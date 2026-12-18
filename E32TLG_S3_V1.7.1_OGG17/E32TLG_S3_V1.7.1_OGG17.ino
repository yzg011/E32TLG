/* ============================================================================
   E32TLG 中文版 v2‑HTTPClient 长轮询版 + 标题栏时分显示 + TG语音播放(V1.2.0)
   ESP32 + SH1106 128x64 (I2C) + 旋转编码器 + Telegram 家庭留言机
   ✔ 完全移除 UniversalTelegramBot，使用 HTTPClient 实现 getUpdates 长轮询
   ✔ 无Webhook、不需要证书；超时保护，超长消息/图片不会卡死后台任务
   ✔ 保留全部原有UI、按键、WiFiManager配置、NVS存储、蜂鸣器
   ✔ 标题栏 HH:MM 网络时间，放在标题文字和右上角图标中间
   ✔ Telegram OTA —— 发 /flash 后把 .bin 直接发给机器人即可远程升级（仅联系人1）
   ✔ 修复：/change 选中无 Chat ID 联系人后，发送不再反复报错；切换后界面即时刷新
   ---------------------------------------------------------------------------
   ★ V1.1.0 新增：接收 Telegram 语音消息并用 MAX98357A(I2S) 播放
     - 语音格式为 OGG 容器 + Opus 编码，这里做完整 OGG 页/分段表解析（稳定版）
     - Opus 用 libopus 全解码器（TG 语音多为 SILK/混合模式，CELT-only 解不出来）
     - 播放运行在独立任务，不阻塞 Telegram 长轮询与界面
     - 播放期间：旋转编码器=音量，编码器键=暂停/继续，返回键/确认键=停止
     - 播放期间自动暂停 getUpdates 轮询，避免双 TLS 连接抢内存
   ---------------------------------------------------------------------------
   依赖库
     U8g2 >= 2.35 / WiFiManager >= 2.0.17 / ArduinoJson >= 6
     esp32_opus 1.0.3（作者 sh123，Arduino 库管理器搜 esp32_opus）
     Update（ESP32 Arduino Core 内置，无需额外安装）
     ESP32 核心驱动 driver/i2s.h（内置，无需安装）
    硬件接线（ESP32-S3，Simplex 分离输入/输出）
      MAX98357A : DIN->GPIO7   BCLK->GPIO15  LRC->GPIO16  VIN->5V  GND->GND
      INMP441   : WS->GPIO4    SCK->GPIO5    SD->GPIO6    VDD->3V3  L/R->GND
      OLED SSD1306 : SDA->GPIO41  SCL->GPIO42  VCC->3V3  GND->GND
      PTT 按键  : GPIO0 -> GND（按住录音，松开发送；INPUT_PULLUP）
      注意 GPIO0 是 BOOT 脚：上电/复位时不要按住，否则会进下载模式
    分区表：使用工程目录里的 partitions.csv（16MB，双 3MB APP + 9MB SPIFFS）
             IDE 里 Partition Scheme 选 Custom
   字库：u8g2_font_wqy12_t_gb2312 或 u8g2_font_wqy12_t_gb2312a(更小111KB)
   ============================================================================ */
#include <Wire.h>
#include <SPIFFS.h>
#include <U8g2lib.h>
#include <WiFi.h>
#include <WiFiClientSecure.h>
#include <esp_task_wdt.h>
#include <HTTPClient.h>
#include <Update.h>
#include <ArduinoJson.h>
#include <Preferences.h>
#include <WiFiManager.h>
#include <time.h>
#include <driver/i2s.h>
#include <opus.h>
#include <Adafruit_NeoPixel.h>

/* ---------------------------------------------------------------------------
   引脚定义（ESP32-S3）
   GPIO 0/3/45/46 是 strapping 脚，26~37 被 flash/PSRAM 占用，一律避开
   --------------------------------------------------------------------------- */
#define ENC_A        8
#define ENC_B        9
#define ENC_BTN      20
#define BTN_BACK     40
#define BTN_CONFIRM  39
#define BUZZER       21          // 原 35：OPI PSRAM 数据线，禁止占用；改到 21
#define WS2812_PIN   48          // 板载 RGB 状态灯（单颗，NEO_GRB）

/* ---------------------------------------------------------------------------
   状态灯（WS2812）：只改状态变量，由独立任务刷新，任何任务里都能安全调用
   --------------------------------------------------------------------------- */
#define LED_KAPAL   0            // 关
#define LED_SABIT   1            // 常亮
#define LED_YAVAS   2            // 慢闪 500ms
#define LED_HIZLI   3            // 快闪 150ms
#define LED_BIRKEZ  4            // 闪一次后自动关

#define LED_MAVI    0, 0, 255
#define LED_YESIL   0, 255, 0
#define LED_KIRMIZI 255, 0, 0

Adafruit_NeoPixel wsLed(1, WS2812_PIN, NEO_GRB + NEO_KHZ800);

static volatile uint8_t  ledR = 0, ledG = 0, ledB = 0, ledMod = LED_KAPAL;
static volatile uint32_t ledBitisMs = 0;      // 定时自动熄灭（0 = 不自动）
static volatile uint32_t ledSeq = 0;          // 指令序号：每次 ledAyarla 自增
static uint32_t ledZaman = 0;                 // 最后一条指令的时刻（空闲熄灯用）

/* sureMs > 0 时到点自动关灯。只写参数 + 序号，真正驱动灯的是 ledGorevi */
static void ledAyarla(uint8_t r, uint8_t g, uint8_t b, uint8_t mod, uint32_t sureMs = 0) {
  ledR = r; ledG = g; ledB = b;
  ledBitisMs = sureMs ? (millis() + sureMs) : 0;
  ledZaman = millis();
  ledMod = mod;
  ledSeq = ledSeq + 1;          // 最后自增，保证任务读到的是完整参数
}

/* 灯的“真实”亮灭状态只由本任务维护，绝不与其它任务共享，
   这样任何任务随时改状态都不会把灯锁死在常亮 */
static void ledGorevi(void *) {
  bool     yan   = false;       // 板上灯的当前状态
  uint32_t sonSeq = 0;
  uint32_t faz    = 0;          // 当前亮/灭相位起点
  uint32_t bitis  = 0;
  uint8_t  mod    = LED_KAPAL;
  uint8_t  r = 0, g = 0, b = 0;

  for (;;) {
    uint32_t seq = ledSeq;
    if (seq != sonSeq) {                        // 有新指令：整帧重置
      sonSeq = seq;
      r = ledR; g = ledG; b = ledB;
      mod = ledMod; bitis = ledBitisMs;
      faz = millis();
      if (yan) { wsLed.clear(); wsLed.show(); yan = false; }
    }
    if (bitis && (int32_t)(millis() - bitis) >= 0) {    // 到点自动关
      bitis = 0; mod = LED_KAPAL;
      if (yan) { wsLed.clear(); wsLed.show(); yan = false; }
    }
    switch (mod) {
      case LED_KAPAL:
        if (yan) { wsLed.clear(); wsLed.show(); yan = false; }
        break;
      case LED_SABIT:
        if (!yan) { wsLed.setPixelColor(0, r, g, b); wsLed.show(); yan = true; }
        break;
      case LED_BIRKEZ: {
        uint32_t d = millis() - faz;
        if (!yan && d >= 60) {
          wsLed.setPixelColor(0, r, g, b); wsLed.show(); yan = true; faz = millis();
        } else if (yan && d >= 220) {
          wsLed.clear(); wsLed.show(); yan = false; mod = LED_KAPAL;
        }
        break;
      }
      default: {
        uint32_t p = (mod == LED_HIZLI) ? 150 : 500;
        if (millis() - faz >= p) {
          faz = millis(); yan = !yan;
          if (yan) wsLed.setPixelColor(0, r, g, b); else wsLed.clear();
          wsLed.show();
        }
        break;
      }
    }
    vTaskDelay(pdMS_TO_TICKS(30));
  }
}

/* ---------------------------------------------------------------------------
   I2S 音频引脚
   输出 MAX98357A：DIN=7  BCLK=15 LRC=16
   输入 INMP441  ：WS=4   SCK=5   SD=6  （L/R 接 GND = 左声道）
   --------------------------------------------------------------------------- */
#define I2S_BCLK_PIN  15
#define I2S_LRC_PIN   16
#define I2S_DOUT_PIN   7
#define I2S_PORT      I2S_NUM_0
#define I2S_ORNEKLEME 48000        // Opus 原生输出 48kHz

/* ---------------------------------------------------------------------------
   OLED I2C：SDA=41 SCL=42
   --------------------------------------------------------------------------- */
#define I2C_SDA_PIN   18
#define I2C_SCL_PIN   17

/* ---------------------------------------------------------------------------
  升级版本
   --------------------------------------------------------------------------- */
#define FIRMWARE_VER "V1.7.1-OGG17"    // 每次升级改这里！刷完看 /ver 确认

/* ---------------------------------------------------------------------------
   基本参数
   --------------------------------------------------------------------------- */
#define FONT_CN          u8g2_font_wqy12_t_gb2312
#define AP_ADI           "E32TLG-Setup"
#define KISI_SAYISI      4
#define TELEGRAM_ARALIK  2000      // 轮询间隔
#define LOG_HB           0         // 1 秒 [HB] 心跳：默认关闭，排障时改 1
#define LOG_STACK        1         // 10 秒 [STACK] 栈水位：不需要改 0
#define CIFT_TIK_ARALIK  300       // 双击判定窗口
#define UZUN_BAS_SURE    2000      // 确认键长按
#define GERI_UZUN_SURE   3000      // 返回键长按
#define TUS_DEBOUNCE     15        // 按键去抖
#define BILDIRIM_SURE    5000      // 新消息提示时长
#define KAYMA_ARALIK     300       // 长文本滚动间隔
#define TUSBAS_TEKRAR    60        // 编码器键防连击
#define TZ_OFFSET        28800     // UTC+8 8*3600

int seciliKisiIndex = -1;

WiFiClientSecure client;
int64_t tg_last_update_id = 0;      // getUpdates offset，持久化在 NVS 的 "upd"
int64_t tgOtaSonUpd       = -1;     // 已处理过的升级 update_id，NVS "otau"，防重复刷机
uint32_t sonNvsYaz        = 0;      // offset 写 NVS 的节流计时
volatile bool tgReInit = false;

U8G2_SH1106_128X64_NONAME_F_HW_I2C u8g2(U8G2_R0, U8X8_PIN_NONE);
Preferences preferences;
WiFiManager wm;

bool encOnceki = false;
bool backOnceki = false;
bool confOnceki = false;

unsigned long sonSaatCizim = 0;

// 时间
struct tm timeinfo;
bool timeSynced = false;

/* ---------------------------------------------------------------------------
   机器人参数（NVS 命名空间 e32tlg）
   --------------------------------------------------------------------------- */
String botToken = "";
String chatIDleri[KISI_SAYISI]   = {"", "", "", ""};
String kisiIsimleri[KISI_SAYISI] = {"妈妈", "爸爸", "姐姐", "家庭群"};

WiFiManagerParameter *pToken = nullptr;
WiFiManagerParameter *pChat[KISI_SAYISI];
WiFiManagerParameter *pIsim[KISI_SAYISI];

/* ---------------------------------------------------------------------------
   Telegram OTA 运行状态
   用法：给机器人发 /flash 看提示 -> 把编译好的 .bin 直接发过去 -> 自动升级重启
   权限：只有「联系人1」的 Chat ID 能触发刷机，其他联系人发 .bin 会被拒绝
   --------------------------------------------------------------------------- */
volatile bool otaSuruyor = false;   // 升级进行中（主循环据此画进度条）
volatile int  otaYuzde   = 0;       // 0~100
volatile bool otaBasarisiz = false; // 升级失败，等主循环提示
bool          otaEkranVardi = false; // 进度画面画过没有（用于恢复主界面）
String otaSonHata = "";

const char *PARAM_ID_CHAT[KISI_SAYISI]  = {"c1", "c2", "c3", "c4"};
const char *PARAM_ID_ISIM[KISI_SAYISI]  = {"n1", "n2", "n3", "n4"};
const char *PARAM_LBL_CHAT[KISI_SAYISI] = {
  "联系人1 Chat ID", "联系人2 Chat ID", "联系人3 Chat ID", "家庭群 Chat ID"
};
const char *PARAM_LBL_ISIM[KISI_SAYISI] = {
  "联系人1 名称", "联系人2 名称", "联系人3 名称", "家庭群 名称"
};

/* ---------------------------------------------------------------------------
   输入字符 / 快捷消息
   --------------------------------------------------------------------------- */
const char *harfler[] = {
  "a", "b", "c", "d", "e", "f", "g", "h", "i", "j",
  "k", "l", "m", "n", "o", "p", "q", "r", "s", "t",
  "u", "v", "w", "x", "y", "z",
  "0", "1", "2", "3", "4", "5", "6", "7", "8", "9",
  " ", ".", "-", "!", "?"
};
int harfSayisi = sizeof(harfler) / sizeof(harfler[0]);

const char *hazirMesajlar[] = {
  "好", "可以", "不行", "我出门了马上到",
  "你在哪里", "我在等你", "等一下马上来"
};
int hazirMesajSayisi = sizeof(hazirMesajlar) / sizeof(hazirMesajlar[0]);

/* ---------------------------------------------------------------------------
   运行状态
   --------------------------------------------------------------------------- */
int seciliKisi = 0;
String aktifChatID = "";
bool kisiSecildi = false;
int mod = 0;              // 0 = 编写消息，1 = 快捷消息
int harfIndex = 0;
String mesaj = "";

volatile int enkoderDegisim = 0;
volatile int encA_son = HIGH;

String mesajGecmisi[KISI_SAYISI][4];
String mesajTipleri[KISI_SAYISI][4];

volatile bool telegramBagli = false;
volatile unsigned long sonBasariliIstek = 0;

int kaymaOffset0 = 0;
int kaymaOffset1 = 0;
unsigned long sonKaymaZamani = 0;
unsigned long sonCizim = 0;
int hazirMesajIndex = 0;

volatile bool bildirimVar = false;
volatile unsigned long bildirimZamani = 0;
unsigned long sonEncAksiyon = 0;
unsigned long sonConfirmZamani = 0;

// TG /change 切换联系人后，通知主循环立即刷新界面
volatile bool uiNeedRefresh = false;

/* ---------------------------------------------------------------------------
   线程间队列（UI <-> Telegram 任务）
   --------------------------------------------------------------------------- */
struct IsPaketi {
  int    kisi;
  String metin;
};
QueueHandle_t kuyrukGelen = nullptr;    // 后台收到的消息
QueueHandle_t kuyrukGiden = nullptr;    // 待发送的消息

volatile bool tgYeniden = false;
volatile bool tgHazir   = false;
volatile bool gonderimBitti = false;
volatile bool gonderimBasarili = false;

/* =========================================================================
   语音播放全局状态（V1.1.0 新增）
   ========================================================================= */
#define SES_BOSTA      0
#define SES_INDIRME    1
#define SES_CALIYOR    2
#define SES_DURAKLAT   3

volatile int  sesDurum    = SES_BOSTA;   // 当前语音状态
volatile bool sesDurdur   = false;       // 停止请求
volatile bool sesDuraklat = false;       // 暂停请求
volatile int  sesSes      = 60;          // 音量 0~100
volatile bool sesHataVar  = false;       // 播放失败标记（主循环负责显示）
volatile int  sesHataKod  = 0;           // 失败阶段：101 getFile / 201 下载 / 202 解码器 / 203 内存
volatile int  sesHataEk   = 0;           // 附加信息（HTTP 状态码 或 opus 错误码）

struct SesIstek {
  int    kisi;
  String fileId;
};
QueueHandle_t kuyrukSes = nullptr;       // 待播放语音队列

/* =========================================================================
   URL编码，用于发送消息POST payload
   ========================================================================= */
String urlEncode(String s) {
  String out;
  for (char c : s) {
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
        || c == '-' || c == '_' || c == '.' || c == '~') {
      out += c;
    } else {
      out += '%';
      char buf[3];
      sprintf(buf, "%02X", (uint8_t)c);
      out += buf;
    }
  }
  return out;
}

// 获取 HH:MM 时间字符串
String getTimeStr() {
  if (!timeSynced || !getLocalTime(&timeinfo)) {
    return "--:--";
  }
  char buf[16];
  strftime(buf, sizeof(buf), "%H:%M", &timeinfo);
  return String(buf);
}

/* =========================================================================
   一、机器人参数存取
   ========================================================================= */
void ayarlariYukle() {
  botToken = preferences.getString("token", "");
  for (int i = 0; i < KISI_SAYISI; i++) {
    chatIDleri[i]   = preferences.getString(PARAM_ID_CHAT[i], "");
    kisiIsimleri[i] = preferences.getString(PARAM_ID_ISIM[i], kisiIsimleri[i]);
    if (kisiIsimleri[i].length() == 0) kisiIsimleri[i] = "联系人" + String(i + 1);
  }
}

void kaydetParametreler() {
  if (pToken != nullptr) botToken = String(pToken->getValue());
  for (int i = 0; i < KISI_SAYISI; i++) {
    if (pChat[i] != nullptr) chatIDleri[i]   = String(pChat[i]->getValue());
    if (pIsim[i] != nullptr) kisiIsimleri[i] = String(pIsim[i]->getValue());
  }
  botToken.trim();
  for (int i = 0; i < KISI_SAYISI; i++) {
    chatIDleri[i].trim();
    kisiIsimleri[i].trim();
    if (kisiIsimleri[i].length() == 0) kisiIsimleri[i] = "联系人" + String(i + 1);
  }
  preferences.putString("token", botToken);
  for (int i = 0; i < KISI_SAYISI; i++) {
    preferences.putString(PARAM_ID_CHAT[i], chatIDleri[i]);
    preferences.putString(PARAM_ID_ISIM[i], kisiIsimleri[i]);
  }
}

/* =========================================================================
/* =========================================================================
   二、Telegram 后台任务（运行在 core 0，HTTPClient getUpdates长轮询）
   统一规则：所有 Telegram 请求固定走 tg.z2m.store 代理，不再访问 api.telegram.org
   ========================================================================= */
#define TG_HOST          "tg.z2m.store"      // 只用代理域名，不再访问官方 api.telegram.org

static String tgUrl(const String &yol) {
  return String("https://") + TG_HOST + "/bot" + botToken + yol;
}

void sendTgAck(String chatId, String msg) {
  ledAyarla(LED_KIRMIZI, LED_YAVAS, 2000);   // 发送文字：红灯闪烁
  Serial.print("[TG] sendTgAck chatId=");
  Serial.println(chatId);

  DynamicJsonDocument ackDoc(512);
  ackDoc["chat_id"] = chatId;
  ackDoc["text"]    = msg;
  String ackBuf;
  serializeJson(ackDoc, ackBuf);

  Serial.print("[TG] body=");
  Serial.println(ackBuf);

  for (int h = 0; h < 2; h++) {
    WiFiClientSecure ackClient;
    ackClient.setInsecure();
    ackClient.setTimeout(4000);

    HTTPClient ackHttp;
    if (!ackHttp.begin(ackClient, tgUrl("/sendMessage"))) {
      Serial.printf("[TG] %s begin 失败\n", h == 0 ? "第1次" : "第2次");
      continue;
    }
    ackHttp.addHeader("Content-Type", "application/json");

    int code = ackHttp.POST(ackBuf);
    Serial.printf("[TG] %s code=%d\n", h == 0 ? "第1次" : "第2次", code);
    Serial.println(ackHttp.getString());
    ackHttp.end();

    if (code > 0) return;          // 拿到 HTTP 响应就算通，不再换地址
    delay(150);
  }
}
int chatIDdenKisiIndex(String chatID, String fromID) {
  for (int i = 0; i < KISI_SAYISI; i++) {
    if (chatIDleri[i].length() > 0 && chatID == chatIDleri[i]) return i;
  }
  if (chatIDleri[3].length() > 0 && chatID == chatIDleri[3]) return 3;
  for (int i = 0; i < 3; i++) {
    if (chatIDleri[i].length() > 0 && fromID == chatIDleri[i]) return 3;
  }
  return -1;
}

void tgGorevi(void *param) {
  unsigned long sonPoll = 0;
  int pollFailCnt = 0;

  for (;;) {

    if(tgYeniden || tgReInit){
      tgYeniden = false;
      tgReInit = false;
      tgHazir = false;
      pollFailCnt = 0;
      // 不从 0 重来：否则会把 24 小时内的旧消息（含 .bin）再拉一遍，导致重复刷机
      tg_last_update_id = preferences.getLong64("upd", 0);
      tgOtaSonUpd       = preferences.getLong64("otau", -1);
      Serial.printf("[TG] 恢复 offset=%lld  otaUpd=%lld\n",
                    (long long)tg_last_update_id, (long long)tgOtaSonUpd);
      telegramBagli = false;
      if(botToken.length() < 20){
        tgHazir = true;
        vTaskDelay(pdMS_TO_TICKS(500));
        continue;
      }
      tgHazir = true;
      sonPoll = millis();
    }

    if (!tgHazir || botToken.length()<20) {
      vTaskDelay(pdMS_TO_TICKS(100));
      continue;
    }

    if(pollFailCnt >=5){
      Serial.println(F("[TG]连续失败"));
      pollFailCnt = 0;
      vTaskDelay(pdMS_TO_TICKS(300));
      continue;
    }

    /* ---- 处理待发送消息队列 ---- */
    IsPaketi *s = nullptr;
    if (xQueueReceive(kuyrukGiden, &s, 0) == pdTRUE) {
      bool ok = false;
      if(chatIDleri[s->kisi].length()>0){
        String payload = "chat_id="+chatIDleri[s->kisi]+"&text="+urlEncode(s->metin);
        for(int h=0; h<2; h++){
          WiFiClientSecure cl;
          cl.setInsecure();
          cl.setHandshakeTimeout(4);
          cl.setTimeout(4000);
          HTTPClient hc;
          if(!hc.begin(cl, tgUrl("/sendMessage"))){
            Serial.printf("[TG] 发送%s begin 失败\n", h==0?"第1次":"第2次");
            cl.stop();
            continue;
          }
          hc.addHeader("Content-Type","application/x-www-form-urlencoded");
          int httpCode = hc.POST(payload);
          hc.end();
          cl.stop();
          if(httpCode == 200){
            ok = true;
            sonBasariliIstek = millis();
            pollFailCnt = 0;
            break;
          }
          Serial.printf("[TG] 发送%s code=%d\n", h==0?"第1次":"第2次", httpCode);
          delay(120);
        }
        if(!ok) pollFailCnt++;
      }
      gonderimBasarili = ok;
      gonderimBitti = true;
      delete s;
      continue;
    }

    /* ---- 音频任务占用网络时，暂停轮询，避免双 TLS 抢堆内存 ---- */
    if (sesDurum != SES_BOSTA) {
      sonPoll = millis();          // 不累计轮询延迟，播完立刻接着拉
      sonBasariliIstek = millis(); // WiFi 正在传音频，连接是好的
      vTaskDelay(pdMS_TO_TICKS(50));
      continue;
    }

    /* ---- getUpdates 长轮询接收消息 ---- */
    if (WiFi.status() == WL_CONNECTED && millis() - sonPoll >= TELEGRAM_ARALIK) {
      sonPoll = millis();
      // 每次请求都新建 client：复用同一个 WiFiClientSecure 在上一次握手失败后会残留状态，
      // 表现为之后一直 code=-1（日志里"代理 code=-1"就是这个）
      int    httpCode = -1;
      String payload;
      for (int h = 0; h < 2; h++) {
        WiFiClientSecure cl;
        cl.setInsecure();
        cl.setHandshakeTimeout(4);
        cl.setTimeout(4000);
        HTTPClient hc;
        if (!hc.begin(cl, tgUrl("/getUpdates?timeout=1&offset=" + String(tg_last_update_id)))) {
          Serial.printf("[TG] getUpdates %s begin 失败\n", h == 0 ? "第1次" : "第2次");
          cl.stop();
          continue;
        }
        hc.setTimeout(4000);
        httpCode = hc.GET();
        if (httpCode == 200) {
          payload = hc.getString();
        } else {
          Serial.printf("[TG] getUpdates %s code=%d，换地址\n",
                        h == 0 ? "第1次" : "第2次", httpCode);
        }
        hc.end();
        cl.stop();
        if (httpCode == 200) break;
        delay(150);
      }
      // 安静模式：无新消息且 code=200 时完全不打印，只在有消息或出错时留痕
      if (httpCode != 200) {
        Serial.printf("[TG] 拉取失败 code=%d heap=%d\n", httpCode, ESP.getFreeHeap());
      }
      if (httpCode == 200) {
        DynamicJsonDocument doc(4096);
        DeserializationError err = deserializeJson(doc,payload);
        if(!err && doc["ok"]==true){
          JsonArray res = doc["result"];
          if (res.size() > 0) {
            Serial.printf("[TG] 收到 %u 条新消息 heap=%d\n",
                          (unsigned)res.size(), ESP.getFreeHeap());
            Serial.flush();
          }
          for(JsonObject item : res){
            int64_t upd_id = item["update_id"];
            tg_last_update_id = upd_id + 1;

            // offset 定期落盘，重启后不会把旧消息再吃一遍
            if (millis() - sonNvsYaz > 3000) {
              sonNvsYaz = millis();
              preferences.putLong64("upd", tg_last_update_id);
            }

            if(!item.containsKey("message")) continue;
            JsonObject msg = item["message"];

            /* ================= 固件文件（Telegram OTA） ================= */
            if (msg.containsKey("document")) {
              String oChatId = msg["chat"]["id"].as<String>();
              String oAd     = msg["document"]["file_name"].as<String>();
              String oFileId = msg["document"]["file_id"].as<String>();
              int    oBoyut  = msg["document"]["file_size"] | 0;

              Serial.printf("[OTA] 收到文件 %s (%d 字节)\n", oAd.c_str(), oBoyut);

              // 二次保险：太久以前发的 .bin（重启后补拉到的）一律不再刷
              time_t simdi = time(nullptr);
              int    mdate = msg["date"] | 0;
              bool   eskiMsg = (simdi > 1700000000 && mdate > 0 &&
                                (simdi - (time_t)mdate) > 120);

              if (!otaYetkiliMi(oChatId)) {
                sendTgAck(oChatId, "❌ 只有管理员（联系人1）可以升级固件");
              } else if (!oAd.endsWith(".bin") && !oAd.endsWith(".BIN")) {
                sendTgAck(oChatId, "⚠️ 只接受 .bin 固件文件，收到的是 " + oAd);
              } else if (oBoyut <= 0 || oBoyut > 4 * 1024 * 1024) {
                sendTgAck(oChatId, "⚠️ 文件大小异常（" + String(oBoyut) + " 字节），已拒绝");
              } else if (eskiMsg) {
                Serial.printf("[OTA] 跳过历史 .bin（%d 秒前发的）\n",
                              (int)(simdi - (time_t)mdate));
                preferences.putLong64("upd", tg_last_update_id);
              } else if (upd_id <= tgOtaSonUpd) {
                // 重启后重新拉到的同一条/更旧的 .bin，直接吃掉，不再刷一次
                Serial.printf("[OTA] 跳过已处理过的 update_id=%lld\n", (long long)upd_id);
                preferences.putLong64("upd", tg_last_update_id);
              } else {
                // 先记账再刷机，这样即使升级中途重启也不会重来
                tgOtaSonUpd = upd_id;
                preferences.putLong64("otau", upd_id);
                preferences.putLong64("upd", tg_last_update_id);
                tgOtaBaslat(oChatId, oFileId, oAd, oBoyut);   // 内部成功会重启
              }
              continue;
            }

            /* ================= 语音消息（V1.1.0 新增） ================= */
            if (msg.containsKey("voice")) {
              String chatIdStr = msg["chat"]["id"].as<String>();
              String fromIdStr = msg["from"]["id"].as<String>();
              String vFileId   = msg["voice"]["file_id"].as<String>();
              int    vSure     = msg["voice"]["duration"] | 0;

              int vIdx = chatIDdenKisiIndex(chatIdStr, fromIdStr);
              if (vIdx >= 0 && vFileId.length() > 0) {
                // 1) 把“[语音 5s]”当普通消息投递，界面/蜂鸣器由主循环统一处理
                IsPaketi *vg = new IsPaketi();
                vg->kisi  = vIdx;
                vg->metin = "[语音 " + String(vSure) + "s]";
                if (xQueueSend(kuyrukGelen, &vg, 0) != pdTRUE) delete vg;

                // 2) 播放请求投递给音频任务
                SesIstek *sr = new SesIstek();
                sr->kisi   = vIdx;
                sr->fileId = vFileId;
                if (xQueueSend(kuyrukSes, &sr, 0) != pdTRUE) {
                  delete sr;
                  Serial.println("[SES] 播放队列已满，丢弃本条语音");
                }
              }
              continue;
            }

            if(!msg.containsKey("text")) continue;

            String chatIdStr = msg["chat"]["id"].as<String>();
            String fromIdStr = msg["from"]["id"].as<String>();
            String textRaw = msg["text"].as<String>();

            // /start 判断
            if (textRaw == "/start") {
              if(telegramBagli){
                sendTgAck(chatIdStr, "✅ 设备在线");
              }
              continue;
            }

if (textRaw == "/check") {
  Serial.println("[TG] 进入 /check");
  sendTgAck(chatIdStr, "👤 当前选中：" + kisiIsimleri[seciliKisi]);
  continue;
}

if (textRaw == "/ver") {
  Serial.println("[TG] 进入 /Ver");
  sendTgAck(chatIdStr, "📦 当前版本：" + String(FIRMWARE_VER));
  continue;
}

if (textRaw == "/flash" || textRaw == "/ota") {
  Serial.println("[TG] 进入 /flash");
  if (!otaYetkiliMi(chatIdStr)) {
    sendTgAck(chatIdStr, "❌ 只有管理员（联系人1）可以升级固件");
    continue;
  }
  sendTgAck(chatIdStr, "📦 当前版本：" + String(FIRMWARE_VER) +
                       "\n\n升级方法：把编译好的 .bin 文件直接发给我即可。\n"
                       "Arduino IDE：项目 -> 导出已编译的二进制文件\n"
                       "（文件在 build 输出目录，改名不影响）");
  continue;
}



if (textRaw == "/change") {
  int foundIdx = chatIDdenKisiIndex(chatIdStr, fromIdStr);
  if (foundIdx >= 0) {
    seciliKisiIndex = foundIdx;
    seciliKisi = foundIdx;
    aktifChatID = chatIDleri[foundIdx];

    // 直接进入该联系人聊天界面
    kisiSecildi = true;
    mod = 0;
    mesaj = "";
    harfIndex = 0;

    kaymaOffset0 = 0;
    kaymaOffset1 = 0;
    uiNeedRefresh = true;

    String ack = "✅ 已切换到：" + kisiIsimleri[foundIdx];
    if (aktifChatID.length() == 0) {
      ack += "\n⚠️ 该联系人未配置 Chat ID，无法发送消息";
    }
    sendTgAck(chatIdStr, ack);
  } else {
    sendTgAck(chatIdStr, "❌ 你不在联系人列表中");
  }
  continue;
}



            if(textRaw.length()>280) textRaw = textRaw.substring(0,280);

            int idx = chatIDdenKisiIndex(chatIdStr, fromIdStr);
            if(idx < 0) continue;

            IsPaketi *g = new IsPaketi();
            g->kisi = idx;
            g->metin = textRaw;
            if(xQueueSend(kuyrukGelen,&g,0) != pdTRUE){
              delete g;
            } else {
              ledAyarla(LED_YESIL, LED_YAVAS, 1500);   // 收到文字：绿灯闪烁
            }
          }
          telegramBagli = true;
          sonBasariliIstek = millis();
        }else{
          pollFailCnt++;
        }
      }else{
        pollFailCnt++;
      }
    }

    if(millis() - sonBasariliIstek >15000){
      telegramBagli = false;
    }
    vTaskDelay(pdMS_TO_TICKS(50));
  }
}

/* =========================================================================
   三、显示辅助
   ========================================================================= */
int metinGenisligi(const String &s) {
  return u8g2.getUTF8Width(s.c_str());
}

void kayanYaz(int y, const String &s, int ofs) {
  if (s.length() == 0) return;
  int w = metinGenisligi(s);
  if (w <= 126) {
    u8g2.drawUTF8(0, y, s.c_str());
    return;
  }
  String tekrar = s + "     ";
  int wt = metinGenisligi(tekrar);
  int y0 = (y - 11 < 0) ? 0 : (y - 11);
  u8g2.setClipWindow(0, y0, 128, y + 2);
  u8g2.drawUTF8(-ofs, y, tekrar.c_str());
  u8g2.drawUTF8(-ofs + wt, y, tekrar.c_str());
  u8g2.setMaxClipWindow();
}

void girisYaz(int y, const String &s) {
  int w = metinGenisligi(s);
  int x = (w <= 126) ? 0 : (126 - w + 2);
  u8g2.setClipWindow(0, y - 11, 128, 64);
  u8g2.drawUTF8(x, y, s.c_str());
  u8g2.setMaxClipWindow();
}

void ekranMesaj(const String &satir1, const String &satir2) {
  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.drawUTF8(0, 11, "E32TLG");
  u8g2.drawLine(0, 14, 127, 14);
  if (satir1.length()) kayanYaz(30, satir1, 0);
  if (satir2.length()) kayanYaz(46, satir2, 0);
  u8g2.sendBuffer();
  sonCizim = millis();
}

/* =========================================================================
   四、状态图标
   ========================================================================= */
void wifiIkonu(int x, bool bagli) {
  int yukseklikler[] = {3, 5, 7, 9};
  int rssi = WiFi.RSSI();
  int doluCubuk = 0;
  if (bagli) {
    if      (rssi >= -55) doluCubuk = 4;
    else if (rssi >= -65) doluCubuk = 3;
    else if (rssi >= -75) doluCubuk = 2;
    else                  doluCubuk = 1;
  }
  for (int i = 0; i < 4; i++) {
    int cx = x + i * 4;
    int cy = 11;
    int h  = yukseklikler[i];
    if (i < doluCubuk) u8g2.drawBox(cx, cy - h, 3, h);
    else               u8g2.drawFrame(cx, cy - h, 3, h);
  }
  if (!bagli) u8g2.drawStr(x + 18, 10, "!");
}

void telegramIkonu(int x, bool bagli) {
  if (bagli) {
    u8g2.drawLine(x,     6, x + 3, 10);
    u8g2.drawLine(x + 1, 6, x + 4, 10);
    u8g2.drawLine(x + 3, 10, x + 9, 2);
    u8g2.drawLine(x + 4, 10, x + 10, 2);
  } else {
    u8g2.drawLine(x,     2, x + 9, 11);
    u8g2.drawLine(x + 1, 2, x + 10, 11);
    u8g2.drawLine(x + 9, 2, x, 11);
    u8g2.drawLine(x + 10, 2, x + 1, 11);
  }
}

void mektupIkonu(int x) {
  u8g2.drawFrame(x, 3, 12, 8);
  u8g2.drawLine(x, 3, x + 6, 8);
  u8g2.drawLine(x + 12, 3, x + 6, 8);
}

// 语音播放指示图标（标题栏右侧，替换 Telegram 图标位置前的小图标）
void sesIkonu(int x) {
  // 小喇叭
  u8g2.drawBox(x, 5, 3, 5);
  u8g2.drawLine(x + 3, 5, x + 6, 2);
  u8g2.drawLine(x + 3, 9, x + 6, 12);
  u8g2.drawLine(x + 6, 2, x + 6, 12);
}

/* =========================================================================
   五、界面
   ========================================================================= */
void kisiSecimEkrani() {
  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.setDrawColor(1);
  u8g2.drawUTF8(0, 11, "E32TLG");
  // 选人界面也加上时间
  String t = getTimeStr();
  int tw = metinGenisligi(t);
  u8g2.drawUTF8(128 - tw - 2, 11, t.c_str());
  u8g2.drawLine(0, 14, 127, 14);
  u8g2.drawUTF8(0, 26, "发送给谁");
  if (seciliKisi > 0)
    u8g2.drawUTF8(3, 39, kisiIsimleri[seciliKisi - 1].c_str());
  u8g2.drawBox(0, 41, 128, 13);
  u8g2.setDrawColor(0);
  String seciliAd = kisiIsimleri[seciliKisi];
  if (seciliKisi == 3) seciliAd = "* " + seciliAd;
  u8g2.drawUTF8(3, 51, seciliAd.c_str());
  u8g2.setDrawColor(1);
  if (seciliKisi < KISI_SAYISI - 1)
    u8g2.drawUTF8(3, 63, kisiIsimleri[seciliKisi + 1].c_str());
  u8g2.sendBuffer();
  sonCizim = millis();
}

void apCallback(WiFiManager *m) {
  ledAyarla(LED_MAVI, LED_HIZLI);      // 配网门户打开：蓝色快闪
  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.drawUTF8(0, 11, "配置模式");
  u8g2.drawLine(0, 14, 127, 14);
  u8g2.drawUTF8(0, 28, "热点 " AP_ADI);
  u8g2.drawUTF8(0, 44, "打开 192.168.4.1");
  u8g2.drawUTF8(0, 58, "配置WiFi和机器人");
  u8g2.sendBuffer();
  sonCizim = millis();
}

String mesajSatiri(int idx) {
  String t = mesajGecmisi[seciliKisi][idx];
  if (t.length() == 0) return "";
  String p = (mesajTipleri[seciliKisi][idx] == "ben") ? "我> " : "对< ";
  return p + t;
}

void ekraniGuncelle() {
  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.setDrawColor(1);
  String baslik = "> " + kisiIsimleri[seciliKisi];
  String timestr = getTimeStr();
  int titleW = metinGenisligi(baslik);
  int timeW  = metinGenisligi(timestr);

  // 先画标题文字
  u8g2.drawUTF8(0, 11, baslik.c_str());
  // 时间放在标题后面，留一点空隙
  int timeX = titleW + 4;
  // 防止时间跑到图标区域，超过就不画时间
  if(timeX + timeW < 84){
    u8g2.drawUTF8((128-timeW)/2, 11, timestr.c_str());
  }

  if (bildirimVar && millis() - bildirimZamani < BILDIRIM_SURE) {
    if ((millis() - bildirimZamani) % 400 < 200) mektupIkonu(114);
  } else {
    wifiIkonu(88, WiFi.status() == WL_CONNECTED);
    if (WiFi.status() == WL_CONNECTED) {
      if (sesDurum != SES_BOSTA) {
        // 播放中：本来放 Telegram 状态图标的位置改成闪烁的小喇叭
        // 400ms 亮 / 400ms 灭，主循环播放期间每 200ms 重画一次，所以闪得出来
        if ((millis() / 400) % 2 == 0) sesIkonu(112);
      } else {
        telegramIkonu(112, telegramBagli);
      }
    }
  }
  u8g2.drawLine(0, 14, 127, 14);
  if (mod == 0) {
    String s1 = mesajSatiri(1);
    if (s1.length()) kayanYaz(26, s1, kaymaOffset1);
    String s0 = mesajSatiri(0);
    if (s0.length()) kayanYaz(39, s0, kaymaOffset0);
    u8g2.drawLine(0, 50, 127, 50);

    /* ---- 底部状态行：语音播放时显示状态+音量条，否则显示输入行 ---- */
    if (sesDurum != SES_BOSTA) {
      const char *et = "播放中";
      if (sesDurum == SES_INDIRME)       et = "载入中";
      else if (sesDurum == SES_DURAKLAT) et = "已暂停";
      u8g2.drawUTF8(0, 62, et);
      u8g2.drawFrame(46, 53, 80, 10);
      int bw = map(sesSes, 0, 100, 0, 78);
      if (bw > 0) u8g2.drawBox(47, 54, bw, 8);
    } else {
      girisYaz(62, ">" + mesaj + String(harfler[harfIndex]));
    }
  } else {
    u8g2.drawUTF8(0, 26, "快捷消息");
    u8g2.drawLine(0, 29, 127, 29);
    if (hazirMesajIndex > 0)
      kayanYaz(39, String(hazirMesajlar[hazirMesajIndex - 1]), 0);
    u8g2.drawBox(0, 41, 128, 13);
    u8g2.setDrawColor(0);
    u8g2.drawUTF8(3, 51, hazirMesajlar[hazirMesajIndex]);
    u8g2.setDrawColor(1);
    if (hazirMesajIndex < hazirMesajSayisi - 1)
      kayanYaz(63, String(hazirMesajlar[hazirMesajIndex + 1]), 0);
  }
  u8g2.sendBuffer();
  sonCizim = millis();
  sonSaatCizim = millis();
}

/* =========================================================================
   六、提示音（优先走喇叭，没接喇叭才用蜂鸣器）
   提示音改为 QQ 风格的两连音“嘀嘀”
   ========================================================================= */
bool hoparlorHazir = false;     // i2sBaslat() 成功置 true

/* 静音填充，用于音符之间留空隙 */
static void i2sSessiz(uint16_t ms) {
  if (!hoparlorHazir) return;
  int16_t sifir[128];
  memset(sifir, 0, sizeof(sifir));
  int kalan = I2S_ORNEKLEME * ms / 1000;
  while (kalan > 0) {
    int n = kalan > 128 ? 128 : kalan;
    size_t bw = 0;
    if (i2s_write(I2S_PORT, sifir, n * sizeof(int16_t), &bw, pdMS_TO_TICKS(100)) != ESP_OK) break;
    kalan -= n;
  }
}

/* 合成一个音符：正弦 + 二次谐波，起音 4ms 淡入，之后指数衰减 */
static void i2sNota(uint16_t frekans, uint16_t ms, uint8_t ses) {
  if (!hoparlorHazir || ms == 0) return;

  int16_t buf[192];
  int     toplam = I2S_ORNEKLEME * ms / 1000;
  float   faz    = 0.0f;
  float   adim   = 2.0f * PI * frekans / I2S_ORNEKLEME;
  int     amp    = 16000 * (int)ses / 100;
  if (amp > 24000) amp = 24000;
  const float sure = ms / 1000.0f;

  for (int yaz = 0; yaz < toplam; ) {
    int n = (toplam - yaz) > 192 ? 192 : (toplam - yaz);
    for (int i = 0; i < n; i++) {
      float t   = (float)(yaz + i) / I2S_ORNEKLEME;
      float atak = t / 0.004f;                       // 4ms 起音
      if (atak > 1.0f) atak = 1.0f;
      float sonum = expf(-2.6f * t / sure);          // 指数衰减
      float v = (sinf(faz) + 0.22f * sinf(2.0f * faz)) * atak * sonum;
      buf[i] = (int16_t)(v * amp);
      faz += adim;
      if (faz > 2.0f * PI) faz -= 2.0f * PI;
    }
    size_t bw = 0;
    if (i2s_write(I2S_PORT, buf, n * sizeof(int16_t), &bw, pdMS_TO_TICKS(200)) != ESP_OK) return;
    yaz += n;
  }
}

int bipTip = 0;
uint8_t bipAdim = 0;
unsigned long bipSonraki = 0;

/* tip 1 = 收到新消息（QQ 两连音）
   tip 2 = 操作/发送成功（单声轻“叮”） */
void bipBaslat(uint8_t tip) {
  bipTip = tip;

  // 喇叭已就绪，并且当前没有在放语音 → 用喇叭出提示音
  if (hoparlorHazir && sesDurum == SES_BOSTA) {
    bipAdim = 0;
    if (tip == 1) {
      i2sNota(880,  70, sesSes);      // 嘀
      i2sSessiz(45);
      i2sNota(1174, 95, sesSes);      // 嘀（高一度）
    } else {
      i2sNota(1318, 80, sesSes);      // 叮
    }
    return;
  }

  // 没有喇叭（或正在播语音）→ 退回无源蜂鸣器
  bipAdim = 1;
  if (tip == 1)      tone(BUZZER, 880,  70);
  else if (tip == 2) tone(BUZZER, 1318, 80);
  bipSonraki = millis() + 200;
}

void bipDongu() {
  if (bipAdim == 0) return;
  if ((long)(millis() - bipSonraki) < 0) return;
  if (bipTip == 1) {
    if (bipAdim == 1) {
      tone(BUZZER, 880, 70);
      bipAdim = 2;
      bipSonraki = millis() + 160;
    } else if (bipAdim == 2) {
      tone(BUZZER, 1174, 95);
      bipAdim = 0;
    } else {
      bipAdim = 0;
    }
  } else {
    if (bipAdim == 1) {
      tone(BUZZER, 1318, 80);
      bipAdim = 0;
    } else {
      bipAdim = 0;
    }
  }
}
/* =========================================================================
   七、消息处理
   ========================================================================= */
bool aktifKisidanMi(int kisiIndex) {
  return kisiIndex == seciliKisi;
}

void mesajEkle(String mesajMetni, String tip, int kisiIndex) {
  if (kisiIndex < 0 || kisiIndex >= KISI_SAYISI) return;
  mesajMetni.replace("\r", " ");
  mesajMetni.replace("\n", " ");
  mesajMetni.replace("\t", " ");
  if (mesajMetni.length() > 300) mesajMetni = mesajMetni.substring(0, 300);
  for (int i = 3; i > 0; i--) {
    mesajGecmisi[kisiIndex][i] = mesajGecmisi[kisiIndex][i - 1];
    mesajTipleri[kisiIndex][i] = mesajTipleri[kisiIndex][i - 1];
  }
  mesajGecmisi[kisiIndex][0] = mesajMetni;
  mesajTipleri[kisiIndex][0] = tip;
  if (kisiIndex == seciliKisi) {
    kaymaOffset0 = 0;
    kaymaOffset1 = 0;
  }
}

void mesajGonder(String m) {
  if (m.length() == 0) return;
  // 每次发送前重新同步当前联系人 Chat ID，避免 TG /change 后变量不同步
  aktifChatID = chatIDleri[seciliKisi];

  if (!tgHazir || botToken.length() < 20) {
    ekranMesaj("机器人未就绪", "长按返回键重新配置");
    delay(900);
    ekraniGuncelle();
    return;
  }
  if (chatIDleri[seciliKisi].length() == 0) {
    ekranMesaj("该联系人无 Chat ID", "长按返回键配置");
    delay(900);
    ekraniGuncelle();
    return;
  }
  mesajEkle(m, "ben", seciliKisi);
  IsPaketi *p = new IsPaketi();
  p->kisi  = seciliKisi;
  p->metin = m;
  if (xQueueSend(kuyrukGiden, &p, 0) != pdTRUE) {
    delete p;
    ekranMesaj("发送失败", "队列已满稍后再试");
    delay(900);
  }
  bipBaslat(2);
  ekraniGuncelle();
}

void kuyruguIsle() {
  IsPaketi *g = nullptr;
  bool yeniVar = false;
  while (xQueueReceive(kuyrukGelen, &g, 0) == pdTRUE) {
    if (g->metin.length() > 0) {
      mesajEkle(g->metin, "o", g->kisi);
      if (g->kisi != seciliKisi) {
        bildirimVar = true;
        bildirimZamani = millis();
      }
      yeniVar = true;
    }
    delete g;
  }
  if (yeniVar) {
    bipBaslat(1);
    if (kisiSecildi) ekraniGuncelle();
  }
  if (gonderimBitti) {
    gonderimBitti = false;
    if (!gonderimBasarili) {
      ekranMesaj("发送失败", "请检查网络或 Chat ID");
      delay(900);
      ekraniGuncelle();
    }
  }
}

/* =========================================================================
   七-B、Telegram OTA（内建在长轮询里，不再需要 TelegramOTA 库）
   发 /flash 给机器人 -> 按提示把 .bin 直接发过去 -> 写入 OTA 分区 -> 重启
   只有「联系人1」是管理员，其他联系人发 .bin 会被拒绝
   ========================================================================= */
bool otaYetkiliMi(const String &chatId) {
  if (chatIDleri[0].length() > 0 && chatId == chatIDleri[0]) return true;
  return false;
}

// 取 file_path（固定走代理）；失败返回空串
String tgDosyaYolu(const String &fileId, int &sonKod) {
  for (int h = 0; h < 2; h++) {
    String host   = String("https://") + TG_HOST;
    String getUrl = host + "/bot" + botToken + "/getFile?file_id=" + fileId;

    WiFiClientSecure c;
    c.setInsecure();
    c.setTimeout(15000);

    HTTPClient http;
    if (!http.begin(c, getUrl)) {
      vTaskDelay(pdMS_TO_TICKS(200));
      continue;
    }
    http.setTimeout(15000);
    sonKod = http.GET();

    if (sonKod == 200) {
      String p = http.getString();
      http.end();
      DynamicJsonDocument d(1024);
      if (!deserializeJson(d, p) && d["ok"].as<bool>()) {
        String fp = d["result"]["file_path"].as<String>();
        if (fp.length() > 0) return fp;
      }
    } else {
      http.end();
    }
    vTaskDelay(pdMS_TO_TICKS(200));
  }
  return "";
}

/* ---- 下载 .bin 刷进 OTA 分区；成功直接重启，不返回 ---- */
void tgOtaBaslat(String chatId, String fileId, String dosyaAdi, int boyut) {
  Serial.println("[OTA] 收到固件 " + dosyaAdi + " " + String(boyut) + " 字节");
  sendTgAck(chatId, "📥 收到固件 " + dosyaAdi + "（" + String(boyut / 1024) +
                    " KB），开始升级…\n当前 " + String(FIRMWARE_VER) + "，请勿断电");

  sesDurdur    = true;        // 停掉正在播的语音，腾出内存
  otaSuruyor   = true;
  otaYuzde     = 0;
  otaBasarisiz = false;

  String hata  = "";
  int    sonKod = 0;

  /* ---------- 1. getFile ---------- */
  String fPath = tgDosyaYolu(fileId, sonKod);
  if (fPath.length() == 0) {
    hata = "取文件信息失败 " + String(sonKod);
  } else {
    Serial.println("[OTA] file_path=" + fPath);

    /* ---------- 2. 下载并边下边写 ---------- */
    String aday[2];
    aday[0] = "https://tg.z2m.store/file/bot" + botToken + "/" + fPath;
    aday[1] = "https://tg.z2m.store/bot"      + botToken + "/" + fPath;

    bool tamam = false;

    for (int i = 0; i < 2 && !tamam; i++) {
      WiFiClientSecure c;
      c.setInsecure();
      c.setTimeout(20000);

      HTTPClient http;
      if (!http.begin(c, aday[i])) {
        vTaskDelay(pdMS_TO_TICKS(300));
        continue;
      }
      http.setTimeout(20000);
      int code = http.GET();
      Serial.printf("[OTA] 地址%d 返回 %d\n", i + 1, code);

      if (code == 200) {
        int    len    = http.getSize();
        size_t toplam = (len > 0) ? (size_t)len : (size_t)boyut;
        Serial.printf("[OTA] 固件长度 %u\n", (unsigned)toplam);

        if (!Update.begin(toplam)) {
          hata = "Update.begin 失败（分区表没有 OTA 槽？）";
          Update.printError(Serial);
        } else {
          ledAyarla(LED_MAVI, LED_SABIT);   // 升级中：蓝灯常亮
          WiFiClient *st = http.getStreamPtr();
          static uint8_t buf[4096];   // 下载/OTA 4KB 静态缓冲：少 3/4 次 read 调用，且不占任务栈
          size_t  yazilan = 0;
          unsigned long sonVeri = millis();

          while (toplam == 0 || yazilan < toplam) {
            int n = st->read(buf, sizeof(buf));
            if (n > 0) {
              if (Update.write(buf, n) != (size_t)n) {
                hata = "写 flash 失败";
                Update.printError(Serial);
                break;
              }
              yazilan += n;
              sonVeri  = millis();
              otaYuzde = toplam ? (int)((yazilan * 100) / toplam) : 0;
              if (otaYuzde > 100) otaYuzde = 100;
            } else if (!st->connected() && !st->available()) {
              break;                       // 数据读完
            } else if (millis() - sonVeri > 20000) {
              hata = "下载超时";
              break;
            } else {
              vTaskDelay(pdMS_TO_TICKS(5));
            }
          }

          Serial.printf("[OTA] 已写入 %u / %u 字节\n", (unsigned)yazilan, (unsigned)toplam);

          if (hata.length() == 0 && yazilan > 0) {
            if (Update.end(true) && !Update.hasError()) {
              tamam = true;
            } else {
              hata = "Update.end 失败";
              Update.printError(Serial);
            }
          } else if (hata.length() == 0) {
            hata = "没有收到任何数据";
          }
        }
      } else {
        hata = "下载失败 HTTP " + String(code);
      }

      http.end();
      c.stop();
      if (!tamam) vTaskDelay(pdMS_TO_TICKS(300));
    }
  }

  otaSuruyor = false;

  if (hata.length() == 0) {
    Serial.println("[OTA] 升级成功，即将重启");
    otaYuzde = 100;
    sendTgAck(chatId, "✅ 固件写入成功，设备重启中…");
    delay(800);
    ESP.restart();
  } else {
    Serial.println("[OTA] 升级失败: " + hata);
    otaSonHata   = hata;
    otaBasarisiz = true;
    sendTgAck(chatId, "❌ 升级失败：" + hata + "\n原固件仍可正常使用");
  }
}
/* =========================================================================
   七-C、语音下载 + Opus 解码 + I2S 播放（MAX98357A）
   流程：整包下载到内存(PSRAM 优先) -> 解析 OGG 页/分段表 -> libopus 解码
         -> 软件音量 -> I2S 推给功放
   失败码：E101 getFile / E201 下载 / E202 解码器 / E203 内存（C 后为 HTTP 或 opus 码）
   ========================================================================= */
#define SES_MAX_BYTES (1024 * 1024)   // 单条语音最大 1MB
#define PCM_MAX       5760            // 120ms @48kHz 单声道
#define OGG_PKT_MAX   1500            // 单个 opus 包上限

uint8_t *sesBuf    = nullptr;         // 整条语音文件
size_t   sesBufLen = 0;

/* ---- I2S 初始化（只做一次） ---- */
void i2sBaslat() {
  i2s_config_t cfg = {};
  cfg.mode                 = (i2s_mode_t)(I2S_MODE_MASTER | I2S_MODE_TX);
  cfg.sample_rate          = I2S_ORNEKLEME;
  cfg.bits_per_sample      = I2S_BITS_PER_SAMPLE_16BIT;
  cfg.channel_format       = I2S_CHANNEL_FMT_ONLY_LEFT;   // MAX98357A 单声道
  cfg.communication_format = I2S_COMM_FORMAT_STAND_I2S;
  cfg.intr_alloc_flags     = 0;
  cfg.dma_buf_count        = 8;
  cfg.dma_buf_len          = 256;
  cfg.use_apll             = false;
  cfg.tx_desc_auto_clear   = true;    // 没数据时补 0，防爆音
  cfg.fixed_mclk           = 0;

  if (i2s_driver_install(I2S_PORT, &cfg, 0, nullptr) != ESP_OK) {
    Serial.println("[SES] I2S 驱动安装失败");
    return;
  }

  i2s_pin_config_t pin = {};
  pin.mck_io_num   = I2S_PIN_NO_CHANGE;
  pin.bck_io_num   = I2S_BCLK_PIN;
  pin.ws_io_num    = I2S_LRC_PIN;
  pin.data_out_num = I2S_DOUT_PIN;
  pin.data_in_num  = I2S_PIN_NO_CHANGE;
  i2s_set_pin(I2S_PORT, &pin);
  i2s_zero_dma_buffer(I2S_PORT);

  hoparlorHazir = true;
  Serial.printf("[SES] I2S 就绪 BCLK=%d LRC=%d DIN=%d\n",
                I2S_BCLK_PIN, I2S_LRC_PIN, I2S_DOUT_PIN);
}

/* ---- 把整条语音下载到内存 ---- */
bool sesIndir(const String &fileId) {
  sesBufLen = 0;
  if (sesBuf) { free(sesBuf); sesBuf = nullptr; }

  int sonKod = 0;
  String fPath = tgDosyaYolu(fileId, sonKod);     // 复用 OTA 里的 getFile
  if (fPath.length() == 0) {
    Serial.printf("[SES] getFile 失败 code=%d\n", sonKod);
    sesHataKod = 101;
    sesHataEk  = sonKod;
    sesHataVar = true;
    return false;
  }
  Serial.println("[SES] file_path=" + fPath);
  vTaskDelay(pdMS_TO_TICKS(200));                 // 让上一条 TLS 彻底释放

  String aday[2];
  aday[0] = "https://tg.z2m.store/file/bot" + botToken + "/" + fPath;
  aday[1] = "https://tg.z2m.store/bot"      + botToken + "/" + fPath;

  int sonHttp = 0;

  for (int tur = 0; tur < 2 && sesBufLen == 0 && !sesDurdur; tur++) {
    for (int i = 0; i < 2 && sesBufLen == 0; i++) {
      if (sesDurdur) break;

      WiFiClientSecure c;
      c.setInsecure();
      c.setTimeout(10000);

      HTTPClient http;
      if (!http.begin(c, aday[i])) {
        vTaskDelay(pdMS_TO_TICKS(300));
        continue;
      }
      http.setTimeout(10000);
      int code = http.GET();
      sonHttp = code;
      Serial.printf("[SES] 地址%d 返回 %d\n", i + 1, code);

      if (code == 200) {
        int len = http.getSize();
        uint8_t *b = nullptr;

        if (len > 0 && len <= SES_MAX_BYTES) {
          b = (uint8_t *)ps_malloc(len);
          if (!b) b = (uint8_t *)malloc(len);
        } else if (len <= 0) {                    // 长度未知，按上限申请
          b = (uint8_t *)ps_malloc(SES_MAX_BYTES);
          if (!b) b = (uint8_t *)malloc(SES_MAX_BYTES);
          len = SES_MAX_BYTES;
        }

        if (!b) {
          Serial.printf("[SES] 内存不足，需要 %d 字节\n", len);
          sesHataKod = 203;
          sesHataEk  = len;
          sesHataVar = true;
          http.end();
          c.stop();
          return false;
        }

        WiFiClient *st = http.getStreamPtr();
        size_t got = 0;
        unsigned long sonVeri = millis();

        while (got < (size_t)len) {
          int n = st->read(b + got, len - got);
          if (n > 0) {
            got += n;
            sonVeri = millis();
          } else if (!st->connected() && !st->available()) {
            break;                                // 数据读完
          } else if (millis() - sonVeri > 10000) {
            Serial.println("[SES] 下载超时");
            break;
          } else {
            vTaskDelay(pdMS_TO_TICKS(5));
          }
        }

        if (got > 0) {
          sesBuf    = b;
          sesBufLen = got;
          Serial.printf("[SES] 下载完成 %u 字节\n", (unsigned)got);
        } else {
          free(b);
        }
      }

      http.end();
      c.stop();
      vTaskDelay(pdMS_TO_TICKS(200));
    }
  }

  if (sesBufLen == 0) {
    Serial.printf("[SES] 音频下载失败，最后 HTTP=%d\n", sonHttp);
    sesHataKod = 201;
    sesHataEk  = sonHttp;
    sesHataVar = true;
    return false;
  }
  return true;
}

/* ---- 播放时被按键/音量打断的检查点；返回 false 表示要停止 ---- */
bool sesKontrol() {
  while (sesDuraklat && !sesDurdur) {
    vTaskDelay(pdMS_TO_TICKS(50));
  }
  return !sesDurdur;
}

/* ---- 解析 OGG 并把 Opus 包送解码器 ---- */
bool sesCal(const uint8_t *data, size_t len) {
  int hata = 0;
  OpusDecoder *dec = opus_decoder_create(I2S_ORNEKLEME, 1, &hata);
  if (hata != 0 || !dec) {
    Serial.printf("[SES] 解码器创建失败 err=%d\n", hata);
    sesHataKod = 202;
    sesHataEk  = hata;
    sesHataVar = true;
    return false;
  }

  int16_t *pcm = (int16_t *)ps_malloc(PCM_MAX * sizeof(int16_t));
  if (!pcm) pcm = (int16_t *)malloc(PCM_MAX * sizeof(int16_t));
  if (!pcm) {
    opus_decoder_destroy(dec);
    sesHataKod = 203;
    sesHataEk  = PCM_MAX * 2;
    sesHataVar = true;
    return false;
  }

  uint8_t pkt[OGG_PKT_MAX];
  int  pktLen = 0;
  size_t pos  = 0;
  bool   ok   = true;
  uint32_t paketSay = 0;

  while (pos + 27 <= len) {
    if (memcmp(data + pos, "OggS", 4) != 0) { pos++; continue; }   // 重同步
    if (!sesKontrol()) { ok = true; break; }

    int nseg = data[pos + 26];
    size_t hdr = 27 + nseg;
    if (pos + hdr > len) break;

    size_t body = 0;
    for (int i = 0; i < nseg; i++) body += data[pos + 27 + i];
    if (pos + hdr + body > len) break;

    size_t segOff = pos + hdr;
    for (int i = 0; i < nseg; i++) {
      int sl = data[pos + 27 + i];
      if (pktLen + sl <= OGG_PKT_MAX) {
        memcpy(pkt + pktLen, data + segOff, sl);
      }
      segOff += sl;
      pktLen += sl;

      if (sl < 255) {                       // 一个完整包结束
        if (pktLen >= 8 && memcmp(pkt, "OpusHead", 8) == 0) {
          // 头包，跳过（采样率/声道由解码器统一为 48k 单声道）
        } else if (pktLen >= 8 && memcmp(pkt, "OpusTags", 8) == 0) {
          // 注释包，跳过
        } else if (pktLen > 0) {
          int n = opus_decode(dec, pkt, pktLen, pcm, PCM_MAX, 0);
          if (n < 0) {
            Serial.printf("[SES] opus_decode 错误 %d\n", n);
            sesHataKod = 202;
            sesHataEk  = n;
            sesHataVar = true;
            ok = false;
            break;
          }
          if (n > 0) {
            int v = sesSes;
            for (int k = 0; k < n; k++) {
              pcm[k] = (int16_t)(((int32_t)pcm[k] * v) / 100);
            }
            size_t bw = 0;
            i2s_write(I2S_PORT, pcm, n * sizeof(int16_t), &bw, portMAX_DELAY);
            paketSay++;
          }
          if (!sesKontrol()) { ok = true; goto bitir; }
        }
        pktLen = 0;
      }
    }

    pos += hdr + body;
  }

bitir:
  Serial.printf("[SES] 播放结束，共 %u 包\n", (unsigned)paketSay);
  free(pcm);
  opus_decoder_destroy(dec);
  return ok;
}

/* ---- 音频任务：独立在 core 1 上跑，栈给足 ---- */
void sesGorevi(void *arg) {
  Serial.println("[SES] 音频任务启动");
  for (;;) {
    SesIstek *sr = nullptr;
    if (xQueueReceive(kuyrukSes, &sr, portMAX_DELAY) != pdTRUE) continue;
    if (!sr) continue;

    Serial.printf("[SES] 收到播放请求 heap=%d psr=%d", ESP.getFreeHeap(), ESP.getFreePsram());
    ledAyarla(LED_YESIL, LED_YAVAS);          // 收到语音：绿灯闪烁
    String fileId = sr->fileId;
    delete sr;

    sesDurdur   = false;
    sesDuraklat = false;
    sesDurum    = SES_INDIRME;

    if (sesIndir(fileId)) {
      if (!sesDurdur) {
        sesDurum = SES_CALIYOR;
        ledAyarla(LED_YESIL, LED_SABIT);       // 播放语音：绿灯常亮
        i2s_zero_dma_buffer(I2S_PORT);
        sesCal(sesBuf, sesBufLen);
      }
    }

    if (sesBuf) { free(sesBuf); sesBuf = nullptr; }
    sesBufLen   = 0;
    sesDurum    = SES_BOSTA;
    ledAyarla(0, 0, 0, LED_KAPAL);             // 播放结束：灭灯
    sesDurdur   = false;
    sesDuraklat = false;
    i2s_zero_dma_buffer(I2S_PORT);
    vTaskDelay(pdMS_TO_TICKS(100));
  }
}

/* =========================================================================
   七-D、录音（INMP441）+ 上传到 Telegram
   按住 PTT(GPIO39) 说话 -> 松开自动发送；最长 60 秒，超时自动发
   录音直接写 SPIFFS 文件，不占 PSRAM（本板 PSRAM 初始化不可用）
   ========================================================================= */
#define PTT_PIN          0          // 按住 = LOW（GPIO0 = BOOT 脚）
#define MIK_BCLK_PIN     5
#define MIK_WS_PIN       4
#define MIK_SD_PIN       6
#define MIK_PORT         I2S_NUM_1
#define MIK_ORNEKLEME    16000
#define MIK_KAZANC       2          // 数字增益（INMP441 偏小声）
#define KAYIT_MAX_SN     60
#define KAYIT_DOSYA      "/rec.wav"
#define KAYIT_GONDER     "/send.wav"   // 打包好带正确头部的待发文件

bool     mikHazir      = false;
bool     spiffsHazir   = false;
uint32_t sonKayitBit   = 0;         // 上次录音结束时刻，用于防抖
bool     kayitEkraniVar = false;
File     kayitDosya;

/* ---- 录音全部放在 PSRAM：44 字节头部 + PCM ---- */
#define WAV_BAS 44
uint8_t *kayitBuf = nullptr;
size_t   kayitKap = 0;
TaskHandle_t hTg = nullptr;
TaskHandle_t hSes = nullptr;
uint32_t sonStackRapor = 0;
/* ---- 麦克风 I2S：先试 APLL，失败自动退回内置时钟 ---- */
void mikBaslat() {
  i2s_config_t cfg = {
    .mode                 = (i2s_mode_t)(I2S_MODE_MASTER | I2S_MODE_RX),
    .sample_rate          = MIK_ORNEKLEME,
    .bits_per_sample      = I2S_BITS_PER_SAMPLE_32BIT,   // INMP441 是 24 位数据，32 位槽读才能拿到全精度
    .channel_format       = I2S_CHANNEL_FMT_ONLY_LEFT,
    .communication_format = I2S_COMM_FORMAT_STAND_I2S,
    .intr_alloc_flags     = 0,
    .dma_buf_count        = 8,      // 8×256=2048 采样≈128ms，边录边编码不会丢音
    .dma_buf_len          = 256,
    .use_apll             = true,
    .tx_desc_auto_clear   = false,
    .fixed_mclk           = 0
  };
  i2s_pin_config_t pin = {
    .mck_io_num   = I2S_PIN_NO_CHANGE,
    .bck_io_num   = MIK_BCLK_PIN,
    .ws_io_num    = MIK_WS_PIN,
    .data_out_num = I2S_PIN_NO_CHANGE,
    .data_in_num  = MIK_SD_PIN
  };

  esp_err_t r = i2s_driver_install(MIK_PORT, &cfg, 0, NULL);

  if (r != ESP_OK) {           // 常见：该端口不支持 APLL
    Serial.printf("[MIK] APLL 安装失败 err=%d，改用内置时钟重试\n", (int)r);
    i2s_driver_uninstall(MIK_PORT);
    cfg.use_apll = false;
    r = i2s_driver_install(MIK_PORT, &cfg, 0, NULL);
  }

  if (r != ESP_OK) {
    Serial.printf("[MIK] I2S 驱动安装失败 err=%d（端口 %d 被占用？）\n",
                  (int)r, (int)MIK_PORT);
    mikHazir = false;
    ekranMesaj("麦克风初始化失败", "检查 INMP441 接线");
    delay(1500);
    return;
  }

  i2s_set_pin(MIK_PORT, &pin);
  i2s_zero_dma_buffer(MIK_PORT);
  i2s_stop(MIK_PORT);

  mikHazir = true;
  Serial.printf("[MIK] 就绪 BCLK=%d WS=%d SD=%d  apll=%d\n",
                MIK_BCLK_PIN, MIK_WS_PIN, MIK_SD_PIN, (int)cfg.use_apll);
}
/* ---- 录音界面 ---- */
void kayitEkrani(int sn, int seviye) {
  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.setDrawColor(1);
  u8g2.drawUTF8(0, 11, "语音消息");
  char buf[16];
  snprintf(buf, sizeof(buf), "%02d:%02d", sn / 60, sn % 60);
  int w = metinGenisligi(buf);
  u8g2.drawUTF8(128 - w - 2, 11, buf);
  u8g2.drawLine(0, 14, 127, 14);

  u8g2.drawUTF8(0, 30, "● 录音中");
  u8g2.drawFrame(0, 36, 128, 10);
  int bw = map(seviye, 0, 100, 0, 124);
  if (bw > 0) u8g2.drawBox(2, 38, bw, 6);

  if (sn >= KAYIT_MAX_SN) u8g2.drawUTF8(0, 60, "已达上限，发送中");
  else                    u8g2.drawUTF8(0, 60, "松开发送");
  u8g2.sendBuffer();
  kayitEkraniVar = true;
}

void kayitBitirEkran() {
  kayitEkraniVar = false;
  sonKayitBit = millis();
  if (kisiSecildi) ekraniGuncelle(); else kisiSecimEkrani();
}

/* ---- WAV 头（44 字节） ---- */
void wavBasligi(File &f, uint32_t veriBoyut) {
  uint8_t h[44];
  memcpy(h, "RIFF", 4);
  uint32_t riff = 36 + veriBoyut;      memcpy(h + 4,  &riff, 4);
  memcpy(h + 8, "WAVEfmt ", 8);
  uint32_t fmtSz = 16;                 memcpy(h + 16, &fmtSz, 4);
  uint16_t pcm = 1;                    memcpy(h + 20, &pcm, 2);
  uint16_t ch  = 1;                    memcpy(h + 22, &ch, 2);
  uint32_t sr  = MIK_ORNEKLEME;        memcpy(h + 24, &sr, 4);
  uint32_t br  = MIK_ORNEKLEME * 2;    memcpy(h + 28, &br, 4);
  uint16_t ba  = 2;                    memcpy(h + 32, &ba, 2);
  uint16_t bps = 16;                   memcpy(h + 34, &bps, 2);
  memcpy(h + 36, "data", 4);
  memcpy(h + 40, &veriBoyut, 4);
  f.seek(0);
  f.write(h, 44);
}

/* ---- WAV 头写进内存缓冲（44 字节） ---- */
void wavBasligiBellek(uint8_t *p, uint32_t veriBoyut) {
  uint8_t h[44];
  memcpy(h, "RIFF", 4);
  uint32_t riff = 36 + veriBoyut;      memcpy(h + 4,  &riff, 4);
  memcpy(h + 8, "WAVEfmt ", 8);
  uint32_t fmtSz = 16;                 memcpy(h + 16, &fmtSz, 4);
  uint16_t pcm = 1;                    memcpy(h + 20, &pcm, 2);
  uint16_t ch  = 1;                    memcpy(h + 22, &ch, 2);
  uint32_t sr  = MIK_ORNEKLEME;        memcpy(h + 24, &sr, 4);
  uint32_t br  = MIK_ORNEKLEME * 2;    memcpy(h + 28, &br, 4);
  uint16_t ba  = 2;                    memcpy(h + 32, &ba, 2);
  uint16_t bps = 16;                   memcpy(h + 34, &bps, 2);
  memcpy(h + 36, "data", 4);
  memcpy(h + 40, &veriBoyut, 4);
  memcpy(p, h, 44);
}

/* ---- 从文件流式 multipart 上传（以文件真实大小为准） ---- */
bool tgDosyaGonder(const String &chatId, File &f, size_t boyut,
                   const char *method, const char *alan, const char *adi,
                   const char *mime, String &hata) {
  // 关键：长度以文件真实大小为准，避免"差 44 字节"这种 Content-Length 不符
  size_t gercek = f.size();
  if (gercek == 0) { hata = "文件为空"; return false; }
  if (gercek != boyut) {
    Serial.printf("[MIK] 长度修正: 传入 %u -> 实际 %u\n",
                  (unsigned)boyut, (unsigned)gercek);
    boyut = gercek;
  }

  String bnd = "----E32TLG" + String(millis());
  String pre = "--" + bnd + "\r\nContent-Disposition: form-data; name=\"chat_id\"\r\n\r\n" +
               chatId + "\r\n--" + bnd + "\r\nContent-Disposition: form-data; name=\"" +
               String(alan) + "\"; filename=\"" + String(adi) + "\"\r\nContent-Type: " +
               String(mime) + "\r\n\r\n";
  String son = "\r\n--" + bnd + "--\r\n";
  size_t govde = pre.length() + boyut + son.length();

  const char *hostlar[1] = {"tg.z2m.store"};   // 只走代理

  for (int tur = 0; tur < 3; tur++) {          // 三轮重试，全部只走代理
    for (int h = 0; h < 1; h++) {
    WiFiClientSecure c;
    c.setInsecure();
    c.setHandshakeTimeout(6);
    c.setTimeout(20000);

    if (!c.connect(hostlar[h], 443)) {
      Serial.printf("[MIK] 代理连接失败，准备重试\n");
      hata = String(hostlar[h]) + " 连接失败";
      c.stop();
      delay(150);
      continue;
    }

    String yol = String("/bot") + botToken + "/" + method;
    c.print(String("POST ") + yol + " HTTP/1.1\r\n");
    c.print(String("Host: ") + hostlar[h] + "\r\n");
    c.print("Content-Type: multipart/form-data; boundary=" + bnd + "\r\n");
    c.print("Content-Length: " + String((unsigned)govde) + "\r\n");
    c.print("Connection: close\r\n\r\n");
    c.print(pre);

    f.seek(0);
    static uint8_t buf[4096];     // 上传 4KB 静态缓冲：少 3/4 次 write 调用，且不占任务栈
    size_t gonderilen = 0;
    bool   yazHata = false;
    unsigned long sonYaz = millis();

    while (gonderilen < boyut) {
      size_t n = f.read(buf, sizeof(buf));
      if (n == 0) { yazHata = true; break; }        // 读不到数据，直接判错
      size_t off = 0;
      while (off < n) {
        size_t w = c.write(buf + off, n - off);
        if (w == 0) {
          if (!c.connected() || millis() - sonYaz > 8000) { yazHata = true; break; }
          delay(5);
          continue;
        }
        off += w;
        sonYaz = millis();
      }
      if (yazHata) break;
      gonderilen += n;
    }

    // 保险：万一文件比声明的短，用 0 补齐，保证 Content-Length 与实际发出的字节一致，
    // 否则服务器会一直等剩余字节，回包为空（之前"少 44 字节"就是这个症状）
    if (!yazHata && gonderilen < boyut) {
      uint8_t sifir[128];
      memset(sifir, 0, sizeof(sifir));
      size_t kalan = boyut - gonderilen;
      while (kalan > 0) {
        size_t w = c.write(sifir, kalan > sizeof(sifir) ? sizeof(sifir) : kalan);
        if (w == 0) { yazHata = true; break; }
        gonderilen += w;
        kalan -= w;
      }
      Serial.printf("[MIK] 已用 0 补齐 %u 字节\n", (unsigned)(boyut - gonderilen));
    }

    bool tam = (!yazHata && gonderilen == boyut);
    if (tam) c.print(son);

    String cevap;
    unsigned long t0 = millis();
    while (tam && millis() - t0 < 20000) {
      while (c.available()) {
        char ch = c.read();
        if (cevap.length() < 1200) cevap += ch;
        t0 = millis();
      }
      if (!c.connected() && !c.available()) break;
      delay(10);
    }
    c.stop();

    Serial.printf("[MIK] %s@%s 发出 %u/%u 字节 回包 %d\n", method, hostlar[h],
                  (unsigned)gonderilen, (unsigned)boyut, cevap.length());

    if (tam && cevap.indexOf("\"ok\":true") > 0) return true;

    if (!tam) {
      hata = "发送不完整 " + String((unsigned)gonderilen) + "/" + String((unsigned)boyut);
    } else {
      int p = cevap.indexOf("\"description\":\"");
      if (p > 0) hata = cevap.substring(p + 15, cevap.indexOf('"', p + 15));
      else       hata = "回包为空";
    }
    delay(250);
    }   // 内层：主机
    if (tur < 2) {
      Serial.printf("[MIK] 第 %d 轮全部地址失败，1 秒后重试\n", tur + 1);
      delay(1000);
    }
   }
  return false;
}
/* =========================================================================
   七-D、OGG/Opus 编码：录音 PCM -> Telegram 绿色语音条（sendVoice）
   手写 OGG 页，不依赖 libogg（避免大块连续内存申请）
   ========================================================================= */
#define OGG_FRAME_MS   60
#define OGG_ORNEK      960            // 16000Hz * 60ms = 960 采样
#define OGG_GRANUL     2880           // OGG 时间轴固定 48kHz：60ms = 2880
#define OGG_SERIAL     0x54564731UL
#define OPUS_PRE_SKIP  312            // 6.5ms @48kHz

/* ---- 流式编码状态：录音过程中每满 60ms 就编一帧 ---- */
OpusEncoder *oggEnc      = nullptr;
uint16_t    *oggKare     = nullptr;     // 960 采样帧缓冲（内部 RAM 1920 字节）
size_t       oggKareDolu = 0;
uint32_t     oggGranule  = 0;
uint32_t     oggSeq      = 0;
size_t       oggOrnek    = 0;           // 已录入的采样总数（16kHz）

uint8_t *oggBuf    = nullptr;
size_t   oggKap    = 0;
size_t   oggBoyut  = 0;
int      oggSaniye = 0;
char     oggHata[72] = "";

static uint32_t crcTab[256];
static bool     crcHazir = false;

static void crcBaslat() {
  for (int i = 0; i < 256; i++) {
    uint32_t r = (uint32_t)i << 24;
    for (int k = 0; k < 8; k++) r = (r & 0x80000000UL) ? ((r << 1) ^ 0x04c11db7UL) : (r << 1);
    crcTab[i] = r;
  }
  crcHazir = true;
}

static uint32_t crcHesap(const uint8_t *d, size_t n) {
  uint32_t c = 0;
  for (size_t i = 0; i < n; i++) c = (c << 8) ^ crcTab[((c >> 24) & 0xff) ^ d[i]];
  return c;
}

/* 写一个 OGG 页，返回整页字节数 */
static size_t oggSayfa(uint8_t *out, uint8_t tip, uint32_t granule,
                       uint32_t seq, const uint8_t *pkt, size_t len) {
  size_t n255  = len / 255;
  size_t kalan = len % 255;
  size_t seg   = n255 + 1;
  size_t h     = 27 + seg;

  memcpy(out, "OggS", 4);
  out[4] = 0;
  out[5] = tip;
  for (int i = 0; i < 4; i++) { out[6 + i] = (uint8_t)(granule >> (8 * i)); out[10 + i] = 0; }
  for (int i = 0; i < 4; i++) out[14 + i] = (uint8_t)(OGG_SERIAL >> (8 * i));
  for (int i = 0; i < 4; i++) out[18 + i] = (uint8_t)(seq >> (8 * i));
  for (int i = 0; i < 4; i++) out[22 + i] = 0;          // CRC 位置先清零
  out[26] = (uint8_t)seg;
  uint8_t *q = out + 27;
  for (size_t i = 0; i < n255; i++) *q++ = 255;
  *q++ = (uint8_t)kalan;
  if (len) memcpy(out + h, pkt, len);

  uint32_t crc = crcHesap(out, h + len);
  for (int i = 0; i < 4; i++) out[22 + i] = (uint8_t)(crc >> (8 * i));
  return h + len;
}

/* 追加一页到输出缓冲 */
static bool oggEkle(uint8_t tip, uint32_t granule, const uint8_t *pkt, size_t len) {
  if (oggBoyut + 27 + 6 + len > oggKap) { strcpy(oggHata, "页溢出"); return false; }
  oggBoyut += oggSayfa(oggBuf + oggBoyut, tip, granule, oggSeq++, pkt, len);
  return true;
}

/* 把当前帧缓冲编码成一页 */
static bool oggKareKodla(uint8_t tip) {
  static uint8_t pkt[1400];        // 放静态区，别再压 loopTask 的 8KB 栈
  uint32_t t0 = millis();
  int n = opus_encode(oggEnc, (const opus_int16 *)oggKare, OGG_ORNEK, pkt, sizeof(pkt));
  uint32_t dt = millis() - t0;
  static uint32_t enUzun = 0;
  if (dt > enUzun) enUzun = dt;
  if (dt > 20) Serial.printf("[OGG] 编码偏慢 %lums 峰值=%lums\n",
                             (unsigned long)dt, (unsigned long)enUzun);
  if (n <= 0) {
    snprintf(oggHata, sizeof(oggHata), "encode %d", n);
    return false;
  }
  oggGranule += OGG_GRANUL;
  return oggEkle(tip, oggGranule, pkt, (size_t)n);
}

/* 开始一次录音编码：建编码器、写 OpusHead / OpusTags */
bool oggBasla(int maxSn) {
  oggBoyut = 0; oggSaniye = 0; oggOrnek = 0;
  oggGranule = 0; oggSeq = 2; oggKareDolu = 0;
  oggHata[0] = 0;
  if (!crcHazir) crcBaslat();

  size_t gerek = 8192 + (size_t)maxSn * 6000;      // 20kbps≈2.5KB/s，留足余量
  if (gerek > oggKap) {
    if (oggBuf) { free(oggBuf); oggBuf = nullptr; oggKap = 0; }
    oggBuf = (uint8_t *)ps_malloc(gerek);
    if (!oggBuf) oggBuf = (uint8_t *)malloc(gerek);
    if (!oggBuf) {
      snprintf(oggHata, sizeof(oggHata), "内存不足 %u", (unsigned)gerek);
      Serial.printf("[OGG] 输出缓冲申请失败 %u 字节\n", (unsigned)gerek);
      return false;
    }
    oggKap = gerek;
    Serial.printf("[OGG] 输出缓冲 %u 字节 @%p\n", (unsigned)gerek, oggBuf);
  }

  if (!oggKare) {
    oggKare = (uint16_t *)malloc(OGG_ORNEK * sizeof(uint16_t));
    if (!oggKare) { strcpy(oggHata, "帧缓冲不足"); return false; }
  }

  int e = 0;
  oggEnc = opus_encoder_create(16000, 1, OPUS_APPLICATION_VOIP, &e);
  if (!oggEnc || e != OPUS_OK) {
    snprintf(oggHata, sizeof(oggHata), "编码器 %d", e);
    if (oggEnc) { opus_encoder_destroy(oggEnc); oggEnc = nullptr; }
    return false;
  }
  opus_encoder_ctl(oggEnc, OPUS_SET_BITRATE(32000));
  opus_encoder_ctl(oggEnc, OPUS_SET_COMPLEXITY(5));
  opus_encoder_ctl(oggEnc, OPUS_SET_VBR(1));
  opus_encoder_ctl(oggEnc, OPUS_SET_SIGNAL(OPUS_SIGNAL_VOICE));

  /* OpusHead */
  uint8_t head[19];
  memcpy(head, "OpusHead", 8);
  head[8]  = 1;                                       // version
  head[9]  = 1;                                       // channels
  head[10] = OPUS_PRE_SKIP & 0xff;
  head[11] = (OPUS_PRE_SKIP >> 8) & 0xff;
  head[12] = 0x80; head[13] = 0x3e;                   // 16000 = 0x3E80
  head[14] = 0;    head[15] = 0;
  head[16] = 0;    head[17] = 0;                      // gain
  head[18] = 0;                                       // mapping family
  if (!oggEkle(0x02, 0, head, 19)) return false;

  /* OpusTags */
  uint8_t tags[24];
  memcpy(tags, "OpusTags", 8);
  uint32_t vl = 6, cl = 0;
  memcpy(tags + 8, &vl, 4);
  memcpy(tags + 12, "E32TLG", 6);
  memcpy(tags + 18, &cl, 4);
  if (!oggEkle(0x00, 0, tags, 22)) return false;

  return true;
}

/* 录音过程中喂 PCM：攒满 960 个采样就立刻编码，录音与编码并行 */
bool oggPcmEkle(const int16_t *pcm, int n) {
  if (!oggEnc) return false;
  oggOrnek += n;
  for (int i = 0; i < n; i++) {
    oggKare[oggKareDolu++] = (uint16_t)pcm[i];
    if (oggKareDolu == OGG_ORNEK) {
      oggKareDolu = 0;
      if (!oggKareKodla(0x00)) return false;
    }
  }
  return true;
}

/* 收尾：补零凑满最后一帧并打 EOS。返回 0 成功 */
int oggBitir() {
  if (!oggEnc) return -1;
  while (oggKareDolu < OGG_ORNEK) oggKare[oggKareDolu++] = 0;
  oggKareDolu = 0;

  bool ok = oggKareKodla(0x04);                       // 最后一页打 EOS
  opus_encoder_destroy(oggEnc);
  oggEnc = nullptr;
  if (!ok) return -2;

  oggSaniye = (int)((oggOrnek + 8000) / 16000);
  if (oggSaniye < 1) oggSaniye = 1;
  Serial.printf("[OGG] 完成 %u 字节 %d 秒 采样=%u 编码对象=%u\n",
                (unsigned)oggBoyut, oggSaniye, (unsigned)oggOrnek, (unsigned)oggSeq);
  return 0;
}

/* 放弃本次编码 */
void oggIptal() {
  if (oggEnc) { opus_encoder_destroy(oggEnc); oggEnc = nullptr; }
  oggBoyut = 0; oggKareDolu = 0; oggOrnek = 0;
}

/* =========================================================================
   上传：内存 -> multipart -> tg.z2m.store（只走代理）
   sure > 0 时附带 duration 字段（sendVoice 用）
   ========================================================================= */
bool tgMultipartGonder(const String &chatId, const uint8_t *veri, size_t boyut,
                       const char *method, const char *alan, const char *adi,
                       const char *mime, int sure, String &hata) {
  if (!veri || boyut == 0) { hata = "缓冲区为空"; return false; }

  String bnd = "----E32TLG" + String(millis());
  String pre = "--" + bnd + "\r\nContent-Disposition: form-data; name=\"chat_id\"\r\n\r\n" +
               chatId + "\r\n";
  if (sure > 0) {
    pre += "--" + bnd + "\r\nContent-Disposition: form-data; name=\"duration\"\r\n\r\n" +
           String(sure) + "\r\n";
  }
  pre += "--" + bnd + "\r\nContent-Disposition: form-data; name=\"" + String(alan) +
         "\"; filename=\"" + String(adi) + "\"\r\nContent-Type: " + String(mime) + "\r\n\r\n";
  String son = "\r\n--" + bnd + "--\r\n";
  size_t govde = pre.length() + boyut + son.length();

  for (int tur = 0; tur < 3; tur++) {
    WiFiClientSecure c;
    c.setInsecure();
    c.setHandshakeTimeout(6);
    c.setTimeout(20000);

    if (!c.connect(TG_HOST, 443)) {
      hata = String(TG_HOST) + " 连接失败";
      c.stop();
      delay(200);
      continue;
    }

    String yol = String("/bot") + botToken + "/" + method;
    c.print(String("POST ") + yol + " HTTP/1.1\r\n");
    c.print(String("Host: ") + TG_HOST + "\r\n");
    c.print("Content-Type: multipart/form-data; boundary=" + bnd + "\r\n");
    c.print("Content-Length: " + String((unsigned)govde) + "\r\n");
    c.print("Connection: close\r\n\r\n");
    c.print(pre);

    size_t gonderilen = 0;
    bool   yazHata    = false;
    unsigned long sonYaz = millis();

    while (gonderilen < boyut) {
      size_t n = boyut - gonderilen;
      if (n > 4096) n = 4096;
      size_t off = 0;
      while (off < n) {
        size_t w2 = c.write(veri + gonderilen + off, n - off);
        if (w2 == 0) {
          if (!c.connected() || millis() - sonYaz > 8000) { yazHata = true; break; }
          delay(5);
          continue;
        }
        off += w2;
        sonYaz = millis();
      }
      if (yazHata) break;
      gonderilen += n;
    }

    if (!yazHata && gonderilen < boyut) {          // 用 0 补齐，保证 Content-Length 一致
      uint8_t sifir[128];
      memset(sifir, 0, sizeof(sifir));
      size_t kalan = boyut - gonderilen;
      while (kalan > 0) {
        size_t w2 = c.write(sifir, kalan > sizeof(sifir) ? sizeof(sifir) : kalan);
        if (w2 == 0) { yazHata = true; break; }
        gonderilen += w2;
        kalan -= w2;
      }
    }

    bool tam = (!yazHata && gonderilen == boyut);
    if (tam) c.print(son);

    String cevap;
    unsigned long t1 = millis();
    while (tam && millis() - t1 < 20000) {
      while (c.available()) {
        char ch = c.read();
        if (cevap.length() < 1200) cevap += ch;
        t1 = millis();
      }
      if (!c.connected() && !c.available()) break;
      delay(10);
    }
    c.stop();

    Serial.printf("[TG] %s 发出 %u/%u 字节 回包 %d\n", method,
                  (unsigned)gonderilen, (unsigned)boyut, cevap.length());

    if (tam && cevap.indexOf("\"ok\":true") > 0) return true;

    if (!tam) {
      hata = "发送不完整 " + String((unsigned)gonderilen) + "/" + String((unsigned)boyut);
    } else {
      int q = cevap.indexOf("\"description\":\"");
      if (q > 0) hata = cevap.substring(q + 15, cevap.indexOf('"', q + 15));
      else       hata = "回包为空";
    }
    delay(300);
  }
  return false;
}

/* ---- 发送一条录音：绿色语音条（OGG/Opus） ---- */
bool kayitGonder(const String &chatId) {
  if (!oggBuf || oggBoyut == 0) { Serial.println("[MIK] 语音缓冲为空"); return false; }
  String hata;

  bool ok = tgMultipartGonder(chatId, oggBuf, oggBoyut, "sendVoice", "voice",
                              "ses.ogg", "audio/ogg", oggSaniye, hata);
  Serial.printf("[MIK] sendVoice %s  %u 字节  %s\n",
                ok ? "成功" : "失败", (unsigned)oggBoyut, hata.c_str());
  if (ok) return true;

  // 语音条失败时退回普通音频文件，至少保证内容能送达
  ok = tgMultipartGonder(chatId, oggBuf, oggBoyut, "sendAudio", "audio",
                         "ses.ogg", "audio/ogg", oggSaniye, hata);
  Serial.printf("[MIK] sendAudio %s  %u 字节  %s\n",
                ok ? "成功" : "失败", (unsigned)oggBoyut, hata.c_str());
  return ok;
}

/* 录音 + Opus 编码跑在独立的 24KB 栈任务里，避免 loopTask(8KB) 栈溢出 panic */
static void kayitIsi();
static volatile bool kayitSuruyor = false;

static void kayitTaskGiris(void *) {
  kayitIsi();
  ledAyarla(0, 0, 0, LED_KAPAL);          // 录音流程结束，灭灯
  kayitSuruyor = false;
  vTaskDelete(NULL);
}

void kayitDongusu() {
  if (kayitSuruyor) return;
  kayitSuruyor = true;
  BaseType_t r = xTaskCreatePinnedToCore(kayitTaskGiris, "kayit", 32768, NULL, 2, NULL, 1);
  if (r != pdPASS) {
    Serial.println("[MIK] 录音任务创建失败，改在主循环里跑");
    kayitIsi();
    ledAyarla(0, 0, 0, LED_KAPAL);
    kayitSuruyor = false;
    return;
  }
  while (kayitSuruyor) vTaskDelay(pdMS_TO_TICKS(20));
}

static void kayitIsi() {
  ledAyarla(LED_KIRMIZI, LED_SABIT);      // 按住录音：红灯常亮
  Serial.printf("[MIK] 进入录音 mik=%d chatLen=%d heap=%d psram=%d\n",
                (int)mikHazir, aktifChatID.length(), ESP.getFreeHeap(), ESP.getFreePsram());
  Serial.flush();
  if (aktifChatID.length() == 0) {
    ekranMesaj("该联系人无 Chat ID", "无法发送语音"); delay(1200); kayitBitirEkran(); return;
  }

  const int maxSn = KAYIT_MAX_SN;

  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.drawUTF8(0, 30, "准备录音…");
  u8g2.sendBuffer();

  if (!oggBasla(maxSn)) {
    Serial.println(String("[MIK] 编码初始化失败: ") + oggHata);
    ekranMesaj("编码初始化失败", oggHata);
    delay(1500);
    kayitBitirEkran();
    return;
  }

  i2s_start(MIK_PORT);
  i2s_zero_dma_buffer(MIK_PORT);

  static int32_t ham[256];                              // 32 位采样：24 位数据在高位
  static int16_t pcm[256];                              // 转 16 位后交给编码器
  uint32_t basla    = millis();
  uint32_t sonCizim = 0;
  int      seviye   = 0;
  int      sonSn    = -1;
  bool     kodHata  = false;

  Serial.println("[MIK] 开始录音（边录边编码）"); Serial.flush();

  {
    size_t atilan = 0;                                 // 丢弃 60ms 起振噪声
    while (atilan < (size_t)MIK_ORNEKLEME * 60 / 1000) {
      size_t br = 0;
      i2s_read(MIK_PORT, ham, sizeof(ham), &br, pdMS_TO_TICKS(50));
      atilan += br / 4;
    }
  }

  while ((millis() - basla) < (uint32_t)maxSn * 1000) {
    if (digitalRead(PTT_PIN) == HIGH && millis() - basla > 300) break;   // 松手

    size_t br = 0;
    i2s_read(MIK_PORT, ham, sizeof(ham), &br, pdMS_TO_TICKS(100));
    int n = br / 4;
    if (n <= 0) continue;

    int32_t tepe = 0;
    for (int i = 0; i < n; i++) {
      int32_t s24 = ham[i] >> 8;                 // 24 位有效数据，±8388607
      int32_t s   = (int32_t)(((int64_t)s24 * MIK_KAZANC) >> 8);   // 24 位域内放大，不掉精度
      if (s > 32767)  s = 32767;
      if (s < -32768) s = -32768;
      pcm[i] = (int16_t)s;
      int32_t a = s < 0 ? -s : s;
      if (a > tepe) tepe = a;
    }

    vTaskDelay(1);                                     // 让出 CPU，否则编码吃满会喂不开看门狗
    if (!oggPcmEkle(pcm, n)) {                         // 满一帧就立刻编码
      kodHata = true;
      Serial.println(String("[MIK] 编码中断: ") + oggHata);
      break;
    }

    int sv = (int)(tepe * 100 / 32768);
    seviye = (seviye * 3 + sv) / 4;

    int sn = (int)((millis() - basla) / 1000);
    if (sn != sonSn || millis() - sonCizim > 150) {
      sonSn = sn;
      sonCizim = millis();
      kayitEkrani(sn > KAYIT_MAX_SN ? KAYIT_MAX_SN : sn, seviye);
    }
  }

  i2s_stop(MIK_PORT);

  if (kodHata) {
    oggIptal();
    ekranMesaj("编码失败", oggHata);
    delay(1500);
    kayitBitirEkran();
    return;
  }

  int r = oggBitir();
  if (r != 0) {
    oggIptal();
    Serial.println(String("[MIK] 收尾失败: ") + oggHata);
    ekranMesaj("编码失败", oggHata);
    delay(1500);
    kayitBitirEkran();
    return;
  }

  if (oggOrnek < MIK_ORNEKLEME / 4) {                  // < 0.25 秒视为误触
    Serial.printf("[MIK] 太短 %u 采样，取消\n", (unsigned)oggOrnek);
    oggIptal();
    ekranMesaj("录音太短", "已取消");
    delay(800);
    kayitBitirEkran();
    return;
  }

  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.drawUTF8(0, 11, "语音消息");
  u8g2.drawLine(0, 14, 127, 14);
  u8g2.drawUTF8(0, 30, (String(oggSaniye) + " 秒  发送中…").c_str());
  u8g2.drawUTF8(0, 48, (String(oggBoyut / 1024) + " KB").c_str());
  u8g2.sendBuffer();

  ledAyarla(LED_KIRMIZI, LED_YAVAS);   // 发送语音：红灯闪烁
  bool ok = kayitGonder(aktifChatID);
  if (!ok) {
    Serial.println("[MIK] 第一次发送失败，2 秒后再试一次");
    delay(2000);
    ok = kayitGonder(aktifChatID);
  }

  if (ok) {
    mesajEkle("[语音 " + String(oggSaniye) + "s]", "ben", seciliKisi);
    bipBaslat(1);
  }
  ledAyarla(0, 0, 0, LED_KAPAL);        // 发送完成：一律灭灯

  u8g2.clearBuffer();
  u8g2.setFont(FONT_CN);
  u8g2.drawUTF8(0, 11, "语音消息");
  u8g2.drawLine(0, 14, 127, 14);
  u8g2.drawUTF8(0, 34, ok ? "已发送" : "发送失败");
  if (!ok) u8g2.drawUTF8(0, 52, "查看串口 [MIK]");
  u8g2.sendBuffer();
  delay(1000);

  oggIptal();

  uint32_t bekle = millis();
  while (digitalRead(PTT_PIN) == LOW && millis() - bekle < 5000) delay(20);

  kayitBitirEkran();
}

/* =========================================================================
   八、编码器中断
   ========================================================================= */
void IRAM_ATTR enkoderISR() {
  int a = digitalRead(ENC_A);
  int b = digitalRead(ENC_B);
  if (encA_son == HIGH && a == LOW) {
    if (b == HIGH) enkoderDegisim++;
    else           enkoderDegisim--;
  }
  encA_son = a;
}

/* =========================================================================
   九、非阻塞按键
   ========================================================================= */
#define TUS_ENC   0
#define TUS_BACK  1
#define TUS_CONF  2
uint8_t       tusPin[3]       = {ENC_BTN, BTN_BACK, BTN_CONFIRM};
bool          tusRaw[3]       = {false, false, false};
unsigned long tusRawZaman[3]  = {0, 0, 0};
bool          tusDurum[3]     = {false, false, false};
unsigned long tusBasZaman[3]  = {0, 0, 0};
bool          tusUzun[3]      = {false, false, false};

bool tusOku(int idx) {
  bool raw = (digitalRead(tusPin[idx]) == LOW);
  if (raw != tusRaw[idx]) {
    tusRaw[idx] = raw;
    tusRawZaman[idx] = millis();
  }
  if (tusDurum[idx] != tusRaw[idx] && millis() - tusRawZaman[idx] >= TUS_DEBOUNCE) {
    tusDurum[idx] = tusRaw[idx];
    if (tusDurum[idx]) {
      tusBasZaman[idx] = millis();
      tusUzun[idx] = false;
    }
  }
  return tusDurum[idx];
}

/* =========================================================================
   十、WiFi + 参数配置
   ========================================================================= */
void portalBaslat() {
  ledAyarla(LED_MAVI, LED_HIZLI);      // 配网：蓝色快闪
  ekranMesaj("进入配置模式", "热点 " AP_ADI);
  delay(200);
  wm.setConfigPortalTimeout(300);
  wm.startConfigPortal(AP_ADI);
  ayarlariYukle();
  tgReInit = true;
  Serial.println("[WiFi] 配置门户结束");
}

void wifiBaslat() {
  ledAyarla(LED_MAVI, LED_YAVAS);      // 连 WiFi：蓝色闪烁
  ekranMesaj("正在连接网络", "请稍候");
  delay(300);
  wm.setDebugOutput(false);
  wm.setConnectTimeout(20);
  wm.setConfigPortalTimeout(300);
  wm.setAPCallback(apCallback);
  wm.setSaveParamsCallback(kaydetParametreler);
  wm.setBreakAfterConfig(true);
  wm.setTitle("E32TLG Setup");
  wm.setCustomHeadElement("<meta charset=\"utf-8\">");

  pToken = new WiFiManagerParameter("token", "机器人 Token (Bot Token)", botToken.c_str(), 100);
  wm.addParameter(pToken);

  for (int i = 0; i < KISI_SAYISI; i++) {
    pChat[i] = new WiFiManagerParameter(PARAM_ID_CHAT[i], PARAM_LBL_CHAT[i],
                                        chatIDleri[i].c_str(), 40);
    pIsim[i] = new WiFiManagerParameter(PARAM_ID_ISIM[i], PARAM_LBL_ISIM[i],
                                        kisiIsimleri[i].c_str(), 24);
    wm.addParameter(pChat[i]);
    wm.addParameter(pIsim[i]);
  }

  if (!wm.autoConnect(AP_ADI)) {
    ekranMesaj("WiFi连接失败", "即将重启");
    delay(3000);
    ESP.restart();
  }
  kaydetParametreler();
  ledAyarla(LED_YESIL, LED_BIRKEZ);    // WiFi 连上：绿闪一次
  String ip = WiFi.localIP().toString();
  ekranMesaj("已连接 " + WiFi.SSID(), ip);
  Serial.println("[WiFi] " + WiFi.SSID() + " -> " + ip);

  // NTP 同步时间
  configTime(TZ_OFFSET, 0, "ntp.aliyun.com", "time.windows.com");
  timeSynced = false;
  for(int i=0;i<10;i++){
    if(getLocalTime(&timeinfo)){
      timeSynced = true;
      break;
    }
    delay(500);
  }
  if(timeSynced) Serial.println("[NTP] 时间同步成功");
  else Serial.println("[NTP] 时间同步失败");

  tgReInit = true;
  delay(500);
}

/* =========================================================================
   十-B、启动诊断：RTC 里记阶段，复位后仍可读
   ========================================================================= */
RTC_NOINIT_ATTR uint32_t g_asama;    // 上次停在哪一步
RTC_NOINIT_ATTR uint32_t g_acilis;   // 启动次数

#define ASAMA(n) do { g_asama = (n); Serial.printf("[BOOT] 阶段 %u\n", (unsigned)(n)); Serial.flush(); } while (0)

static const char* resetAdi(esp_reset_reason_t r) {
  switch (r) {
    case ESP_RST_POWERON:  return "上电";
    case ESP_RST_SW:       return "软件复位";
    case ESP_RST_PANIC:    return "崩溃 panic";
    case ESP_RST_INT_WDT:  return "中断看门狗";
    case ESP_RST_TASK_WDT: return "任务看门狗";
    case ESP_RST_WDT:      return "看门狗";
    case ESP_RST_BROWNOUT: return "电压跌落";
    case ESP_RST_EXT:      return "外部复位";
    default:               return "其它";
  }
}

/* =========================================================================
   十一、setup
   ========================================================================= */
void setup() {
  Serial.begin(115200);
  esp_task_wdt_config_t wcfg = { 20000, 0x0, true };   // 不监控 idle：IDLE1 饿死会误判卡死导致重启
  esp_err_t wrc = esp_task_wdt_reconfigure(&wcfg);
  Serial.printf("[WDT] idle 监控已关闭（只看显式订阅的任务）rc=%d\n", (int)wrc);
  delay(200);
  Serial.println();
  Serial.println("========================================");
  Serial.println(" E32TLG " FIRMWARE_VER "  (ESP32-S3)");
  Serial.printf("[BOOT] 第 %u 次启动  复位=%s(%d)  上次停在阶段 %u\n",
                (unsigned)(++g_acilis), resetAdi(esp_reset_reason()),
                (int)esp_reset_reason(), (unsigned)g_asama);
  Serial.flush();
  ASAMA(1);
  Serial.printf(" chip=%s cores=%d flash=%uMB psram=%uKB\n",
                ESP.getChipModel(), ESP.getChipCores(),
                (unsigned)(ESP.getFlashChipSize() / 1048576),
                (unsigned)(ESP.getPsramSize() / 1024));
  Serial.println("========================================");

  ASAMA(2);   // 即将初始化 OLED
  Wire.begin(I2C_SDA_PIN, I2C_SCL_PIN);
  Wire.setClock(400000);
  u8g2.begin();
  u8g2.setFont(FONT_CN);
  Serial.println("[BOOT] OLED 初始化完成");
  Serial.flush();
  ASAMA(3);

  pinMode(ENC_A,       INPUT_PULLUP);
  pinMode(ENC_B,       INPUT_PULLUP);
  pinMode(ENC_BTN,     INPUT_PULLUP);
  pinMode(BTN_BACK,    INPUT_PULLUP);
  pinMode(BTN_CONFIRM, INPUT_PULLUP);
  // GPIO33~37 在 OPI PSRAM 模式下归 PSRAM 使用，绝不能再配成 GPIO
  if (BUZZER < 33 || BUZZER > 37) pinMode(BUZZER, OUTPUT);
  pinMode(PTT_PIN,     INPUT_PULLUP);   // 按住 = LOW

  ASAMA(4);   // 引脚就绪，开始响蜂鸣器
  wsLed.begin();
  wsLed.setBrightness(60);
  wsLed.clear();
  wsLed.show();
  xTaskCreatePinnedToCore(ledGorevi, "led", 3072, nullptr, 1, nullptr, 0);
  // 开机提示音在 i2sBaslat() 之后用喇叭播（见 setup 后半段）
  ASAMA(5);
  attachInterrupt(digitalPinToInterrupt(ENC_A), enkoderISR, CHANGE);

  ASAMA(6);   // 打开 NVS
  preferences.begin("e32tlg", false);
  ayarlariYukle();

  ASAMA(7);   // NVS 读完
  // 录音落盘用（替代 PSRAM 大缓冲）
  spiffsHazir = SPIFFS.begin(true);
  Serial.printf("[MIK] SPIFFS %s  总%d 已用%d", spiffsHazir ? "OK" : "FAIL",
                (int)SPIFFS.totalBytes(), (int)SPIFFS.usedBytes());

  ASAMA(8);   // SPIFFS 挂载完
  // 音量为用户级设置，与机器人参数分开存
  sesSes = preferences.getInt("vol", 60);
  if (sesSes < 0)   sesSes = 0;
  if (sesSes > 100) sesSes = 100;

  // 恢复 Telegram 拉取进度，避免重启后重复消费旧消息（尤其是 .bin 触发重复升级）
  tg_last_update_id = preferences.getLong64("upd", 0);
  tgOtaSonUpd       = preferences.getLong64("otau", -1);
  Serial.printf("[TG] offset=%lld  otaUpd=%lld\n",
                (long long)tg_last_update_id, (long long)tgOtaSonUpd);

  ASAMA(9);   // 即将初始化 I2S 喇叭
  i2sBaslat();          // MAX98357A 初始化
  bipBaslat(2);         // 开机“叮”，优先走喇叭
  ASAMA(10);  // 喇叭 OK，即将初始化麦克风
  mikBaslat();          // INMP441 初始化
  Serial.printf("[SES] HEAP=%d  PSRAM=%d\n", ESP.getFreeHeap(), ESP.getPsramSize());
  Serial.flush();
  ASAMA(11);  // 麦克风 OK，即将建队列/任务

  kuyrukGelen = xQueueCreate(6, sizeof(IsPaketi *));
  kuyrukGiden = xQueueCreate(4, sizeof(IsPaketi *));
  kuyrukSes   = xQueueCreate(2, sizeof(SesIstek *));

  xTaskCreatePinnedToCore(tgGorevi, "telegram", 24576, nullptr, 1, &hTg, 0);
  // 音频任务单独跑，栈给足（TLS + opus 解码）
  xTaskCreatePinnedToCore(sesGorevi, "ses", 32768, nullptr, 2, &hSes, 1);

  ASAMA(12);  // 任务已建，即将进入 WiFi
  ekranMesaj("正在启动", "读取参数");
  delay(300);
  ASAMA(13);  // WiFi 前
  wifiBaslat();
  ASAMA(14);  // WiFi 后（连不上会在这里卡很久）

  if (botToken.length() < 20) {
    portalBaslat();
    ayarlariYukle();
  }

  if (botToken.length() < 20) {
    ekranMesaj("未配置机器人", "长按返回键进入配置");
    delay(1500);
  }

  seciliKisi   = 0;
  kisiSecildi  = false;
  enkoderDegisim = 0;
  encOnceki = backOnceki = confOnceki = false;
  kisiSecimEkrani();
  ASAMA(99);  // 启动完成
  Serial.println("[BOOT] setup() 完成");
  Serial.flush();
}

/* =========================================================================
   十二、loop
   ========================================================================= */
void loop() {
  vTaskDelay(1);   // 必须在最前面：loop 里有多处 return 会提前退出，末尾那句被跳过就又把 IDLE1 饿死
  bool e = tusOku(TUS_ENC);
  bool b = tusOku(TUS_BACK);
  bool c = tusOku(TUS_CONF);

  kuyruguIsle();

  /* 空闲时彩灯必须熄灭：没有录音/播放/升级，2.5 秒后强制关灯 */
  if (sesDurum == SES_BOSTA && !kayitSuruyor && !otaSuruyor) {
    static uint32_t sonIdleLed = 0;
    if (millis() - sonIdleLed > 500) {
      sonIdleLed = millis();
      if (ledMod != LED_KAPAL && (millis() - ledZaman) > 2500) ledAyarla(0, 0, 0, LED_KAPAL);
    }
  }

  /* 1 秒心跳：默认关闭，排障时把 LOG_HB 改 1 */
#if LOG_HB
  {
    static uint32_t sonKalp = 0;
    if (millis() - sonKalp >= 1000) {
      sonKalp = millis();
      Serial.printf("[HB] %lus heap=%d psr=%d q=%u ses=%d lp=%u\n", (unsigned long)(millis()/1000),
                    ESP.getFreeHeap(), ESP.getFreePsram(),
                    kuyrukGelen ? (unsigned)uxQueueMessagesWaiting(kuyrukGelen) : 0, (int)sesDurum,
                    (unsigned)uxTaskGetStackHighWaterMark(NULL));
    }
  }
#endif

  // Telegram /change 切换联系人后，立即刷新屏幕
  if (uiNeedRefresh) {
    uiNeedRefresh = false;
    if (kisiSecildi) {
      ekraniGuncelle();
    } else {
      kisiSecimEkrani();
    }
  }

  /* ---------------- 语音播放失败提示（带阶段码，便于定位） ---------------- */
  if (sesHataVar) {
    sesHataVar = false;
    String s1 = "语音失败 E" + String(sesHataKod) + " C" + String(sesHataEk);
    String s2 = "RAM " + String(ESP.getFreeHeap() / 1024) + "K PSRAM " + String(ESP.getPsramSize() / 1024) + "K";
    ekranMesaj(s1, s2);
    Serial.println("[SES] 失败 " + s1 + " " + s2);
    delay(2000);
    if (kisiSecildi) ekraniGuncelle(); else kisiSecimEkrani();
  }

  /* ---------------- 栈水位（10 秒一次，剩得越少越危险） ---------------- */
#if LOG_STACK
  if (millis() - sonStackRapor >= 10000) {
    sonStackRapor = millis();
    Serial.printf("[STACK] tg=%u/%u  ses=%u/%u  heap=%d\n",
                  hTg  ? (unsigned)uxTaskGetStackHighWaterMark(hTg)  : 0, (unsigned)24576,
                  hSes ? (unsigned)uxTaskGetStackHighWaterMark(hSes) : 0, (unsigned)32768,
                  ESP.getFreeHeap());
  }
#endif

  /* ---------------- 每分钟刷新一次时间显示 ---------------- */
  if (millis() - sonSaatCizim >= 60000) {
    if (getLocalTime(&timeinfo)) {
      sonSaatCizim = millis();
      if (!kisiSecildi) kisiSecimEkrani();
      else             ekraniGuncelle();
    }
  }

  /* ---------------- 语音播放状态跟随刷新（不然会一直停在“载入中”） ---------------- */
  {
    static int      sonSesDurum = SES_BOSTA;
    static uint32_t sonSesCizim = 0;
    bool degisti = (sesDurum != sonSesDurum);
    bool aktif   = (sesDurum != SES_BOSTA);
    if (degisti || (aktif && millis() - sonSesCizim > 200)) {
      sonSesDurum = sesDurum;
      sonSesCizim = millis();
      if (!kisiSecildi) kisiSecimEkrani();
      else              ekraniGuncelle();
    }
  }

/* ---------------- Telegram OTA 进度显示 ---------------- */
  if (otaSuruyor) {
    static int sonYuzde = -1;
    otaEkranVardi = true;
    if (otaYuzde != sonYuzde) {
      sonYuzde = otaYuzde;
      u8g2.clearBuffer();
      u8g2.setFont(FONT_CN);
      u8g2.drawUTF8(0, 11, "固件升级中");
      u8g2.drawLine(0, 14, 127, 14);
      u8g2.drawFrame(0, 28, 128, 12);
      int bw = map(otaYuzde, 0, 100, 0, 124);
      if (bw > 0) u8g2.drawBox(2, 30, bw, 8);
      u8g2.drawUTF8(0, 56, (String(otaYuzde) + "% 请勿断电").c_str());
      u8g2.sendBuffer();
    }
  } else if (otaEkranVardi) {           // 升级结束（成功会直接重启，跑到这基本是失败）
    otaEkranVardi = false;
    if (kisiSecildi) ekraniGuncelle(); else kisiSecimEkrani();
  }

  /* ---------------- OTA 失败提示 ---------------- */
  if (otaBasarisiz) {
    otaBasarisiz = false;
    ekranMesaj("升级失败", otaSonHata);
    delay(2500);
    if (kisiSecildi) ekraniGuncelle(); else kisiSecimEkrani();
  }

  bipDongu();

  /* =======================================================================
     语音播放控制模式：播放/暂停期间接管编码器与按键
     旋转 = 音量，编码器键 = 暂停/继续，返回键或确认键 = 停止
     ======================================================================= */
  if (sesDurum != SES_BOSTA) {
    if (enkoderDegisim != 0) {
      int yeni = sesSes + (enkoderDegisim > 0 ? 5 : -5);
      if (yeni < 0)   yeni = 0;
      if (yeni > 100) yeni = 100;
      if (yeni != sesSes) {
        sesSes = yeni;
        preferences.putInt("vol", sesSes);
      }
      enkoderDegisim = 0;
      ekraniGuncelle();
    }

    if (e && !encOnceki) {                       // 编码器键：暂停 / 继续
      if (sesDurum == SES_CALIYOR) {
        sesDuraklat = true;
        sesDurum = SES_DURAKLAT;
      } else if (sesDurum == SES_DURAKLAT) {
        sesDuraklat = false;
        sesDurum = SES_CALIYOR;
      }
      ekraniGuncelle();
    }

    if ((b && !backOnceki) || (c && !confOnceki)) {   // 停止播放
      sesDurdur = true;
      sesDuraklat = false;
      Serial.println("[SES] 用户手动停止");
    }

    encOnceki = e; backOnceki = b; confOnceki = c;
    return;
  }

  /* ---------------- 选联系人 ---------------- */
  if (!kisiSecildi) {
    if (enkoderDegisim != 0) {
      if (enkoderDegisim > 0) seciliKisi = (seciliKisi + 1) % KISI_SAYISI;
      else                    seciliKisi = (seciliKisi - 1 + KISI_SAYISI) % KISI_SAYISI;
      enkoderDegisim = 0;
      kisiSecimEkrani();
    }
    if ((e && !encOnceki) || (c && !confOnceki)) {
      aktifChatID = chatIDleri[seciliKisi];
      kisiSecildi = true;
      kaymaOffset0 = 0;
      kaymaOffset1 = 0;
      enkoderDegisim = 0;
      if (aktifChatID.length() == 0) {
        ekranMesaj("该联系人无 Chat ID", "长按返回键配置");
        delay(800);
      }
      ekraniGuncelle();
    }
    encOnceki = e; backOnceki = b; confOnceki = c;
    return;
  }

  /* ---------------- 语音录制：按住 PTT 说话，松开发送 ---------------- */
  if (digitalRead(PTT_PIN) == LOW && millis() - sonKayitBit > 400) {
    // 按住超过 30ms 才算按下，滤掉抖动
    delay(30);
      Serial.printf("[PTT] 按下 mik=%d spiffs=%d chatLen=%d\n",
                    (int)mikHazir, (int)spiffsHazir, aktifChatID.length());
      Serial.flush();
    if (digitalRead(PTT_PIN) == LOW) {
      kayitDongusu();
      encOnceki = e; backOnceki = b; confOnceki = c;
      return;
    }
  }

  /* ---------------- 编码器键：按下立即加字符 ---------------- */
  if (e && !encOnceki && millis() - sonEncAksiyon > TUSBAS_TEKRAR) {
    if (mod == 0) {
      mesaj += String(harfler[harfIndex]);
      ekraniGuncelle();
    }
    sonEncAksiyon = millis();
  }
  encOnceki = e;

  /* ---------------- 旋转 ---------------- */
  if (enkoderDegisim != 0) {
    if (mod == 0) {
      if (enkoderDegisim > 0) harfIndex = (harfIndex + 1) % harfSayisi;
      else                    harfIndex = (harfIndex - 1 + harfSayisi) % harfSayisi;
    } else {
      if (enkoderDegisim > 0) hazirMesajIndex = (hazirMesajIndex + 1) % hazirMesajSayisi;
      else                    hazirMesajIndex = (hazirMesajIndex - 1 + hazirMesajSayisi) % hazirMesajSayisi;
    }
    enkoderDegisim = 0;
    ekraniGuncelle();
  }

  /* ---------------- 返回键 ---------------- */
  if (b && !tusUzun[TUS_BACK] && millis() - tusBasZaman[TUS_BACK] >= GERI_UZUN_SURE) {
    tusUzun[TUS_BACK] = true;
    ekranMesaj("进入配置模式", "请稍候");
    delay(150);
    portalBaslat();
    mesaj = "";
    harfIndex = 0;
    enkoderDegisim = 0;
    ekraniGuncelle();
  }
  if (!b && backOnceki && !tusUzun[TUS_BACK]) {
    if (mod == 1) {
      mod = 0;
      ekraniGuncelle();
    } else if (mesaj.length() > 0) {
      int sonByte = mesaj.length() - 1;
      while (sonByte > 0 && (mesaj[sonByte] & 0xC0) == 0x80) sonByte--;
      mesaj = mesaj.substring(0, sonByte);
      ekraniGuncelle();
    }
  }
  backOnceki = b;

  /* ---------------- 确认键 ---------------- */
  if (c && !tusUzun[TUS_CONF] && millis() - tusBasZaman[TUS_CONF] >= UZUN_BAS_SURE) {
    tusUzun[TUS_CONF] = true;
    kisiSecildi = false;
    mod = 0;
    mesaj = "";
    enkoderDegisim = 0;
    kisiSecimEkrani();
  }
  if (!c && confOnceki && !tusUzun[TUS_CONF]) {
    if (mod == 1) {
      mesajGonder(String(hazirMesajlar[hazirMesajIndex]));
      mod = 0;
      hazirMesajIndex = 0;
      ekraniGuncelle();
    } else {
      unsigned long simdi = millis();
      if (sonConfirmZamani != 0 && simdi - sonConfirmZamani < CIFT_TIK_ARALIK) {
        sonConfirmZamani = 0;
        mod = 1;
        hazirMesajIndex = 0;
        ekraniGuncelle();
      } else {
        sonConfirmZamani = simdi;
      }
    }
  }
  confOnceki = c;

  if (sonConfirmZamani != 0 && millis() - sonConfirmZamani > CIFT_TIK_ARALIK) {
    if (mod == 0 && mesaj.length() > 0) {
      mesajGonder(mesaj);
      mesaj = "";
      harfIndex = 0;
    }
    sonConfirmZamani = 0;
  }

  /* ---------------- 新消息提示闪烁 ---------------- */
  if (bildirimVar) {
    if (millis() - bildirimZamani >= BILDIRIM_SURE) {
      bildirimVar = false;
      ekraniGuncelle();
    } else if (millis() - sonCizim >= 250) {
      ekraniGuncelle();
    }
  }

  /* ---------------- 长文本滚动 ---------------- */
  if (mod == 0 && millis() - sonKaymaZamani > KAYMA_ARALIK) {
    sonKaymaZamani = millis();
    bool guncelle = false;
    String s0 = mesajSatiri(0);
    String s1 = mesajSatiri(1);
    if (s0.length() && metinGenisligi(s0) > 124) {
      kaymaOffset0 += 2;
      if (kaymaOffset0 >= metinGenisligi(s0 + "     ")) kaymaOffset0 = 0;
      guncelle = true;
    }
    if (s1.length() && metinGenisligi(s1) > 124) {
      kaymaOffset1 += 2;
      if (kaymaOffset1 >= metinGenisligi(s1 + "     ")) kaymaOffset1 = 0;
      guncelle = true;
    }
    if (guncelle) ekraniGuncelle();
  }

  /* 必须让出 CPU：loopTask 是 CPU1 上优先级 1 的任务，绝不让步会把 IDLE1 饿死，
     5 秒后任务看门狗判定卡死直接重启（日志里 IDLE1 (CPU 1) did not reset）。*/
  vTaskDelay(1);
}