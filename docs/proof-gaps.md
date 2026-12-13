# 哪些結論尚未成立？

[已核對命題](clinical.md) · [模組狀態](proof-catalog.md) · [外部重用](external-reuse.md) · [生理模型預作清單](physiology-queue.md)

| 方向 | 已知 | 下一個驗收條件 |
|---|---|---|
| 診斷相依性 | 分層獨立足以相乘，聯合 LR 有修正項 | 以資料來源和設計支持各層的假設。來源重疊時拒絕直接相乘 |
| 效應室 | 固定輸入的一步反例已核對 | 比較上游 ODE 定理的時間域、初值和輸入界，再推導分段輸入的數值誤差 |
| PK | 單室恆速輸注唯一性需所有實數時間 | 找出只在非負時間有解時可用的唯一性結果，優先查 Mathlib |
| 生理界限 | 脈壓變異有界，Windkessel 存在尺度族 | 驗證實際求值順序、浮點誤差及額外觀測所能消除的歧義 |
| [組織水交換 W1](physiology-queue.md) | 固定有效粒子量時單步總水守恆、兩側正體積、方向與交叉差衰減 | 確認外部交換後的輸入、浮點倒數與累積誤差、有效粒子量估計和時間常數來源 |
| [腎排出 R1](physiology-queue.md) | 水和溶質各自扣帳後非負、收支閉合。相同正濾過量可有不同排出 | 獨立支持各自濾過量及重吸收比例，界定分泌、延遲與原庫存 |
| [熱稀釋 T1](physiology-queue.md) | 給定正面積下界與尾面積上界，可限制端點修正後的截窗反算相對偏差 | 以觀測支持兩界，另驗基線漂移及倒數近似誤差 |
| [氧欠量 O1](physiology-queue.md) | 抵銷限於舊欠量時的收支與清零判準 | 另驗供需資料、償還策略與生理效度，臨床損傷閾值需要實證 |
| [自主呼吸 V1](physiology-queue.md) | 限頻後不超過目標，正死腔扣除降低肺泡通氣量 | 比對實際送氣、週期離散化、肌力及氣道壓限 |
| [心率儲備 S1](physiology-queue.md) | 化學刺激的有界增量及飽和極限 | 校準輸入刺激與個體儲備，驗證時間與節律反應 |
| [接合處 N1](physiology-queue.md) | 兩態隱式步進的比例界、零進入恢復及快慢乘積界 | 分別驗證轉移速率與快速因子的來源，阻斷表型須另有實證 |
| [肺區開放 L1](physiology-queue.md) | 指定單步目標下的隱式步進保留區間且不越過目標 | 分別驗證開閉條件、時間常數與連續多步耦合 |
| [肺區通暢度 L2](physiology-queue.md) | 有效值介於殘餘通路和原通暢度之間 | 量測殘餘傳導，核對壓差、灌流及通氣灌流配對 |
| [吸氣分流 D1](physiology-queue.md) | 限壓前區分未供、逸散和保留量，兩階段收支閉合 | 結合限壓、呼出及氣體組分核對病人端送達量 |
| [多區濾出 W2](physiology-queue.md) | 共用同一次血漿快照且回流不超過當地存量時，各庫非負並維持總量 | 核對各區份額、回流延遲和有限精度下的總額殘差 |
| [阻力降幅 S2](physiology-queue.md) | 直接以 R1 給出阻力比例上下界及端點 | 驗證正阻力範圍及各股血流，靜脈容量與通透性分開估計 |
| [腦區水量 C1](physiology-queue.md) | 內外水池之間交換不改相對初始水量的有號增量 | 另核對血管、腦脊液及其他佔位，壓力反應需要獨立模型 |
| [濾糖 R2](physiology-queue.md) | 給定當步回收容量時的排糖條件、上限與供體收支 | 核對尿液載體、容量來源、單步換算與管路延遲 |
| [乳酸回收 G1](physiology-queue.md) | 依份額回收時的產糖界與碳當量收支 | 另驗能量代價、回收比例及剩餘碳去向 |
| [肝入口 H1](physiology-queue.md) | 同一基準與總體積下兩種分流比例可有相同的混合糖濃度 | 獨立取得分流或門脈觀測，驗證採樣位置與時鐘 |
| [胰島素首渡 H2](physiology-queue.md) | 直接沿用 R1 的比例界與端點 | 確認來源在首渡前，排除靜脈注入及全身淨值重複扣除 |
| [腔靜脈分配 V2](physiology-queue.md) | 直接重用 L1、R1 的比例界、零步及互補份額 | 核對應力容積基準、重力目標、時間常數及回流量 |
| [室隔位移 V3](physiology-queue.md) | 正順應性下的位移方向及雙側參考容積收支 | 另驗充盈壓、舒張順應性和心室事件，排除重複轉移血量 |
| [低剪切黏度 V4](physiology-queue.md) | 增益非負時的倍率界、單調性及交界連續性 | 另驗剪切率估計、血比容單位與紅血球聚集參數 |
| [事件頻率 E1](physiology-queue.md) | 由半開窗與正間隔下界推出整數計數及頻率上限 | 核對實際不應期、時鐘、重複事件、漏記與射血 |
| [MetHb 比例 M1](physiology-queue.md) | 直接沿用 N1 的非負步長比例界 | 檢查非 COHb 母量為零的處理、氧化劑耗用及庫間轉移 |
| [保存保留比例 P1](physiology-queue.md) | 初值一、零進入時的單步保留與非增性 | 分別校準可流失鉀及 2,3-DPG 的損失率，檢查步長及輸注後作用 |
| [受者 2,3-DPG D2](physiology-queue.md) | 各來源含量按實際 Hb 質量加權後介於兩者之間 | 核對留存量、實際輸入量、再合成及親和力 |
| [血漿磷酸鹽 P2](physiology-queue.md) | 在同一混合濃度假設下，最末存量與流出量合計等於可用量 | 核對流出等效體積、輸入順序、腎調節與組織交換 |
| [Lidocaine 游離分率 L3](physiology-queue.md) | 固定正解離常數時，游離比例隨未占用位點增加而下降 | 驗證競爭求解與解離常數，毒性和臨床作用另驗 |
| [乾濕氣體 A2](physiology-queue.md) | 正乾氣壓下可往返換算，正乾量時各分壓及水汽壓合計等於總壓 | 核對水汽壓、氣體標準、凝結及實際體積計量 |
| [有限水合 C2](physiology-queue.md) | 兩來源界限制單步解，固定目標時殘差隨接觸量增加縮小 | 另驗酵素動力學及目標會變動的聯立求解器 |
| [尿碳酸氫鹽 R3](physiology-queue.md) | 直接引用 R1 的淨排出界與端點 | 另驗單筆鈉碳收支、尿液載體與其他酸鹼調節機制 |
| [器官氣體 G2](physiology-queue.md) | 單區可逆交換及不重疊分區加總守恆 | 驗證過床血量、組織等效容量及氣體標準換算 |
| [分區藥物 P3](physiology-queue.md) | 重用 G2 的有號轉移界、守恆與斷流條件 | 驗證實際血流分配、首過輸入、接觸及分配係數 |
| [單步轉化 M2](physiology-queue.md) | 凍結負荷時移除量有界，歸屬與未歸屬份額合計守恆 | 檢驗參數與步長，另行換算母藥當量和實體產物質量 |
| [皮下釋出 K1](physiology-queue.md) | 直接套用 M2 的單步釋出界與後續比例分配 | 另驗局部 pH、游離與中性比例、通透性和系統可用率 |
| [共同血漿 N2](physiology-queue.md) | 同一更新後血漿量與有限個局部庫聯立時非負且守恆 | 核對區域映射、相鄰交換及同一步事件順序 |
| [雙相轉移 L4](physiology-queue.md) | 兩相供體界與正體積條件下的縮放等價式 | 檢查零油相分支、微小體積數值誤差及輸注和失血收支 |
| [受體儲備 R4](physiology-queue.md) | 反應界及正效能單配體的極限、半最大位置 | 核對多配體競爭、效能與儲備獨立可識別性 |
| [轉運體可用率 N3](physiology-queue.md) | 直接套用 L3 的比例範圍與嚴格遞減性 | 核對暴露、快平衡和雙向轉運 |
| [囊泡流出 S3](physiology-queue.md) | 共用步末留存量時，兩路扣除各自有界且總量守恆 | 檢查合成、回收、基線與事件時序 |
| [飽和蒸氣 V5](physiology-queue.md) | 分流範圍、端點、出口上限及目標可行唯一性 | 核對液量不足、沖洗與實際送達濃度 |
| [超閾排氣 A3](physiology-queue.md) | 直接套用 M2 排量界和成分分配 | 核對組成、實際閥動態及機型標定 |
| [水膜排水 F3](physiology-queue.md) | 直接套用 P2 的留存、外流與總量 | 核對產水換算、基礎膜與乾燥條件 |
| [GABA 兩態 G3](physiology-queue.md) | 套用 L3 的歸一比例界與固定開態權重時的嚴格遞減性 | 核對權重、離子電流與藥效 |
| [冠脈效應室 C3](physiology-queue.md) | 套用 C2 的濃度界、零灌流及固定目標殘差 | 核對灌流、有效容積及血漿游離濃度 |
| [血紅素混合 H3](physiology-queue.md) | 兩個純組分端點、飽和度界及固定配比下的嚴格保序 | 檢驗單條曲線、可達範圍及數值反解 |
| [兩點校正 I1](physiology-queue.md) | 正跨度內插、兩端和反解唯一性 | 驗證標準氣、感測飽和和交叉干擾 |
| [交換器釋水 H4](physiology-queue.md) | 直接重用 M2 的可釋量和份額界 | 核對濕度需求、餘量去向與冷凝 |
| [基線漂移 T2](physiology-queue.md) | 有限窗線性去漂移、面積區間與正面積反比界 | 核對漂移來源、取樣近似、感測延遲及窗外損失 |
| [膜材料吸附 M3](physiology-queue.md) | 沿用 G2、P3 的正反向供體上限 | 核對材料飽和、競爭及消除 |
| [浴槽熱交換 H5](physiology-queue.md) | 兩次沿用 C2 的單步溫度界 | 核對熱容、整體熱帳與回流 |
| [因子 X 活化 X1](physiology-queue.md) | 沿用 M2 的單步量界及零驅動條件 | 驗證鈣濃度、速率及抑制 |
| [封閉比例 W3](physiology-queue.md) | 沿用 N1 的隱式比例界和零步長條件 | 核對形成、再開啟及失血模型 |
| [枸櫞酸電荷 C4](physiology-queue.md) | 固定價態下配對不變性及僅由鈉配平的移出等價式 | 核對其他反離子、質子化、蛋白質及全液電荷 |
| [枸櫞酸配對 C5](physiology-queue.md) | 未配對界與配對鈣、配體同步移出 | 核對實際配對量、膜輸運與體積換算 |
| [尿枸櫞酸 R5](physiology-queue.md) | 各成分分別沿用 R1 的排泄界及重吸收端點 | 核對共同鈉、水量及腎外移除 |
| [含水阻力 H6](physiology-queue.md) | 固定含水時有向耗散、零阻、零流與單調性 | 核對含水時序、實測壓降與熱濕交換 |
| [閥流量 V6](physiology-queue.md) | 截頂流量界與被動壓力殘差的嚴格單調性 | 驗證各支路方向、可行零點和數值精度 |
| [接點漏氣 D3](physiology-queue.md) | 有向位移平衡、機器端封閉及無漏條件 | 核對物種組成、實際儲量與斷線後供氣 |
| [兩相存量 N4](physiology-queue.md) | 飽和兩相的體積界、端點與總量恆等式 | 核對物性適用域、降溫與單氣相轉換 |
| [吸氣負荷 V7](physiology-queue.md) | 恆流末壓預算的可行上限、等式及零阻力極限 | 核對送達波形、死腔及氣體交換 |
| [張力增益 S4](physiology-queue.md) | 單步正基準放大界、單調性及零增益 | 核對張力來源、時序及臨床反射方向 |
| [分區氧攝取 O2](physiology-queue.md) | 絕對差前提下的供需最小值與剩餘輸送量非負 | 核對需求、提取分率和實際輸送 |
| [供需合併偏差 O3](physiology-queue.md) | 同時存在不足及餘裕時才嚴格高估，並有精確偏差式 | 核對分區獨立性與採樣時序 |
| [分區糖解 G4](physiology-queue.md) | 局部提取上限、共同係數與總交付量 | 核對實際糖扣帳及下游代謝 |
| [肌肉需求 M4](physiology-queue.md) | 保留指定比例後的有限分區權重和及上界 | 核對需求權重及分區實際攝取 |
| [ATP 回補 M5](physiology-queue.md) | 有號儲量變化、總回補與氧化回補限制 | 核對水解供體、反應效率和熱量 |
| [重複恢復請求 O4](physiology-queue.md) | 延後部分不重複入帳、抵扣上界與全償條件 | 核對實際氧當量、時間窗及回補來源 |
| [動靜脈路由 O5](physiology-queue.md) | 兩庫最大絕對殘差、同時閉合與總額相消反例 | 核對預期拓撲、原生交換終點、跨界步驟與數值容許 |
| [共同載體 P4](physiology-queue.md) | 相同正血漿分率消去、供體界、零抽取與排空 | 核對血漿分率適用域及局部均勻性 |
| [混合順序 P5](physiology-queue.md) | 先混合後抽取的量界、精確順序差與符號 | 核對抽取時鐘、腔內混勻和實際入帳 |
| [跨界熱收支 H7](physiology-queue.md) | 患者單側焓的基準平移與合併三庫後的外浴熱 | 核對同端實際量、共同基準與同步測溫 |
| [核心熱容量 H8](physiology-queue.md) | 正末容量、共同參考下的溫升與純抽取極限 | 核對物性、混勻、其他淨熱及數值精度 |
| [雙相水合與氯交換 C6](physiology-queue.md) | 有號交換的唯一四庫非負解、判別式分支及兩相收支 | 核對氣體、酸鹼及水量的聯立解與浮點實作 |
| [紅血球水移 W4](physiology-queue.md) | 有限接觸的座標零點等價、相水守恆與出口方向 | 核對有效量、時間常數、非理想滲透與氣體聯立求解 |
| [靜脈庫來源 C7](physiology-queue.md) | 先抽後入的分批留存、單庫重播等價、守恆與反序差異 | 核對同一時序、混勻及分相反應 |
| [全血與標準鹼剩餘 C8](physiology-queue.md) | 匯出原式唯一性、比例界、參考點、稀釋差與完全氧合修正 | 核對成人 37 °C 樣本、鐵位點單位及測量條件 |
| [磷酸鹽負電荷 P6](physiology-queue.md) | 四物種配分、逐級質量作用、同一氫濃度的電荷增量及平均電荷反序 | 核對相體積、有效常數、結合及酸鹼聯立解 |
| [腎血漿與濾過上限 R6](physiology-queue.md) | 同股血漿量、濾過上限、未滿足量與排出收支 | 核對灌流、總 Hb、MCHC、濾過比例及時段 |
| [尿鉀與遠端交換 R7](physiology-queue.md) | 共用氯、鈉電荷與預留全部濾過鉀後的分泌供體界 | 核對來源物質、分泌調節與尿液量 |

pending 表示缺少和當前原始碼及環境相符的檢查報告，不能視為證明失敗或未有人處理。先重播已有證明，再考慮新增定理。GitHub Issues 或 Projects 可追蹤負責人、優先級與驗收進度。驗證狀態由 Lean 報告及版本化清冊記錄。

## PPV 的代入與重用

[固定推導輸入](https://github.com/u9401066/nsforge-mcp/blob/c72e9e7ba1dbe53fb424e78dca0955723b3ff3ab/examples/formal/ppv.json) 的摘要是 `217d5849751ef39bc308e1971ab39b8d5c21dce553f465f177ea0c30d0a44548`。以該版本的 `nsforge derive` 讀取 JSON。審查模型摘要後，在 [PulseVariation](../lean/PulseVariation.lean) 的 PulseExport 命名空間保留輸出的定義，沿用檔案開頭的 import。查重命中既有界限定理。新增的連結檢查原式代入和與既有定義的相等性。數值誤差、量測可靠性及參數可識別性另驗。來源搜尋未涵蓋所有 Lean 語法，無法宣稱首證。

[共同縮放檢查](https://github.com/u9401066/nsforge-mcp/blob/14ac40237151da132112a1ce4f728e9a67ae2fb4/src/nsforge/domain/formal_export.py) 對同一輸入回報零次齊次。查重找到 ClearanceIdentifiability.scale_invariance 使用的 Mathlib 定理 mul_div_mul_left。PulseExport.scale_ambiguity 直接引用同一上游結果，補上 PPV 特有的分子分母變換、定義域、原方程和不同輸入的見證。僅觀察 PPV 無法唯一識別絕對尺度。若另有一個絕對壓力量測，需要重新審查可識別性和噪音。

## 單室消除曲線的參數可識別性

[固定推導輸入](https://github.com/u9401066/nsforge-mcp/blob/55309ac9c9791bd1cd181e582997c69e986560ec/examples/formal/bolus.json) 的摘要為 `b0ba7b445420026bfad33ddc394278cfe0dc3a00355893b35ca3e0274ce4b197`。以該版 nsforge derive 重播，參數依序為 CL、M、t、V。檢查單位及前提後，將輸出的定義放在 [BolusExport](../lean/Convolution.lean#L155) 中，沿用檔案頂端的 import。沒有執行外來 Lean 腳本。

查重先找到同檔的 bolusResponse、bolus_at_zero、bolus_positive，並引用 Mathlib 的實指數單射、導數及比例消去。DosingKinetics 的恆速輸注假設不同。此次補的是輸出定義和原模型的對應、微分方程、兩個絕對樣本下的唯一性及正規化反例。未主張搜尋涵蓋所有既有定理。

唯一性條件假定資料可由模型生成，沒有保證任意測量都存在正參數解。接近同時取樣、起始時間誤差、輸入質量未知、非瞬時分布或多房室模型需另驗。正規化曲線只反映 CL/V。浮點求值、反向梯度、優化器收斂、外部預測仍需獨立資料與驗證。

## 兩室交換與等距採樣

[固定推導輸入](https://github.com/u9401066/nsforge-mcp/blob/488bc7c0da0cd0705ee5931e08070408b222fe95/examples/formal/biexponential.json)
摘要為 `83fb25f0d4160d9a6204aa976621c1c8e4b452f1a60f5283644c99096a5e8a33`，模型摘要為 `cc75b66dcb4d3670a8b026b682ce20733e1a2acd9395f0d812cbe06f2629f773`。
[SSbiexp](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/SSbiexp.html) 是曲線參考。
查過本庫、Mathlib 與已下載上游的 biexp 候選後，沿用 TwoCompAnalytical 的
MacroParams、biexpConc、conc_at_zero 和 conc_pos。DeconvolutionInputRate
另有交換對稱性。索引可能漏掉其他名稱。新增證明在 BiexpExport。
給定 α+β、αβ 與微觀常數的關係，兩條導數方程成立。初始中央濃度另需 A+B = D/V₁，
周邊量起點為零另需初始斜率。未證明全域唯一性、
有限精度反解、實際藥物符合假設或電路編譯保真。

[上游比較與重播](reuse-review.md) 追蹤 Stoodfast 的兩室初值問題與本地條件式導數。已移除把前提換成定義名稱的 trace_identity 和 det_identity。保留 traceSum、detProduct 與實際使用它們的推論。
