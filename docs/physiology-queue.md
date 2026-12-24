# 生理模型預作清單

[數學問題與重用條件](physiology/topics.md) · [具名定理清冊](proofs.tsv) · [缺口](proof-gaps.md) · [批次 TSV](physiology/index.tsv)

依問題選一批，核對輸入版本、假設、單位和反例。具名定理須回查清冊的模組、宣告與狀態。匿名例數只計該頁 Lean 程式區塊內的 `example`，沒有程式區塊的批次仍可能引用定理。例數不表示已驗定理數或臨床有效性。

可用 `rg '尿|renal' docs/physiology/index.tsv` 搜尋，再讀取命中列的檔案。要重現歷史結果請依原文所列版本和命令操作。[分檔前原文](https://github.com/u9401066/nsforge-lean4-bridge/blob/52450a37ac29f0e99b5de5645cc6dcdac64d4dc0/docs/physiology-queue.md) 保留最初的行號。

## 架構與流程

**生理批次與定理狀態**

```mermaid
flowchart LR
    N1["生理問題"] --> N2["批次紀錄"] --> N3["匿名例子"]
    N1 --> N4["具名宣告"] --> N5["清冊狀態"]
```

**按主題重播**

```mermaid
flowchart LR
    N1["搜尋批次"] --> N2["找當時版本"] --> N3["閱讀單位與假設"] --> N4["選取對應例子"]
```

### 操作畫面

用「腎」查本機批次索引，取得主題及紀錄位置。

![用「腎」查本機批次索引，取得主題及紀錄位置](screenshots/renal.png)

| 批次 | 問題與輸入 | 匿名例數 | 批內定位 |
|---|---|---:|---|
| <a name="w1-的交付契約"></a><a name="w1-推導與重播"></a><a name="w1-判讀"></a><a name="候選問題的條件分析"></a>001 | [組織水交換 W1](physiology/001.md) | 0 | [重播](physiology/001.md#w1-推導與重播) · [判讀](physiology/001.md#w1-判讀) |
| <a name="第二批交付契約"></a><a name="第二批推導與重播"></a><a name="第二批判讀"></a>002 | [腎排出 R1、熱稀釋 T1、氧欠量 O1](physiology/002.md) | 0 | [重播](physiology/002.md#第二批推導與重播) · [判讀](physiology/002.md#第二批判讀) |
| <a name="第三批交付契約"></a><a name="第三批推導與重播"></a><a name="第三批判讀"></a>003 | [自主呼吸 V1、心率儲備 S1、接合處 N1](physiology/003.md) | 0 | [重播](physiology/003.md#第三批推導與重播) · [判讀](physiology/003.md#第三批判讀) |
| <a name="第四批交付契約"></a><a name="第四批推導與重播"></a><a name="第四批判讀"></a>004 | [肺區開放 L1、肺區通暢度 L2、吸氣分流 D1](physiology/004.md) | 0 | [重播](physiology/004.md#第四批推導與重播) · [判讀](physiology/004.md#第四批判讀) |
| <a name="第五批交付契約"></a><a name="第五批推導與重播"></a><a name="第五批判讀"></a>005 | [多區濾出 W2、阻力降幅 S2、腦區水量 C1](physiology/005.md) | 0 | [重播](physiology/005.md#第五批推導與重播) · [判讀](physiology/005.md#第五批判讀) |
| <a name="第六批交付契約"></a><a name="第六批推導與重播"></a><a name="第六批判讀"></a>006 | [濾糖 R2、乳酸回收 G1、肝入口 H1、胰島素首渡 H2](physiology/006.md) | 0 | [重播](physiology/006.md#第六批推導與重播) · [判讀](physiology/006.md#第六批判讀) |
| <a name="第七批交付契約"></a><a name="第七批推導與重播"></a><a name="第七批判讀"></a>007 | [腔靜脈分配 V2、室隔位移 V3、低剪切黏度 V4](physiology/007.md) | 0 | [重播](physiology/007.md#第七批推導與重播) · [判讀](physiology/007.md#第七批判讀) |
| <a name="第八批預作清單"></a><a name="第八批推導與重播"></a><a name="第八批判讀"></a>008 | [事件頻率 E1、MetHb 比例 M1、保存保留比例 P1](physiology/008.md) | 0 | [重播](physiology/008.md#第八批推導與重播) · [判讀](physiology/008.md#第八批判讀) |
| <a name="第九批預作清單"></a><a name="第九批推導與重播"></a><a name="第九批判讀"></a>009 | [受者 2,3-DPG D2、血漿磷酸鹽 P2、Lidocaine 游離分率 L3](physiology/009.md) | 0 | [重播](physiology/009.md#第九批推導與重播) · [判讀](physiology/009.md#第九批判讀) |
| <a name="第十批預作清單"></a><a name="第十批推導與重播"></a><a name="第十批判讀"></a>010 | [乾濕氣體 A2、有限水合 C2、尿碳酸氫鹽 R3](physiology/010.md) | 0 | [重播](physiology/010.md#第十批推導與重播) · [判讀](physiology/010.md#第十批判讀) |
| <a name="第十一批預作清單"></a><a name="第十一批推導與重播"></a><a name="第十一批判讀"></a>011 | [器官氣體 G2、分區藥物 P3、單步轉化 M2](physiology/011.md) | 0 | [重播](physiology/011.md#第十一批推導與重播) · [判讀](physiology/011.md#第十一批判讀) |
| <a name="第十二批預作清單"></a><a name="第十二批推導與重播"></a><a name="第十二批判讀"></a>012 | [皮下釋出 K1、共同血漿 N2、雙相轉移 L4](physiology/012.md) | 0 | [重播](physiology/012.md#第十二批推導與重播) · [判讀](physiology/012.md#第十二批判讀) |
| <a name="第十三批預作清單"></a><a name="第十三批推導與重播"></a><a name="第十三批判讀"></a>013 | [受體儲備 R4、轉運體可用率 N3、囊泡流出 S3](physiology/013.md) | 0 | [重播](physiology/013.md#第十三批推導與重播) · [判讀](physiology/013.md#第十三批判讀) |
| <a name="第十四批預作清單"></a><a name="第十四批推導與重播"></a><a name="第十四批判讀"></a>014 | [飽和蒸氣 V5、超閾排氣 A3、水膜排水 F3](physiology/014.md) | 0 | [重播](physiology/014.md#第十四批推導與重播) · [判讀](physiology/014.md#第十四批判讀) |
| <a name="第十五批預作清單"></a><a name="第十五批推導與重播"></a><a name="第十五批判讀"></a>015 | [GABA 兩態 G3、冠脈效應室 C3、血紅素混合 H3](physiology/015.md) | 0 | [重播](physiology/015.md#第十五批推導與重播) · [判讀](physiology/015.md#第十五批判讀) |
| <a name="第十六批預作清單"></a><a name="第十六批推導與重播"></a><a name="第十六批判讀"></a>016 | [兩點校正 I1、交換器釋水 H4、基線漂移 T2](physiology/016.md) | 0 | [重播](physiology/016.md#第十六批推導與重播) · [判讀](physiology/016.md#第十六批判讀) |
| <a name="第十七批預作清單"></a><a name="第十七批推導與重播"></a><a name="第十七批判讀"></a>017 | [膜材料吸附 M3、浴槽熱交換 H5、因子 X 活化 X1、封閉比例 W3](physiology/017.md) | 0 | [重播](physiology/017.md#第十七批推導與重播) · [判讀](physiology/017.md#第十七批判讀) |
| <a name="第十八批預作清單"></a><a name="第十八批推導與重播"></a><a name="第十八批判讀"></a>018 | [枸櫞酸電荷 C4、枸櫞酸配對 C5、尿枸櫞酸 R5](physiology/018.md) | 0 | [重播](physiology/018.md#第十八批推導與重播) · [判讀](physiology/018.md#第十八批判讀) |
| <a name="第十九批預作清單"></a><a name="第十九批推導與重播"></a><a name="第十九批判讀"></a>019 | [含水阻力 H6、閥流量 V6、接點漏氣 D3](physiology/019.md) | 0 | [重播](physiology/019.md#第十九批推導與重播) · [判讀](physiology/019.md#第十九批判讀) |
| <a name="第二十批預作清單"></a><a name="第二十批推導與重播"></a><a name="第二十批判讀"></a>020 | [兩相存量 N4、吸氣負荷 V7、張力增益 S4](physiology/020.md) | 0 | [重播](physiology/020.md#第二十批推導與重播) · [判讀](physiology/020.md#第二十批判讀) |
| <a name="第二十一批預作清單"></a><a name="第二十一批推導與重播"></a><a name="第二十一批判讀"></a>021 | [分區氧攝取 O2、供需合併偏差 O3、分區糖解 G4](physiology/021.md) | 0 | [重播](physiology/021.md#第二十一批推導與重播) · [判讀](physiology/021.md#第二十一批判讀) |
| <a name="第二十二批預作清單"></a><a name="第二十二批推導與重播"></a><a name="第二十二批判讀"></a>022 | [肌肉需求 M4、ATP 回補 M5、重複恢復請求 O4](physiology/022.md) | 0 | [重播](physiology/022.md#第二十二批推導與重播) · [判讀](physiology/022.md#第二十二批判讀) |
| <a name="第二十三批預作清單"></a><a name="第二十三批推導與重播"></a><a name="第二十三批判讀"></a>023 | [動靜脈路由 O5](physiology/023.md) | 0 | [重播](physiology/023.md#第二十三批推導與重播) · [判讀](physiology/023.md#第二十三批判讀) |
| <a name="第二十四批預作清單"></a><a name="第二十四批推導與重播"></a><a name="第二十四批判讀"></a>024 | [共同載體 P4、混合順序 P5](physiology/024.md) | 0 | [重播](physiology/024.md#第二十四批推導與重播) · [判讀](physiology/024.md#第二十四批判讀) |
| <a name="第二十五批預作清單"></a><a name="第二十五批推導與重播"></a><a name="第二十五批判讀"></a>025 | [跨界熱收支 H7、核心熱容量 H8](physiology/025.md) | 0 | [重播](physiology/025.md#第二十五批推導與重播) · [判讀](physiology/025.md#第二十五批判讀) |
| <a name="第二十六批預作清單"></a><a name="第二十六批推導與重播"></a><a name="第二十六批判讀"></a>026 | [雙相水合與氯交換 C6 · anion-exchange](physiology/026.md) | 0 | [重播](physiology/026.md#第二十六批推導與重播) · [判讀](physiology/026.md#第二十六批判讀) |
| <a name="第二十七批預作清單"></a><a name="第二十七批推導與重播"></a><a name="第二十七批判讀"></a>027 | [紅血球水移 W4 · erythrocyte-transit](physiology/027.md) | 0 | [重播](physiology/027.md#第二十七批推導與重播) · [判讀](physiology/027.md#第二十七批判讀) |
| <a name="第二十八批預作清單"></a><a name="第二十八批推導與重播"></a><a name="第二十八批判讀"></a>028 | [靜脈庫來源 C7 · venous-cohorts](physiology/028.md) | 0 | [重播](physiology/028.md#第二十八批推導與重播) · [判讀](physiology/028.md#第二十八批判讀) |
| <a name="第二十九批預作清單"></a><a name="第二十九批推導與重播"></a><a name="第二十九批判讀"></a>029 | [全血與標準鹼剩餘 C8 · base-excess](physiology/029.md) | 0 | [重播](physiology/029.md#第二十九批推導與重播) · [判讀](physiology/029.md#第二十九批判讀) |
| <a name="第三十批預作清單"></a><a name="第三十批推導與重播"></a><a name="第三十批判讀"></a>030 | [磷酸鹽負電荷 P6 · phosphate-charge](physiology/030.md) | 0 | [重播](physiology/030.md#第三十批推導與重播) · [判讀](physiology/030.md#第三十批判讀) |
| <a name="第三十一批預作清單"></a><a name="第三十一批推導與重播"></a><a name="第三十一批判讀"></a>031 | [腎血漿與濾過上限 R6 · renal-capacity](physiology/031.md) | 0 | [重播](physiology/031.md#第三十一批推導與重播) · [判讀](physiology/031.md#第三十一批判讀) |
| <a name="第三十二批預作清單"></a><a name="第三十二批推導與重播"></a><a name="第三十二批判讀"></a>032 | [尿鉀與遠端交換 R7 · urinary-potassium](physiology/032.md) | 0 | [重播](physiology/032.md#第三十二批推導與重播) · [判讀](physiology/032.md#第三十二批判讀) |
| <a name="第三十三批預作清單"></a><a name="第三十三批推導與重播"></a><a name="第三十三批判讀"></a>033 | [組織鉀氯轉運 C9 · tissue-kcl](physiology/033.md) | 0 | [重播](physiology/033.md#第三十三批推導與重播) · [判讀](physiology/033.md#第三十三批判讀) |
| <a name="第三十四批預作清單"></a><a name="第三十四批推導與重播"></a><a name="第三十四批判讀"></a>034 | [腎排母藥 R8 · renal-parent](physiology/034.md) | 0 | [重播](physiology/034.md#第三十四批推導與重播) · [判讀](physiology/034.md#第三十四批判讀) |
| <a name="第三十五批預作清單"></a><a name="第三十五批推導與重播"></a><a name="第三十五批判讀"></a>035 | [終板快慢可用率 N5 · endplate-shift](physiology/035.md) | 0 | [重播](physiology/035.md#第三十五批推導與重播) · [判讀](physiology/035.md#第三十五批判讀) |
| <a name="第三十六批預作清單"></a><a name="第三十六批推導與重播"></a><a name="第三十六批判讀"></a>036 | [鈣鎂競爭 C10 · divalent-sites](physiology/036.md) | 0 | [重播](physiology/036.md#第三十六批推導與重播) · [判讀](physiology/036.md#第三十六批判讀) |
| <a name="第三十七批預作清單"></a><a name="第三十七批推導與重播"></a><a name="第三十七批判讀"></a>037 | [尿枸櫞酸形態 R9 · citrate-speciation](physiology/037.md) | 0 | [重播](physiology/037.md#第三十七批推導與重播) · [判讀](physiology/037.md#第三十七批判讀) |
| <a name="第三十八批預作清單"></a><a name="第三十八批推導與重播"></a><a name="第三十八批判讀"></a>038 | [鈣鎂載體分流 C11 · divalent-transfer](physiology/038.md) | 0 | [重播](physiology/038.md#第三十八批推導與重播) · [判讀](physiology/038.md#第三十八批判讀) |
| <a name="第三十九批預作清單"></a><a name="第三十九批推導與重播"></a><a name="第三十九批判讀"></a>039 | [非氧結合權重 M6 · heme-weight](physiology/039.md) | 0 | [重播](physiology/039.md#第三十九批推導與重播) · [判讀](physiology/039.md#第三十九批判讀) |
| <a name="第四十批預作清單"></a><a name="第四十批推導與重播"></a><a name="第四十批判讀"></a>040 | [氧化還原分率換算 M7 · heme-redox-share](physiology/040.md) | 0 | [重播](physiology/040.md#第四十批推導與重播) · [判讀](physiology/040.md#第四十批判讀) |
| <a name="第四十一批預作清單"></a><a name="第四十一批推導與重播"></a><a name="第四十一批判讀"></a>041 | [封閉檢體 CO 平衡 M8 · heme-competition](physiology/041.md) | 0 | [重播](physiology/041.md#第四十一批推導與重播) · [判讀](physiology/041.md#第四十一批判讀) |
| <a name="第四十二批預作清單"></a><a name="第四十二批推導與重播"></a><a name="第四十二批判讀"></a>042 | [串聯導通量 A4 · series-capacity](physiology/042.md) | 0 | [重播](physiology/042.md#第四十二批推導與重播) · [判讀](physiology/042.md#第四十二批判讀) |
| <a name="第四十三批預作清單"></a><a name="第四十三批推導與重播"></a><a name="第四十三批判讀"></a>043 | [均混管路實送差額 E.8 · delivery-offset](physiology/043.md) | 0 | [重播](physiology/043.md#第四十三批推導與重播) · [判讀](physiology/043.md#第四十三批判讀) |
| <a name="第四十四批預作清單"></a><a name="第四十四批推導與重播"></a><a name="第四十四批判讀"></a>044 | [管路固化 E.11 · line-precipitate](physiology/044.md) | 0 | [重播](physiology/044.md#第四十四批推導與重播) · [判讀](physiology/044.md#第四十四批判讀) |
| <a name="第四十五批預作清單"></a><a name="第四十五批推導與重播"></a><a name="第四十五批判讀"></a>045 | [競爭抑制移除差 E4 · inhibition-loss](physiology/045.md) | 0 | [重播](physiology/045.md#第四十五批推導與重播) · [判讀](physiology/045.md#第四十五批判讀) |
| <a name="第四十六批預作清單"></a><a name="第四十六批推導與重播"></a><a name="第四十六批判讀"></a>046 | [中間體水解 E5 · intermediate-hydrolysis](physiology/046.md) | 0 | [重播](physiology/046.md#第四十六批推導與重播) · [判讀](physiology/046.md#第四十六批判讀) |
| <a name="第四十七批預作清單"></a><a name="第四十七批推導與重播"></a><a name="第四十七批判讀"></a>047 | [腎小管交換 R10 · tubular-exchange](physiology/047.md) | 0 | [重播](physiology/047.md#第四十七批推導與重播) · [判讀](physiology/047.md#第四十七批判讀) |
| <a name="第四十八批預作清單"></a><a name="第四十八批推導與重播"></a><a name="第四十八批判讀"></a>048 | [合成氣源可達流量 D4 · source-capacity](physiology/048.md) | 0 | [重播](physiology/048.md#第四十八批推導與重播) · [判讀](physiology/048.md#第四十八批判讀) |
| <a name="第四十九批預作清單"></a><a name="第四十九批推導與重播"></a><a name="第四十九批判讀"></a>049 | [混合氣體有號餘量 D5 · source-margin](physiology/049.md) | 0 | [重播](physiology/049.md#第四十九批推導與重播) · [判讀](physiology/049.md#第四十九批判讀) |
| <a name="第五十批預作清單"></a><a name="第五十批推導與重播"></a><a name="第五十批判讀"></a>050 | [兩刻平均動脈壓差 S5 · shock-pressure-pair](physiology/050.md) | 0 | [重播](physiology/050.md#第五十批推導與重播) · [判讀](physiology/050.md#第五十批判讀) |
| <a name="第五十一批預作清單"></a><a name="第五十一批推導與重播"></a><a name="第五十一批判讀"></a>051 | [有限氣室接觸 M9 · heme-contact](physiology/051.md) | 0 | [重播](physiology/051.md#第五十一批推導與重播) · [判讀](physiology/051.md#第五十一批判讀) |
| <a name="第五十二批預作清單"></a><a name="第五十二批推導與重播"></a><a name="第五十二批判讀"></a>052 | [局部氧合響應 M10 · heme-sensitivity](physiology/052.md) | 0 | [重播](physiology/052.md#第五十二批推導與重播) · [判讀](physiology/052.md#第五十二批判讀) |
| <a name="第五十三批預作清單"></a><a name="第五十三批推導與重播"></a><a name="第五十三批判讀"></a>053 | [血池內重分配 M11 · heme-redistribution](physiology/053.md) | 0 | [重播](physiology/053.md#第五十三批推導與重播) · [判讀](physiology/053.md#第五十三批判讀) |
| <a name="第五十四批預作清單"></a><a name="第五十四批推導與重播"></a><a name="第五十四批判讀"></a>054 | [單一血批有限接觸 M12 · heme-perfusion](physiology/054.md) | 0 | [重播](physiology/054.md#第五十四批推導與重播) · [判讀](physiology/054.md#第五十四批判讀) |
| <a name="第五十五批預作清單"></a><a name="第五十五批推導與重播"></a><a name="第五十五批判讀"></a>055 | [接收池替換 M13 · heme-settlement](physiology/055.md) | 0 | [重播](physiology/055.md#第五十五批推導與重播) · [判讀](physiology/055.md#第五十五批判讀) |
| <a name="第五十六批預作清單"></a><a name="第五十六批推導與重播"></a><a name="第五十六批判讀"></a>056 | [暫態氮平衡 M14 · nitrogen-balance](physiology/056.md) | 0 | [重播](physiology/056.md#第五十六批推導與重播) · [判讀](physiology/056.md#第五十六批判讀) |
| <a name="第五十七批預作清單"></a><a name="第五十七批推導與重播"></a><a name="第五十七批判讀"></a>057 | [三型製備共同氧張力 M15 · variant-oxygen](physiology/057.md) | 0 | [重播](physiology/057.md#第五十七批推導與重播) · [判讀](physiology/057.md#第五十七批判讀) |
| <a name="第五十八批預作清單"></a><a name="第五十八批推導與重播"></a><a name="第五十八批判讀"></a>058 | [純態雙溫位點校準 T3 · thermal-carbamate](physiology/058.md) | 0 | [重播](physiology/058.md#第五十八批推導與重播) · [判讀](physiology/058.md#第五十八批判讀) |
| <a name="第五十九批預作清單"></a>059 | [給藥紀錄與血漿採樣對時、成人基準](physiology/059.md) | 0 | 見原文 |
| <a name="第六十批預作清單"></a>060 | [ECG、脈波傳遞與袖帶校時](physiology/060.md) | 0 | 見原文 |
| <a name="第六十一批預作清單"></a>061 | [血氧有效時段與肺循環轉移](physiology/061.md) | 0 | 見原文 |
| <a name="第六十二批預作清單"></a>062 | [分支示蹤、肺葉位移與區域實送](physiology/062.md) | 0 | 見原文 |
| <a name="第六十三批預作清單"></a>063 | [全血 ACT 與血漿 anti-Xa 配對](physiology/063.md) | 0 | 見原文 |
| <a name="第六十四批預作清單"></a>064 | [行為、甦醒、痛覺與等效刺激](physiology/064.md) | 0 | 見原文 |
| <a name="第六十五批預作清單"></a>065 | [TOF、BIS、逆轉與復發追蹤](physiology/065.md) | 0 | 見原文 |
| <a name="第六十六批預作清單"></a>066 | [低氧灌流、洗出、受體與心室負荷](physiology/066.md) | 0 | 見原文 |
| <a name="第六十七批預作清單"></a>067 | [笑氣、腔靜脈回流、灌流與壓力反射](physiology/067.md) | 0 | 見原文 |
| <a name="第六十八批預作清單"></a>068 | [肌肉耗氧、鈣、輔助藥物與適應](physiology/068.md) | 0 | 見原文 |
| <a name="第六十九批預作清單"></a>069 | [多站位供氧與斷線時鐘](physiology/069.md) | 0 | 見原文 |
| <a name="第七十批預作清單"></a><a name="第七十批推導與重播"></a>070 | [R11 有限多配體的共同空位 · dual-binding](physiology/070.md) | 0 | [重播](physiology/070.md#第七十批推導與重播) |
| <a name="第七十一批預作清單"></a><a name="第七十一批處置與重播"></a>071 | [蒸發外流與潛熱 · evaporation-volume](physiology/071.md) | 0 | [重播](physiology/071.md#第七十一批處置與重播) |
| <a name="第七十二批預作清單"></a><a name="第七十二批處置與重播"></a>072 | [旁路血漿運送 · plasma-exchange](physiology/072.md) | 0 | [重播](physiology/072.md#第七十二批處置與重播) |
| <a name="第七十三批預作清單"></a><a name="第七十三批處置與重播"></a><a name="兩個匿名-lean-範例"></a><a name="既有宣告可用的範圍"></a>073 | [濕式鹼石灰吸收劑 · absorber-heat](physiology/073.md) | 2 | [重播](physiology/073.md#第七十三批處置與重播) |
| <a name="第七十四批預作清單"></a><a name="第七十四批處置與重播"></a><a name="同檢體的兩種電荷表示"></a>074 | [枸櫞酸與鈣鎂配對 · citrate-pairs](physiology/074.md) | 1 | [重播](physiology/074.md#第七十四批處置與重播) |
| <a name="第七十五批預作清單"></a><a name="第七十五批處置與重播"></a><a name="同解離率下的有限和"></a><a name="縮減的適用條件"></a>075 | [單一受體競爭 · competitive-signal](physiology/075.md) | 1 | [重播](physiology/075.md#第七十五批處置與重播) |
| <a name="第七十六批預作清單"></a><a name="第七十六批處置與重播"></a><a name="量的方向與兩個總清除量的交集"></a>076 | [一對一包合與清除 · capture-clearance](physiology/076.md) | 2 | [重播](physiology/076.md#第七十六批處置與重播) |
| <a name="第七十七批預作清單"></a><a name="第七十七批處置與重播"></a><a name="位移與時序核對"></a>077 | [呼吸拮抗與劑量反推 · respiratory-shift](physiology/077.md) | 3 | [重播](physiology/077.md#第七十七批處置與重播) |
| <a name="第七十八批預作清單"></a><a name="第七十八批處置與重播"></a><a name="置換次序與反推條件"></a>078 | [溫度、深度與基線代謝 · basal-demand](physiology/078.md) | 2 | [重播](physiology/078.md#第七十八批處置與重播) |
| <a name="第七十九批預作清單"></a><a name="第七十九批處置與重播"></a><a name="單床極限與局部反例"></a>079 | [並聯灌流床與局部供氧 · parallel-beds](physiology/079.md) | 3 | [重播](physiology/079.md#第七十九批處置與重播) |
| <a name="第八十批預作清單"></a><a name="第八十批處置與重播"></a><a name="水電荷與單一離子的濃度"></a>080 | [顯汗水鹽與蒸發熱 · sweat-loss](physiology/080.md) | 3 | [重播](physiology/080.md#第八十批處置與重播) |
| <a name="第八十一批預作清單"></a><a name="第八十一批處置與重播"></a><a name="條件反算的範圍"></a>081 | [Figge 弱酸與磷酸鹽 · figge-phosphate](physiology/081.md) | 4 | [重播](physiology/081.md#第八十一批處置與重播) |
| <a name="第八十二批預作清單"></a><a name="第八十二批處置與重播"></a><a name="同拍校準與截頂"></a>082 | [手肌 TOF 與誘發電壓 · hand-activation](physiology/082.md) | 4 | [重播](physiology/082.md#第八十二批處置與重播) |
| <a name="第八十三批預作清單"></a><a name="第八十三批處置與重播"></a><a name="負增益與衰減識別"></a>083 | [藥效反應週轉 · response-turnover](physiology/083.md) | 4 | [重播](physiology/083.md#第八十三批處置與重播) |
| <a name="第八十四批預作清單"></a><a name="第八十四批處置與重播"></a><a name="交互項與可行域"></a>084 | [同一刺激的等效線 · stimulus-isobole](physiology/084.md) | 5 | [重播](physiology/084.md#第八十四批處置與重播) |
| <a name="第八十五批預作清單"></a><a name="第八十五批處置與重播"></a><a name="同窗逐氣種的三庫與兩個接縫"></a>085 | [逐口雙向乾氣收支 · bidirectional-gas](physiology/085.md) | 5 | [重播](physiology/085.md#第八十五批處置與重播) |
| <a name="第八十六批預作清單"></a><a name="第八十六批預作補充"></a><a name="第八十六批處置與重播"></a>086 | [循環庫的分流與外流 · blood-partition](physiology/086.md) | 7 | [重播](physiology/086.md#第八十六批處置與重播) |
| <a name="第八十七批預作清單"></a><a name="第八十七批處置與重播"></a>087 | [定時集尿與末拍偏差 · urine-window](physiology/087.md) | 7 | [重播](physiology/087.md#第八十七批處置與重播) |
| <a name="第八十八批預作清單"></a><a name="第八十八批處置與重播"></a>088 | [管路壓降與 Reynolds 數 · airway-reynolds](physiology/088.md) | 7 | [重播](physiology/088.md#第八十八批處置與重播) |
| <a name="第八十九批預作清單"></a><a name="第八十九批處置與重播"></a>089 | [凝血反應與抑制 · inhibition-extents](physiology/089.md) | 7 | [重播](physiology/089.md#第八十九批處置與重播) |
| <a name="第九十批預作清單"></a><a name="第九十批處置與重播"></a>090 | [QT、JT 與機械對時 · beat-jt](physiology/090.md) | 9 | [重播](physiology/090.md#第九十批處置與重播) |
| <a name="第九十一批預作清單"></a><a name="第九十一批處置與重播"></a>091 | [三個血量庫的環流 · loop](physiology/091.md) | 8 | [重播](physiology/091.md#第九十一批處置與重播) |
| <a name="第九十二批預作清單"></a><a name="第九十二批處置與重播"></a>092 | [有限水力網路 · relaxation](physiology/092.md) | 8 | [重播](physiology/092.md#第九十二批處置與重播) |
| <a name="第九十三批預作清單"></a><a name="第九十三批處置與重播"></a>093 | [Donnan 平衡與固定負電荷](physiology/093.md) | 7 | [重播](physiology/093.md#第九十三批處置與重播) |
| <a name="第九十四批預作清單"></a><a name="第九十四批處置與重播"></a>094 | [體重與消失速率的異速縮放 · allometry](physiology/094.md) | 7 | [重播](physiology/094.md#第九十四批處置與重播) |
| <a name="第九十五批預作清單"></a><a name="第九十五批處置與重播"></a>095 | [油氣分配與不動端點 · oil](physiology/095.md) | 7 | [重播](physiology/095.md#第九十五批處置與重播) |
| <a name="第九十六批預作清單"></a><a name="第九十六批處置與重播"></a>096 | [蛋白競爭與可逆結合 · protein](physiology/096.md) | 7 | [重播](physiology/096.md#第九十六批處置與重播) |
| <a name="第九十七批預作清單"></a><a name="第九十七批處置與重播"></a>097 | [神經肌肉接合處的乙醯膽鹼 · cleft](physiology/097.md) | 8 | [重播](physiology/097.md#第九十七批處置與重播) |
| <a name="第九十八批預作清單"></a><a name="第九十八批處置與重播"></a>098 | [磷酸鹽三階解離 · phosphate](physiology/098.md) | 7 | [重播](physiology/098.md#第九十八批處置與重播) |
| <a name="第九十九批預作清單"></a><a name="第九十九批處置與重播"></a>099 | [Adair 五態 · adair](physiology/099.md) | 10 | [重播](physiology/099.md#第九十九批處置與重播) |
| <a name="第一百批預作清單"></a><a name="第一百批處置與重播"></a>100 | [端胺反應與 carbamate · carbamate](physiology/100.md) | 11 | [重播](physiology/100.md#第一百批處置與重播) |
| <a name="第一百零一批預作清單"></a><a name="第一百零一批處置與重播"></a>101 | [中間體水解 · hydrolysis](physiology/101.md) | 10 | [重播](physiology/101.md#第一百零一批處置與重播) |
| <a name="第一百零二批預作清單"></a><a name="第一百零二批處置與重播"></a>102 | [GABA 聯合位點 · gaba-states](physiology/102.md) | 12 | [重播](physiology/102.md#第一百零二批處置與重播) |
| <a name="第一百零三批預作清單"></a><a name="第一百零三批處置與重播"></a>103 | [局部鈉通道 · sodium-cycle](physiology/103.md) | 9 | [重播](physiology/103.md#第一百零三批處置與重播) |
| <a name="第一百零四批預作清單"></a><a name="第一百零四批處置與重播"></a>104 | [NMDA 四態 · nmda-cycle](physiology/104.md) | 11 | [重播](physiology/104.md#第一百零四批處置與重播) |
| <a name="第一百零五批預作清單"></a><a name="第一百零五批處置與重播"></a>105 | [體外多路血漿交換 · plasma-window](physiology/105.md) | 9 | [重播](physiology/105.md#第一百零五批處置與重播) |
| <a name="第一百零六批預作清單"></a><a name="第一百零六批處置與重播"></a>106 | [游離濃度與持定位點 · held-sites](physiology/106.md) | 8 | [重播](physiology/106.md#第一百零六批處置與重播) |
| <a name="第一百零七批預作清單"></a><a name="第一百零七批處置與重播"></a>107 | [μ 受體三態 · mor-cycle](physiology/107.md) | 10 | [重播](physiology/107.md#第一百零七批處置與重播) |
| <a name="第一百零八批預作清單"></a><a name="第一百零八批處置與重播"></a>108 | [肌肉 ATP 週轉與鎂 · muscle-turnover](physiology/108.md) | 12 | [重播](physiology/108.md#第一百零八批處置與重播) |
| <a name="第一百零九批預作清單"></a><a name="第一百零九批處置與重播"></a>109 | [兩相藥物交換 · phase-window](physiology/109.md) | 11 | [重播](physiology/109.md#第一百零九批處置與重播) |
| <a name="第一百一十批預作清單"></a><a name="第一百一十批處置與重播"></a>110 | [乙醯膽鹼酯酶的半步轉移 · esterase-cycle](physiology/110.md) | 14 | [重播](physiology/110.md#第一百一十批處置與重播) |
| <a name="第一百一十一批預作清單"></a><a name="第一百一十一批處置與重播"></a>111 | [球面壓力與開放條件 · interface-pressure](physiology/111.md) | 12 | [重播](physiology/111.md#第一百一十一批處置與重播) |
| <a name="第一百一十二批預作清單"></a><a name="第一百一十二批處置與重播"></a>112 | [分區蒸發的水鹽供體 · regional-evaporation](physiology/112.md) | 13 | [重播](physiology/112.md#第一百一十二批處置與重播) |
| <a name="第一百一十三批預作清單"></a><a name="第一百一十三批處置與重播"></a>113 | [分段顯汗峰值 · sweat-peak](physiology/113.md) | 12 | [重播](physiology/113.md#第一百一十三批處置與重播) |
| <a name="第一百一十四批預作清單"></a><a name="第一百一十四批處置與重播"></a>114 | [器官與閉腔共享灌流 · cavity-perfusion](physiology/114.md) | 11 | [重播](physiology/114.md#第一百一十四批處置與重播) |
| <a name="第一百一十五批預作清單"></a><a name="第一百一十五批處置與重播"></a>115 | [濕氣體有效容積與參照分壓 · carrier-pressure](physiology/115.md) | 12 | [重播](physiology/115.md#第一百一十五批處置與重播) |
| <a name="第一百一十六批預作清單"></a><a name="第一百一十六批處置與重播"></a>116 | [逐型血紅素阻斷 · variant-blockade](physiology/116.md) | 7 | [重播](physiology/116.md#第一百一十六批處置與重播) |
| <a name="第一百一十七批預作清單"></a><a name="第一百一十七批處置與重播"></a>117 | [門脈乳酸首渡 · portal-lactate](physiology/117.md) | 10 | [重播](physiology/117.md#第一百一十七批處置與重播) |
| <a name="第一百一十八批預作清單"></a><a name="第一百一十八批處置與重播"></a>118 | [液態汗顯焓與熱容量 · runoff-enthalpy](physiology/118.md) | 12 | [重播](physiology/118.md#第一百一十八批處置與重播) |
| <a name="第-119-批的電位與向量"></a><a name="第-119-批的反推與判讀"></a><a name="第-119-批的來源與重播"></a>119 | [十二導程心電圖的正反向推導與貼片交換 · ECG lead placement](physiology/119.md) | 0 | [判讀](physiology/119.md#第-119-批的反推與判讀) · [重播](physiology/119.md#第-119-批的來源與重播) |
| <a name="第-120-批的連續流量與逐搏配對"></a><a name="第-120-批的偏差與判讀"></a><a name="第-120-批的來源與重播"></a>120 | [不等心搏間隔的心輸出與灌流 · AF cardiac output](physiology/120.md) | 0 | [判讀](physiology/120.md#第-120-批的偏差與判讀) · [重播](physiology/120.md#第-120-批的來源與重播) |
| <a name="第-121-批的訊號邊界"></a><a name="第-121-批的逐點與整段判讀"></a><a name="第-121-批的查重與重播"></a>121 | [心電圖九個測量接點的重接與歧義 · ECG wiring](physiology/121.md) | 0 | [判讀](physiology/121.md#第-121-批的逐點與整段判讀) · [重播](physiology/121.md#第-121-批的查重與重播) |
| <a name="第-122-批的插值前提"></a><a name="第-122-批的單一讀值與區間"></a><a name="第-122-批的同端點反例"></a><a name="第-122-批的查重與驗收"></a>122 | [心電圖貼片校準路徑的誤差與辨識界限 · ECG path](physiology/122.md) | 0 | 見原文 |
| <a name="第-123-批的問題"></a><a name="第-123-批的五種候選位置"></a><a name="第-123-批的查重與驗收"></a>123 | [校驗點兩側的單調區間判準 · ECG path order](physiology/123.md) | 0 | 見原文 |
| <a name="第-124-批的問題"></a><a name="第-124-批的條件定理"></a><a name="第-124-批的辨識邊界"></a><a name="第-124-批的查重範圍"></a>124 | [心電偶極的電導與幾何尺度歧義 · ECG torso scaling](physiology/124.md) | 0 | 見原文 |
| <a name="第-125-批的問題"></a><a name="第-125-批的精確最大值"></a><a name="第-125-批的未知列與缺測"></a><a name="第-125-批的查重與驗收"></a>125 | [下一筆數值量測最壞會留下幾種機制 · interval overlap](physiology/125.md) | 0 | 見原文 |
| <a name="第-126-批的問題"></a><a name="第-126-批的開瓣條件與唯一性"></a><a name="第-126-批的逆問題"></a><a name="第-126-批的收支界"></a><a name="第-126-批的查重與驗收"></a>126 | [單搏射血、前負荷歧義與閉環收支 · Closed-loop ejection](physiology/126.md) | 0 | 見原文 |
| <a name="第-127-批的問題"></a><a name="第-127-批的可行集合"></a><a name="第-127-批的查重與驗收"></a>127 | [固定流量後的瓣口面積歧義 · Hydraulic area](physiology/127.md) | 0 | 見原文 |
| <a name="第-128-批的問題"></a><a name="第-128-批的條件定理"></a><a name="第-128-批的實給邊界"></a><a name="第-128-批的查重與驗收"></a>128 | [逐袋實給量與兩種載體混合 · Delivered phase mixture](physiology/128.md) | 0 | 見原文 |
| <a name="第-129-批的問題"></a><a name="第-129-批的同步誤差界"></a><a name="第-129-批的近似逆與停止條件"></a><a name="第-129-批的查重與驗收"></a>129 | [以同步訊號預測留出的導程 · Held-out lead](physiology/129.md) | 0 | 見原文 |
| <a name="第-130-批的問題"></a><a name="第-130-批的壓差與量測"></a><a name="第-130-批的雙窗辨識"></a>130 | [肺循環短窗與阻力辨識 · Pulmonary window](physiology/130.md) | 0 | 見原文 |
| <a name="第-131-批的排除條件"></a><a name="第-131-批的直接重用"></a>131 | [兩個預測能否同時解釋同一讀值 · Closed intervals](physiology/131.md) | 2 | 見原文 |
| <a name="第-132-批的計數單位"></a><a name="第-132-批的剩餘額度"></a><a name="第-132-批的查重範圍"></a><a name="第-132-批的匿名例"></a>132 | [一個來源失真時，哪些量測仍能排除兩列同時相容？ · Source faults](physiology/132.md) | 3 | 見原文 |
| <a name="第-133-批的判讀"></a><a name="第-133-批的兩步反例"></a><a name="第-133-批的查重與範圍"></a><a name="第-133-批的重播"></a>133 | [熱稀釋算出的是哪一種平均流率？](physiology/133.md) | 3 | [判讀](physiology/133.md#第-133-批的判讀) · [重播](physiology/133.md#第-133-批的重播) |
| <a name="第-134-批的判讀"></a><a name="第-134-批的查重與重播"></a>134 | [方向閾值、讀出延遲與查問精度](physiology/134.md) | 0 | [判讀](physiology/134.md#第-134-批的判讀) · [重播](physiology/134.md#第-134-批的查重與重播) |
| <a name="第-135-批的判讀"></a><a name="第-135-批的誤差盒"></a><a name="第-135-批的查重與驗證"></a>135 | [單一衰減的誤差界與串聯順序](physiology/135.md) | 0 | [判讀](physiology/135.md#第-135-批的判讀) |
| <a name="第-136-批的壓力判讀"></a><a name="第-136-批的有限交換"></a><a name="第-136-批的查重與驗證"></a>136 | [同壓不同肺與有限氣體交換](physiology/136.md) | 0 | [判讀](physiology/136.md#第-136-批的壓力判讀) |
| <a name="第-137-批的增重判讀"></a><a name="第-137-批的供氧判讀"></a><a name="第-137-批的查重與驗證"></a>137 | [增重、代謝需求與受限的實際耗氧](physiology/137.md) | 0 | [判讀](physiology/137.md#第-137-批的增重判讀) · [判讀](physiology/137.md#第-137-批的供氧判讀) |
| <a name="第-138-批的收集時鐘"></a><a name="第-138-批的可辨性"></a><a name="第-138-批的查重與驗收"></a>138 | [延遲收集的尿量與兩次模擬的可辨性](physiology/138.md) | 6 | 見原文 |
| <a name="第-139-批的脈搏比例"></a><a name="第-139-批的回收目標"></a><a name="第-139-批的定義和核對"></a>139 | [指尖光學比例與腎臟水回收中的多對一關係](physiology/139.md) | 6 | 見原文 |
| <a name="第-140-批的合併偏差判讀"></a><a name="第-140-批的歷史條件"></a><a name="第-140-批的查重與重播"></a>140 | [共享萃取上限、區域缺氧量與回饋時的保守界](physiology/140.md) | 2 | [判讀](physiology/140.md#第-140-批的合併偏差判讀) · [重播](physiology/140.md#第-140-批的查重與重播) |
| <a name="第-141-批的壓力判讀"></a><a name="第-141-批的區域供氧判讀"></a><a name="第-141-批的查重與重播"></a>141 | [血壓報告的共同偏移與供氧候選的超界條件](physiology/141.md) | 6 | [判讀](physiology/141.md#第-141-批的壓力判讀) · [判讀](physiology/141.md#第-141-批的區域供氧判讀) · [重播](physiology/141.md#第-141-批的查重與重播) |
