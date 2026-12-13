# 生理模型預作清單

先釐清物理邊界，再查[既有結果](clinical.md)、[模組清冊](proofs.tsv)、Mathlib 和[外部來源](external-reuse.md)。若命題相同，只補引用和變數映射。待重播的命題先核對陳述，不能當成已驗結果。每批只把具備固定輸入與可觀察量的項目交給下游。清單表示工作順序，逐條驗證狀態以清冊與同版 Lean 報告為準。

| 順序 | 數學問題 | 先查與可沿用項 | 驗收或暫緩條件 |
|---|---|---|---|
| W1 | 固定有效溶質的雙水池鬆弛 | FluidKinetics 的外部通量、FluidElectrolyte 的等張與方向命題、Mathlib 有序域 | [實數子步](../lean/FluidKinetics.lean#L181)已驗，待核對下游步序、有限精度與校準 |
| R1 | 腎小球過濾、重吸收與排出 | 重用有序域不等式，水與溶質共用一個實數式 | [條件收支與反例](../lean/FluidKinetics.lean#L299)已驗。仍需提供各自的濾過量與重吸收比例 |
| T1 | 有限窗熱稀釋 | 沿用感測端點修正與除法單調性 | [截窗相對偏差上界](../lean/FluidKinetics.lean#L342)已驗。仍需取得正面積下界、尾積分上界及漂移模型 |
| O1 | 供氧與需求差額的累積 | 分開實體氧庫與供需欠量，重用 min 上界 | [條件抵銷與清零判準](../lean/FluidKinetics.lean#L390)已驗。償還機制與受損閾值仍需實證 |
| V1 | 自主呼吸型態 | 重用分鐘通氣量與死腔扣除 | [指令與限頻](../lean/Ventilation.lean#L200)已驗，仍缺肌力及實際送氣對照 |
| S1 | 化學性心率儲備 | 重用 Hill 曲線與正儲備上界 | [增量範圍及飽和極限](../lean/Nociception.lean#L177)已驗，刺激、交感增益與節律另驗 |
| N1 | 接合處不可用比例 | 重用有界鬆弛及衰減量 | [隱式步進與快慢比例](../lean/Nociception.lean#L232)已驗，動力學與阻斷表型仍需實證 |
| L1 | 肺區單步開放比例 | 沿用歸一化鬆弛界 | [隱式原式與不越界](../lean/Nociception.lean#L301)已驗，機械目標與時間常數另驗 |
| L2 | 肺區有效通暢度 | 沿用衰減量界 | [殘餘通路與端點](../lean/Nociception.lean#L352)已驗，實際灌流與氧合另驗 |
| D1 | 吸氣流量兩階分帳 | 連用兩次 R1 的單步比例式 | [未供與逸散](../lean/FluidKinetics.lean#L439)已驗，限壓、送達及呼出另驗 |
| W2 | 多區血漿濾出額度 | 有限和、逐區份額上限 | [總預算與分區收支](../lean/FluidKinetics.lean#L475)已驗，份額、可用量及管路延遲另驗 |
| S2 | 全身阻力比例降幅 | 完整重用 R1，無新增定理 | [比例界及兩端點](../lean/FluidKinetics.lean#L299)已驗，實際正阻力範圍與機制另驗 |
| C1 | 腦區血管外水量增減 | 沿用 W1 正體積及移水守恆 | [有號增量及移水不變性](../lean/FluidKinetics.lean#L532)已驗，未推斷顱內壓 |
| R2 | 濾糖的飽和回收 | 重用 O1 封頂抵銷 | [排糖條件與供體收支](../lean/FluidKinetics.lean#L571)已驗，另核對尿液載體與回收容量 |
| G1 | 乳酸轉回葡萄糖 | 重用 W2 份額與 R1 剩餘量 | [分配界及碳當量](../lean/FluidKinetics.lean#L618)已驗，另驗代謝路徑與能量成本 |
| H1 | 肝臟雙路入流 | 體積加權與比例歧義 | [混合與異比例同濃度反例](../lean/FluidKinetics.lean#L663)已驗，另核對採血位置、體積與時鐘 |
| H2 | 內源胰島素首渡 | 完整重用 R1，無新增定理 | [比例界及兩端點](../lean/FluidKinetics.lean#L299)已驗，注入量和全身淨值另行入帳 |
| V2 | 腔靜脈區應力容積 | 重用 L1 的比例步進及 R1 的互補份額 | [區間與端點](../lean/Nociception.lean#L301)已驗，未驗靜水壓目標及實際回流 |
| V3 | 室隔耦合位移 | 正順應性、雙邊限幅 | [壓差方向與參考容積收支](../lean/CardiacOutput.lean#L164)已驗，未驗心室力學 |
| V4 | 低剪切黏度倍率 | 有序域比例界及最小值連續性 | [倍率上界、方向與交界](../lean/CardiacOutput.lean#L219)已驗，需另驗流變參數 |
| E1 | 半開窗內心室事件頻率 | 沿用 V1 的比值式，加上有限和與整數上界 | [計數與頻率上界](../lean/Ventilation.lean#L251)已驗，間距下界與事件記錄完整性另驗 |
| M1 | 非 COHb 中的 MetHb 比例 | 完整重用 N1 隱式步進 | [單步區間界](../lean/Nociception.lean#L244)已驗，母量、轉移與結合競爭另驗 |
| P1 | 保存後紅血球內容保留比例 | 取 N1 初值一、進入率零 | [保留比例與非增性](../lean/Nociception.lean#L277)已驗，血袋實測及輸注反應另驗 |
| D2 | 輸血後 2,3-DPG 含量 | 共用兩項分母的混合式 | [兩來源界與零輸入](../lean/FluidKinetics.lean#L740)已驗，另驗再合成與實際親和力 |
| P2 | 血漿磷酸鹽收支 | 重用 D2 匯出及儲槽流出上界 | [存量與流出量收支](../lean/FluidKinetics.lean#L761)已驗，另驗有效清除與組織交換 |
| L3 | Lidocaine 游離分率 | 特化混合式的分子與基準 | [分率、位點單調性與端點](../lean/FluidKinetics.lean#L777)已驗，另驗位點競爭與解離常數 |
| A2 | 標準乾量與濕氣體積 | 正分母消去與有限和 | [往返換算及分壓總和](../lean/FluidKinetics.lean#L822)已驗，水汽來源與凝結另驗 |
| C2 | 微血管有限接觸水合 | 套用 D2 的兩來源混合界 | [隱式步進及固定目標殘差](../lean/FluidKinetics.lean#L880)已驗，兩相聯立求解與催化參數另驗 |
| R3 | 尿中碳酸氫鹽 | 完整重用 R1 比例式 | [排出界及端點](../lean/FluidKinetics.lean#L299)已驗，配對鈉、碳換算及尿液載體另驗 |
| G2 | 分區氣體收付 | 重用 W1 正體積及單區收支 | [雙向供體界與分區守恆](../lean/FluidKinetics.lean#L936)已驗，須另驗過床量和乾氣基準 |
| P3 | 區域藥物交換 | 與 G2 共用實數式 | [分區守恆與斷流](../lean/FluidKinetics.lean#L936)已驗，須另驗接觸係數及不重疊血流 |
| M2 | 凍結負荷的單步轉化 | 重用儲槽上界與 W2 份額總額 | [母藥移除界與產物收支](../lean/FluidKinetics.lean#L1019)已驗，須另驗步長、游離率與產物歸屬 |
| K1 | 皮下釋出與後續分配 | 完整重用 M2 移除上界與份額分配 | [單步釋出界及去向](../lean/FluidKinetics.lean#L1029)已驗，局部參數與可用率另驗 |
| N2 | 多個局部庫共用血漿 | 沿用 D2 的實數式 | [聯立收支及非負性](../lean/FluidKinetics.lean#L1069)已驗，解剖對應及時間反應另驗 |
| L4 | 雙相可逆交換 | 以 M2 兩次有界移除之差表示 | [供體界與正體積縮放](../lean/FluidKinetics.lean#L1117)已驗，零體積與實際輸入量另驗 |
| R4 | 受體儲備與反應 | 沿用 D2 的兩來源混合界 | [反應範圍與單配體半最大位置](../lean/FluidKinetics.lean#L1203)已驗，競爭和參數另驗 |
| N3 | 轉運體可用率 | 完整重用 L3 的比例定理 | [嚴格正值與遞減性](../lean/FluidKinetics.lean#L789)已驗，暴露與轉運量另驗 |
| S3 | 囊泡兩路流出 | 沿用 P2 的留存與合計外流界 | [分路上界與總收支](../lean/FluidKinetics.lean#L1185)已驗，合成、回收及時序另驗 |
| V5 | 飽和蒸氣分流 | 沿用 Mathlib 負分母不等式與比例反解 | [分流界、端點與可行唯一性](../lean/FluidKinetics.lean#L1300)已驗，沖洗與液量限制另驗 |
| A3 | 超過閾值的排氣量 | 直接重用 M2 的移除界及份額分配 | [排氣界與分種收支](../lean/FluidKinetics.lean#L1029)已驗，閥動態與標定另驗 |
| F3 | 額外水膜排水 | 直接重用 P2 的留存與外流界 | [留存、排水及總量](../lean/FluidKinetics.lean#L729)已驗，產水反應及乾燥另驗 |
| G3 | GABA 兩態歸一化 | 直接重用 L3 的比例定理 | [開態比例界及遞減性](../lean/FluidKinetics.lean#L789)已驗，配分權重及電流另驗 |
| C3 | 冠脈效應室 | 直接重用 C2 的隱式更新 | [單步濃度界及殘差](../lean/FluidKinetics.lean#L892)已驗，組織分配與藥效另驗 |
| H3 | 功能性血紅素混合飽和度 | 引用 Mathlib 閉區間及開正半軸的凸性 | [含端點的界與保序](../lean/FluidKinetics.lean#L1359)已驗，曲線形狀及數值反解另驗 |
| I1 | 吸光度兩點校正 | 引用 Mathlib 正跨度除法與反解等價式 | [內插範圍、端點與唯一性](../lean/FluidKinetics.lean#L1403)已驗，交叉干擾與實機校正另驗 |
| H4 | 熱濕交換器釋水 | 直接重用 M2、K1 的移除與分配界 | [需求截斷前的可釋量](../lean/FluidKinetics.lean#L1029)已驗，熱量和壓降另驗 |
| T2 | 線性基線漂移 | 引用 Mathlib 有限和分配律與除法反序 | [有限窗校正與反比界](../lean/FluidKinetics.lean#L1435)已驗，漂移率和窗外尾面積另驗 |
| M3 | 膜材料可逆吸附 | 重用 G2、P3 的有號轉移 | [供體量界](../lean/FluidKinetics.lean#L948)已驗，飽和容量與消除另驗 |
| H5 | 入口混合與浴槽熱交換 | 依序套用兩次 C2 的單步混合 | [各步溫度界](../lean/FluidKinetics.lean#L892)已驗，累積能量帳另驗 |
| X1 | 固定游離鈣下的因子 X 活化 | 重用 M2 的單步移除 | [活化量界](../lean/FluidKinetics.lean#L1029)已驗，鈣消耗及抑制另驗 |
| W3 | 傷口封閉與再開啟 | 重用 N1 的隱式兩態更新 | [比例範圍與零步長](../lean/Nociception.lean#L244)已驗，纖維蛋白量與失血另驗 |
| C4 | 枸櫞酸與鈣鎂電荷 | 引用 C5 與 Mathlib 分配律 | [配對不變性及中性移出](../lean/FluidKinetics.lean#L1537)已驗，全液電中性另驗 |
| C5 | 枸櫞酸鈣配對 | 映射 R2 的有界差量 | [未配對界及兩路轉移](../lean/FluidKinetics.lean#L1488)已驗，配對來源另驗 |
| R5 | 枸櫞酸尿排泄 | 兩路分別套用 R1 | [排泄界和重吸收端點](../lean/FluidKinetics.lean#L311)已驗，共用鈉和水量另驗 |
| H6 | 含水阻力與有向壓降 | 套用 Mathlib 平方非負與乘法保序 | [耗散、端點與單調性](../lean/FluidKinetics.lean#L1582)已驗，含水狀態及實測另驗 |
| V6 | 有限閥流量與壓力殘差 | 引用 Mathlib 保序與嚴格單調函數的單射性 | [截頂與至多一根](../lean/FluidKinetics.lean#L1609)已驗，零點存在性及數值誤差另驗 |
| D3 | 接點位移與漏氣 | 沿用 Mathlib 加法群反解 | [位移平衡與唯一性](../lean/FluidKinetics.lean#L1658)已驗，物種和斷線邊界另驗 |
| N4 | 定溫兩相存量 | 套用 I1 的單位內插 | [液量界、兩端與莫耳守恆](../lean/FluidKinetics.lean#L1688)已驗，單氣相及降溫另驗 |
| V7 | 恆流吸氣負荷 | 沿用 D2 的正分母比例界 | [末壓預算、可行界及零阻力](../lean/FluidKinetics.lean#L1728)已驗，實際吸氣波形另驗 |
| S4 | 延遲張力與血管增益 | 引用 Mathlib 左乘保序 | [單次增益界與零增益](../lean/FluidKinetics.lean#L1767)已驗，反射方向與強度另驗 |
| O2 | 分區氧攝取 | 引用 Mathlib 最小值的絕對差恆等式 | [攝取界與剩餘輸送量](../lean/FluidKinetics.lean#L1796)已驗，需求及提取分率另驗 |
| O3 | 合併供需的高估量 | 沿用 C5 差量界及 Mathlib 有限和正值條件 | [偏差公式與嚴格正條件](../lean/FluidKinetics.lean#L1834)已驗，跨時段聚合另驗 |
| G4 | 共同葡萄糖庫限量 | 引用 R2 局部裁量和有限和分配律 | [各床上限與等比例分配](../lean/FluidKinetics.lean#L1881)已驗，實際扣帳與細胞內代謝另驗 |
| M4 | 保留肌肉需求份額 | 沿用 W2 的有限區域分配 | [個別上界與份額合計](../lean/FluidKinetics.lean#L1939)已驗，需求來源另驗 |
| M5 | ATP 淨儲存及回補 | 區分有號存量變化和 O1 的非負欠量 | [舊缺口與氧化回補界](../lean/FluidKinetics.lean#L1982)已驗，生成效率另驗 |
| O4 | 未供恢復請求與新缺額 | 沿用 R2 的裁量與 O1 的抵扣規則 | [新缺額與回補上界](../lean/FluidKinetics.lean#L2015)已驗，實際回補氧當量另驗 |
| O5 | 動靜脈兩庫氣體殘差 | 沿用 Mathlib 最大值與絕對差恆等式 | [最大絕對誤差及相消反例](../lean/BloodGas.lean#L176)已驗，預期回流位置另驗 |
| P4 | 共同血漿分率與抽取量 | 沿用 P2 的供體界及 Mathlib 同因數消去 | [等價抽取量與兩端](../lean/FluidKinetics.lean#L2075)已驗，均勻性另驗 |
| P5 | 混合與抽取順序 | 沿用 D2 濃度界和 P4 抽取量界 | [順序差、零值與正負方向](../lean/FluidKinetics.lean#L2116)已驗，腔內實際混勻另驗 |
| H7 | 體外抽取與回流的淨焓 | 沿用同一端口兩側等量的熱帳條件 | [參考平移與三庫熱收支](../lean/FluidKinetics.lean#L2178)已驗，端點實測另驗 |
| H8 | 核心熱容量變化 | 映射 C2 混合步與 D2 濃度界 | [熱量恆等式、純抽取與混合界](../lean/FluidKinetics.lean#L2219)已驗，物性及混勻另驗 |
| C6 | 雙相水合與氯交換 | 重用 C2 水合、介值定理與判別式恆等式 | [唯一可行根及兩相收支](../lean/FluidKinetics.lean#L2294)已驗，氣體與酸鹼整體聯立另驗 |
| W4 | 紅血球水量的有限接觸 | 沿用 W1 水移量、正性與守恆 | [座標等價、兩相體積與出口方向](../lean/FluidKinetics.lean#L2437)已驗，聯立解及時間常數另驗 |
| C7 | 混勻靜脈庫的分批留存 | 沿用 P4 同庫抽取與 P5 混合時序差 | [先抽後入的兩來源分帳及守恆](../lean/FluidKinetics.lean#L2551)已驗，反應及實際時序另驗 |
| C8 | 全血及標準鹼剩餘 | 沿用正乘數消去及比例界 | [雙重稀釋、參考點和完全氧合修正](../lean/BloodGas.lean#L239)已驗，樣本重建及臨床效度另驗 |
| P6 | 無機磷酸鹽的負電荷增量 | 重用 P2 總量及 D2 加權平均 | [四物種配分、增量方向及氫濃度反序](../lean/FluidKinetics.lean#L2684)已驗，活度及酸鹼求解另驗 |
| R6 | 同一步腎血漿供應與濾過上限 | 沿用 O2 需求與供應取小值及 R1 排出與回收 | [血漿供應界、未滿足量及排出帳](../lean/FluidKinetics.lean#L2799)已驗，灌流與濾過參數另驗 |
| R7 | 尿鉀、鈉與單份氯 | 沿用 R6 灌流界、R1 回收、O2 最小值與 C4 電荷帳 | [分鹽、遠端交換與鈉電荷收支](../lean/FluidKinetics.lean#L2867)已驗，轉運與調節另驗 |
| C9 | 組織鉀氯同向轉運 | 沿用 W1 鬆弛比例與 L4 雙向供體界 | [兩種離子分帳、反向對稱及固定體積的驅力界](../lean/FluidKinetics.lean#L2992)已驗，移水後須重算 |
| R8 | 腎濾過與血漿母藥濃度 | 沿用 P4 抽取、R1 回收與 R6 濾過界 | [母藥收支及總濃度變化方向](../lean/FluidKinetics.lean#L3146)已驗，藥物參數與無水排泄另驗 |
| N5 | 終板電壓與快慢可用率 | 沿用 S1 飽和曲線及 N1 隱式步、恢復與可用率乘積 | [電流平衡與洗出後的慢態](../lean/Nociception.lean#L410)已驗，局部暴露、肌力及臨床外推另驗 |
| C10 | 鈣鎂競爭兩個共用位點池 | 沿用 L3 空位分率、C5 剩餘量與反三角界 | [雙池割線、誤差上界與條件唯一性](../lean/FluidKinetics.lean#L3245)已驗，存在性及數值誤差另驗 |
| R9 | 尿枸櫞酸的鈣鎂配對態 | 沿用 R5 三路回收、C4 配對電荷與 R7 尿鈉帳 | [配對總量及可辨認區間](../lean/FluidKinetics.lean#L3430)已驗，管腔再平衡及專屬鈉量另驗 |
| C11 | 鈣鎂分流與共用位點 | 沿用 C10 位點界、P4 抽取與 W2 分區總帳 | [雙路供體、部分電荷與回流守恆](../lean/FluidKinetics.lean#L3566)已驗，篩分與蛋白電荷另驗 |
| M6 | 異常 heme 位點的非氧結合權重 | 沿用 H3 雙端混合與二階行列式 | [位點分帳、飽和度增量與權重辨認](../lean/FluidKinetics.lean#L3697)已驗，實際權重及臨床效度另驗 |
| M7 | 同池 COHb 與 MetHb 分率換算 | 沿用 M1 隱式步與 M6 位點基準 | [分母換算、兩向轉移與讀值偏差](../lean/Nociception.lean#L535)已驗，跨池輸運及速率另驗 |
| M8 | 固定氧張力的封閉 CO 平衡檢體 | 沿用 C6 可行根唯一性及 M6 位點帳 | [判別式、唯一解、反解與兩相收支](../lean/FluidKinetics.lean#L3840)已驗，親和參數與動態交換另驗 |
| A4 | 肺膜與血側串聯導通量 | 沿用 M2 單側上界，交換兩側再用一次 | [共同縮放、正值倒數、分母限幅偏差](../lean/FluidKinetics.lean#L4016)已驗，灌流分配與交換參數另驗 |
| E.8 | 離線均混管路的實送與供應差額 | 沿用混合槽流出界與封頂收支 | [精確差額、估計入帳及任意有限窗首尾差](../lean/FluidKinetics.lean#L4091)已驗，控制器與目標濃度另驗 |
| E.11 | 單一水性探針的管路固化與流出 | 以超額套用 M2，再以扣除固相後的量套用混合槽界 | [門檻分支、唯一性、排液單調性及反解條件](../lean/FluidKinetics.lean#L4166)已驗，溶解度和實際製劑相容性另驗 |
| E4 | 競爭抑制下單步移除量的對照差 | 沿用 M2 的移除界與產物帳，獨立核對 CYP 的表觀 Km 及 Vmax | [差額、額外負荷單調性與尺度反例](../lean/FluidKinetics.lean#L4292)已驗，跨步效應與人體交互作用另驗 |
| E5 | 分叉轉移中第一中間體的水解 | 重用 S3 三次，區分母物質與中間體的結構單元數 | [單步水解量、兩單元收支及既存量反例](../lean/FluidKinetics.lean#L4387)已驗，溫度與生物參數另驗 |
| R10 | 有限血側供體的腎小管雙向交換 | 以扣除分泌後的供體沿用 L4，另核對未電離比例 | [尿排量界、分泌增量、逆向接觸單調性與反例](../lean/FluidKinetics.lean#L4473)已驗，實際接觸體積另驗 |
| D4 | 合成氣源的線性與二次壓降 | 固定壓頭沿用 V6 的流量上限，存量另用 N4 | [非負唯一根、實送壓降界、保序與端點](../lean/FluidKinetics.lean#L4572)已驗，熱力狀態及離散更新另驗 |
| D5 | 抽象氣體標示條件與混合餘量 | 沿用 V6 截頂界，分開核對來源與蒸氣 | [標示可行最大量、物種映射、混合餘量與零體積](../lean/FluidKinetics.lean#L4658)已驗，實際供應與人體交換另驗 |
| S5 | 兩個指定時點的組間平均動脈壓差 | 沿用 O5 的實數恆等式，兩項輸入均改為 mmHg | [較大絕對差及相消反例](../lean/BloodGas.lean#L176)已驗，全窗與同時點控制組降幅另驗 |
| M9 | 固定條件檢體的單步有限 CO 接觸 | 沿用 W1 比例與 M8 有效平衡，恢復實際兩相總量 | [位點界、實體收支、條件反解與反向反例](../lean/FluidKinetics.lean#L4752)已驗，多氣體與輸運另驗 |
| M10 | 有效 CO 根的誤差和局部氧合響應 | 重用 M8 判別式與 M9 有效量，從有限差求正式導數 | [界、殘差、沿路徑微分及條件氧斜率](../lean/FluidKinetics.lean#L4899)已驗，多變量聯解與收斂另驗 |
| M11 | 輸運後單一血池的 CO 重分配 | 沿用 M10 殘差分解及 M8 可行根，分池換算再加總 | [供體界、方向、體積與克當量收支、配對反例](../lean/FluidKinetics.lean#L5087)已驗，跨池輸運與外部氣體另驗 |
| M12 | 單一血批、旁路與有限氣室 | 正接觸血量沿用 M9 的雙向帳，氧與二氧化碳各用 A4 有效容量 | [兩形態收支、分流、零流與合成反例](../lean/FluidKinetics.lean#L5213)已驗，跨步氣路及聯立求解另驗 |
| M13 | 輸運後以混合出口替換已泵入的血批 | 直接重用 M5 的有號實數式，接回 M12 的有限氣室和接觸支 | [接收池可行性、單次入帳與負庫反例](../lean/FluidKinetics.lean#L5335)已驗，逐物種非負與數值積分另驗 |
| M14 | 四種乾氣的等量進出與暫態氮平衡 | 重用 P4 的比例提取、A2 的非空分壓與 Mathlib 指數界 | [洗出量、收支、氮反推及反例](../lean/FluidKinetics.lean#L5417)已驗，氮的其他轉移與數值穩定性另驗 |
| M15 | 共同氧張力下的三型可溶製備 | 重用 H3 的容量混合與 Mathlib 介值定理，逐型量化飽和與結合量 | [Adair 單調性、總氧界、反解及反例](../lean/FluidKinetics.lean#L5553)已驗，材料參數與數值求根另驗 |
| T3 | 已知純態占有率的雙溫位點校準 | 重用未占位分率、H3 的半權重混合及 Mathlib 指數商 | [純態常數、比值、斜率與退化情形](../lean/FluidKinetics.lean#L5719)已驗，封閉全血及材料數據另驗 |
| R11 | 有限多配體的共同空位（F.1） | N2 直接給出每個配體的隱式步與總量守恆 | [空位解、有限和及固定點等價](../lean/FluidKinetics.lean#L5871)已驗，游離濃度由外部給定 |

## W1 的交付契約

1. 推導。外部交換完成後取細胞內、間質水量 vi、ve（mL）和有效滲透粒子量 ni、ne（mOsm），四者嚴格為正。水交換子步固定兩邊粒子量。由平衡條件 ni / (vi + shift) = ne / (ve - shift) 求目標轉移量，再乘鬆弛比例。固定 NSForge 輸入、模型摘要、輸出與參數次序。
2. 重用及驗證。先比對正方向、假設與單步動態。證明 dt ≥ 0、tau > 0（秒）下 alpha = dt / (tau + dt) 落在 [0,1)。獨立驗證 0 ≤ alpha ≤ 1 下 shift = alpha × (ni × ve − ne × vi) / (ni + ne) 的原式、方向、總水量、正體積及殘差。令 g = ni × ve − ne × vi，更新後 g' = (1 − alpha) × g。alpha = 0 時恆等，alpha = 1 時濃度相等，後者是理想端點。
3. 下游核對。正值進細胞，vi 加一次，ve 減同一量。檢查秒與毫升、步序、觀測值及無效輸入。浮點運算、外部通量、粒子量估計、時間常數校準與臨床結果均需獨立驗證。此步不代表患者全身水分布。

### W1 推導與重播

固定 [NSForge 0.6.0 輸入](https://github.com/u9401066/nsforge-mcp/blob/9c272dc5b34b7e99a3d10751c6d3bca8e2875f72/examples/graph/tissue-water.jsonl)。第 1 行為圖的輸入，各取第 2、3 行交給同版 `nsforge derive`。比對 `input_digest`、`formal.model_sha256` 和 `formal.lean`。保留匯出的 NSForgeExport 區塊，共用檔頭的 Mathlib.Tactic，依節點放進對應命名空間。

| 節點與參數次序 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| TissueWater.Alpha (dt, tau) | `2119166e67d675d702837b82d0861c8c8585b0dfc7998e7f0844548dea385d92` | `f2210599fb44ad813b2ace359dfb0fb97d6061fbac714059ec5ef7d7c1a9825e` |
| TissueWater.Shift (alpha, ne, ni, ve, vi) | `15b8bb1b352c396b4d8293717455d10f58776be6a0a8452abff2013a050b1f5a` | `38dc03734da555bbd91aa7a5f95e18b24469d15122c0a089a2d62bda3a73c8e2` |

### W1 判讀

[W1 查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/7294f06eeb00e9d2f07d095804139ac49a295a52/reviews/FluidKinetics.json)納入兩個清冊和兩個 Mathlib 單檔。FluidElectrolyte 的 waterShift 用外減內，正值向外，其等張及高張陳述未提供兩側更新後的體積。上游 mass_balance_twoComp 是兩室藥物模型候選，未當成水量證明。沿用 Mathlib 的 div_lt_one 和 div_eq_div_iff，在本地核對兩個匯出節點。搜尋結果不能保證涵蓋其他專案。

- `relaxation_fraction` 核對時間節點與零步長。由 `step_admissible` 把輸出傳至水交換節點，再以 `solves_transfer` 核對原式。
- `water_conserved` 與 `positive_volumes` 約束交換後的兩個體積。`transfer_direction` 要求正比例。`zero_fraction` 另涵蓋零比例。
- `residual` 約束交叉差。水量變化時濃度差另有變動的分母，不能把相同縮減倍數套在濃度差。`full_equilibrium` 只對理想全鬆弛成立，有限正時間常數下單步比例小於一。

## 候選問題的條件分析

用 [NSForge 0.6.0](https://github.com/u9401066/nsforge-mcp/tree/9c272dc5b34b7e99a3d10751c6d3bca8e2875f72) 分析合成條件。以下記錄第二批選題時尚缺的條件，後續證明範圍見下方交付契約。

- R1。若排出量等於濾過量減去重吸收量，非負性可直接引用 Mathlib 的 `sub_nonneg`。線性求解器在同一濾過量 1/2 下，找到重吸收 0 與 1/2 兩個見證。只有濾過量不能決定是否有正排出。先等重吸收或排出邊界明確，再考慮多庫命題。
- T1。設 A > 0 為截窗面積，E ≥ 0 為未收集面積。固定相同正分子，截窗反算值相對完整反算值的偏差為 E / A，已經符號等價與零尾端檢查。優先沿用 `MixingReservoir.window_area` 及有序域除法界限。仍需區分端點修正與窗外尾積分，基線漂移另議。
- O1。先缺 1 單位再多供 1 單位，若償還介於零與多供量間，償還 1 或 3/4 都可行。只知道供應量不能推得欠量清零。只累計正缺額的情況沿用非負和式，暫緩建立償還定理。

## 第二批交付契約

第一批的條件分析決定下列邊界。先查重並固定推導輸入，再檢查有條件的結論。各題分開記錄實數結論與尚缺的實證。

- R1。提供非負濾過量 filtered 與重吸收比例 fraction ∈ [0,1]，輸出 excreted = filtered × (1 − fraction)。以 mL 水和 mmol 溶質分別實例化。給定 filtered ≤ available，證明排出有界、原庫扣帳後非負、收支閉合及兩個端點。正濾過量仍可對應不同的排出。不得從腎血流單獨推出濾過率或重吸收率。
- T1。正截窗面積 area 及未收集面積 tail ≥ 0（K·s）。驗收 bias = tail / area 的相對反算式、尾面積上界與面積下界的比值界。沿用 MixingReservoir.window_area 處理窗內端點。不得由單一感測值推定窗外面積或實際心輸出量。
- O1。用 mL 氧記帳。提供原欠量 prior、本步正缺額 deficit、可抵銷量 credit，均非負，且 credit ≤ prior。驗收 remaining = prior + deficit − credit，非負、閉合及一次不能超額償還。選用 credit = min(prior, efficiency × surplus)，surplus ≥ 0，efficiency ∈ [0,1]。不預設生理償還效率，不推斷器官受損。

### 第二批推導與重播

用 [NSForge 0.6.0 的固定版本](https://github.com/u9401066/nsforge-mcp/tree/43707c21864e21fdfaea42d6b915820961bf1721/examples/formal) 分別將下列 JSON 交給 `nsforge derive`。比對輸入、模型摘要和相應命名空間的 `NSForgeExport`。水與溶質的兩段 Lean 匯出完全相同，共用一組定理。單位、庫存和重吸收比例由各自的呼叫端提供。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `renal-water.json` · RenalBalance (filtered, fraction) | `63429ce930e8174a7a95b33cda0823e368eab1d29d7fa036671d0d9644a166cf` | `132b6a13ec0a64554b3f4fb8a4063c4df1cc461d3acc9f35aad1a2b56d25ea20` |
| `renal-solute.json` · RenalBalance (filtered, fraction) | `b695dccaa039f926720deedf9a19f9d5e8d65aa719c79aeeb98f26287bf31c49` | `7b2a127c000972d09af8d68d866ac5ff31548daee03e9cfed247400c28846650` |
| `thermal-bias.json` · ThermalBias (area, tail) | `bef07e8f7707bd261006ae3475150cd60f6ee37f818b20c072b7c52c015cc7c0` | `980c794395c3d2f64fc014fcb9f0e7de72a5da48c4f8e3b8d83d53cb9d256359` |
| `oxygen-balance.json` · OxygenBalance (credit, deficit, prior) | `8f5411f5c305271906f2a729625c0a3d2eabb36ea362ba5d8675689cc71a8cb9` | `891bf3353be858a1c0c9aabaeb4fd4d847f9005e423a7313d6f521869d330a58` |

### 第二批判讀

[查重紀錄](https://github.com/u9401066/nsforge-lean4-bridge/blob/c35eefc9822cb1f374b0d47abb70d4982a800c17/reviews/FluidKinetics.json)比對 29 筆候選。既有的腎清除占比與重吸收比例定義不同，兩室藥物收支及四庫氧量守恆也無法確定單步排出或氧欠量償還。Mathlib 的有序域、最小值與除法界限可直接引用。此搜尋範圍未涵蓋全部外部專案。

- R1。以 `RenalBalance.step` 驗證先移出濾過量再回補等於只扣淨排出量。實作擇一記帳。對正濾過量，重吸收比例 0、1 造成不同排出，見 `filtration_ambiguous`。未涵蓋額外分泌、跨步延遲及膀胱排空。
- T1。先用 `MixingReservoir.window_area` 修正窗內面積，再用 `ThermalBias.corrected_window` 約束相對偏差。固定同一正分子，以完整反算值為參考。尾積分為窗外遺漏的信號面積，應獨立提供上界。感測端點差已計入窗內，不得重複計帳。
- O1。以 `OxygenBalance.capped_credit` 驗收可選的抵銷策略，再以 `step` 核對欠量。由 `repayment_iff`，清零須同時沒有新缺額且折減後盈餘足以償還原有欠量。未估計效率、供需或損傷。相同數值的體積須採相同的氧氣量測條件。

三者均為實數條件式。浮點求值、測量偏差、參數識別與跨步臨床適用性另驗。

## 第三批交付契約

| 題目 | 已有命題與待查差異 | 驗收與限制 |
|---|---|---|
| V1 自主呼吸型態 | Ventilation 已有分鐘通氣及死腔界，先核對正值前提 | 目標 target ≥ 0 mL/min，指令潮氣量 volume > 0 mL，rate = target / volume。證明未限頻時保留目標、限頻時不超過目標及可達判準。分開零驅動、死腔損失與肌力影響 |
| S1 化學性心率儲備 | 先查受體飽和及比例界，區分數學形式與生理證據 | reserve ≥ 0 每分鐘，stimulus ≥ 0 無單位。extra = reserve × stimulus / (1 + stimulus)。核對增量界、零刺激及飽和。只驗收指定刺激後的增量，無交感增益與心律校準 |
| N1 接合處慢性不可用比例 | 先查兩態動力學、鬆弛與隱式步進 | prior ∈ [0,1]，dt ≥ 0 秒，entry、recovery ≥ 0 每秒。由 slow − prior = dt × (entry × (1 − slow) − recovery × slow) 解單步比例。核對原式、比例界、零驅動恢復及與快速未阻斷比例相乘的界。此式不證明特定藥物、劑量或兩期阻斷的生理效度 |

### 第三批推導與重播

以 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/d2e1b2f5297419dcccbd944dc0649066967f3e1d/examples/formal) 對下列各檔執行 `nsforge derive`，比對摘要與 `formal.lean`。命名空間各自保留完整 `NSForgeExport` 區塊，共用所屬模組的匯入。N1 原式右側含待解的下一步 slow，必須先移項求解再驗收。直接把右側當成輸出會留下未解變數。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `breath-rate.json` · BreathRate (target, volume) | `4003a7e1a44efb85713ca32aab1118e03b9addbf29871894f0dbb2f49de20ebb` | `f6041c29485bd9c14bf2ce0d3e482e2d9931fc0e66e52a8a3079028fae3a98af` |
| `chemo-reserve.json` · ChemoReserve (reserve, stimulus) | `793f90afc52f1bea563d0ae17440583a67cfcf24c6b4a26f0b0579d6390df325` | `4481cb8704e152151c0f3f749098e3166b94a4fda40c674558b73a3f5eb753ae` |
| `junction-state.json` · JunctionState (dt, entry, prior, recovery) | `1eafc556d60bc2a982afd75d2f60b0bbc649cf3a8e8ddf6c70a06c6aa25b8ee8` | `9d738cc59803ebf18a1772534631eca1616864b340cd8b1f86ab84ffbdca24b4` |

### 第三批判讀

[通氣查重](https://github.com/u9401066/nsforge-lean4-bridge/blob/45171ca8eeee334e9c8b539cedfed84bbff4de4a/reviews/Ventilation.json)與[反應曲線及鬆弛查重](https://github.com/u9401066/nsforge-lean4-bridge/blob/45171ca8eeee334e9c8b539cedfed84bbff4de4a/reviews/Nociception.json)分別比對 11、25 筆候選。可重用範圍由變數映射決定。相同反應曲線無法證明相同生理機制。

- V1。先算未限頻的 rate，再取 min(rate, cap)。當 cap ≥ 0，達標條件為 target ≤ cap × volume。若目標為零，指令呼吸率為零，不能代入要求正頻率的 VentParams。正頻率且未限頻時，沿用 `dead_space_ratio` 和 `VA_lt_MV`，正死腔使肺泡通氣量嚴格低於指令目標。肌力及壓力造成的損失另計。
- S1。令 Hill 指數與半飽和常數皆為 1，接回 `nri_le_emax`。零刺激或零儲備時增量為零。正儲備時，任意有限非負刺激下增量嚴格低於儲備，刺激趨於正無窮時才趨近儲備。此為輸入極限，沒有時間演化或心律預測。
- N1。令 x = dt × entry，y = dt × recovery。若 x + y > 0，取無單位步長 x + y、時間常數 1 及目標 x / (x + y)，套用 `StressDrive.lag_bounds`。若 x + y = 0，狀態不變。entry 為零時新值為 prior / (1 + y)。以 `StressDrive.attenuated` 的衰減分母 1 約束 fast × (1 − slow)。只在給定非負速率及歸一化比例下成立，未驗證藥物特異性、作用分期或浮點實作。

## 第四批交付契約

| 順序 | 固定問題與單位 | 查重與預作義務 | 不作推論 |
|---|---|---|---|
| L1 | 肺區狀態 x 朝當期目標 y 鬆弛，τ(x′−x)=dt(y−x′)，dt ≥ 0、τ > 0 秒，x 和 y 在 [0,1] | 查 StressDrive.lag_bounds、JunctionState.implicit_step，核對零步與不越過目標 | 目標、時間常數、表面張力與開放壓關係均未校準 |
| L2 | 開放比例 f、剩餘傳導 r、原通暢度 p 都在 [0,1]，有效通暢度 p(r+(1−r)f) | 查既有衰減與插值，驗上下界、完全阻斷及兩端點 | 通暢度不是實測流量，不能推出氧合改善 |
| D1 | 容控正向指令流量 Q ≥ 0 L/s，先扣未供比例，再從可供流量扣逸散比例，各在 [0,1] | 若匯出與 RenalBalance 相同，直接重用 step、endpoints，僅補兩階段分帳。未供量不可記作環境逸散 | 分流在限壓前，未解病人端送達、呼出與氣體組分 |

### 第四批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/fcf6266bc9ad295f3af7af6ae294df12471035c0/examples/formal) 的各檔交給同版 `nsforge derive`，核對 `input_digest`、`formal.model_sha256` 和 `formal.lean` 內的 NSForgeExport 區塊。D1 共用 R1 的匯出定義與單步定理。兩者的來源、單位和模型摘要分開留存。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `lung-recruitment.json` · LungRecruitment (dt, prior, target, tau) | `81c1c1a7280e40a4a8eea097e62a0ee7def7e4544bbdc53671de0553590bb7d5` | `92223a7de3e9aa1528a60675d028f1f573d23b7b79d023c0d2bd0b3aba365fed` |
| `lung-patency.json` · LungPatency (fraction, patency, residual) | `f6eb7b9a050b3af147db312be3e7ab3720ea8996708042300d05a2015398a97c` | `a31dacd3627d5cbeb9c951ce5975f5b389fedb5a5cfdd2f51844f97f739457ee` |
| `supply-split.json` · RenalBalance (available, fraction) | `bcbdea768582a84d55d19c3d1e8d78792ac4e314cb7c7d9a7dabb6122828eb4f` | `cdf6c3bc5e78de5372f11d238234d21c2c30f89372e1830f47d26432702b6a46` |

### 第四批判讀

[鬆弛與通暢度查重](https://github.com/u9401066/nsforge-lean4-bridge/blob/cdf474eb73ecc45d93f3cc837b40729f134ef93f/reviews/Nociception.json)和[分流查重](https://github.com/u9401066/nsforge-lean4-bridge/blob/cdf474eb73ecc45d93f3cc837b40729f134ef93f/reviews/FluidKinetics.json)分別比對 17 和 9 筆候選。等式與單位轉換須分別核對。Lean 模型使用實數，未推論數值電路誤差或組織生理效度。

- L1。原式右側取更新後的 x′。由 `implicit_step`，正步長可沿用 `StressDrive.lag_bounds`，零步時保持前值。由 `no_overshoot`，不論上升或下降，更新值介於 x 和 y 之間。剩餘差額 y − x′ = τ / (dt + τ) × (y − x)。若右側誤用 x，步長大於時間常數時就可能越過目標。
- L2。把 1 − r 按開放比例 f 衰減，利用 `StressDrive.attenuated` 核對附加傳導，再加回 r 並乘 p。由 `bounds` 和 `endpoints`，完全塌陷留下 p × r，完全開放回到 p，上游完全阻斷時為零。
- D1。將 `RenalBalance.step` 中 filtered 的位置改綁當次可分配流量。第一次從 Q 扣未供比例 m，第二次只從已供流量 Q × (1 − m) 扣逸散比例 ℓ。由 `two_stage`，保留量與逸散量加回已供量，再加未供量才回到 Q。由 `outage`，完全斷供和全量逸散的保留量都為零，但前者逸散零，後者逸散 Q。分帳止於限壓之前。

## 第五批交付契約

| 順序 | 推導與重用 | 證明義務與邊界 |
|---|---|---|
| W2 | 在同一時間點取可用血漿 D ≥ 0 mL。第 i 區上限為 D × sᵢ，各 sᵢ 非負且和不超過一。查 FlowAllocation.exact_split、MixingReservoir.capped_step 和 Finset 求和 | 各區只動用其上限時總濾出不超過 D。各區回流另由當地存量供應，總庫與分區的增減相抵。實數守恆不免除浮點殘差檢查 |
| S2 | 基礎血管阻力 R 乘 (1−u)，u 為介於零與一的無因次降幅。若與 RenalBalance 的實數式相同則沿用 step、endpoints | 結果介於零與 R，實際循環只取合法正阻力。靜脈非應力容量與通透性為獨立輸入，不由單一血壓推定 |
| C1 | 腦區佔位增量為目前間質水與細胞水之和減兩者初始總量，單位 mL。查 TissueWater.water_conserved | 結果可正可負。重用區內純移水的守恆，核對只移水不改該增量。腦脊液、血管及外加佔位須分列，不能從恆等式推得顱內壓 |

### 第五批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/b4b840b284225f5de76afaf28d12167409e49747/examples/formal) 的各檔分別交給同版 `nsforge derive`。比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport 區塊。S2 和 R1 的匯出區塊逐字一致，兩者的量綱與實作單位分別在輸入中記錄。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `bed-grant.json` · BedGrant (available, share) | `24b36a4cb0191c7b7f5db3b1c32005fe941928cffed1fa90eb32cb9b774933e2` | `30b7482ea12ac055c0395bfbe607b2246da600db24c9b8dd3c9c8dc79438c6a8` |
| `shock-resistance.json` · RenalBalance (baseline, fraction) | `23427419e931b639530bfa4f3561ceb40d75b7d2def4f0bfc38baed84a94cce8` | `62fd1d795ad7cf6e505e17186ac8f3cda79232a361223310583c8c3c2e3b4a93` |
| `cranial-water.json` · CranialWater (cellular, initial, interstitial) | `08192b09a655bb866057e015b859d06f28de60b8720ea3e2c3b0fd5106c33879` | `c2d5af66d649c76e2bed40bf36b18bddc954bf2a80601b86099183c99a9b2342` |

### 第五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/d3c484b02affd4f98df747b34dd324b87f964b5a/reviews/FluidKinetics.json)比對 19 個候選。Mathlib 部分加法版有限和定理由屬性生成，文字查詢未列出，已直接引用並檢查型別。

- W2。每區使用步初同一可用量 D，且 D 不大於步初血漿量。分區份額非負、總和至多為一，允許留下未分配的額度。`regional_cap` 以總和約束每一份額。`total_budget` 將各區實際濾出相加，總量至多為 D。`bank_balance` 再要求每區回流介於零與該區步初存量之間。濾出及回流各在兩端收付一次，總量守恆且各庫非負。當步回流不得提高濾出上限，單區也不能支用其他區的庫存。
- S2。以基礎阻力 R 同時代入 `RenalBalance.step` 的 available、filtered，比例降幅 u 代入 fraction。結果 R × (1 − u) 落在 [0, R]。`endpoints` 直接給出降幅零與一的兩個端點。若下游用阻力作分母，須另取 R > 0 和 u < 1。未推得靜脈容量或微血管通透性。
- C1。`signed_change` 判別目前兩池水量之和相對基準的正負與零，保留減少量。`transfer_invariant` 結合 W1 的 `positive_volumes` 與 `water_conserved`，確認區內水移動後輸入仍有效且增量不變。不得把同一移水量另加至腦區總量。血漿交換、腦脊液、血管容積及其他佔位須逐項處理。

僅核對上述假設下的精確實數運算。跨步延遲、參數、浮點額度超支及實際壓力反應另驗。

## 第六批交付契約

| 順序 | 預作問題與重用方向 | 前提及驗收 |
|---|---|---|
| R2 | 腎排糖為當步濾糖減回收，單位 mmol。先查 OxygenBalance.capped_credit、repayment_iff 與 MixingReservoir.capped_step | 回收量為濾糖與非負容量的較小值。驗收排出上界、開始排出條件和供體守恆。無尿卻有糖外流的情境必須另行拒絕 |
| G1 | 已扣除的乳酸以指定份額轉回葡萄糖，兩分子對一分子，查 BedGrant.regional_cap 與分率界限 | 按 mmol 核對來源界限與未轉化量，驗碳當量。未驗證能量成本或肝臟轉化率 |
| H1 | 兩路血漿進肝，基準濃度相同，腸道只在門脈加一筆糖。查既有流量加權與有限庫收支 | 門脈體積正、肝動脈體積非負時，驗混合濃度及糖量守恆。斷流時不定義混合濃度。這個混合問題不能識別流量比例 |
| H2 | 內源門脈胰島素量扣除首渡比例，單位 mU。若 Lean 匯出一致，直接重用 RenalBalance.step 與 endpoints | 只對明示為首渡前的分泌量套用。靜脈注入量及已是全身淨值的來源不可再扣首渡 |

### 第六批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/01560a46d8c0f92696eda5c1f25dfe8eea7c4cbb/examples/formal) 的各檔交給同版 `nsforge derive`，核對摘要及 `formal.lean` 的 NSForgeExport 區塊。H2 直接沿用 R1 的實數匯出，來源與單位仍獨立記錄。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `renal-glucose.json` · RenalGlucose (filtered, recovered) | `5673955247d608e21386a5b16f16a4ee06bf14f572b1e257f522e6b4db1f382b` | `04478e68f7fa2cbfd731411b7998e91c8489153ebff972f7564851b6235af9a7` |
| `lactate-recycling.json` · LactateRecycling (fraction, removed) | `2f00eddd6429a8a17fb5e800955cc45369895104639825b31c0fb5613d625fde` | `d1a50d4c7f4fcaf8be11f11b75589ba79fbb64d772a3678cd6b1a2d86454ae38` |
| `hepatic-inlet.json` · HepaticInlet (absorbed, arterial, baseline, portal) | `6a6787aca5bd044ff7e71cbb993f2878bf6cbc7f5ad34fb20b98beec17211f40` | `9927ed0ebac6c09ff7e35493413ba7c66f9cc034ba6bf5e7afb42d1172fa7409` |
| `insulin-pass.json` · RenalBalance (available, fraction) | `b0a39fd0868c09fc60738ab0935f7159061d37f62525e58b7abb6d21d2e75411` | `e995e54583c9718d999f33a90c697f7a69f2af500d890e330d04c02c08159a54` |

### 第六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/3a4cd673dcda7650539f2817e520a0520d76524e/reviews/FluidKinetics.json)比對 15 個候選。重用範圍限於代數關係。化學計量、物質、採樣位置、體積基準與時鐘仍須在下游分別核對。

- R2。把濾糖量和回收量代入 O1 的 prior 和 credit，新增缺額取零。`donor_balance` 驗證扣除淨排出量一次就能閉合收支。回收取濾糖量和容量的較小值時，`threshold` 以效率一重用 O1，推出當步排糖為正恰好對應濾糖超過容量。兩者都用當步 mmol。無尿液卻出現正排糖時須拒絕這組輸入。
- G1。以 W2 的單一份額約束來分配已扣除的乳酸。兩個三碳分子對應一個六碳分子。`allocation` 顯示葡萄糖產量最多為移除乳酸量的一半。`carbon_balance` 沿用 R1 算出未轉回部分，驗收 6 × 葡萄糖 + 3 × 未轉回乳酸當量 = 3 × 已移除乳酸。移除量不得再扣第二次。未指定其餘碳去向。
- H1。`mixing` 假設同一步內兩路基準血漿糖濃度相同（mmol/L）。門脈另收一次吸收量（mmol），入口濃度在基準與門脈濃度之間。門脈體積必須為正。`split_ambiguity` 固定正總體積、基準及吸收量，肝動脈取總量的四分之一或二分之一都會給出同一混合濃度。只觀測入口濃度無法反推出分流比例。
- H2。以首渡前內源胰島素量（mU）同時代入 `RenalBalance.step` 的 available 和 filtered，首渡移除比例代入 fraction。剩餘量介於零與原量間，比例零保留全部，比例一則剩零，直接引用 `endpoints`。靜脈注入與全身淨值須繞過此扣除。

以上各式均為實數單步結果。未校準回收容量、糖質新生效率、吸收與首渡參數，也未驗證實際浮點累積誤差。

## 第七批交付契約

| 順序 | 預作問題與重用方向 | 假設與驗收 |
|---|---|---|
| V2 | 下腔區的應力容積比例隨時間趨近平衡目標。若匯出相同，直接使用 LungRecruitment.implicit_step 和 no_overshoot | 比例在零與一之間，時間常數正，零步不變。用當步可用應力容積乘互補分率，重用 RenalBalance.step、endpoints。總量為零時無法反推份額 |
| V3 | 右減左充盈壓差乘增益及兩個舒張順應性的串聯等效量，得到有號的室隔位移量。查既有有號轉移與容量界限 | 兩順應性正，增益介於零與一。位移以可用的左右平衡容積截斷，右加左減後保持非負且和不變。沒有血液跨越室隔 |
| V4 | 在零至交界剪切率內，黏度倍率為 1 加增益乘血比容乘未達交界值的相對差距。查分率上界與端點 | 交界值正，增益非負，血比容在零與一之間。驗倍率界限、交界連續及剪切增加時不增。沒有驗證低剪切定律或紅血球聚集參數 |

### 第七批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/495691e2350fd79a55b4f07f14451c749ef75688/examples/formal) 的各檔交給同版 `nsforge derive`，比對輸入摘要、模型摘要及 `formal.lean` 的 NSForgeExport 區塊。V2 比例更新的模型摘要與 L1 也相同。各自的輸入摘要和物理定義可辨別兩種用途。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `caval-share.json` · LungRecruitment (dt, prior, target, tau) | `0834c1dd291f64399af5c6ab5cf49667a474722494f62d86eb9ed414fe020142` | `92223a7de3e9aa1528a60675d028f1f573d23b7b79d023c0d2bd0b3aba365fed` |
| `caval-volume.json` · RenalBalance (available, fraction) | `a407e70f61f224cca30bf597acda8beb554661c34bc642f1c8d5b394a23d56a5` | `0bd62900f563d23c6a5435b9b6714e18a88082eb0f99e5a1f3f73a5a4858cac8` |
| `septal-shift.json` · SeptalShift (gain, gradient, left, right) | `93ac134bba54dd37e4c72ff07c6c6ecea0393146ec56130270d39e6432c7cb53` | `654d866660e89d6279d6d0e42ee8e8e2fdb891308052f0ca35e7fa27b8d09a03` |
| `low-shear.json` · LowShear (gain, hematocrit, shear, threshold) | `48f293bf153d8bf77d84e774691eeeeafaa69c4836990397c376024020ea1949` | `35a94480ebbe7b87fd9f430358ab0bc3c4d0a877f7bc74d7617a15e722ee441b` |

### 第七批判讀

[查重審查](../reviews/CardiacOutput.json)比對 15 筆候選。V2 直接使用既有定理。V3、V4 新增的命題僅涵蓋給定的實數式。

- V2。用 `LungRecruitment.implicit_step` 及 `no_overshoot` 更新下腔區份額 f。以同一步應力總容積 V（mL）代入 `RenalBalance.step` 的 available 和 filtered。下腔區為 f × V，上腔區為 (1 − f) × V。`endpoints` 涵蓋 f 取 0 或 1。當 V = 0，任何份額都對應兩區零容積，不能由容積反推 f。
- V3。gradient 取右減左充盈壓差（mmHg），左右順應性均正（mL/mmHg）。由 `equilibrium` 及 `direction`，零增益或零壓差得到零位移，正增益時原始位移與壓差同號。`bounded_pair` 取右、左參考容積 rv、lv（mL），先以 min(lv, max(−rv, raw)) 限幅一次，再右加左減同一值。兩者非負且和不變。此步只調整平衡參考容積，沒有轉移血液。
- V4。剪切率 s 與正交界值 t 都用每秒，血比容 H 以 [0,1] 比例輸入。`multiplier` 與 `antitone` 保證在 0 ≤ s ≤ t 時倍率介於 1 與 1 + gain × H 間，剪切增加時倍率不增。`transition` 以 min(s,t) 取值，在 t 連續且自 t 起等於 1，沒有證明交界處可微。

以上不涉及循環求解器、離散閥門事件、紅血球聚集校準或個人病程。

## 第八批預作清單

先比對匯出區塊，再依命題分工。三份推導的實數定義都已存在。各以來源、輸入摘要及單位區分。分率共用代數，血品保存特例另需固定初值與單向條件。

| 編號 | 問題與前提 | 重用與待辦 | 未涵蓋 |
|---|---|---|---|
| E1 ventricular-frequency | 正長度的已完成秒窗內計數非負，求心室活化頻率 | 重用 BreathRate.command。另查等距下界對半開窗內事件計數的限制，僅補既有界無法涵蓋之處 | 不應期和鈉通道參數、同時事件優先順序、實際射血 |
| M1 met-redox | 只計非 COHb 中的 MetHb 分率，非負進出速率與秒數，母量為零時跳過 | 重用 JunctionState.implicit_step，不重證兩態反應 | 氧化劑消耗、結合競爭及各庫轉移 |
| P1 storage-retention | 初值一、進入速率零，依保存秒數及損失率求剩餘比例 | 重用 JunctionState.implicit_step 與 recovery_only，分別代入可流失鉀及 2,3-DPG | 血袋實測、供者差異與輸注後親和力 |

查重時排除只含整數時鐘推進的 BreathTiming.phase_next 及指定呼吸死腔的 BreathRate.dead_space。兩者皆無法推得心室事件的時間間距。

### 第八批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/d7e790451c7be06b2856e54dd5f4f7c8a432076c/examples/formal) 的各檔交給同版 `nsforge derive`，核對輸入、模型摘要與 `formal.lean` 的 NSForgeExport 區塊。三段匯出皆與既有定義逐字相符。M1 和 P1 與 N1 的模型摘要相同，須以輸入摘要與下方代入條件辨識用途。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `ventricular-frequency.json` · BreathRate (count, window) | `81fef9f99852bd484e5f98d8c69cf7270492fb2c9d582bea1def3f4658db8bb1` | `c8ed1b9a8878054f174ba60a1efe42844f36211a79d87bdea9876637f4e16410` |
| `met-redox.json` · JunctionState (dt, entry, prior, recovery) | `28927101b935c28cb045985dbdd3bedc783f060e09543425fbc367ab8a8ba4dc` | `9d738cc59803ebf18a1772534631eca1616864b340cd8b1f86ab84ffbdca24b4` |
| `storage-retention.json` · JunctionState (dt, entry, prior, recovery) | `5e626344c2ad17b7dd5a05d439685592912c7b37233c445282fb8b5f898024ad` | `9d738cc59803ebf18a1772534631eca1616864b340cd8b1f86ab84ffbdca24b4` |

### 第八批判讀

[查重審查](../reviews/Ventilation.json)比對 16 筆候選。三個純量式都不需另立定理。僅加上從事件間隔推得半開窗上限的通用命題。

- E1。固定已完成的秒窗 (t − W, t]，W > 0。將 n 筆成功事件依時間排序，相鄰時間差至少 r > 0 秒。`BreathRate.event_window_bound` 以 `Finset.sum_range_sub` 將相鄰間隔相加。非空時 (n − 1)r 至多為末筆減首筆，嚴格小於 W。由 `Nat.lt_ceil` 可得 n ≤ ⌈W/r⌉，結合 `command` 後每秒頻率在 0 與 ⌈W/r⌉ / W 之間，空窗也成立。當 W/r 不是整數，不能直接用 1/r 當作窗內頻率上界。例若 W = 1 秒，r = 0.4 秒，(0,1] 可容納 0.1、0.5、0.9 秒三次事件。若兩端皆計入，整數比值時上限可多一筆。實作需另核對時鐘、排序、重複事件與記錄完整性。
- M1。母量為非 COHb 血紅素，為零時跳過。氧化率與還原率（每秒）分別代入 entry 和 recovery，prior 取母量中 MetHb 比例。由 `JunctionState.implicit_step`，非負步長保持比例在 [0,1]，零步不變。若母量在庫間改變，必須另記轉入與轉出。
- P1。對每種成分各自取 prior = 1、entry = 0、dt 為保存秒數、recovery 為該成分的非負損失率（每秒）。沿用 `JunctionState.implicit_step` 和 `recovery_only` 得到一次隱式步進保留比例 1 / (1 + dt × recovery)，以此模型計算可流失鉀或 2,3-DPG 的剩餘份額。一次長步與多次短步通常不同。此計算不提供血袋參數或輸注後療效。

## 第九批預作清單

| 編號與輸入 | 來源格的生理意義 | 優先重用與待核對 | 未涵蓋 |
|---|---|---|---|
| D2 recipient-dpg | 受者留下及實際送入的 2,3-DPG 總量非負，留下的 Hb 正，輸入的 Hb 非負 | 以兩個 Hb 質量之和作分母。與 P2 使用同一匯出。核對混合後比例及兩來源的界 | 體內再合成、血球異質性、實測親和力 |
| P2 plasma-phosphate | 已納入輸入的磷酸鹽量非負，終末血漿體積正，損失及清除等效體積非負 | 優先套用 MixingReservoir.output_bounds，補同一匯出的平衡及存量界 | 組織交換、腎調節及個人酸鹼狀態 |
| L3 unbound-lidocaine | 解離常數正，競爭後尚未占用的位點濃度非負 | 核對 ProteinBinding 的假設。以 D2/P2 的分配式特化到解離常數和自由位點，查單調性與零位點端點 | 競爭求解器、解離常數校準及臨床毒性 |

三式皆已通過符號推導與零增量端點。D2 和 P2 的 Lean 區塊相同，單位及物質不同。查重後保留一份共用定義，分開索引臨床意義。限於實數比例與守恆，沒有由此核准病人模型。

### 第九批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/cc098d9d3a1bf805615c44b282242c8d74f68ef2/examples/formal) 的各檔交給同版 `nsforge derive`，核對輸入與模型摘要及 `formal.lean` 的 NSForgeExport 區塊。D2 和 P2 的三個參數依序綁定相容單位的總量、正基準和非負增量。L3 給定兩個濃度，輸出為無單位比例。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `recipient-dpg.json` · MixedLevel (amount, base, extra) | `3a90c62cf26d7930225807860414917176aee933dc72251e15bc311879c94797` | `a6e2b4d85bd5bcd6a22480ce36f43d734fd88f7b2eb111baf7fdafbda08294e0` |
| `plasma-phosphate.json` · MixedLevel (available, final, outflow) | `fd5890e3ca9c6d444ccf79f04f4bf1a1a47d153866e8daa54723013875631594` | `391d5148ccb729014f46e899f81dc147636869ae92e25e3c26faa45b44567cd9` |
| `unbound-lidocaine.json` · UnboundFraction (free, kd) | `5559bda8f7d586004be03b40cecf2c884d5829f4881d2f1f1cd189e3510e2037` | `c14e62eade49880f67e0f165d23cef644c98558a668eea664d6916d6c2e1b66b` |

### 第九批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/b870b652a98126879ad3d1a9188b85106cf036c6/reviews/FluidKinetics.json)比對 15 筆候選。`MixedLevel.balance` 驗證兩個輸入檔共用的實數式。物質、單位、流出順序與混合假設分別核對。

- D2。base 和 extra 分別是受者留存和實際輸入的 Hb 質量（g）。各自的 2,3-DPG 含量（μmol/g Hb）乘對應質量，加總成 amount（μmol）。由 `source_bounds`，混合值介於兩來源含量間。若輸入 Hb 為零，對應輸入量也必須為零，此時保留受者原值。此界不要求兩個含量小於一。沒有以血袋標示量取代實際輸入量。
- P2。available（mmol）已計入當步輸入。final 是正終末血漿體積，outflow 是非負等效流出體積，均用 L。假設兩者共用同一混合濃度（mmol/L）。`stock_bounds` 直接引用 `MixingReservoir.output_bounds`，最終存量與流出量都介於零和可用量之間，合計等於可用量。流出量只扣一次。此結果不提供清除率或酸鹼推論。
- L3。free 是競爭後未占用位點濃度，kd 是正解離常數，兩者同用 μmol/L。`as_level` 以 kd、kd、free 依序代入 `MixedLevel.balance`，得到游離比例 kd / (kd + free) 在 (0,1]，零位點時為 1。`site_dependence` 證明固定 kd 時，未占用位點增加使游離比例嚴格下降。[ProteinBinding](../lean/ProteinBinding.lean) 的 BindingParams 已假設這個分率範圍，其待驗宣告沒有在此引用。仍須獨立求解競爭、核對實際解離常數與藥物濃度，不能據此判斷毒性。

## 第十批預作清單

| 編號與輸入 | 實數條件與查重方向 | 待核對 | 保留限制 |
|---|---|---|---|
| A2 wet-volume | 正的絕對溫度、標準壓、乾氣壓差，乾量非負。核對既有 Dalton 與 STPD 換算 | 乾量往返、正量時各乾氣分壓加水汽回復總壓 | 水汽壓是輸入，沒有假定飽和、凝結或通氣校準 |
| C2 capillary-hydration | 入口與當下平衡目標非負，無因次接觸量為速率乘秒數。查既有隱式鬆弛及混合界 | 解的範圍、零接觸及距目標的縮減 | 目標在血氣迭代內更新，未證兩相完整解收斂或酵素動力學 |
| R3 urinary-bicarbonate | 非負濾過量及單位區間內回收率。與 RenalBalance 同一匯出 | 直接套用 step 與 endpoints，核對伴隨鈉的電荷及單筆碳體積換算 | 未含可滴定酸、尿銨與細胞內緩衝 |

先重播既有匯出及檢查模組，再補不同的命題。正負號、有效時間窗、計量單位及分母條件都需分開核對。

### 第十批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/8cefc43d897a29f7bcfa784f209f54881e8e8b34/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入及模型摘要和 `formal.lean` 的 NSForgeExport 區塊。R3 和 R1 溶質版連模型摘要都相同，物質與伴隨離子須以輸入摘要和使用條件區分。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `wet-volume.json` · WetVolume (dry, pressure, reference, standard, temperature, vapour) | `0a1873c90ef1b18b2ce3e779b32d1f23329851224dbccdaa55305fe2b13ababf` | `f1c9009fd93ee4cede66e030c343eee755ee4850d77cc0fb5845e7b3011ad748` |
| `capillary-hydration.json` · CapillaryHydration (exposure, prior, target) | `c3b237dfbcdcea3f7917dcfa3ed88fbc11caa0118e9a3ab57d2fb19c20d0dd67` | `39eb1b010c01608b9a00051b7d4c572ad8d80a44e35cca8f7643571ab2eadc3b` |
| `urinary-bicarbonate.json` · RenalBalance (filtered, fraction) | `eca9a0b47f04fbda44f727315913cd183831f2dcde84a5c7bf482f8ccb86d4af` | `7b2a127c000972d09af8d68d866ac5ff31548daee03e9cfed247400c28846650` |

### 第十批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/b5bc77fbf5d3e892cbc9c350282df8c5816552cf/reviews/FluidKinetics.json)比對 16 個候選。只採用可追溯的實數恆等式與有限和。水汽壓、接觸量與腎臟回收率均由呼叫端提供。

- A2。總壓、標準壓與水汽壓用同一單位，溫度為 K，體積為 mL。`roundtrip` 先換算成濕氣體積，再乘乾氣壓及標準溫度，除以標準壓與當下溫度的乘積即回到原乾量。零乾量對應零濕體積。只有乾量嚴格為正時才能把濕體積當分母。若各非負乾氣分量之和等於總乾量，`partial_pressures` 驗證各分壓非負，合計後加一次水汽壓即得總壓。未指定飽和水汽壓或凝結機制。
- C2。prior 和 target 均為非負濃度（mmol/L），接觸量 e 為每秒速率乘秒數。以 1 和 e 作權重，`mixed_step` 直接用 `MixedLevel.source_bounds`，更新濃度介於兩者之間，零接觸時不變。`residual` 給出 target − current = (target − prior) / (1 + e)。固定前值及目標，e 趨近正無窮時更新濃度趨近目標。在聯立血氣迭代內重算目標時，這個極限無法保證整體收斂。
- R3。以 `RenalBalance.step` 及 `endpoints` 處理當步濾過量與回收比例。以 mmol 計的淨排出量 x 介於零和濾過量之間。若模型指定成對排出 NaHCO₃，帳上須同時移除 x mmol 的 Na⁺ 及 x mmol 的 HCO₃⁻，兩者電荷增減相抵。碳量只移除 x mmol。若另以標準乾氣體積記碳，依同一標準的每 mmol 體積換算這筆 x，避免重複扣帳。配對離子、換算常數、供體可用量與非零尿液載體屬於下游檢查。可滴定酸、尿銨及細胞緩衝未在此建模。

## 第十一批預作清單

先核對具名定理的假設與匯出內容。NSForge 試推的兩種分區交換有相同的實數表示，只維護一份。保留兩份帶單位的輸入，避免把氣量當成藥量。

| 代號與匯出 | 先查與沿用 | 需要驗證的差異 | 留給電路和資料的問題 |
|---|---|---|---|
| G2 `organ-gas`、P3 `regional-pass` → PerfusedExchange | `TissueWater.water_conserved`、`positive_volumes` 及 FlowLimitedDist 的萃取率 | Δ=c(BK−VT)/(K+cV)。B、T 為通過及組織物質量，K 為正組織等效容量，V 是非負過床量。0≤c≤1。對照 TissueWater 的鬆弛係數 c(K+V)/(K+cV)。允許空庫及逆向回流，驗證 −T≤Δ≤B、分區合計守恆及 V=B=0 時不交換 | G2 使用 mL STPD 與等效血量 mL，c=1。P3 使用 mg 及 L，c=PS/(PS+Q)。需實際分區過床量、獨立分配係數、非重疊血流與首過量測 |
| M2 `saturable-pass` → SaturablePass | `MixingReservoir.output_bounds` 與 EnzymeKinetics 初速 | 可用量 A 非負、負荷 L 正、驅動 D 非負，三者均為 mg。重用排出界得到 M=AD/(L+D)。驗證已知產物與未歸屬部分以母藥當量合計為 M，零驅動無代謝 | L=Km(Kp·V+Q·dt)+fA，D=dt·Vmax·activity·f。凍結分母只近似單步，需獨立游離率、酵素參數、產物比例與步長收斂證據 |

### 第十一批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/b0e8fb0c92a275380cf38a2806dcf5ba1d4387be/examples/formal) 的各檔交給同版 `nsforge derive`。比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport 區塊。G2 與 P3 輸出的實數定義逐字相同，兩個帶單位的模型摘要不同。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `organ-gas.json` · PerfusedExchange (blood, capacity, contact, parcel, tissue) | `ce2cc5a71ff6b1539745370429025f0241b0df16bda3704b5bee408c4db0e43b` | `30c69c7b6853f24a9bc619c746ffeabcc4e75e66a346b6ae2afb948b51d9591c` |
| `regional-pass.json` · PerfusedExchange (blood, capacity, contact, parcel, tissue) | `97487837289e3b605d927ba9c044485905015821a74c1637562e62d30f697412` | `e2be7f48a1348ca3f1b9cc938aa23cc6dffc13742a796a3808f2d2b33f3a68f7` |
| `saturable-pass.json` · SaturablePass (available, drive, load) | `5c1ddb5c8810ebb4b8a1f299ed19aa76e5fbbd6aa0b71d04b5972d2e8e18cdb3` | `b021620452c6e8ffe40ff2397b848e43f350c2da8f64b8afce348721e22aacba` |

### 第十一批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/08be0c352f0083c648a19219816c2439335872a6/reviews/FluidKinetics.json)比對 13 個候選。FlowLimitedDist 的待驗攝取率只考慮單向的非負乘積，沒有涵蓋逆向回流。EnzymeKinetics 的待驗初速沒有給出單步庫存扣除量。以下使用已有通過核對的代數命題。

- G2 與 P3。`donor_bounds` 設 α = c(K + V) / (K + cV)，證明 α 在 [0,1]。代入 W1 時取 ne = V、ni = K、ve = B、vi = T。這個映射只用於比較代數。正載量、正組織量和正過床量下，直接沿用 `TissueWater.positive_volumes` 得到嚴格界。可為零時保留 −T ≤ Δ ≤ B。
- 分區加總。`regional_balance` 以同一個 Δ 從通過的血液扣除並加至組織。各側非負，逐區引用 `TissueWater.water_conserved` 再加總。實際過床血流不得重複分配。`no_flow` 證明 Δ = 0 恰好在 c = 0 或 BK = VT 時成立。V 和 B 同為零即可停止交換。只有 B = 0 且 V > 0 時，若 c 和 T 仍正，物質可由組織回流。
- M2。以 A、L、D 分別代入 `MixingReservoir.output_bounds` 的 available、volume、displacement。`removal_bounds` 得到 0 ≤ M ≤ A，且 M = 0 恰好對應 A 或 D 為零。`products` 用 `BedGrant.total_budget` 核對任意有限個非負產物份額，總和至多為一。已歸屬產物、未歸屬轉化量和剩餘母藥合計為 A，單位統一為 mg 母藥當量。需要另外換算各產物的實際質量。

這些命題沒有驗證過床分配、接觸量模型、分配係數、游離率、酵素活性或臨床參數，也沒有對跨步累積或有限精度給出誤差界。

## 第十二批預作清單

皮下釋出及共用血漿的試推匯出已與既有實數定義逐字相同。先核對單位與事件，再補聯立守恆及可逆交換的缺口。

| 代號與輸入 | 可重用的定理 | 剩餘義務與適用範圍 |
|---|---|---|
| K1 `subcutaneous-release` | `SaturablePass.removal_bounds`、`products` | 可用量 A 為 mg，load=1，drive=PS·dt·fu·n/V 無因次。釋出量 R=A·drive/(1+drive)。依外部可用率 F 分成 F·R 及 (1−F)·R。重用上下界和有限分配，不由此推定 pKa、局部 pH、PS、F 或人體吸收曲線 |
| N2 `shared-plasma` | `MixedLevel.balance` | 兩段局部存量 Dᵢ 與共同血漿 P 以 µmol 計。aᵢ、bᵢ 為非負正逆向接觸量。amount=P+ΣaᵢDᵢ/(1+aᵢ)，base=1，extra=Σbᵢ/(1+aᵢ)。證 P′=amount/(1+extra) 與 Dᵢ′=(Dᵢ+bᵢP′)/(1+aᵢ) 同時非負且總量不變。局部相鄰段間直接交換共用下列式子。感覺阻斷、解剖映射及作用時間另驗 |
| L4 `phase-transfer` | 先比對 `PerfusedExchange`、`TissueWater` | 各相 A、B 以 µmol 計。獨立非負係數 a、b。Δ=(aA−bB)/(1+a+b)，含雙向與零係數。驗證供體界及同量借貸。若 b=d/W、W>0，驗證同乘 W 的等價式以避開極小油量的倒數。無油時走無交換分支，不用定理外推。油量、失血與實送體積由下游另核對 |

### 第十二批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/bc1c713c037fad57114ca3d632d2a4a546c967b3/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport 區塊。K1 和 N2 分別直接使用 M2、D2 的匯出。L4 只增加一份有號轉移匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `subcutaneous-release.json` · SaturablePass (available, drive, load) | `02390c328102aacbd50ece2b466fd703c712e315358630efaa3bbc523da7c958` | `ceee09e2d3134a849b89bfb7392c4c17ec4a1e3a34ee0f2d9dcf3c5bc6d5ac0c` |
| `shared-plasma.json` · MixedLevel (amount, base, extra) | `748f44e7a8a7ce852e800c2399f67328f797e90b0ec5db3a1dd6e760578c4eec` | `502a94b525d35538846a8a1af52e3f0518f9712836c30f24e97c09caa0e28055` |
| `phase-transfer.json` · PhaseTransfer (donor, forward, receiver, reverse) | `0ec84a6d86a3cc07341b2450e75c266eb7ff06cb283d65db7cc3e06e3863378b` | `b556ce72923542619d19db17381980dafc3fdcb6343498cd383b2f6ad7b6067a` |

### 第十二批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/352b8006323607533a0e8d1a89d011c92100e2d4/reviews/FluidKinetics.json)比對 20 個候選。上游兩室解析解沒有直接涵蓋同一步、多庫共用的離散更新。沿用既有分母界、非負分配及有限和。

- K1。取 load = 1，drive 為非負、無單位的接觸量，`SaturablePass.removal_bounds` 給出單步釋出量 R 在 0 至皮下可用量 A 之間。以 `products` 的單一份額 F ∈ [0,1] 分配 R，區分到達量 F × R、其餘釋出量 (1 − F) × R 和留存量 A − R。三者單位均為 mg。M2 原用途為轉化量，這裡的用途取決於實際去向，無法據此指定吸收或代謝參數。
- N2。`MixedLevel.shared_plasma` 覆蓋任意有限個非負庫存，兩段模型取 n = 2。amount 以 μmol 計，base 與 extra 無單位。引用 `balance` 得到同一個非負 P′，所有局部庫都使用它更新。每庫滿足 Dᵢ′ − Dᵢ = bᵢP′ − aᵢDᵢ′ 且 Dᵢ′ ≥ 0。加總後 P′ + ΣDᵢ′ = P + ΣDᵢ。依序改寫血漿量後再餵入下一段，無法直接套用這條結論。
- L4。令前、逆向接觸量為 a、b，兩相可用量為 A、B。`PhaseTransfer.donor_bounds` 用 M2 的移除上界兩次，分別令驅動及負荷為 (a, 1 + b)、(b, 1 + a)。同分母下取差可得 −B ≤ Δ ≤ A。兩側僅記入一次淨額，更新後非負且合計不變。若 b = d / W、d ≥ 0 且 W > 0，`scaled` 給出 Δ = (A × a × W − B × d) / ((1 + a) × W + d)。代數上可免算 1 / W，浮點穩定性仍需檢查。若 W = 0，須另走無油相分支。

這些實數證明不包含輸注事件順序、實際送入的油量、失血及局部藥效或人體時間反應。

## 第十三批預作清單

受體占據、效能、增益與轉運體可用率分別建模。先查 ReceptorBinding、FluidKinetics 和 Mathlib，試推後只為尚缺的條件補命題。

| 代號及輸入 | 既有證明 | 待核與限制 |
|---|---|---|
| R4 `receptor-reserve` | ReceptorBinding 的單配體占據及 `MixedLevel.source_bounds` | 已按效能加權的訊號 0≤s≤1，儲備 r≥0。R=(1+r)s/(1+rs)。驗 s≤R≤1、端點及零儲備，另核單配體 s=εC/(Kd+C) 的半最大反應位置。競爭、增益及受體密度須獨立量測 |
| N3 `net-availability` | `UnboundFraction.as_level`、`site_dependence` | 試推匯出相同。free 為游離 atomoxetine 濃度，kd 為抑制常數，均用 nmol/L。非負濃度與正 Ki 下只改變可用轉運體比例 Ki/(Ki+free)。不直接縮放去甲腎上腺素存量。藥物暴露、雙向通量與快平衡假設另驗 |
| S3 `vesicle-retention` | `MixedLevel.balance`、`MixingReservoir.output_bounds` | 初始量 V≥0 nmol、base=1、extra=a+b。非負接觸量 a、b 是動員與神經外排速率乘步長。驗 V′=V/(1+a+b) 與 aV′、bV′ 非負且合計為 V，互不透支。直接外排進突觸間隙，動員進胞質。合成、回收、基線及分泌時序屬下游 |

### 第十三批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/e22f79f16574c4dc3a4d2c0e23019646c261f6bd/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport 區塊。N3 與 L3、S3 與 N2 的實數定義分別逐字相同，實際單位與參數意義由各自的輸入決定。R4 新增一份匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `receptor-reserve.json` · ReceptorReserve (reserve, signal) | `3b0a5d7c8ec107613beeb5ebdeb3144a017c98dd1ea047521db13aa680ed698a` | `3bcd97de60739b1baa82c50937c811215a8d01f34b7e1a4b83d148d2b455e7f5` |
| `net-availability.json` · UnboundFraction (free, kd) | `a52f5e8d20e21f38d7f2bf51a4717edeadb088a6329aae79aff23245d1924717` | `c20ecef401d51b052c9d2dabdc36aa493f3ea90dbf6cde5aa54a0c42e052ae4e` |
| `vesicle-retention.json` · MixedLevel (amount, base, extra) | `4578233720d632c97f81843f6ec1234891b02f9dad023e410f9f23a9c6045d57` | `0b7c6cd71fd391c4272b228f3a0baa3409d9d11cf44efea7e863032f116deab7` |

### 第十三批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/c5ed106baab0403616c1ef4ac27c1a0842df051e/reviews/FluidKinetics.json)比對 20 個候選。現有 `occupancy_half_at_Kd` 尚待重驗，處理的是配體占據率。反應還受效能和儲備影響。

- R4。令 s ∈ [0,1]，r ≥ 0。把 s 與 1 依權重 1 和 rs 混合，`ReceptorReserve.response_bounds` 由 `MixedLevel.source_bounds` 得 s ≤ R ≤ 1，訊號兩端點不變，零儲備時 R = s。以單配體 s = εC/(Kd+C) 代入，要求 Kd > 0、0 < ε ≤ 1、C ≥ 0。`single_ligand` 證明高濃度極限為 ε(1+r)/(1+rε)，達到這個極限一半的唯一濃度為 Kd/(1+rε)。若 ε = 0，反應恆為零，無法指定唯一的半最大濃度。
- N3。以游離抑制劑濃度及正 Ki 對應 `UnboundFraction.as_level` 的 free、kd。`site_dependence` 保證固定 Ki 時，比例 Ki/(Ki+free) 隨 free 嚴格遞減。零濃度下比例為一，有限非負濃度下比例保持正值。僅套用於可用轉運體，外部模型須另核對暴露量和轉運方向。
- S3。令兩個非負接觸量 a、b 分別代表動員及外排。由 `MixedLevel.balance` 取 V′ = V/(1+a+b)，`competing_exits` 以 `stock_bounds` 取得合併流出界。更新後 V′、動員至胞質的 aV′、外排至突觸間隙的 bV′ 均在 [0,V]，且合計恰為 V。單位為 nmol，額外來源與回收須分開入帳。

以上限定於實數模型。受體競爭、效能與儲備的可識別性、藥物暴露、分泌時序與人體反應均待獨立驗證。

## 第十四批預作清單

先比對 NSForge 實數匯出與現有宣告。三式皆可由單一平衡關係解出。只新增蒸氣分流反解缺少的命題，查重後才寫證明。

| 編號 | 單步問題與前提 | 重用與待驗 |
|---|---|---|
| V5 `vapor-split` | 乾載氣的飽和蒸氣分率 0 < s < 1，沖洗前目標 0 ≤ t ≤ s。求 x·s(1−t)=t(1−s) | 查飽和混合及比值反解。需證分流在 [0,1]、還原目標及唯一性。限載氣正且液體足夠，不保證實送濃度 |
| A3 `apl-spill` | 只對閾值以上的乾氣量 E ≥ 0 mL STPD 求排量。正順應性 C，非負導通係數 G，步長 Δt > 0。以 GΔt/C 為驅動，負載一 | 逐字重用 SaturablePass.removal_bounds 與 products，核對分種排氣界及守恆，未涵蓋閥動態和機型標定 |
| F3 `film-retention` | 反應產水折成體積後加在基礎水膜以上的額外液量，非負 mL。單位底數，額外權重為非負排水率乘秒數 | 逐字重用 MixedLevel.balance 與 stock_bounds，比對留存、排水與總量。基礎膜不排出，未涵蓋完全乾燥或副產物 |

驗收時固定各自輸入、單位、定義與定理，對照端點與不可行條件。三者僅針對集總模型的實數式，不含數值後端或實機驗證。

### 第十四批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/729509d0ffec985024e7646c87b1d16f217f5080/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport。A3、F3 分別沿用 M2、P2 的實數定義，按各自的輸入核對單位。V5 只保留一份匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `vapor-split.json` · VaporSplit (saturation, target) | `1a73e665069f3c48a42c07b404ed68d299844b75b0ff1445ed4e647e46e7feb4` | `0c272ca05022dcfcd758fea76d28ddecc7c5cf129ada39c8f163514eebf3178b` |
| `apl-spill.json` · SaturablePass (available, drive, load) | `871307d6c7d408029e529e39edb3a8432e48889c89dd674e994283ea1bbc0ed3` | `764b01539fd0ad9acb36a57e8ce49ddcdc81930ce7f4bb268a7a32387b4c8bd6` |
| `film-retention.json` · MixedLevel (amount, base, extra) | `0b2a085758bca94b901bc9aee36855ea0ae599fea773a47a77e67b636d9c3e6a` | `5ef3bf2d452d4f8234f07ad93f30a40105fea7fd9a130cb32e96f0cd4635dacb` |

### 第十四批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/28819f4f025810a28558cc2f740e350d1df6f796/reviews/FluidKinetics.json)比對 25 個候選。既有勝算往返定理只還原單一比例，還需要飽和上限和目標可行性。另兩式直接引用原定理。

- V5。設飽和分率 0 < s < 1，目標 t ∈ [0,s]。`VaporSplit.split_bounds` 保留匯出的 x = t(s−1)/(s(t−1))，以負分母不等式證得 x ∈ [0,1]，並驗原式。目標為零及達飽和時，分流分別為零和一。以正載氣量正規化後，`outlet_iff` 對任意 x ∈ [0,1] 證明出口 xs/(xs+1−s) 在 [0,s]，等於 t 的充要條件為目標可行且 x 恰為反解值。超過飽和的目標無解。這裡假設蒸氣充足，未含沖洗或實際送達量。
- A3。以超閾乾氣量 E、驅動 d = GΔt/C、負載一套用 `SaturablePass.removal_bounds`。排量 Ed/(1+d) 在 [0,E]，E 或 d 為零即無排氣。非負的混合氣份額合計至多為一時，`products` 保證已分配與未分配排量之和等於總排量，加回剩餘超閾量即為 E。單位為 mL STPD。各氣種的實際庫存仍需用相同混合組成核對。
- F3。令 A 為加入反應產水體積後的額外水膜量，k 為非負排水率乘步長。`MixedLevel.balance` 取 base = 1、extra = k，得留存量 V = A/(1+k)。`stock_bounds` 保證 V、kV 均在 [0,A] 且合計為 A，均用 mL。k 為零時全數留存。基礎水膜另計，未包含材料副產物、膜乾燥或反應動力學。

## 第十五批預作清單

三項單式先用 NSForge 重播。前兩項與現有匯出逐字相同，沿用具名定理。第三項須支援純組分端點。先查重再處理數學義務。

| 編號 | 模型與前提 | 待核對內容 |
|---|---|---|
| G3 `gaba-gate` | 兩態配分權重歸一化。舊符號 kd 位置放正開態權重，free 位置放非負閉態權重，兩值無因次 | 重用 UnboundFraction.as_level 與 site_dependence。固定開態權重才可直接比較閉態權重。未證配分模型、離子電流或鎮靜作用 |
| C3 `coronary-site` | 非負游離濃度 µmol/L，冠脈血流量 L/min 乘間隔分鐘數再除以正有效容積 L | 重用 CapillaryHydration.mixed_step 與 residual，核對濃度界、零灌流與殘差。此為效應室，不另外移走母藥 |
| H3 `fetal-saturation` | 同一氧分壓下兩種功能性 Hb 的飽和度 a、b 和 HbF 容量分率 f 均屬 [0,1]，混合值 (1−f)a+fb | 查 MixedLevel.source_bounds 與 Mathlib 凸組合，須含 f=1。核對兩端、界與同一配比下兩條嚴格遞增曲線混合後的次序，供反算使用。未證單條曲線、數值反解或胎盤生理 |

各項固定輸入、匯出、單位與假設。數學結論不能當作受體製備、器官灌流或胎側血液的實測證據。

### 第十五批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/bc9a3d9ee1f7544c4c732ac4a4a74b3a20c90b00/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。G3、C3 分別與 L3、C2 的匯出完全相同，沿用原定理並重新對應輸入意義。H3 新增一份匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `gaba-gate.json` · UnboundFraction (free, kd) | `46eb91532bba5514eb8f55f0dab5f2c0bef49505b951766b534cb4026d4b6d87` | `c522d359685c57f91258093d7da6cc29b98cfcd7055ea05b118e98afabd487c8` |
| `coronary-site.json` · CapillaryHydration (exposure, prior, target) | `bc6ce0a935987cda3116045ce12129d06a3a294458256ac697491fdcf201ca0d` | `b70a794f24ff5a33f7399f3f9d7849466c9274e53dd486369345f2d739362067` |
| `fetal-saturation.json` · FetalSaturation (adult, fetal, share) | `451b09d38c07d1adeb913570eadcce7e1f4fc4ae6b1b22e48a543773e4fc1683` | `1b8e004435f7407252c3ff988eee9e6fc562ad215bdb0ce2623818b0a74f04cf` |

### 第十五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/d3b0c967646f6d8c3526137bf4cc267208354c87/reviews/FluidKinetics.json)比對 23 個候選。原 `MixedLevel.source_bounds` 要求第一個權重嚴格為正，直接取 1−f 會遺漏純 HbF。Mathlib 的 `convex_Icc` 和 `convex_Ioi` 均容許一個權重為零。

- G3。以非負閉態權重及正開態權重分別填入 free、kd。`UnboundFraction.as_level` 給出開態比例在 (0,1]，閉態權重為零時等於一。`site_dependence` 在開態權重固定下證得隨閉態權重增加而嚴格下降。兩個權重皆無因次，未涵蓋電流、通道數或藥物作用。
- C3。令 e 為冠脈血流量乘時間後除以有效容積。對非負的效應室濃度 P 及固定游離血漿濃度 T，`CapillaryHydration.mixed_step` 保證 P′ 介於 P、T 之間。零灌流時 P′ = P。`residual` 給出 T−P′ = (T−P)/(1+e)，固定 P、T 且 e 趨向無窮時，P′ 趨向 T。濃度均以 µmol/L 計。效應室只更新讀值，母藥存量另由藥動模型核對。
- H3。`FetalSaturation.mix_bounds` 對同一氧分壓下的兩個組分飽和度 a、b 取凸組合 (1−f)a+fb，落在兩者之間且在 [0,1] 內。容量分率 f 為零時取 a，為一時取 b。`strict_mono` 將兩條曲線的正增量作同一凸組合，證明混合曲線在共同定義域嚴格遞增。可達的目標至多對應一個氧分壓。若配比隨分壓而改變，這條定理不適用。曲線的嚴格遞增、目標可達性與求根誤差須另驗。

## 第十六批預作清單

三個感測或交換子問題的實數式均能由既有 NSForge 介面解出。先查重，再就未涵蓋的校正前提補證明。

| 編號 | 前提與剩餘義務 | 適用限制 |
|---|---|---|
| I1 `optical-span` | 吸光度零點 z、標準氣讀值 s、待測 y 滿足 0 ≤ z ≤ y ≤ s、z < s。已知標準氣乾分率 r ∈ (0,1]，求 r(y−z)/(s−z) 的界、端點與反解唯一性 | 只作區間內插，排除飽和、交叉干擾與校準資料本身的真實性 |
| H4 `hme-release` | 既有 SaturablePass.removal_bounds、products，供體為額外蓄水 mg，負載一，驅動為吸氣量除以有效交換容積 | 與既有推導模型及單位相同，輸入用途不同。僅核對需求截斷前可釋量，未驗冷凝、熱量與壓降 |
| T2 `baseline-drift` | 量測溫降上疊加線性漂移率 d，右端取樣時間矩 M=Σ tᵢΔtᵢ ≥ 0。校正面積為 A−dM，核對漂移率上下界對應面積區間及正面積下反算次序 | 先查 ThermalBias 與既有有限窗恆等式。漂移不等同窗外尾面積，也不保證正面積，未知背景需獨立來源 |

逐項固定來源、輸出單位、定理及未證條件。不能從實數結論推定設備校準或人體驗證完成。

### 第十六批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/46cd3190f47079be1f25129d4c2ba016b92d311f/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport。H4 與 K1 的模型及匯出相同，應以輸入摘要辨別用途。I1 和 T2 各加入一份匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `optical-span.json` · OpticalSpan (observed, reference, span, zero) | `50381134154e5e2ae2ddde158bad276a785651ee69cd8f22b3d4e72f5eda9f5f` | `21d614fe541c7a07ad50d69f316ced40a90185758ccbd7a9413b1bd29062a8a9` |
| `hme-release.json` · SaturablePass (available, drive, load) | `b6b992563d6da7ae74341510db82a12b28d703145417831a65c792f9d07e22ba` | `ceee09e2d3134a849b89bfb7392c4c17ec4a1e3a34ee0f2d9dcf3c5bc6d5ac0c` |
| `baseline-drift.json` · BaselineDrift (moment, observed, rate) | `1afd7bab92101842386c45e5a72f062daddb71f7d8b8fdee55d9c16c9593cb3e` | `8a647d35f3d64caad230603e4ce8359a85987fa8558f9509367f19321c197f79` |

### 第十六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/24a34ef2f175a35beaf328cb8b8e904a97976a4e/reviews/FluidKinetics.json)比對 25 個候選。混合界只接受已知配比。感測延遲的端點校正、窗外缺失面積、線性漂移分屬三項誤差，各自需要量測前提。

- I1。讀值 y 位於零點 z 和標準氣讀值 s 之間，z < s，標準氣乾分率 r 嚴格正且至多為一。`OpticalSpan.span_bounds` 給出 x = r(y−z)/(s−z) 在 [0,r]，兩個校正點分別回傳 0 和 r。`inverse_iff` 證明滿足 z + x(s−z)/r = y 的 x 唯一。未涵蓋外插、非線性、飽和或校準誤差。
- H4。令額外蓄水 A 以 mg 計，驅動 d 為吸氣量除以正交換容積，負載為一。`SaturablePass.removal_bounds` 給出可釋量 R = Ad/(1+d) 位於 [0,A]，無吸氣或無額外蓄水時為零。若以實際需求決定份額 q ∈ [0,1]，`products` 可將 R 分為 qR 和 (1−q)R，加回 A−R 即為 A。未使用的釋量仍須記回存量。證明本身不推定需求、冷凝與熱量。
- T2。以秒計的右端時刻 tᵢ、寬度 Δtᵢ 均非負。若各筆溫降量測為未漂移訊號加上 d × tᵢ，其中 d 是固定漂移率 K/s，`BaselineDrift.sample_window` 證明扣除 dM 可精確還原未漂移樣本的有限和，M = Σ tᵢΔtᵢ 以 s² 計。若 d ∈ [l,u]，觀測面積為 A，`inverse_bounds` 給出校正面積 C ∈ [A−uM,A−lM]，面積單位為 K·s。僅在 A−uM > 0 且 k > 0 時，才有 k/C ∈ [k/(A−lM),k/(A−uM)]。這裡僅核對取樣和，未保證連續曲線的積分精度或漂移率可從訊號本身辨識。

## 第十七批預作清單

四個 NSForge 預檢輸出都比對到既有 Lean 定義，先覆核變數、單位與定理，保留新用途的獨立輸入記錄。

| 編號 | 前提與可重用證明 | 適用限制 |
|---|---|---|
| M3 `membrane-sorption` | PerfusedExchange.donor_bounds。有限血庫與材料庫各以 mg 計，容積同用 mL、分配容積正、接觸分率在零與一之間 | 正負通量各受供體限制，未推定材料飽和容量或消除 |
| H5 `bath-exchange` | CapillaryHydration.mixed_step。絕對溫度 K，熱容量比非負。先混合入口與原膜血，再以浴槽導熱量係數乘時間和混合熱容之比作第二次接觸 | 單次混合界，未驗累積熱帳或不等量回流 |
| X1 `calcium-activation` | SaturablePass.removal_bounds。可用因子 X 以 nmol 計，以一為負載，固定游離鈣下的非負速率乘時間為無因次驅動 | 僅界定轉為 Xa 的量，不推定鈣消耗與抑制速率 |
| W3 `wound-seal` | JunctionState.implicit_step。封閉比例在閉區間 [0,1]，形成與再開啟率非負，步長非負 | 現象層比例界，無法由此得知纖維蛋白量或預測實際失血 |

### 第十七批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/3d6a32c687de8f5f619cc04f03dfaf1ebb3a2f99/examples/formal) 的四個輸入交給同版 `nsforge derive`。比對輸入和模型摘要，再將 `formal.lean` 去除共用 import，逐字核對下列命名空間中的 NSForgeExport。四項均對到既有定義與已驗定理，本批無新增 Lean 宣告。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `membrane-sorption.json` · PerfusedExchange (blood, capacity, contact, parcel, tissue) | `f7f65eef6d19902fab0fb96f888272e9969f3d669d87eb060aa15d4076e3eebb` | `df9c368e435d0aa32a44abc5d38e506516209459728f69ad54b69370dd002993` |
| `bath-exchange.json` · CapillaryHydration (exposure, prior, target) | `0e188cbf1a2fd2f1b7c88c6f35a5c40a1e524ecbd4fc49c96bd862567515d013` | `1cb079045c6733a26b0cf6388406f865edd91f51ed067d94b3c785f302ccb81a` |
| `calcium-activation.json` · SaturablePass (available, drive, load) | `478b2f9c1fb99a8e62dd0e414c0dbce6f51f4d542bccebae15cceff7f880e1c9` | `88e8a53f9d76f417ab68db228e9559fb048310b8f290b0cfdb898781888eb4a1` |
| `wound-seal.json` · JunctionState (dt, entry, prior, recovery) | `9363a8976259e27a18c432096465770aa98fd8c5ccd14eb6e24d94ee05e6d3ac` | `c4aaf84ac342270658aac078696b475c164dd6bdf00544bf91d063e4023d9a72` |

### 第十七批判讀

以[審查前版本](https://github.com/u9401066/nsforge-lean4-bridge/tree/ccc0417fe31f3893a8e2942b89f924be40d7a97b)的雙索引和鎖定的 Mathlib `Algebra/GroupWithZero/Units/Basic.lean`、`Algebra/Order/GroupWithZero/Basic.lean` 查重。依 [NSForge 搜尋流程](reuse-review.md) 採下列查詢，命中本庫 39 筆、上游 2 筆、Mathlib 6 筆。兩個 Mathlib 檔案分別有 2、12 個未解析標頭。選用本庫已驗的四個精確對應，無需執行外來 Lean 程式。

```json
{"terms":["PerfusedExchange","CapillaryHydration","SaturablePass","JunctionState","mass_balance_twoComp","dose_response_monotone","div_le_iff","eq_div_iff","membrane","sorption","wound","activation"],"limit":50}
```

- M3。以膜內血中藥量 B 和材料藥量 T 對應 blood、tissue，單位均為 mg。parcel 與 capacity 分別填血液容積和正的等效分配容積，均用 mL。`PerfusedExchange.donor_bounds` 在接觸分率屬於 [0,1] 時給出 −T ≤ Δ ≤ B。正值移入材料，負值釋回血中。材料庫仍保留吸附量，未驗飽和容量或不可逆損失。
- H5。對非負接觸量 e，`CapillaryHydration.mixed_step` 將 T 更新至 (T+eU)/(1+e)，介於 T 和 U 之間。第一次以原膜血和入口血溫為 T、U，e 取入口熱容與原有正熱容之比。第二次使用混合後溫度與浴槽溫度，e 取導熱係數乘時間再除以正混合熱容。溫度均用 K。各步 e = 0 時維持當步初值。這兩次局部界未涵蓋不等量回流及整體能量帳。
- X1。令 A 為可用因子 X 的 nmol 數，d 為固定游離鈣條件下的非負活化速率乘時間。`SaturablePass.removal_bounds` 取負載一，得新增 Xa 量 Ad/(1+d) 在 [0,A]。可用量或驅動為零時，新增量為零。游離鈣、抑制及已生成 Xa 另行追蹤。
- W3。以形成及再開啟率對應 entry、recovery，單位為 s⁻¹，步長以 s 計。`JunctionState.implicit_step` 保證由 [0,1] 內的 prior 更新後，封閉面積比例仍在 [0,1]，零步長時維持原值。此模型直接描述比例，無法據以換算纖維蛋白量或推估實際失血。

## 第十八批預作清單

NSForge 已能解出下列三個子式。先查重，僅補現有定理未涵蓋的實數義務。固定價態是顯式的研究假設。

| 編號 | 前提與剩餘義務 | 適用限制 |
|---|---|---|
| C4 `citrate-charge` | Ca、Mg、Cit 總量濃度非負，價態 +2、+2、−3。求額外電荷 2(Ca+Mg)−3Cit，以 mmol 基本電荷/L 計。證明一比一 CaCit⁻ 成對前後電荷相同，及中性鈉鹽移出時的收支 | 其餘離子、蛋白與基準電荷須另記，不含質子化、鎂結合、代謝及 pH 預測 |
| C5 `citrate-pair` | 已知 CaCit 配對量介於零與總 Cit 之間。核對未配對量、上下界與合計。轉移同一份複合物須同時帶走等莫耳 Ca 與 Cit | 不推定游離鈣、結合常數、膜篩選係數或梯度來源 |
| R5 `urinary-citrate` | 重用 RenalBalance.step、endpoints，對未配對 Cit 與 CaCit 各自套用非負濾過量及 [0,1] 重吸收比例 | 腎外清除獨立。只界定各成分排泄量，須另查共用鈉、水量及可用供體 |

### 第十八批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/1cbdc18513790ea84cf11fbdac7f565bd5f7bd98/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。R5 和 R1 溶質項共用同一匯出與模型摘要，依輸入摘要辨別用途。C5 與 R2 的差量公式參數順序相反，保留兩者的原始匯出並驗證映射。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `citrate-charge.json` · CitrateCharge (calcium, citrate, magnesium) | `bd6dd06989eccb3ac20156fcd140c0d3e0b94eac9c808de25565f6ec94915444` | `1cdd17c24990bd8be8aed1d2572ed2d0dec3ad85fa1396c24e3a224afe816d82` |
| `citrate-pair.json` · CitratePair (paired, total) | `5e0b9aee5cece99991cbcf3d47f125d50677f736f9ac88127284e2247f82259f` | `096ba2324a983412439a7fa9db37afc051c1fb37750e88ed4e7b2762aa8e5c0e` |
| `urinary-citrate.json` · RenalBalance (filtered, fraction) | `8d540eaa6be93f07141796541b9a748f71769db0d9306eb10b6538c4ce76fc9d` | `7b2a127c000972d09af8d68d866ac5ff31548daee03e9cfed247400c28846650` |

### 第十八批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/454860b28119214453eaade09959ec9414285260/reviews/FluidKinetics.json)比對 13 個候選。固定價態下先區分未配對的 Cit³⁻ 和複合物 CaCit⁻，再處理共同鈉需求。令 Ca、Mg、Cit 為各自的總濃度，P 為複合物濃度，0 ≤ P ≤ min(Ca,Cit)。本模型只計這些成分及指定的鈉量，未含其他配體、質子化或 pH 回算。

- C5。`CitratePair.unpaired_bounds` 將總量與配對量分別對應到 `RenalGlucose.donor_balance` 的 filtered、recovered，得未配對濃度 U = Cit−P ∈ [0,Cit]，全配對時 U = 0。以同一體積為基準，若實際移出未配對 u ∈ [0,U] 和複合物 p ∈ [0,P]，`transfer` 得剩餘總枸櫞酸 Cit−u−p、配對 P−p、未配對 U−u。鈣總量扣 p，未與枸櫞酸配對的鈣量不變。這部分鈣仍可能與其他配體結合。
- C4。`CitrateCharge.pair_invariant` 核對 2(Ca+Mg)−3Cit = 2(Ca−P+Mg)−3U−P，單位為 mmol 基本電荷/L。若鈉足夠，且只有鈉與上述兩種陰離子一同移出，`neutral_removal` 證明移出前後此局部電荷相同的充要條件為移出鈉 3u+p。全液的其餘離子、蛋白質與基準電荷仍須另外配平。
- R5。對兩種成分分別以 mmol 計，每路濾過量 F 不超過其可用量，重吸收比例 r ∈ [0,1]。`RenalBalance.step` 和 `endpoints` 給出尿排 F(1−r) 及 r = 0、1 時全排和零排的端點。兩路須共用可用鈉與水量，若受限須先確定實際排出量，再用 C4、C5 核帳。腎外移除須獨立列計。

C4、C5 匯出量使用 mmol/L。跨體積時先將各路濃度乘相應體積得到 mmol，以共同參照體積換算後才能套用濃度式。體積改變後的濃度應由剩餘量及新體積重算。這些實數命題沒有指定配對平衡、膜轉運或腎臟調節。

## 第十九批預作清單

NSForge 預檢可解出下列實數式。既有比例分流與獨立儲腔卸壓只涵蓋各自的外部指令及單庫情境。沿用已驗的水量界，另核對以下壓力、流量與位移關係。

| 編號 | 前提與剩餘義務 | 適用限制 |
|---|---|---|
| H6 `wet-resistance` | 乾阻及增益非負、含水比例在 [0,1]。有向壓降 ΔP=R₀(1+gw)q，核對 ΔP·q 非負、零阻與固定含水時單調性 | 同一時步起點含水，非冷凝、熱量或實測壓降保證 |
| V6 `valve-flow` | 正向有效壓差 h 非負，導通度 G 非負。核對 Gh 的非負性、截頂後界與單調性，及正順應性下被動邊界殘差的嚴格單調性 | 流入對端壓非增，病人、外漏及回流非減。至多一根，需另查可行域及數值解析度 |
| D3 `junction-leak` | 同一體積基準及時間段。機器端流入位移等於病人端流入、儲量變化與非負外漏之和。核對封閉機器端、無漏退化與解的唯一性 | 不從位移推定氣體組成，不涵蓋斷接後的獨立環境邊界 |

### 第十九批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/e8be4f122ff7653cf11f88cd37f1897e144d5a40/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport。導通度乘壓差的乘法雖與 W2 分配量同型，壓差並無單位分率的上限，故各自保留其定義域。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `wet-resistance.json` · WetResistance (dry, flow, gain, wet) | `fbdd899006ee539b22c7821f2f8c2165aa51fa2a85aae0e458be43ed2b05a719` | `79274e600d2ace145331bf8850074758db72c7b7333c73a4ef16eaff5b5d97b1` |
| `valve-flow.json` · ValveFlow (conductance, head) | `b73650c6c225ffba97fa085435c656945c54cc22a13a05a6c31cf9c3002a6bad` | `5dbebc130c8e074a394dcb74189aa839a585857e813f5dba86f5f6156961a576` |
| `junction-leak.json` · JunctionLeak (leak, patient, stored) | `8848ad500fd13c96e4cca2be8a52fa254369a8ecfbd2981d5872f13d066c1c84` | `578b563dbd3efdc08953730754be02b4cc536e65d3ac2bfa61e6b3eccdf7b92f` |

### 第十九批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/35d98170af5796c59d0e99c27ec8ef7427fb1c3b/reviews/FluidKinetics.json)比對 39 個候選。既有 D1 處理非負供應命令的兩段比例扣除，A3 處理單一儲腔的排量。接點問題另需有向位移及共用壓力的解條件。

- H6。`WetResistance.passive` 取乾阻 R₀ ≥ 0、增益 g ≥ 0、步初含水比例 w ∈ [0,1]。對任何有向流量 q，ΔP = R₀(1+gw)q，故 ΔP·q ≥ 0。固定上述參數時壓降隨 q 不減，乾阻或流量為零時壓降為零。壓力採 cmH₂O，流量採 L/s。含水更新和熱量另計。
- V6。`ValveFlow.capped` 對有效正向壓差 h ≥ 0 和導通度 G ≥ 0 給出 Q = Gh ≥ 0。上限 L ≥ 0 固定時，min(L,Q) 在 [0,L] 內且不超過 Q，隨 h 不減，零壓差時為零。若順應性 C > 0、步長 Δt ≥ 0，且病人、漏氣及回流各項對壓力 P 非減，供應項非增，`residual_strict` 證明 C(P−P₀)+Δt(Q病人+Q漏+Q回−Q入) 在指定域嚴格遞增。此式各項以 L 計。零點至多一個，仍須另驗各支路的方向假設、是否跨越零及數值求解精度。
- D3。`JunctionLeak.balance` 對相同時段及體積基準的位移，給出唯一機器端位移 M = 病人位移 + 儲量變化 + 向外漏量。無漏時只剩前兩項。機器端封閉 M = 0 當且僅當三者之和為零，病人位移與儲量變化可帶負號。每種氣體的濃度與轉移、斷線後的外界供氣都須另核對。

## 第二十批預作清單

NSForge 已預檢三個等式、單位與退化例。既有 `BreathRate.dead_space` 處理有效通氣，`ChemoReserve.recruitment` 處理刺激飽和，`LungRecruitment.implicit_step` 與 `no_overshoot` 處理無因次狀態的隱式更新。沿用這些結果，另外核對下表的推論與適用域。先查重再核對正式推導與具名證明，限實數模型。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| N4 `phase-volume` | 定溫定容 V > 0，液相莫耳密度 l > 氣相密度 v > 0，vV ≤ n ≤ lV。驗 (n−vV)/(l−v) 在 [0,V]、兩相總量、端點 | 滿液端僅數學極限。單氣相壓力、降溫、節流與安全充填量另需資料 |
| V7 `breath-load` | 恆流吸氣時間 T > 0，順應性 C > 0，阻力 R 及可用壓 P 非負。驗最大容積 PCT/(T+RC) 的壓力等式與可行上界、零阻力極限 | 未證實恆壓波形、呼吸驅動、死腔量或氣體交換 |
| S4 `vascular-gain` | 基準阻力 B > 0，增益 g ≥ 0，延遲後張力 z 在 [0,1]。驗 B(1+gz) 的界與零增益退化 | 不能回用上步已放大的阻力。不同於分布性休克的阻力降低，未驗證臨床反應方向 |

### 第二十批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/65b2ad128c56a1bec97a321e4625ee7aae856f22/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。三個子式各有獨立輸入與定義域。所用舊定理只重用實數關係。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `phase-volume.json` · PhaseVolume (amount, capacity, liquid, vapor) | `a38012b7cfce1323c5c18920c597c030f34374b512848f0ee11c2a94c27bb3ce` | `ce2ae2abdb85bb999792ee264e9867a7880cb354f332c59a08035d8b812cd131` |
| `breath-load.json` · BreathLoad (compliance, duration, pressure, resistance) | `6c4b294bd80b4e25df5ccb16d3f73d0bb2781c0d89ff61474169fb9b3696fe3d` | `1ac7e55dce34ff690d8ac07b86fbc00359bb6f84143e3ec833c6956190094bf5` |
| `vascular-gain.json` · VascularGain (baseline, gain, tone) | `1f6ed0693a2dbeb88cf3a74d349c71577e2459ac13ed16c88a1e262d137f84a3` | `b2b2ce9cbcd4c8c5430b9d7e3ab13f9ddbfab19a913304b251a975382e9a2c73` |

### 第二十批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/bac40f0245a342d1e050410f6d33dd515ce20d5c/reviews/FluidKinetics.json)比對 21 個候選。兩相存量可以映射到單位內插，恆流負荷可以映射到單一正分母的混合式。張力已由上游提供，這裡只核對阻力增益。

- N4。`PhaseVolume.inventory` 將總量 n 以純氣相 vV 及純液相 lV 為內插端點，引用 `OpticalSpan.span_bounds` 後乘以正容積 V。若 l > v > 0 且 vV ≤ n ≤ lV，液相體積 x = (n−vV)/(l−v) 落在 [0,V]，兩端分別為零及 V，並滿足 n = lx+v(V−x)。體積用 mL，密度用 mmol/mL。滿液端只表示代數極限，不能用作安全充填建議。未證單氣相、熱交換或節流行為。
- V7。順應性 C > 0、恆流吸氣時間 T > 0、可用壓力 P ≥ 0、阻力 R ≥ 0。`BreathLoad.feasible` 取 `MixedLevel.balance` 的總量為 CTP、兩權重為 T 和 CR，得到最大容積 M = CTP/(T+CR) 屬於 [0,PC]，R = 0 時 M = PC。對候選容積 x，末壓 x/C + Rx/T 不超過 P 當且僅當 x ≤ M，取 M 時剛好等於 P。容積用 L，壓力用 cmH₂O。有效換氣仍須以實際送達量和獨立死腔資料另套 `BreathRate.dead_space` 的前提。
- S4。若刺激先用 `ChemoReserve.recruitment` 限幅，再以 `LungRecruitment.implicit_step` 和 `no_overshoot` 的無因次更新處理延遲，須先核對歸一化及時間單位。`VascularGain.bounds` 僅要求輸入張力 z ∈ [0,1]、當步基準 B > 0 與增益 g ≥ 0。輸出 B(1+gz) 隨張力不減且在 [B,B(1+g)] 內，零增益或零張力時回到 B。阻力用 mmHg·min/L。不可把前步已放大的阻力當作新基準，臨床反應方向與增益須獨立驗證。

## 第二十一批預作清單

先核對 `BedGrant.total_budget`、`RenalGlucose.threshold`、`GasLedger.oxygen_four_stores`、`LactateRecycling.carbon_balance`、既有形式匯出，再查 Mathlib 及外部索引。NSForge 已預檢下列實數式。分區攝取不能預設等於合併後的上限。O2、O3 同一積分級使用非負需求 D、可提取供應 C，單位為 mL STPD/s。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| O2 `bed-uptake` | 另要求差距 M = abs(D − C)。驗 (D+C−M)/2 = min(D,C)，非負且受兩端限制。若 C = E·F，E 在 [0,1]，核對 F 減攝取量非負 | M 的範圍本身不保證這個解等於最小值。未證實個人的需求或提取上限 |
| O3 `pooling-bias` | 有限多個獨立區域。驗 min(ΣD,ΣC) − Σmin(D,C) = min(Σmax(D−C,0),Σmax(C−D,0))。有不足與有餘同時出現時才嚴格為正 | 僅同一時刻，不可先跨時間平均再取最小值，也不是可償還的氧債 |
| G4 `bed-glycolysis` | 血漿濃度 mmol/L 和通過量 L 非負，提取比例在 [0,1]。核對局部可供量上限、零流量以及和有限共用供體合用的界 | 不推論胞內存量、代謝反應方向或器官傷害，需另查實際扣帳 |

### 第二十一批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/4bee974cbdba949d7558e9e3728e37bad82e7858/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport。O2 額外核對絕對差來源，O3 由各區資料推出 local ≤ pooled，G4 另核對局部裁量後的共同供體限制。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `bed-uptake.json` · BedUptake (capacity, demand, mismatch) | `1d0d5e983bc13db82f3dded1f585e627b3cb24a74ba1ff04e37e6130c79dac50` | `e7d2c42269aa51f5c8bd33134c0078749f7aa36c56eeb5b2e3fbc1706d8adcb9` |
| `pooling-bias.json` · PoolingBias (local, pooled) | `117203a93f9303b310506440482c6ec2b7b291ccddb7df3440d9d953f0b91139` | `f1db01a6c69910982e864821ac8efa6eae2a211e28fc60caf954aa5ae32bbc42` |
| `bed-glycolysis.json` · BedGlycolysis (concentration, extraction, plasma) | `f2113ba773077e31659479b2d7f1296590c77ec55665c9ca038e993decba5856` | `edef7a4aa99157077f0bd171ffc758d68d1a5d6f08dbea8dcc3d51e2a3fab587` |

### 第二十一批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/ba2ef935f3bb69fa6c158b31d64db70f03f7b3c6/reviews/FluidKinetics.json)比對 19 個候選。既有氧氣收支、乳酸碳分配各自約束轉移後的總量。局部攝取上限與分區獨立性須另行核對。

- O2。`BedUptake.minimum` 要求 M = abs(D−C)。由 Mathlib 的 `two_nsmul_inf_eq_add_sub_abs_sub` 得 (D+C−M)/2 = min(D,C)。若 C = EF，提取分率 E ∈ [0,1] 且輸送量 F 非負，攝取後剩餘量非負。只要求 M 在 [0,D+C] 仍可能高估。例如 D = 1、C = 3、M = 0 時，匯出解為 2，超過需求。
- O3。`PoolingBias.identity` 對同一時刻、有限個獨立區域，證明 min(ΣD,ΣC)−Σmin(D,C) 等於 Σmax(D−C,0) 與 Σmax(C−D,0) 的較小者。恰在至少一處需求超過供應，另有一處供應超過需求時，合併估計才嚴格偏高。例如兩區 (D,C) 分別為 (3,1)、(1,3)，局部合計 2，合併先算得 4，偏差 2。單位均為 mL STPD/s。這些量不等同於跨時間累計的氧債。
- G4。`BedGlycolysis.local_bounds` 以血漿通過體積 L、濃度 mmol/L 和提取分率 [0,1] 求出可供量，零通過量時為零。`proportional` 先令每床請求為需求與可供量的較小者。令這些請求總量為 T，共同可用量為 A，單位均為 mmol。當 T ≤ A 時全額交付，包含 T = 0。當 T > A 時各床同乘 A/T。每床不超過需求及在地供應，總交付恰為 min(T,A)，共同庫餘量非負。此結論只約束分配，未證物種實際入帳、細胞內糖來源或傷害反應。

## 第二十二批預作清單

預檢以 NSForge 實數式通過。單純的容量減攝取已與既有匯出重合，直接重用。另核對 `BedUptake.minimum`、`OxygenBalance.step`、`capped_credit`、`repayment_iff` 和 `BedGlycolysis.proportional`，再查 Mathlib 及外部索引。全為假設下的收支，不能確立個體參數或療效。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| M4 `muscle-share` | 指定肌肉需求份額 m 屬於 [0,1]，其他非負權重總和 S 正。各項 w(1−m)/S 非負且和為 1−m | 未證需求等於灌流或量得肌肉耗氧 |
| M5 `atp-recovery` | 實際氧化 O、糖解 G、水解 H 均非負，單位 mmol。驗淨儲存 O+G−H、在 O+G ≤ H+舊缺額時正部不超舊缺額，優先當期水解時氧化回補 max(O−H,0) 不超總回補 | 不認定可用供體、轉換效率或熱量 |
| O4 `bed-recovery` | 同期間請求 D 含恢復 R，實耗 U，0 ≤ R,U ≤ D，單位 mL STPD。未供的重複請求 F = min(R,D−U)。新缺額 D−U−F = max(D−R−U,0)。沿用 OxygenBalance 限制舊欠抵扣 | 未使用餘量不能視為還款，恢復請求不逐次累加為新缺額 |

### 第二十二批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/1c00e6072e0e006ad351f31a9572a2361afc4e7e/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。M4 由個別份額推到有限和，M5 加上儲存上限，O4 明定延後量來源及抵扣條件。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `muscle-share.json` · MuscleShare (muscle, others, weight) | `88dc3b59c4f0f3dade74a2389e4f663651d177e2f49ab7a682a417910d83d353` | `31ae02c25baf99a545a9ea85a1b5416c5e373d0b54fb79e46ad49cf60f28795f` |
| `atp-recovery.json` · AtpRecovery (glycolytic, hydrolysis, oxidative) | `6a90cb3e1e51583b088661b7f8cffa90d7e09ee4ebaf1f60edb2e4112149adfd` | `ddd608c30bd9eaa5b06a57a289920d0597528a19f25f54b5cea84aa7e5fb998c` |
| `bed-recovery.json` · BedRecovery (deferred, request, uptake) | `c399fa5ebf01d2b9455652cc94413b171a81d251cda52b11ff011df91f0aaa9d` | `0771047465a754b1431c10ca1674be46f9e0e016421ffd7db3599c52d476019d` |

### 第二十二批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/276d8787ad97aff0b827dfcd2dee9e47cfd346d6/reviews/FluidKinetics.json)比對 27 個候選。O2 和 G4 處理各區可取得的氧與葡萄糖，本批的輸入須改用同期間實際發生的轉移量。不得以供應上限或未用餘量自動抵銷舊欠。

- M4。給定肌肉需求份額 m ∈ [0,1]，其餘權重 wᵢ 非負且總和 S > 0。`MuscleShare.allocation` 以 wᵢ/S 套用 `BedGrant.regional_cap`，每個非肌肉區取得 wᵢ(1−m)/S，落在 [0,1−m]。這些份額合計恰為 1−m，加上 m 後為一。權重不必是血流份額。
- M5。以 mmol 計的 O、G、H 分別為氧化生成、糖解生成及水解的 ATP 量。`AtpRecovery.storage` 給出有號變化 Δ = O+G−H。若舊缺額 P ≥ 0 且 O+G ≤ H+P，則 0 ≤ max(Δ,0) ≤ P。採取氧化生成先支付當期水解的分配規則時，氧化回補 max(O−H,0) 不超過 O 及總回補 max(Δ,0)。未驗 ATP 生成效率或水解所用的供體是否足夠。
- O4。令 D 含恢復請求 R，實耗為 U，R 和 U 均在 [0,D]。單位統一為該期間的 mL STPD。`BedRecovery.fresh_deficit` 用 `RenalGlucose.threshold` 限定延後量 F = min(R,D−U)，證明新缺額 N = D−U−F = max(D−R−U,0)，且已服務的恢復量 R−F 在 [0,U]。若 D = R 且 U = 0，整筆請求延後而 N = 0，不再新增同一筆欠量。
- 抵扣。令 B 為期初氧欠量，A 為已確認且換算為氧當量的回補，0 ≤ A ≤ R−F，效率 e ∈ [0,1]。`BedRecovery.credit` 引用 `OxygenBalance.capped_credit`、`step` 及 `repayment_iff`。抵扣量 min(B,eA) 不超過 B、A 或 U。期末欠量加抵扣恰為 B+N。期末清零當且僅當 N = 0 且 B ≤ eA。從 ATP 換算氧當量需要獨立係數和實際轉移記錄。

## 第二十三批預作清單

先重用 `GasLedger.oxygen_four_stores` 的原生氧帳和 `BedUptake.minimum` 的攝取限制。跨界轉移採 `BedGrant.bank_balance` 同一邊兩端同量的條件，不能由全身總額相符推斷回流位置。查過既有匯出，NSForge 實數式預檢通過。先找 Mathlib 的絕對值與最大值恆等式及外部索引，只補以下連接。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| O5 `route-residual` | 同一氣體與同一已完成跨界步，動脈、靜脈誤差 a、v 各為末量減初量加預期抽取減預期回流，單位 mL STPD。驗 C = abs(a+v)、K = abs(a−v) 時 (C+K)/2 = max(abs(a),abs(v))，為零等價兩庫各自閉合。異號等量誤差不能僅查 C。 | 預期路由需另由拓撲指定。不證抽取來源、時間順序、氣體交換效率、組織分區及浮點誤差。 |

### 第二十三批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/3d53de7d540502f73e8d5ec213df2ac26f4543f6/examples/formal/route-residual.json) 交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。兩個輸入均用 mL STPD，必須由同一氣體、同一個已完成步驟的兩側殘差計算。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `route-residual.json` · RouteResidual (common, contrast) | `b0e0b2bc51f7d94c14710786a1f4326d9a63e3c70e27fb8d1323bdb66316f477` | `328730001d38a4530ba5d3f3a5454addf091e181d6219ffece891353ecd365da` |

### 第二十三批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/b3064dcaaeff080aa152e7e64ae7e87d1a6e392f/reviews/BloodGas.json)比對 10 個候選。`GasLedger.oxygen_four_stores` 核對原生交換的總量，`BedUptake.minimum` 限定攝取，`BedGrant.bank_balance` 以兩端同額轉移結帳。這些總量條件無法單獨識別跨界回流應進入哪個庫。

對動脈和靜脈分別以上一步原生交換完成時的量為起點，計算跨界後末量減起點量，加預期抽取，再減預期回流。令這兩個有號殘差為 a、v，令 C = abs(a+v)、K = abs(a−v)。`RouteResidual.worst` 利用 Mathlib 的 `two_nsmul_sup_eq_add_add_abs_sub`，對兩個誤差和它們的相反數各套用一次，證明 (C+K)/2 = max(abs(a),abs(v))，其值為零當且僅當 a 與 v 各自為零。

`RouteResidual.cancellation` 證明任意 a ≠ 0、v = −a 時 C 為零，最大殘差仍為 abs(a)。例如兩端分別多出和少掉 2 mL STPD 時，C = 0、K = 4，最大殘差為 2 mL STPD。預期抽取與回流須由獨立拓撲給定。若兩邊使用相同的錯誤路由作為預期值，這個檢查無法辨識。證明也沒有設定浮點容許誤差。

## 第二十四批預作清單

NSForge 已預檢兩式。已知 `MixedLevel.stock_bounds` 涵蓋混勻後取出且有正餘量的界，`source_bounds` 涵蓋混合濃度。先查 Mathlib 及既有匯出，只補共同載體與順序差異，不重證混合室平衡。體積以下均為 L，濃度為每 L 全血的 mmol 當量，量為 mmol。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| P4 `carrier-share` | 同一均勻腔，總量 X 非負，0 < f ≤ 1，0 ≤ Q ≤ V 且 V > 0。驗 X·(fQ)/(fV) = XQ/V 及供體界，完整排空與零抽取。 | 僅適用腔內與抽取血有相同正血漿分率 f。不能拿總血量取代局部異質的血漿供體。 |
| P5 `mixing-order` | V > 0，入口 F 非負，0 ≤ Q ≤ V+F，入口濃度 I 與原濃度 C 非負。驗 Q·(VC+FI)/(V+F) − QC = QF(I−C)/(V+F)，判定零差和正負方向。 | Q > V 時 QC 只是比較基準。排程差不作第二次轉移，不能由差值反推實際生物轉運。 |

### 第二十四批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/b2638af5e1a31bbd1be7a81eb06c4658bb008408/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要及 `formal.lean` 的 NSForgeExport。體積均用 L，量用 mmol。P4 的血漿體積與全血體積須先區分，P5 的兩個濃度都要換算到每 L 全血。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `carrier-share.json` · CarrierShare (draw, fraction, stock, volume) | `6cf5601d1db7dd5a8714e3a471998d5d2ecf5959bc95df41e2c68e767236d8df` | `7c2adcbc28a227378e5da70e0ee202109979d6921113fd1a57e3b3d0f5f40615` |
| `mixing-order.json` · MixingOrder (draw, incoming, inlet, opening, volume) | `26c4cb2c0b57102a5f9b3fef04415af8ec2932bec10d5b2c82062d45b29f0ef0` | `acdc4dcda7dffc2144362a98281fe85eff466d92df228bf485739ccb4259063b` |

### 第二十四批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/f98c9919e5b002e74ebeef8b3265aca1efd18f89/reviews/FluidKinetics.json)比對 25 個候選。先由既有混合定理取得濃度及非空餘量的供體界，另補全量排空及順序差。

- P4。若溶質存量 X ≥ 0，均勻腔體積 V > 0，抽取 Q ∈ [0,V]，腔內與抽取血的血漿分率同為 f ∈ (0,1]，`CarrierShare.withdrawal` 以 Mathlib 的 `mul_div_mul_left` 得 X(fQ)/(fV) = XQ/V。若 Q < V，取剩餘量 V−Q 和流出量 Q，直接沿用 `MixedLevel.stock_bounds` 得移出量在 [0,X]。Q = 0 時移出量為零，Q = V 時移出全量，不計算空腔濃度。若兩側血漿分率不同或為零，這個消去條件不成立。
- P5。腔內原有體積 V > 0、濃度 C，加入體積 F ≥ 0、濃度 I。取 0 ≤ Q ≤ V+F。`MixingOrder.contrast` 由 `MixedLevel.source_bounds` 得混合濃度 M = (VC+FI)/(V+F) 介於 C 和 I 之間，再以 P4 證明 0 ≤ QM ≤ VC+FI。與按期初濃度計算的差為 QM−QC = QF(I−C)/(V+F)。`direction` 證明差為零當且僅當 Q = 0、F = 0 或 I = C。若 Q、F 都嚴格正，差的正負與 I−C 一致。Q > V 時 QC 只用作代數比較。實際出帳僅記 QM，順序差不另作物質轉移。

兩式無法單獨確認混勻速度、血漿分率、抽取位置或跨膜選擇性。數值後端仍須分別核對體積和溶質庫的實際邊界收支。

## 第二十五批預作清單

NSForge 已預檢兩式並比對現有匯出。先重用 `HeatLedger.balance` 的人體內部熱交換抵消、`CapillaryHydration.mixed_step` 的定容混合與 `MixedLevel.source_bounds` 的混合界。另查 Mathlib 及外部索引。本批處理跨界抽取與回流不等時的熱容量。G、L 為回流及抽取的熱容量 J/K，均非負，I、T、R 分別為回流、抽取時核心與參考溫度，單位 K 且為正。

| 模型 | 前提與待驗結論 | 不涵蓋 |
|---|---|---|
| H7 `bypass-enthalpy` | 患者淨熱量 N = G(I−R)−L(T−R) J。參考溫度改變 s，N 改變 (L−G)s。與槽 L(T−R)−G(M−R)、膜血 G(M−I)+B 相加只剩外浴熱 B，M 為混合槽出口溫度。 | 抽回量不等時 N 並非單獨與參考無關。兩個端點必須用同一筆接受量。 |
| H8 `core-capacity` | 期初 C > L，期末 C′=C+G−L，其他淨熱 E 可正可負。驗 Δ=(E+G(I−T))/C′，C′(T+Δ−R)=C(T−R)+N+E 對每個 R 成立，僅抽血且 E=0 時 Δ=0，無其他熱時末溫介於兩端。 | 不證理想混合、生理熱參數、量測或機器精度。 |

### 第二十五批推導與重播

將 [NSForge 固定版本](https://github.com/u9401066/nsforge-mcp/tree/629e7273c8246ddd924bfb253df289e1986c7b20/examples/formal) 各檔交給同版 `nsforge derive`，比對輸入、模型摘要與 `formal.lean` 的 NSForgeExport。熱容量用 J/K，溫度用 K，各端輸送的焓及其他熱用 J。G 和 L 分別為同一時段實際回流和抽取的熱容量。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `bypass-enthalpy.json` · BypassEnthalpy (core, datum, gain, inlet, loss) | `6506d26b57b7cb45577577ed9cdff43e6b1d2db3af113c23af42a7125c5799cc` | `6617f116a706f4c6996f6086813b0947caa286b07ba7d6fc4a9e9abc2c211f50` |
| `core-capacity.json` · CoreCapacity (capacity, core, gain, inlet, loss, other) | `dc3e5cb0577efa58c40c67692e48ede24367106297af211540387e99bee9b4ca` | `9f2c0ed54e66c0cfbc51fa57bda5fcbccdf3f6d915bf6685e86f109e3d846f32` |

### 第二十五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/64386af99e6b9f01a56b3e261f6c212ecc189a51/reviews/FluidKinetics.json)比對 22 個候選。人體內部交換的抵消已有 `HeatLedger.balance`。本批只補跨界熱收支以及期初、期末熱容量不同的溫升。

- H7。回流溫度 I、抽取時的核心溫度 T 和共同參考 R 都為正。`BypassEnthalpy.reference_shift` 核對患者淨焓 N = G(I−R)−L(T−R)。參考改為正值 R+s，患者淨焓改變 (L−G)s，恰在 G = L 或 s = 0 時不變。槽出口溫度為 M，外浴熱為 B。`circuit_balance` 證明 N 加上槽的 L(T−R)−G(M−R) 及膜血的 G(M−I)+B，合計就是 B。前提是各端使用相同的實際接受量，且每筆熱量只入帳一次。
- H8。令期初核心熱容量 C > L，期末 C′ = C+G−L > 0，其他有號淨熱為 E。`CoreCapacity.energy_balance` 得溫升 Δ = (E+G(I−T))/C′，並證明 C′(T+Δ−R) = C(T−R)+N+E 對任意共同參考 R 皆成立。改變參考不會改變溫升。E 不能重複包含已記於 N 的回流或抽取熱。
- 當 E = 0，`mixing_bounds` 以 G/(C−L) 作為無因次接觸量，直接套用 `CapillaryHydration.mixed_step` 及其引用的 `MixedLevel.source_bounds`，得到末溫 T+Δ 介於 T、I 之間。僅抽取而無回流時 Δ = 0。若 C ≤ L，這個映射不適用。任意有號 E 下沒有給出溫度生理範圍保證。

此處未驗理想混合、血液比熱、實際浴槽輸熱、感測器時序及浮點求值。

## 第二十六批預作清單

C6 `anion-exchange`。NSForge 已預檢有理式與零交換界。重用 `CapillaryHydration.mixed_step` 和 `residual` 給出未交換前的兩相水合解 P、R。既有 `PhaseTransfer.donor_bounds` 可檢查已知非負出口時的氯交換，但不能預設此非負性。查 Mathlib 及外部索引後補以下義務。

- 每升全血計，血漿及細胞初始氯量為 U、V。令 0<a,b≤1 為各自的 1/(1+水合曝光)，g≥0 為交換曝光 L/mmol，P、R、U、V 非負。令 S=P+R+bU+aV，Δ=1+2gS+g²[(P+R−bU−aV)²+4(aR+bP)(U+V)]。匯出的 discroot 須另證為 √Δ。
- 驗 J=2g(RU−PV)/(1+gS+√Δ) 是 J=g[(R−bJ)(U−J)−(P+aJ)(V+J)] 的唯一四庫非負解，包含 a=b 及 g=0。正向為細胞釋出碳酸氫根及取得等量氯。核對兩相的水合與交換收支、總氯守恆和淨水合量等於總碳酸氫根變化。
- 只涉及固定候選水量與反應目標的一次混合接觸。不證肺膜、酸鹼和水的整體聯立解、動力學常數或浮點精度。

### 第二十六批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/80e8c6063424ae5537fa88d68f9add03ff663a9d/examples/formal/anion-exchange.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。各庫與轉移量均為 mmol/L 全血。cell、inside、outside、plasma 依序對應 R、V、U、P。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `anion-exchange.json` · AnionExchange (a, b, cell, discroot, g, inside, outside, plasma) | `3a4a5b26521a30ef5f640c6fb73b7a44b7483a739341fd62ce8a0547599a32e1` | `25867cb688bb6ea708c2a98a5b2cf404fc2722f6b82330ba17891561b3431d92` |

### 第二十六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/8bfcd3e5b48e31da05b1342d2a19dc6a71ff4c0c/reviews/FluidKinetics.json)比對 40 個候選。上游兩室總量守恆本身無法選出可行根。若直接把交換後的碳酸氫根量當作 `PhaseTransfer.donor_bounds` 的正反向係數來源，會先假定待證的非負性。

- `AnionExchange.feasible_root` 取區間 [max(−P/a,−V), min(R/b,U)]。零在此區間內，左右端各耗盡一個反向或正向供體。交換方程的連續殘差在兩端分別非正、非負，套用 `intermediate_value_Icc` 得到四庫皆非負的解。
- `closed_form` 令 L = 1+gS。由 `discrim_eq_sq_of_quadratic_eq_zero` 得 Δ = (L+2g(a−b)J)²。平方內的量等於 1+g[(P+aJ)+(R−bJ)+b(U−J)+a(V+J)]，至少為 1。故 `Real.sqrt_sq` 選出同一分支，即使 g = 0 或 a = b 仍適用。
- `unique_solution` 將 discroot 固定為 √Δ，核對匯出的前提與等式，並證明所有可行解皆等於匯出值。匯出值本身就是可行解。這不允許任選一個 ≥ 1 的數作為 discroot。
- `phase_balance` 取兩相曝光 ep、er 非負，a = 1/(ep+1)，b = 1/(er+1)。將 `CapillaryHydration.mixed_step` 分別用於非負初值 p、r 與目標 tp、tr 得 P、R，兩者非負。`residual` 的差值及極限只適用於這一步。對上式求得的有號 J，末量 Bp = P+aJ、Br = R−bJ。各相碳酸氫根與氯的合量變化分別等於 Rp = ep(tp−Bp)、Rr = er(tr−Br)，總氯不變，總碳酸氫根變化為 Rp+Rr。各相反應量可為負，J 不另計為外源碳。

僅驗固定目標、固定水量下的一次局部接觸，未識別相間溶解氣通量，未驗整體平衡、參數或數值精度。

## 第二十七批預作清單

W4 `erythrocyte-transit` 已由 NSForge 預檢縮放殘差，輸出 mOsm/L。先重用 `TissueWater.relaxation_fraction`、`step_admissible`、`solves_transfer`、`water_conserved` 及 `positive_volumes`。比對既有定理、Mathlib 與外部索引，僅補座標等價和出口方向。

- 令參考血漿水 p 和紅血球水 r 為正，W=p+r，以每升全血計。入口座標 v、候選出口 u。兩相體積為 wp(x)=p(1−xr/W)、wr(x)=r(1+xp/W)，入口與出口皆為正。出口因子 Ep=wp(u)/p、Er=wr(u)/r。當次有效滲透濃度 I、O 為細胞和血漿各自的 mOsm/L 相水，皆正。令 ni=wr(u)I、ne=wp(u)O，N=ni+ne。
- 驗匯出值 (1−α)N(u−v)−α W Er Ep(I−O) 為零，恰等價於 wr(u)−wr(v)=TissueWater.Shift.NSForgeExport.value α ne ni (wp v) (wr v)。連結兩相反向轉移及正性。α=0 時 u=v，α=1 時 I=O，0<α<1 時核對水流方向與出口濃度差。
- 有限接觸用 α=t/(t+τ)，非負秒數與正時間常數。這是朝有效等滲水份額的鬆弛假設。證明只針對給定候選量，不推論含非理想滲透物、兩相水合、氣體的聯立解存在唯一或人體時間常數。

### 第二十七批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/a3416fa39388c74a61e0f4cbf0ba55776990ac20/examples/formal/erythrocyte-transit.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。cell、plasma、pool、water 依序對應 Er、Ep、N、W。prior、trial 分別為 v、u。各相水量以 L/L 全血計，pool 以 mOsm/L 全血計。inside、outside 以各自相水的 mOsm/L 計。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `erythrocyte-transit.json` · ErythrocyteTransit (alpha, cell, inside, outside, plasma, pool, prior, trial, water) | `64e106ed0a7f99c62aac9dd44b46c0f48676ac6a45afb12f69a14781ba89e121` | `b08cfcc39f61d587d82e611b247ad09257fcac98fa7ab9c2b4f00915a8fe1384` |

### 第二十七批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/8106b27c07a97f27840f462b7ba0e94777439200/reviews/FluidKinetics.json)比對 13 個候選。W1 已有 `TissueWater.relaxation_fraction` 及 `step_admissible`。直接取 t ≥ 0、τ > 0、正的入口相水和正的候選有效量，即可取得 α ∈ [0,1) 及水移匯出的前提。上游兩室總量守恆未指定這些座標及有效量。

- `ErythrocyteTransit.coordinate_iff` 同時核對兩份匯出的前提、W4 原式及座標換算。設 D 是 W4 匯出殘差，d 是 W1 水移量，c = rp/W > 0。引用 `TissueWater.solves_transfer` 得 cD = N[wr(u)−wr(v)−d]。由 N > 0，兩個零點條件等價。
- `phase_volumes` 從細胞水增加 d 推得血漿水減少 d。沿用 `TissueWater.positive_volumes` 及 `water_conserved` 得兩相皆正、合計 W。d = c(u−v) 是相對入口的有號水移量。以參考量 r 為基準的變化 wr(u)−r 只有在 v = 0 時才等於 d。
- `outlet_direction` 核對每個零點。當 0 < α < 1 時，u−v 與 I−O 的正負和零點相同。這裡比較出口濃度，W1 的 `transfer_direction` 用入口相水作分母。α = 0 得 u = v，α = 1 得 I = O。後者是理想等滲端點，有限正 τ 與有限 t 下不會到達。

每次更換候選點都須重新計算 ni、ne，不能將其視作跨步守恆的物質庫。此處未驗聯立解、時間常數的生理來源、浮點誤差或求解器收斂。

## 第二十八批預作清單

C7 `venous-cohorts` 已預檢。先核對 `CarrierShare.withdrawal` 的同庫抽取及 `MixingOrder.contrast` 描述的時序差異。這裡每個子步都先從步初混勻的庫抽取，才加入當列的新量。勿重證單次比例扣帳。

- 期初來源剩餘量 O、之前各列加入的剩餘量 A 與本列新量 F 皆非負，以 mmol 計。留存比例 r∈[0,1]，匯出末量 rO+rA+F，本次移出 (1−r)(O+A)。連回已有的同庫抽取。正體積 V 時 r=1−D/V，D 是實際抽取體積。空庫僅允許 O=A=D=0，此時可設 r=1。
- 優先重用 Mathlib 及現有索引，補任意有限序列的兩來源拆帳。舊來源末量是期初量乘各列留存比例的積。新來源每筆只受之後各列的抽取。核對來源非負、可加性與末量加累計移出等於期初加累計流入，包含空序列與完全抽空。區分先加入後抽出的反例。
- 僅適用指定的同一份實際轉移時序與被動混勻物質。分相反應須分開記錄。此證明不保證非線性化學反應可先混合再求解，不驗證循環參數、設備資料或浮點精度。

### 第二十八批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/db9010425703627e661a7713b22d988d7fbd060a/examples/formal/venous-cohorts.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。earlier、fresh、kept、opening 依序對應 A、F、r、O。O 和 A 都是本列開始時仍留在庫中的量。F 是本列抽取完成後才加入的量。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `venous-cohorts.json` · VenousCohorts (earlier, fresh, kept, opening) | `67c802d1d34ace5873e020b22fdcc577fb48a8a600b9d3d69f4d753744f4f4d7` | `1153529539467b4d2bfae1beb93a1d76ac46bad0e730e185ed97e28bfeaf05b4` |

### 第二十八批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/3aba1e6860880de00cdcf1c706890a7d568fb999/reviews/FluidKinetics.json)比對 20 個候選。上游兩室質量平衡未指定同一庫先抽後入時每批來源的留存。以下只適用被動混勻的同一種物質。

- `VenousCohorts.withdrawal_map` 取正體積 V 及實際抽取量 0 ≤ D ≤ V。令 r = 1−D/V，直接引用 `CarrierShare.withdrawal`，得 (1−r)(O+A) 等於同庫抽取量，介於 0 與 O+A。V = 0 時要求 O = A = 0，且必有 D = 0。此時用 r = 1 的空庫約定，數值實作需顯式分支。
- `row_balance` 核對匯出原式。末量由 rO 與 rA+F 組成，兩者及移出量皆非負。若整庫抽空，僅留下 F。
- `sequence_balance` 依時間順序歸納任意有限序列。期初來源餘量為 O 乘所有 r 的積。先前加入部分為 A 乘同一積，另加每筆 F 乘該筆之後所有 r 的積。從期初開始時設 A = 0。空序列的積為 1、流入與移出均為 0。`ledger` 的兩個來源非負，兩者和等於 `joined` 用匯出式逐列重播的單庫末量。再加非負的累計移出量即得 O+A 加累計流入。
- `order_counterexample` 連回 `MixingOrder.contrast` 和 `direction`。當抽取和流入體積皆正且兩端濃度不同，先混後抽的末量必定不同。例如庫內 1 L 無溶質，抽 1 L，再加含 1 mmol 的 1 L 流入，末量為 1 mmol。若流入先混勻才抽走 1 L，末量為 0.5 mmol。

每列留存比例須來自同一份實際體積時序。未驗時序資料、反應物質先混後算的有效性、設備或數值精度。

## 第二十九批預作清單

C8 `base-excess` 已預檢。查過 AcidBase 的 `ionRatioAcid` 與 `ion_ratio_acid_pos`，可重用於酸解離比值。未見同版全血及標準鹼剩餘的證明。參照 [Siggaard-Andersen 教材](https://siggaard-andersen.dk/OsaTextbook.htm#VSEqn)，同份成人 37 °C 血樣共用一個實數核心。

- 令 h=fraction·hb，F=1−(1−ratio)h/cell。輸出 B(h)=F·(bicarb−reference+(beta+slope·h)(ph−phref))。hb 是總 Hb 鐵位點濃度，bicarb 是血漿報告值。cell=21、reference=24.5、beta=7.7、slope=2.3、ratio=0.57、phref=7.40。全血及標準量分別代入 fraction=1 及 0.33，同時替換兩處 h。
- 先查索引及 Mathlib。接回匯出式，證明正分母下的唯一性、在 0≤hb≤cell、0<ratio≤1、0≤fraction≤1 時 ratio≤F≤1、參考點歸零、固定 pH 時的碳酸氫鹽增量與兩種稀釋的差式。完全氧合全血另減 0.3·He·(1−s)，He 為有效鐵位點濃度，s 為功能飽和度，核對符號與界限。
- 本項不證明 37 °C 樣本重建、Henderson–Hasselbalch 常數、測量可靠度、異常 Hb 的化學或臨床用途。不得以報告量回寫血液庫。

### 第二十九批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/c37e8ca042ec542b3f8b5dac8efc5f71d6885456/examples/formal/base-excess.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。報告值以 mmol/L 計。使用前須將血紅素換成鐵位點的物質量濃度。不得直接套用氧含量式的 g/dL 數值。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `base-excess.json` · BaseExcess (beta, bicarb, cell, fraction, hb, ph, phref, ratio, reference, slope) | `97704ae22242eb5ffc5ced8d9f58d7190bc5e6d9c065c56711756043794b3beb` | `d0809cc0b043f0eee8ce742fb64295a902e99437ba2032d01028c1448c7c2233` |

### 第二十九批判讀

[查重審查](../reviews/BloodGas.json)比對 12 個候選。酸解離比值與氧含量各自有不同的自變數，兩者都不能代替這個報告量。上游兩室質量平衡也未涉及其校正公式。以下為給定血樣數值的實數恆等式。

- `BaseExcess.unique_value` 以正的 cell 消去乘數，證明匯出值為原式的唯一解，並化為預作清單的 B(h)。`factor_bounds` 套用匯出前提得到 0 < ratio ≤ F ≤ 1。
- `reference_response` 證明 bicarb = reference 且 ph = phref 時 B = 0。固定其他輸入，血漿碳酸氫鹽增加 d，報告值增加 Fd。實際報告仍需檢查前後輸入均滿足匯出前提。
- `dilution_difference` 令 h₁ = f·hb、h₂ = g·hb、z = ph−phref。兩值之差 B(h₁)−B(h₂) 等於 (h₁−h₂)[slope·z−(1−ratio)/cell·(bicarb−reference+(beta+slope·(h₁+h₂))z)]。取 f = 1、g = 0.33 可比對全血與標準值。兩處都須替換 h，僅對最終結果乘 0.33 一般不成立。
- `oxygenation_bounds` 取有效鐵位點濃度 He ≥ 0、功能飽和度 s ∈ [0,1]。完全氧合修正後的全血值介於 B(hb)−0.3·He 與 B(hb)，當且僅當 He = 0 或 s = 1 時等於未修正值。這一步另用 He，未以總 Hb 代替。

上述證明未確立教材常數、樣本或測量的可靠度，也未提供異常血紅素、酸鹼狀態或臨床處置的判定。報告量不參與血液庫收支。

## 第三十批預作清單

P6 `phosphate-charge` 已預檢。[既有 P2](https://github.com/u9401066/nsforge-mcp/blob/c37e8ca042ec542b3f8b5dac8efc5f71d6885456/examples/formal/plasma-phosphate.json) 提供混勻後的總濃度。先查 AcidBase 的單步解離比、混合與加權平均定理，重用濃度及正性結果。此處需要同一氫離子濃度下四種磷酸物種的電荷差。

- 氫離子濃度 h 與三個表觀解離常數 K₁、K₂、K₃ 同單位且嚴格為正。四個權重依序為 h³、K₁h²、K₁K₂h、K₁K₂K₃。令 z 為對 0、1、2、3 的加權平均。匯出值為 z·(current−baseline)，單位是 mmol 負電荷當量/L，可為負。
- 查重後只補必要定理。核對正分母下唯一解、四個非負物種的總濃度與逐級質量作用關係、0<z<3、同濃度歸零及增量方向。若有現成加權平均引理則直接用。另確認 h 上升時 z 下降，讓同濃度不同酸度的接線可以查驗。
- [Figge–Fencl 模型](https://acid-base.org/index.html)的固定常數只是代入例。基準及現況必須共用同一 h，避免重複計入基準緩衝。未驗證溫度校正、活度、結合、體積投影、求根收斂或臨床用途。

### 第三十批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/8fff70537fa2cad33b75dd169c9590a456405f70/examples/formal/phosphate-charge.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。baseline 和 current 為 mmol/L，h 與 K₁、K₂、K₃ 皆為 nmol/L。定理用 a、b、c 依序表示三常數。匯出位置在 h 之後依序是 a、c、b。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `phosphate-charge.json` · PhosphateCharge (baseline, current, h, kone, kthree, ktwo) | `128e937b89860c5030f7d5c98213129e3b277e913208d7c69829b6e3d1b93e0e` | `9451f80cd3a4a65c23ee4122effbce6a23cd0da75e440e233dfa6982aefa1219` |

### 第三十批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed91a497decc37c2e198de6893d933ff96baae13/reviews/FluidKinetics.json)比對 20 個候選。既有 `ion_ratio_acid_pos` 僅處理單一解離比。上游兩室質量守恆不含化學配分。P2 的 `MixedLevel.balance` 可給混合後的非負總濃度，`stock_bounds` 可核對實際留存的量。須匹配體積與濃度單位才可接至 P6。

- `PhosphateCharge.unique_value` 令 D 為四個權重之和，N 為各權重乘其負電荷數之和，z = N/D。由 D > 0 得原方程唯一解 z·(current−baseline)。正值代表增加的負電荷當量，不能再把基準的負電荷算入增量。
- `speciation` 對任意非負總濃度 T 令各物種濃度 p₀ 至 p₃ 等於各自權重乘 T/D。將前三個權重之和及末權重代入 `MixedLevel.balance`，得到非負尺度及四者合計 T。另驗 h·p₁ = a·p₀、h·p₂ = b·p₁、h·p₃ = c·p₂，以及 p₁+2p₂+3p₃ = zT。這些關係也涵蓋 T = 0。
- `charge_bounds` 用 `MixedLevel.source_bounds` 限制中間兩個物種的加權平均，再利用正的端點權重得 0 < z < 3。因此匯出值與 current−baseline 同號，且恰在兩者濃度相等時歸零。
- `hydrogen_antitone` 固定 a、b、c，對任意 0 < x < y，將 N(x)D(y)−N(y)D(x) 分解為 y−x 與正多項式的積，得 z(y) < z(x)。在兩個不同酸度下比較同一正總濃度的絕對負電荷量，須各算一次 zT。單次 P6 增量則必須在同一候選 h 下求值。

未驗常數的生理適用性、酸鹼聯立求解、體積投影、活度、結合與測量誤差。

## 第三十一批預作清單

R6 `renal-capacity` 已預檢。已有 `BedUptake.minimum` 可把非負需求與可用量合成實際濾過量，`RenalBalance.step` 已處理回收與排出。先查重，只補同一股血液的總 Hb、紅血球體積及腎血漿供應之間的關係與組合界限。

- 同一步實際穿過全身血管床的全血 B（mL）和總 Hb 質量 H（g），配對相同來源。MCHC 換算成 ρ（g/mL）。B≥0、ρ>0、0≤H≤ρB。腎份額 s 和指定濾過分率上限 u 皆在 [0,1]。腎血漿 Q=s·(B−H/ρ)，濾過上限 A=uQ。
- 核對匯出式的唯一解，0≤A≤Q≤sB。令 G 是本步要求的濾過量（mL），G≥0。重用現成最小值定理取 F=min(G,A)，再連回既有腎回收定理，驗證排出≤F≤Q、零供應無濾過、要求量等於實際量加未滿足量。若已證最小值或回收端點，直接引用。
- u 必須有來源，不給通用正常值。H 應含同一股血所有被計量的 Hb 物種。此處不驗證灌流分布、MCHC、GFR 自我調節、分泌、酸生成或臨床適用性。

### 第三十一批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ac81e00ce484f1a9e23197bc10fb86738884689d/examples/formal/renal-capacity.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。blood、density、hb、limit、share 依序為 B、ρ、H、u、s。B 以 mL 計，H 以 g 計，ρ 以 g/mL 計。若 MCHC 原為 g/dL，需除以 100 換算。B 與 H 取同一步、同一股實際通過的全血。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `renal-capacity.json` · RenalCapacity (blood, density, hb, limit, share) | `84e8788370b571e5cfc4f1fd4f1046895feb38b076ec1b2927c587d5c3445dba` | `90b4f8f57a5dddc8b3c270aaef8a491e4ef0b329876723719bad43b988a48711` |

### 第三十一批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/3541630093fbaf18b05a41996d1a6583758765b6/reviews/FluidKinetics.json)比對 17 個候選。既有 `renal_cl_scales_gfr` 假定 GFR 已知。上游兩室質量守恆也未提供用總 Hb 求可用血漿的關係。R6 僅新增兩個銜接命題。

- `RenalCapacity.plasma_bounds` 由 H ≤ Bρ 與 ρ > 0 得 0 ≤ H/ρ ≤ B。有效腎血漿供應 Q = s(B−H/ρ)，匯出值 A = uQ 是原方程的唯一解，且 0 ≤ A ≤ Q ≤ sB。A 恰在 u = 0、s = 0 或 H = Bρ 至少一項成立時歸零。
- `filtration_balance` 將 `BedUptake.minimum` 的需求與上限分別取為 G、A，差值取 |G−A|，得到 F = min(G,A)。未滿足量 G−F 非負，與 F 相加即為 G。若來源 G 是體積速率，必須先按同一時段積分成要求量。
- 令回收分率 f ∈ [0,1]。直接以 Q 為可用量套入 `RenalBalance.step`，排出量 E 滿足 0 ≤ E ≤ F ≤ Q，且剩餘 Q−E = (Q−F)+fF ≥ 0。Q = 0 時 F 與 E 皆為零，全部 G 未滿足。f = 0 或 1 時的排出量沿用 `RenalBalance.endpoints`。

這些收支以每步 mL 為單位。未驗灌流比例、濾過分率來源、血紅素分布、腎調節、分泌或臨床效度。

## 第三十二批預作清單

R7 `urinary-potassium` 已預檢。先查 `RenalCapacity.filtration_balance`、`RenalBalance.step`、`BedUptake.minimum` 及 `CitrateCharge.neutral_removal`。此批聚焦同一份尿液的鈉、鉀與氯，不能為新增的鉀再扣一次氯。

- 同一時段排出量均為非負 mmol。氯為 L，鉀為 K，碳酸氫根為 b，未配對枸櫞酸為 f，配鈣枸櫞酸為 p。假設 K≤L，求鈉量 N 使 N+K+2p=L+b+3(f+p)。核對匯出式、唯一解及非負性。
- 濾過 KCl 與 NaCl 共用同一份氯。當鉀濃度不超過氯時，先分 KCl，剩餘氯才配鈉。未回收的 KCl 與 NaCl 分別為 U、S。另有遠端交換量 J，由非負請求、S、未濾過血漿能提供的 K 和可動用的鉀庫扣除全部濾過鉀 T 後的餘量共同限制。重用可用定理驗證 L=U+S、K=U+J、N=S−J+b+3f+p、供體界與交換不增加氯。無可用供給時 J 為零。
- 這是假定一比一陽離子交換的收支模型。未證明具體轉運蛋白、激素、細胞內外轉移、尿液量、酸鹼代償或臨床效度。

### 第三十二批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/6ad5b66c72afa51019fa3d9bad8a3c67fe8d6197/examples/formal/urinary-potassium.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。bicarbonate、chloride、free、paired、potassium 依序為 b、L、f、p、K，全部採用同一步實際排出的 mmol。NSForge 說明中 M−L 的 L 指全部濾過鉀，此處改記為 T，以便與氯量 L 區分。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `urinary-potassium.json` · UrinaryPotassium (bicarbonate, chloride, free, paired, potassium) | `81e1c85fb8a5ddd8dbb5424ac48eac46ff37de44c7533f7704def83288fd9ad6` | `affcf0f66e8a9fa0b41d2c5fc7f838638bb5434587cbde62e5305780a46eeec1` |

### 第三十二批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/6bbccc9292ab51f1f60de552ae41ad83f605d5dc/reviews/FluidKinetics.json)比對 13 個候選。上游兩室總量守恆未限定離子配對與供體。本批只驗同一份尿液的電荷與物質收支。

- `UrinaryPotassium.charge_balance` 得唯一的鈉量 N = L−K+b+3f+p。當 0 ≤ K ≤ L 且其他排出量非負，N 非負。對排出的枸櫞酸部分套用 `CitrateCharge.neutral_removal`，配鈣的 p 每 mmol 僅配 1 mmol 鈉。K = L 時 N 只剩 b+3f+p。
- `filtered_split` 從 `RenalCapacity.filtration_balance` 取 0 ≤ F ≤ Q，將濾過量 F 及腎血漿量 Q 由 mL 換為 L。令鉀、氯濃度 k、l 以 mmol/L 計且 0 ≤ k ≤ l。全部濾過鉀 T = Fk，先配等量氯，僅餘 F(l−k) 可配鈉。以各自的回收分率套兩次 `RenalBalance.step`，得未回收的 U、S 非負。U+S 加兩路回收量恰為 Fl。未濾過血漿最多再供應 D = (Q−F)k。
- `distal_exchange` 要求可動用的鉀庫 M ≥ T，保留全部 T，即使已有回收也不在同一步重用。以非負請求 R 和上述 D 代入 `BedUptake.minimum` 得 J = min(R,S,D,M−T)。因此 T+J ≤ M，實際排鉀 K = U+J ≤ M，且 K ≤ U+D ≤ Qk。當且僅當 R、S、D、M−T 至少一項為零時，J 為零。若 M < T，須先處理濾過量與庫存的不一致，這個證明不適用。
- 一比一交換把 S 改為 S−J，且 K+(S−J) = U+S = L。鈉量因此為 S−J+b+3f+p。交換不增加排氯，供體界與離子配對也不保證所有來源庫的鈉、鈣或緩衝物質都足夠。

未驗證具體轉運機制、調節反應、尿液體積、濃度校正或臨床效度。

## 第三十三批預作清單

C9 `tissue-kcl` 已預檢。參考 [UniProt Q9UP95](https://www.uniprot.org/uniprotkb/Q9UP95/entry) 及 [RHEA:72427](https://www.rhea-db.org/rhea/72427) 的電中性 K⁺、Cl⁻ 同向轉運。以下速率律是指定的教學近似。先查 `PhaseTransfer.donor_bounds` 及 `TissueWater.relaxation_fraction`、`TissueWater.water_conserved`，沿用既有的供體及水量界限。

- 細胞內 K、Cl 量 a、b，間質 K、Cl 量 c、d 皆為非負 mmol。令 N=a+b+c+d>0，r=Ve²/(Vi²+Ve²)，q=1−r，α=dt/(τ+dt)∈[0,1)。固定體積下 D=rab−qcd，J=αD/N。正值表示由細胞轉至間質，各搬一份 J。四個庫皆空時單獨定義為零轉移。
- 核對匯出式、兩物種各自的供體界、物質守恆與每側 K−Cl 不變。細胞與間質的理想有效滲透粒子因本步改變 −2J、+2J。核對交換內外及相應體積時 J 反號。
- 固定體積下證明驅力不跨過平衡，且絕對值不增。後續移水使用新粒子數，體積改變後須重新求驅力。此性質不保證跨水步單調。未驗證活度係數、組織轉運參數、主動泵、器官分布、浮點精度與人體效度。

### 第三十三批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/5109fdf2f357f6a5aa8b581cb80edc49d6f2e1c9/examples/formal/tissue-kcl.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。內外各自先傳入 Cl 再傳入 K，故匯出參數依序為 α、b、a、d、c、r。J 以 mmol 計，正值表示兩種離子各從細胞轉往間質 J mmol。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `tissue-kcl.json` · TissueKCl (fraction, innerCl, innerK, outerCl, outerK, weight) | `b1b9cd64087f5f40fb0476c1ce8e7a3ee49dd2d6269cd3e6e73a7887787f3869` | `d31fd03db4f2ffc5212edb77c008b25487b95326e364824bca7826891205be4e` |

### 第三十三批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/558ea595e6d8296a0b68c1393817963dc4c89787/reviews/FluidKinetics.json)比對 26 個候選。上游兩室質量守恆沒有要求兩種物質同向等量轉移。C6 的陰離子反向交換及 R7 的尿鉀替換也不適用於此步。

- `TissueKCl.geometry` 在細胞與間質體積 Vi、Ve 皆為正且同單位時，取 Ve²、Vi² 套用 `TissueWater.relaxation_fraction` 的比例界，得 0 < r < 1。交換體積後權重為 q = 1−r。同一比例定理給出非負接觸時間與正時間常數下的 0 ≤ α < 1。
- `exchange` 以 N = a+b+c+d 區分兩種情形。N > 0 時核對匯出前提、原式及 J = αD/N。N = 0 時四庫皆空，`transfer` 明確回傳零，避開匯出的非零分母要求。對調庫與權重時 J 反號。
- `balances` 令 B = N−α(rb+qd)。由 rb+qd ≤ N 及 α < 1 得 B > 0。取供體 a、接收庫 c 與正反向曝光 αrb/B、αqd/B，套 `PhaseTransfer.donor_bounds` 得 −c ≤ J ≤ a。交換 K、Cl 的角色再套一次得 −d ≤ J ≤ b。兩側四個末量皆非負，鉀與氯各自守恆，各側 K−Cl 不變。若將兩個離子各視為一個理想滲透粒子，細胞與間質粒子量分別改變 −2J、+2J。
- `no_overshoot` 令 X = a+b−J、Y = c+d+J。供體界保證兩者非負且 X+Y = N。固定體積下，更新後驅力為 D·[1−α(rX+qY)/N]。括號內的係數大於零且至多為一，因此驅力保號、零點不變、絕對值不增。

若接續 W1，須以更新後的完整有效粒子量核對正性，再引用 `TissueWater.water_conserved` 及 `positive_volumes`。移水後體積及權重已變，必須重新計算 D。這些定理未驗證實際轉運速率、活度、主動幫浦或跨步收斂。

## 第三十四批預作清單

R8 `renal-parent` 已預檢。核對 [Li 等，式 1](https://doi.org/10.1002/psp4.13254) 的無分泌濾過模型。先查 `CarrierShare.withdrawal`（取 stock=M·f、draw=F、fraction=1）、`RenalCapacity.filtration_balance`、`UnboundFraction.as_level` 和 `RenalBalance.step`，沿用已證的抽取界。新增重點是同步移除水和原形藥時總濃度變化的方向。

- 母藥量 M≥0 μmol，血漿量 V>0 mL，已濾過水量 F 及實際尿水 W 滿足 0≤W≤F≤V 且 W<V。游離比例 f 和有效回收率 r 各在 [0,1]。H=M·f·F/V，回收 rH，尿排 U=(1−r)H。核對 0≤U≤H≤Mf≤M 與母藥收支。
- 核對匯出式 Δ=(M−U)/(V−W)−M/V，單位 μmol/mL。M>0 時濃度上升、相等、下降分別由 W 與 f(1−r)F 的大小判定。M=0 時另列。這個判準限於單一濾過子步與總濃度。
- 記錄 W=0 時尿濃度未定義，實際載體須排除無水而有尿排。游離比例由步前水相決定，不能以中性比例代替。模型未驗證特定藥物回收率、分泌、pH、代謝物或臨床適用性。

### 第三十四批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/20a2a58559f7474ac57e23f36b16ee116ac77233/examples/formal/renal-parent.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。匯出參數依序為 M、F、f、r、W、V。M 以 μmol 計，F、W、V 以 mL 計，變化量是血漿總母藥濃度的差，單位 μmol/mL。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `renal-parent.json` · RenalParent (amount, filtered, free, recovery, urine, volume) | `0a65ae009c8b800665d3953508a0c800be3ba38c4e8ef68ced13c3b50c466c2a` | `106c5958d46d304d8089ec2622ad57a0ac4a05cd4270f24836453dca9da20297` |

### 第三十四批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/6f40ade911db55df880513abf55dc130647f9ba6/reviews/FluidKinetics.json)比對 21 個候選。上游兩室總量守恆及腎清除隨 GFR 變化的命題未指定尿水移出後的濃度分母。R6 的 `RenalCapacity.filtration_balance` 可提供 0 ≤ W ≤ F。另須核對 F ≤ V 及 W < V，不能將每步通過的血漿量直接當作庫存 V。若採 L3 的結合平衡，可從 `UnboundFraction.as_level` 取得 f 的範圍。游離與未離子化是不同條件。

- `RenalParent.mass_balance` 將 M·f、F、1、V 分別代入 `CarrierShare.withdrawal` 的庫存、抽取體積、載體比例和庫體積。再以 H 及 r 套用 `RenalBalance.step` 得 0 ≤ U ≤ H ≤ M·f ≤ M。餘量 M−U = (M−H)+rH，且餘量加 U 等於 M。U 恰在 M、f、F 至少一項為零或 r = 1 時歸零。
- `concentration_change` 確認末血漿量 V−W 為正、末總濃度非負，且匯出值等於 (M−U)/(V−W)−M/V，亦等於 M[W−f(1−r)F]/[V(V−W)]。
- `direction` 當 M > 0 時，若 W 大於、等於、小於 f(1−r)F，總濃度依序上升、不變、下降。若 M = 0，濃度變化恆為零。即使母藥量下降，總濃度也可能因失水而上升。

W = 0 時不能報告 U/W。血漿差式在此仍有定義，但實際尿液載體必須排除 W = 0 且 U > 0 的組合。未驗證藥物回收參數、主動分泌、pH 依賴、代謝物及臨床效度。

## 第三十五批預作清單

N5 `endplate-shift` 已預檢。核對 [Jonsson 等，PMID 16571968](https://pubmed.ncbi.nlm.nih.gov/16571968/) 的肌型受體活化與失敏，以及[骨骼肌鈉通道穩態失活](https://pmc.ncbi.nlm.nih.gov/articles/PMC1464511/)。局部游離暴露為外給。實驗 EC50 不能直接填入單位點 Kd。

- 優先沿用 `JunctionState.implicit_step`、`recovery_only`、`fast_product`。持續活化比例 o∈[0,1] 以 entry=k·o 驅動慢不可用率 s。以新慢態計 w=g·o·(1−s)，g≥0 為電導比。Erev−Vrest=span≥0 mV。核對電流平衡 ΔV=w(span−ΔV)，匯出式、範圍、零驅動及慢失敏增強時位移不增。查 `MixedLevel.source_bounds` 的對位，避免重證一般加權平均。
- h(V)=1/(1+exp((V−Vhalf)/slope))，slope>0。核對相對可用率 q=h(Vrest+ΔV)/h(Vrest) 在 (0,1]，再以 q 作 fast 可用分率。若激動劑洗出、慢態仍正，膜可回到基線而 q(1−s)<1。
- 只核對局部穩態、指定有效開放比例及離散慢態。未證明人體藥動學、刺激後肌力、臨床分期、逆轉或有限精度。

### 第三十五批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/a67890389beaa711dda36bebd9ad7825d1441229/examples/formal/endplate-shift.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。gain、opening、slow、span 依序為 g、o、更新後的 s、Erev−Vrest。位移、電壓及正斜率參數共用 mV。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `endplate-shift.json` · EndplateShift (gain, opening, slow, span) | `3fb9e1fad7dedd7c2406d4a0b5f541d876b3902b296635aa4cc2ea81528c1924` | `9657fc26ace6e1c81bf5ee5d3ce6d82d74894876022f238d78f95d9db686de6c` |

### 第三十五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/326f64eb13a5aff4136d36eb62887705850c98c9/reviews/Nociception.json)比對 22 個候選。取權重 1、w 及兩端值 0、span，`MixedLevel.source_bounds` 的平均可寫為 span·w/(1+w)。同一模組已有 `ChemoReserve.recruitment` 提供此界與零點，直接引用即可，無須跨檔載入另一個混合定理。

- `EndplateShift.current_balance` 證匯出分母等於 −(1+w) 且非零。套上述曲線得 ΔV = w(span−ΔV)，且 0 ≤ ΔV ≤ span。當且僅當 span、g、o 任一為零或 s = 1 時位移為零。
- `slow_attenuation` 比較相同 g、o、span 的兩個慢態。慢不可用率較高時，位移不會增加。未限制其他參數同時改變的情形。
- `availability` 用 `JunctionState.implicit_step` 按進入率 k·o 推進慢態，k、恢復率與時間步長均非負。將更新後的 s 代入位移，以指數單調性得 0 < h(Vrest+ΔV) ≤ h(Vrest)。取比值 q 套 `JunctionState.fast_product` 得 0 ≤ q(1−s) ≤ q ≤ 1。
- `washout` 若 o = 0，引用 `JunctionState.recovery_only` 得 s = prior/(1+dt·recovery)。先前慢態為正時，有限步後仍有 0 < s ≤ prior。此時 ΔV = 0、q = 1，但 q(1−s) < 1。

局部開放比例是輸入。上述證明沒有從暴露或劑量推導開放比例，未驗證藥動學、肌力或臨床分期。精確實數的指數正性也不保證浮點直接求比值的穩定性。

## 第三十六批預作清單

C10 `divalent-sites` 已預檢。[鎂分配綜述](https://pmc.ncbi.nlm.nih.gov/articles/PMC4455825/)與[枸櫞酸採集研究](https://pubmed.ncbi.nlm.nih.gov/9111280/)支持區分游離量與總量，未提供本模型的條件解離常數。先查 `UnboundFraction.as_level`、`CitratePair.unpaired_bounds`、`CitrateCharge.pair_invariant` 及競爭性受體占有率，複用已有的比例界和總電荷恆等式。

- 對任一有限共用位點池 T，給定游離鈣 c、游離鎂 m 與正解離常數 Kc、Km，濃度皆為非負 mmol/L。D=1+c/Kc+m/Km。匯出空位 f=T/D，結合鈣為 fc/Kc，結合鎂為 fm/Km。核對單一位點不可重複占用、質量作用、T=0 與零競爭者邊界。不同配體池各實例化一次。
- 蛋白和枸櫞酸兩池均使用相同的游離 c、m。令 F 為兩個金屬的「游離加各池結合量減總量」殘差。核對非負候選 x、y 的差式。對池 j 設 Wj=Tj/[Dj(x)Dj(y)]，p=ΣWj/Kcj，q=ΣWj/Kmj，t=ΣWj/(Kcj Kmj)，a=y_c·t，b=y_m·t。F(x)−F(y) 對 x−y 的矩陣為 [[1+p+b,−a],[−b,1+q+a]]。
- 利用列向量上的 1 範數與逐欄對角優勢，核對 ‖x−y‖₁≤‖F(x)−F(y)‖₁，導出解若存在則唯一、對精確解的誤差不超過殘差。此界限於精確實數。未證明有限次迭代收斂、浮點精度、人體適用性或完整生理平衡。

### 第三十六批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/7317ad396d0500eb0644471218da51f403f96934/examples/formal/divalent-sites.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。匯出參數依序為 c、Kc、Km、m、T。T 是該池位點總濃度。每池各用自己的兩個條件解離常數與 T，兩池共用同一對游離金屬濃度與體積基準。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `divalent-sites.json` · DivalentSites (calcium, kc, km, magnesium, total) | `e681b0b984a62851f91f20a23efd85df72dd4dfa2c88c3cb91ca585905ebbc3f` | `5f3e6ee52aee3973820153d7d3f3d65a58e6c02b8a038a752aa3883baf84199b` |

### 第三十六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/53ecf3250f41fdc9e18b613e394b23f44ee7af93/reviews/FluidKinetics.json)比對 31 個候選。既有受體占有率與上游兩室質量守恆都未直接提供雙池耦合殘差界。

- `DivalentSites.sites` 令負載為 c/Kc+m/Km，以此和 1 對位 `UnboundFraction.as_level` 得空位分率。令結合鈣為 C、結合鎂為 M。核對 f+C+M = T、C·Kc = fc、M·Km = fm，三者非負。以 `CitratePair.unpaired_bounds` 核對 C+M ≤ T。T = 0 時三者皆零，任一游離物種為零時其結合量為零，兩者皆零時 f = T。
- `one_pool_secant` 用 W = T/[D(x)D(y)] 把兩個候選的空位分別寫為 WD(y)、WD(x)。分別展開兩個結合量差，無須除以座標差。`two_pool_secant` 對兩池套用同一關係，總殘差各只加入一次游離濃度。Lean 的 (x,y) 與 (u,v) 分別對應預作清單的兩組候選。
- `residual_bound` 使用 Mathlib 的 `abs_sub_abs_le_abs_sub` 與 `abs_mul`。將兩列的反三角不等式相加，交叉項恰抵消，得到殘差差值的 1 範數至少是 (1+p)|x−u|+(1+q)|y−v|。因 p、q 非負，該值至少是兩組游離濃度之差的 1 範數。
- `unique_solution` 若 (u,v) 是非負精確解，則 |x−u|+|y−v| ≤ |Fca(x,y)|+|Fmg(x,y)|。因此任意另一個非負精確解必等於 (u,v)。未將浮點計算得到的殘差直接視為此數學上界。

對枸櫞酸池可將兩種二價離子合計後，按合計配對量套用 `CitrateCharge.pair_invariant` 的電荷恆等式，前提是已另核對金屬庫量足夠。該恆等式不提供蛋白電荷模型。此處未證解存在、迭代收斂、條件常數來源或臨床效度。

## 第三十七批預作清單

R9 `citrate-speciation` 已預檢。沿用 C10 的 1∶1 共用位點假設。先重播 `urinary-citrate` 的 `RenalBalance.step`、`endpoints`，分別套用於 Cit³⁻、CaCit⁻ 和 MgCit⁻ 的實際濾過量及各自回收率。沿用 `CitratePair.transfer`、`CitrateCharge.neutral_removal` 與 `UrinaryPotassium.charge_balance`，合計配對量時才將 Ca、Mg 視為一種二價當量。兩個金屬庫各自守恆。

- 封閉的單步尿枸櫞酸模型，三形態排出量分別為 u、a、b，單位 mmol。T=u+a+b，S=3u+a+b 為該筆專屬的配鈉量，和整份尿鈉分開。核對 T≤S≤3T，匯出式 P=(3T−S)/2=a+b 與兩端點。
- 已知同一步各形態的濾過量 U、A、B。核對 u=T−P 在 [0,U] 時，鎂複合物的精確可行區間為 max(0,P−A)≤b≤min(P,B)。兩端可達須有非空區間。證明鎂量可唯一辨認的條件或同一 T、S 對應不同拆分的反例。此區間不能用作額外的供體。
- 此為指定價態、各對離子配鈉、無管腔再平衡或分泌的收支恆等式。沒有直接觀測到 S 時，不能從臨床尿鈉總量推定尿中配對態，亦未涵蓋尿 pH 或總鎂排泄。

### 第三十七批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/2274a00856f9014080f83762fd79e5a6e17ee9d4/examples/formal/citrate-speciation.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。參數依序為 T、S，單位皆為 mmol。三路回收各套一次[第十八批 R5](#第十八批推導與重播) 的 `urinary-citrate.json`，共用既有 RenalBalance 匯出。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `citrate-speciation.json` · CitrateSpeciation (citrate, sodium) | `3bb20854a9e44d40aa132984f4c1512574db75e86aeafed9fe6772d529aeedce` | `a49f3dce256589021a5c916e54fd18eaaae99a295de544a5f5d36e16d2339dcb` |

### 第三十七批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/8557b953dbf1b9a48651918bdd91d9d0a26071f4/reviews/FluidKinetics.json)比對 20 個候選。上游兩室總量守恆不會限定兩個同價金屬各占幾個位點。以下可辨認性假設各路回收率未知，允許在 [0,1] 內獨立變動。

- `CitrateSpeciation.paired_total` 在 0 ≤ T 且 T ≤ S ≤ 3T 時，P 是 3(T−P)+P = S 的唯一解，介於 0 和 T。S = T 恰在全數配對時成立，S = 3T 恰在無配對時成立。空庫兩條皆成立。
- `filtration_balance` 將未配對、配鈣及配鎂三路分別套用 `RenalBalance.step`。每路實際排出量不超過該路濾過量，兩金屬分開守恆。合計後以 a+b 代入 `UrinaryPotassium.charge_balance` 的配對項，將其餘電解質項設為零，沿用該定理引用的 `CitrateCharge.neutral_removal` 和 `CitratePair.transfer`。已驗 S = 3u+a+b、T ≤ S ≤ 3T、P = a+b。
- `split_iff` 驗證精確可行集。給定 b，存在三個可實現 T、S 的回收率，當且僅當 T−P ∈ [0,U] 且 b ∈ [max(0,P−A), min(P,B)]。此時 u = T−P，a = P−b。反向證明對任一濾過量 D > 0、指定排出量 z ∈ [0,D] 取回收率 1−z/D。D = 0 時只能排出零，直接引用 `RenalBalance.endpoints`。
- `identifiable` 在未配對量可行時，若下界大於上界則無解。若下界不大於上界則兩端皆可達，只有相等時才能唯一確定 b。例如 U = 0、A = B = 1、T = S = 1 時，(u,a,b) = (0,1,0) 和 (0,0,1) 都能成立，兩者的鈉與總枸櫞酸完全相同。

可行區間沒有增加來源庫存。整份尿鈉含其他電解質項，不能直接代入 S。此處未驗證尿 pH、管腔再平衡、分泌、其他鎂排泄途徑或臨床效度。

## 第三十八批預作清單

C11 `divalent-transfer` 已預檢。沿用 C10 有限蛋白與枸櫞酸兩種配體池。先核對 `DivalentSites.sites` 的位點上限、`CarrierShare.withdrawal` 的抽取量與 `BedGrant.regional_cap`、`total_budget`、`bank_balance` 的分區供體界。共用篩分係數為教學假設，不由結合平衡推定。

- 一個方向的一種金屬庫存 X mmol，蛋白結合量 XP∈[0,X]，其餘游離和枸櫞酸配對量沿小分子路徑。兩路各自的實際抽取分率 i、p 落在 [0,g]，g≤1 為同一床的分配上限。核對匯出 J=i(X−XP)+p XP，0≤J≤gX，J−iX=(p−i)XP。涵蓋無結合、全結合、等係數與零流。
- 鈣鎂使用同一組分率。核對兩金屬合計占用的蛋白位點轉移不超過 pP，兩種小錯合物合計不超過 iL，P、L 為兩類位點庫存。固定價態下金屬與枸櫞酸的轉移電荷為 i[2(C+M)−3L]+2(p−i)(CP+MP)，其中 C、M 是兩種金屬總量，CP、MP 為蛋白結合量。這項是部分電荷，並未要求單一微血管邊電中性。
- 各方向只使用該方向的供體，淋巴和回吸不能各自花完整庫存。未驗證體內篩分係數、血流分配、蛋白電荷、完整滲透作用或浮點精度。

### 第三十八批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ba268d1e4ca1902ceff6fcb14e46edabfd28b808/examples/formal/divalent-transfer.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。匯出參數依序為 XP、p、i、X。XP 和 X 都是該方向同一供體在步初的量，單位 mmol。兩種分率均為實際接受的抽取比例。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `divalent-transfer.json` · DivalentTransfer (bound, protein, small, stock) | `5369a1d7690d0de93e7d6bfb5c710c47e50353576ce4297710df3223b040c255` | `526ad7683dc27e23f58bc473dab5febdb2f59492ce8a86ebe884e686072277f6` |

### 第三十八批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/a3ee0b117e6090c94094640ef2676e6fc3d20229/reviews/FluidKinetics.json)比對 19 個候選。上游兩室總量守恆沒有處理同一金屬在不同載體上的分配。

- `DivalentTransfer.edge_bounds` 對每個子庫 Y 與其分率 h，若 g > 0，取正規化載體總量 g、抽取 h、庫存 gY，套用 `CarrierShare.withdrawal` 得 0 ≤ hY ≤ gY。g = 0 時兩路皆為零。將子庫 X−XP 和 XP 合併得 0 ≤ J ≤ gX。偏差 J−iX = (p−i)XP，因此無蛋白結合或兩路係數相等時 J = iX，全結合時 J = pX。
- `shared_sites` 取正體積 V（L），以 V 乘 C10 各濃度（mmol/L）得到對應的量。對蛋白和枸櫞酸各用一次 `DivalentSites.sites`。兩種金屬各自符合供體界，合計隨蛋白轉移的占用量 ≤ pP，合計隨小分子轉移的配對量 ≤ iL。這裡 P、L 以 mmol 位點計。
- 令 JC、JM 為鈣、鎂轉移量。金屬與枸櫞酸的部分電荷 2(JC+JM)−3iL = i[2(C+M)−3L]+2(p−i)(CP+MP)。此式以總量計算，不再加一次配對電荷。未包含蛋白及其他離子。
- `regional_balance` 對任意有限個區域，以非負份額總和至多一為前提。去程沿用 `BedGrant.regional_cap` 及 `total_budget`。回程要求同區域的回吸與淋巴分率在每種載體上分別合計至多一，兩筆回程才可共用同一庫存。由抽取式對分率可加，先合計分率再套供體界，最後用 `BedGrant.bank_balance` 得所有末量非負且總量守恆。

以上推論未決定各路篩分係數，也未驗證器官灌流、完整電荷與滲透作用、浮點精度或人體效度。

## 第三十九批預作清單

M6 `heme-weight` 已預檢。在同一份血樣，固定 COHb 與 MetHb 占總 heme 的分率 c、m。二者非負，c+m≤1。可用分率 r=1−c−m，S 是可用鏈上的氧合程度。異常鏈對非氧結合另給插值權重 u、v，S、u、v 皆在 [0,1]，u、v 並非其攜氧率。先核對 `FetalSaturation.mix_bounds`、`MixedLevel.source_bounds` 的假設，不另建二元混合證明。這裡的分率按 heme 位點計，與光學訊號或胎兒計量分開。

- 以兩次凸組合核對 Y=rS+cu+mv ∈ [0,1]，c+m=0 時不能除以零。Y 僅用於氨基甲酸及質子結合的兩端點插值，氧合占總鏈的分率為 rS。固定 c、m、u、v 時，Y 的差與氧合分率之差皆為 rΔS。全阻斷時兩者不隨 S 改變，不可套用嚴格遞增性。
- 在非負總位點量 N 下核對四分量 NrS、Nr(1−S)、Nc、Nm 及總和。N=0 或 r=0 時功能性讀值的分母為零。驗算若把 Y 直接帶入結合氧，多計 N(cu+mv)。溶解氧另計一次。
- 如要反推固定 u、v，已知各樣本 S、c、m 及有效插值讀值，兩組分率向量行列式非零才可直接線性反解。先查既有二元識別定理。未驗證端點權重、異常鏈解離曲線、氧化電荷、氣相動力學、參數臨床效度或浮點求解。

### 第三十九批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/4b50f2b006c2ef1fdc62d92119915ab0662196ec/examples/formal/heme-weight.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。匯出參數依序為 c、u、m、v、S，均為無因次量。分率 c、m 的分母都是同一樣本的總 heme 位點量。u、v 是非氧結合插值的端點權重。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-weight.json` · HemeWeight (carboxy, carbweight, met, metweight, saturation) | `9c8868394f59832f9c929fab7806b8d7076d87917201d56dbd4a9537da435a0c` | `4537255c1fbaf4b4dbbd7b44966e7f1a6b56f900cd67f7699470cdb6b2c8fbec` |

### 第三十九批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/30c8c94920c94aadb7980bb3e725ae0057f30970/reviews/FluidKinetics.json)比對 18 個候選。上游兩室質量守恆與兩時點藥動參數辨認沒有區分異常位點的非氧結合權重。此處只驗精確分率與指定的插值模型。

- `HemeWeight.mix_bounds` 在 c+m > 0 時先按 m/(c+m) 混合 u、v，再以 c+m 將所得權重與 S 混合。兩次引用 `FetalSaturation.mix_bounds` 得 Y ∈ [0,1]。若 c+m = 0，直接得 Y = S，不需計算分率。這也避免對 `MixedLevel.source_bounds` 的正基底假設作額外限制。
- `saturation_change` 核對 Y 與 rS 的增量都是 rΔS。當 c+m = 1 時改變 S 不能改變兩值。這裡未引用要求兩端都嚴格遞增的 `FetalSaturation.strict_mono`。
- `site_balance` 確認氧合、去氧、COHb、MetHb 的位點量依序為 NrS、Nr(1−S)、Nc、Nm，均非負且合計 N。功能性分母 Nr 在 N = 0 或 r = 0 時為零，只有正分母才能藉比值還原 S。若以 NY 作結合氧，會多計 N(cu+mv) 個位點當量。溶解氧須另計一次。
- `identify_weights` 令第 j 份樣本的調整讀值 bⱼ = Yⱼ−(1−cⱼ−mⱼ)Sⱼ。以二階行列式 d = c₁m₂−m₁c₂ 展開，若 d ≠ 0，兩個讀值方程恰等價於 u = (b₁m₂−m₁b₂)/d 和 v = (c₁b₂−b₁c₂)/d。反解後仍需核對兩個權重均在 [0,1]。
- `singular_ambiguity` 證明 d = 0 時，存在兩組不同且均位於單位正方形內的權重，兩份樣本的 Y 完全相同。取任一非零行 (cⱼ,mⱼ)，選 (mⱼ,0) 與 (0,cⱼ) 即可。兩行皆零時任何權重都不影響讀值。因此整體映射不是單射，但個別邊界讀值仍可能只容許一組權重。

兩樣本須共用同一組固定 u、v，且各自已知 S 及有效插值讀值。上述反解沒有證明實驗能取得這些讀值，也未保證近奇異資料的穩定性、氣相動力學或人體效度。

## 第四十批預作清單

M7 `heme-redox-share` 已預檢。同一血池先完成輸運，取反應前的總 Hb 當量 H>0、COHb 當量 C 與 MetHb 當量 M。反應時 H、C 固定，c=C/H，m=M/H，c,m 非負且 c+m≤1。確認分母不同的 M1 與 M6 能否銜接。僅推導交接關係，不另建氧化還原或循環模型。

- M1 在非 COHb 內以 `JunctionState.implicit_step` 計算分率。令 a、b 為氧化和還原速率（1/s），t 為秒，均非負。驗證以全部 heme 為分母的 m′=(m+t·a(1−c))/(1+t(a+b)) 在 [0,1−c]。c<1 時重用 M1，令 prior=m/(1−c)，核對 m′=(1−c)·slow。c=1 時單獨核對 m=m′=0，禁止構造無意義的 prior。
- 驗算氧化與還原的兩個實際轉移分別由原功能位點與原 MetHb 支付，變化量相消並保留 C。核對誤將 m′ 當成非 COHb 內的分率、或在全部 H 上套用 M1 會出現的偏差。M6 的 `HemeWeight.site_balance` 用反應後 c、m′，不可把 prior 直接當 m。
- 分開各血池與各 Hb 形態的有向轉移。沿用 `GasLedger.oxygen_four_stores` 的實數收支恆等式及 `RouteResidual.cancellation` 的局部反例。重用時各項一律取相同單位的 Hb 當量，肺庫與氣體特有項為零。無須再證血流守恆。上述條件不保證任意時間步的非負性、浮點求解、人體反應速率或氣相 CO 的競爭。

### 第四十批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/833ee5bdc88a4021e73cfd1dc354ee7222d60fe4/examples/formal/heme-redox-share.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。參數依序為 c、t、a、m、b。t 以秒計，a、b 以每秒計。c 和 m 以反應前的同一血池總量 H 為分母。[第八批 M1](#第八批推導與重播) 的 `met-redox.json` 使用非 COHb 為分母。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-redox-share.json` · HemeRedoxShare (carboxy, dt, entry, met, recovery) | `88a4ea6a7aa8bac63566ebf77a51ff8a4b0a1c5db5f285a9e1b1699a39860cab` | `821f5cb55266822ae0045745834e7ae1fe0d10169c7bfc1d147a1e4525846f8c` |

### 第四十批判讀

[查重審查](../reviews/Nociception.json)比對 21 個候選。上游兩室總量守恆沒有決定反應分率的分母。M1、M6 必須使用同一批輸運完成後的 Hb 當量。

- `HemeRedoxShare.normalized_step` 令 D = 1+t(a+b)。只在 c < 1 時以 prior = m/(1−c) 套用 `JunctionState.implicit_step`。M1 回傳的 slow 在 [0,1]，而 M7 匯出 m′ = (1−c)slow 在 [0,1−c]。當 c = 1，直接得 m = m′ = 0，無須求 prior。M6 的 `HemeWeight.site_balance` 採 c 與 m′。
- `reaction_ledger` 令反應前功能位點量 F = H(1−c−m)，原 MetHb 量 M = Hm。這個隱式步等價於由 F 支付氧化量 Fta/D，由 M 支付還原量 Mtb/D。每筆皆非負且不超支，兩筆移出在對側等額入帳，末量分別為 H(1−c−m′) 和 Hm′，COHb 仍為 Hc。這給出一組實現同一淨變化的轉移量，未識別真實微觀通量。
- `denominator_bias` 核對三個差值。若誤把 m 當作整池 M1 的 prior，結果比 m′ 多 cta/D。若把 m′ 當成非 COHb 分率再乘 1−c，結果比 m′ 少 cm′。若 c < 1 且直接把 slow 當作全部位點分率，結果比 m′ 多 c·slow。這些偏差可為零，所以只檢查輸出落在 [0,1] 仍可能漏掉分母錯誤。

輸運和反應分開記帳。對每一種 Hb 形態，`GasLedger.oxygen_four_stores` 的各項改以相同 Hb 當量計，肺庫及專屬氣體項取零，內部有向邊只入帳一次。`RouteResidual.cancellation` 已示範兩側等量反向誤差在總帳中抵消的情形，仍須核對各池。未證明跨池輸運的非負性、人體反應速率、氣相 CO 競爭或浮點精度。

## 第四十一批預作清單

M8 `heme-competition` 已預檢。單一平衡檢體封閉的是 CO 總量，外部固定氧張力、兩相 pH、二氧化碳張力與溫度。T 是全部 CO，A 是未被 MetHb 占用的位點，x 是與 heme 結合的 CO，三者均折成 mmol/L 全血。未結合容量 κ>0 由溶解及已知定容氣室貢獻，單位是 mmol/(L·mmHg)。令 PO₂>0、條件氧合程度 S∈[0,1]、外給親和比 M≥0。以 g=MS/(κ PO₂) 將 x PO₂=M PCO (A−x)S 及 κ PCO=T−x 合成 x=g(T−x)(A−x)。

- 查重 `AnionExchange.unique_solution`，優先以 a=1/[2(1+gA)]、b=1、P=V=0、R=(1−a)T、U=A、g′=2g 重用其可行根唯一性。若 x 位於 [0,min(T,A)] 且滿足新式，x≤gA(T−x) 可得 x≤(1−2a)T≤R。反向套入舊式並用 1+2gaA=2(1−a)。此為變數代換，不將兩種生理反應視為相同。
- 核對非負平方根 D=√[1+2g(T+A)+g²(T−A)²]、分母 1+g(T+A)+D 正且 x=2gTA/[1+g(T+A)+D]，包含 g=0、T=0、A=0。匯出的輔助 D 必須以真實判別式核對。確認 T−x、A−x 非負及正庫存時的可反解條件。
- 以 M6 位點帳分開 (A−x)S、(A−x)(1−S)、x 與 MetHb。核對溶解、氣室、結合 CO 三者之和。PO₂=0 不定，未驗證人體親和常數、肺部交換、血流動力學、暴露過程、變 pH 聯立解或浮點精度。

### 第四十一批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/06b446301783d4e0998589a701a252903c73f053/examples/formal/heme-competition.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。參數依序為 D、g、A、T。D 為無因次判別式平方根，g 以 L/mmol 計，A、T 及輸出 x 以 mmol/L 全血計。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-competition.json` · HemeCompetition (discroot, g, sites, total) | `c321c9eb5b3c385212ba1d7fd2de0cc55f63203385de50a1eb0c2e5fcab48883` | `1c52291d9e32939b096f26b9a60099c51d468f23f3ea00d9c9b806615f687aa7` |

### 第四十一批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/6bb7d1a317be22613ea2bfc5c37bdcb643ac647c/reviews/FluidKinetics.json)比對 41 個候選。單一配體占有率通常以游離濃度為已知輸入。本題給定的是總 CO，須同時求解游離和結合部分。C6 已有可直接映射的可行根定理。

- `HemeCompetition.exchange_map` 用預作清單的代換，舊殘差等於 2(1−a)[x−g(T−x)(A−x)]。因 0 < a < 1，兩方程同根。新式的可行根滿足 x ≤ gA(T−x)，故 x ≤ (1−2a)T ≤ R，舊式的供體界也成立。反向由舊式得 0 ≤ x ≤ min(T,A)。這只利用數學結構，與陰離子交換的生理機制無關。
- `unique_solution` 引用 `AnionExchange.unique_solution` 取得唯一可行根 z。令 L = 1+g(T+A)，則 L−2gz = 1+g[(T−z)+(A−z)] ≥ 1。其平方等於 1+2g(T+A)+g²(T−A)²。由 `Real.sqrt_sq` 得 D = L−2gz，且 z(L+D) = 2gTA。這同時驗證匯出前提與原式，不能任取 D ≥ 1 代替真正平方根。
- `inverse` 證明 x = 0 恰在 g、T、A 至少一項為零時成立。當 T、A 皆正，必有 x < T 且 x < A，可反解 g = x/[(T−x)(A−x)]。
- `specimen_balance` 令 κ = κ液+κ氣，各部分非負且合計為正。PCO = (T−x)/κ 非負，κ液·PCO + κ氣·PCO + x = T，並核對 x·PO₂ = M·PCO·(A−x)S。若 T、A、S 皆正，可反解 M = x·PO₂/[PCO·(A−x)S]。當 S = 0 時不作此除法。
- 若 MetHb 位點量為 B 且總位點 A+B > 0，則以 c = x/(A+B)、m = B/(A+B) 代入 `HemeWeight.site_balance`。氧合、去氧、COHb、MetHb 分別為 (A−x)S、(A−x)(1−S)、x、B，合計 A+B。總位點為零時，主方程仍適用，但不能計位點分率。

本項只處理 PO₂ > 0 且 S 已給定的單一平衡檢體。未驗證親和參數、肺部動力學、暴露過程、變 pH 聯立或有限精度。

## 第四十二批預作清單

A4 `series-capacity` 已預檢。同一氣體與路徑，D 為膜導通量，B=θ Vc 為血側導通量，f∈[0,1] 為兩側共用的交換比例。以相同的氣體體積、時間與壓力單位表示 D、B、K。採 Roughton–Forster 串聯阻力形式（doi:10.1152/jappl.1957.11.2.290），額外的共同縮放是假設。

- 先查重 `SaturablePass.removal_bounds`、`MixingReservoir.output_bounds` 和 `FlowLimitedDist.lean` 的 wellStirredCL。直接沿用已核對的第一條。D>0 時令 available=D、drive=B、load=D 得未縮放的 D B/(D+B)。交換 D、B 可得另一上界。單側閉合以零延拓，D=B=0 時不把零分母代入匯出的正和方程。
- 核對 0≤K≤f min(D,B)、兩側同乘 f 等價於串聯結果乘一次 f，含 f=0；f,D,B>0 時才使用阻力倒數。固定下限 ε>0 會在 0<D+B<ε 且兩側和 f 皆正時低估，需明示其比例。小正值合成反例 D=B=10⁻⁹、f=1、ε=10⁻⁸，正確 5×10⁻¹⁰，限幅後 10⁻¹⁰。
- f 不等於血流比例。共同縮放不推論毛細血管幾何容積或灌流也須縮放，不能同時重扣。未涵蓋生理參數校準、通氣與灌流再分配、軸向接觸積分、浮點或人體驗收。

### 第四十二批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/bb4e11757dafa8a225d660291ca139a92698d988/examples/formal/series-capacity.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。依序輸入血側 B、共同分率 f、膜側 D。B、D 和輸出 K 採相同的 L/(min·Pa)，f 無因次。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `series-capacity.json` · SeriesCapacity (blood, fraction, membrane) | `a9acfe5ba89cc0678769d16346e5570afab8a48bea37a17da92a9dadbd2c9119` | `40df9c1a6e1ea2795829a98927abe02333e997b71512b616bc2c1d3a4eca85ff` |

### 第四十二批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/93fc2ad70a17006c4daeecbe23e92f0e77685f9f/reviews/FluidKinetics.json)比對 23 個候選。`wellStirredCL_lt_flow` 以正參數及血流上界為前提與結論，未涵蓋關閉端點。`SaturablePass.removal_bounds` 已用 `MixingReservoir.output_bounds`，可在同一模組直接引用。

- `SeriesCapacity.bounds` 核對 (D+B)K = fDB。用 M2 分別取得未縮放的兩側上界，再乘以非負 f，得到 0 ≤ K ≤ f min(D,B)。在 D+B > 0 的匯出域內，K = 0 恰在 f、D、B 至少一項為零時成立。
- `common_scale` 用 `extended` 明定兩側均關閉時 K = 0。先將兩側乘 f 再串聯，等於串聯後乘一次 f，並涵蓋 f = 0。這個延拓沒有把雙零輸入視為匯出式的合法分母。
- `resistance` 核對 f、D、B 皆正時 K > 0 且 1/K = 1/(fD)+1/(fB)。零導通時不可沿用正值的倒數計算。
- `floor_bias` 證明若 f、D、B 皆正且 D+B < ε，將分母取 max(D+B,ε) 會使結果降至 K·(D+B)/ε。代入預作清單的小正值例，僅保留 1/5。

共同分率的作用位置須另用資料檢驗。上述代數沒有決定灌流或幾何容積，亦未驗證分區接觸、浮點誤差或人體參數。

## 第四十三批預作清單

E.8 `delivery-offset` 已預檢。固定體積 V>0 的理想均混管路，期初質量 A、本步供應量 I、排液量 D 均非負。同一物質的管口交付量 O=D(A+I)/(V+D)，實送差額 δ=O−I。外部直接注入不經過這個庫。僅供離線重播。

- 查重 `MixingReservoir.output_bounds`、`MixingReservoir.capped_step`、`CarrierShare.withdrawal` 及 `MixingOrder.contrast`。直接沿用前兩條分別處理精確流出量及實際入帳。查明差額 δ=(DA−IV)/(V+D)，在 [−I,A] 內，符號取決於 DA−IV。停止供應時若仍有排液及庫存，實送可為正。
- 以 A′=A+I−O 對照 δ=A−A′，跨任意有限步累加只保留期初與期末管存。檢查非負估計在可用量上限後的實際帳，避免把精確有理式當成浮點實送量。相同的直接注入量加在兩臂不改變差額。
- 分開命令端、實送端與目標讀值。相同動力學的兩臂可在同時間格對照濃度誤差，零目標不能作分母。此處未驗證控制器、三室積分、外部供應紀錄、吸收率、測量時序或任何個體的用藥。

### 第四十三批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/020603e1244345b8459ba284bfc6e8ccfb740e0e/examples/formal/delivery-offset.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。依序輸入排液量 D、期初庫存 A、新供應量 I、管路體積 V。D、V 以 mL 計，A、I 和輸出 δ 以 mg 計。所有質量對應同一種物質及同一步。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `delivery-offset.json` · DeliveryOffset (displaced, opening, supplied, volume) | `9ded229c6569ce663763ca40835cc575130c386b06ab2128abe61a5266fe0594` | `cd0f33bf11277923ead0ace4220d4a56946bd9cd86034ba409733f9d6f21eb03` |

### 第四十三批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/b1742f575e0cfa867cf7892e637555db7cc08263/reviews/FluidKinetics.json)比對 45 個候選。P4 可限制抽取量，P5 用期初濃度比較混合順序。這次基準量是本步新供應的質量，分開記錄流出量與兩者的有號差。

- `DeliveryOffset.exact_step` 以 `MixingReservoir.output_bounds` 得 0 ≤ O ≤ A+I。核對原式及 −I ≤ δ = O−I = A−A′ ≤ A。由 V+D > 0，δ 與 DA−IV 同號。若本步 I = 0 但 D、A 皆正，庫存仍會流出。
- `capped_balance` 對任意非負估計 E 取實際入帳量 O = min(A+I,E)。沿用 `MixingReservoir.capped_step` 得 A′ ≥ 0、O ≥ 0 和相同的差額界。此時不要求 O 滿足精確混合式，亦不能只用 DA−IV 推論實送差額的符號。
- `window` 只需要每步 A′ = A+I−O。以 `Finset.sum_range_sub'` 抵消相鄰存量，實送總量減供應總量等於期初管存減期末管存。相同直接注入量逐步抵消，空窗也適用。總差額為零不保證逐步交付相同。

本項只核對離線質量帳。未驗證控制策略、室間傳輸、實際供應、目標讀值、時間同步或浮點誤差。

## 第四十四批預作清單

E.11 `line-precipitate` 已預檢。單一理想水性探針，固定體積 V>0。期初溶解量加當步載液輸入為 A，H 為原體積在所給條件的可溶上限，皆以 μmol 表示。d=D/V，其中 D 是實際總排液量，h=k Δt。定義混合後尚未扣除流出或固相的超額 E=max(A−(1+d)H,0)。匯出式為固化增量 P=h E/(1+d+h)。所有量非負，新增固相留在管內。

- 查重 `SaturablePass.removal_bounds`、`MixingReservoir.output_bounds`、`MixedLevel.competing_exits` 及 `DeliveryOffset.exact_step`。令 available=E、drive=h、load=1+d，直接重用既有界。以 A−P 作均混可用量，只抽取一次。核對 X′=(A−P)/(1+d)、O=dX′、P=h max(X′−H,0) 和 X′+O+P=A。驗證兩分支與唯一性。
- 固定 A、H、h 時，增加 d 不應增加留置固相。若改變載液使 A 也跟著變，不能套用此結論。E>0 時驗證由 P(1+d)/(E−P) 反解 h 的適用域與 E=0 時的不可識別性。當 A=3H、d=h=1 時，P=H/3，O=X′=4H/3。d=0 可固化但無出流，h=0 回到原均混無反應邊界。
- 獨立指定混合液 pH、溶解度、速率及溫度。未涵蓋真實製劑相容性、顆粒輸送、堵塞、再溶解、蛋白結合迭代、人體效應與臨床操作。

### 第四十四批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/84cfa765864adda8d1901439c31c525c8299cfb4/examples/formal/line-precipitate.json) 交給同版 `nsforge derive`，比對兩個摘要及 `formal.lean` 的 NSForgeExport。依序輸入排液比 d、超額 E、接觸量 h。E 與新增固相 P 以 μmol 計，d 與 h 無因次。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `line-precipitate.json` · LinePrecipitate (displacement, excess, exposure) | `966693be9f71a25fb1e2d6e4f8eb3261e589152bc7c8a741836957d60cd01e79` | `ad443dcf12249135981abe19531ddafc89ca2881a8ba25bf4d1ce078e10988ca` |

### 第四十四批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/fc865276f9bee26e47889c45a6009a0314b57491/reviews/FluidKinetics.json)比對 24 個候選。`MixedLevel.competing_exits` 可處理兩個等比例去向，但固化只作用於超額。`DeliveryOffset.exact_step` 只記溶解相庫存變化和流出，這裡還需扣留固相。

- `LinePrecipitate.bounds` 直接套用 `SaturablePass.removal_bounds`。P(1+d+h) = hE，0 ≤ P ≤ E。P = 0 恰在 E = 0 或 h = 0 時成立。若 E > 0，則 P < E。
- `unique_step` 取 E = max(A−(1+d)H,0)。對 A−P 套用 `MixingReservoir.output_bounds`，得到非負溶解量 X′、排液帶走量 O 與固相增量 P，三者合計 A。若 A ≤ (1+d)H 則 X′ ≤ H 且 P = 0。否則 X′ > H 且 P = h(X′−H)。函數 x ↦ x+dx+h max(x−H,0) 嚴格遞增，所以同時滿足三筆帳的解唯一。
- `displacement_antitone` 先比較兩步各自的 E。固定 A、H、h 時，排液比增大使超額非增、分母增大，故 P 非增。若新載液帶入額外物質而改變 A，須重算。
- `inverse` 在 E > 0 時得到 h = P(1+d)/(E−P)。E = 0 時任何非負 h 皆可行並產生相同結果，取 h = 0 與 h = 1 即構成反例。即使能反解 h，也需另知時間才能識別速率。

若追蹤管路總庫存，當步 P 要併入期末固相。單看溶解量會將留置固相誤算為已交付。本項未驗實際藥物相容性、顆粒移動、再溶解或人體效應。

## 第四十五批預作清單

E.11、E.5 `inhibition-loss` 已預檢。對照同一單步的飽和移除，固定可用量 A、驅動量 G、原始負荷 L，所有量以 mg 表示，A、G 非負且 L>0。競爭抑制引入額外負荷 J≥0，兩步移除量分別為 R₀=A G/(L+G) 與 Rᵢ=A G/(L+G+J)。待核對 Δ=R₀−Rᵢ=A G J/((L+G)(L+G+J))。該差只作對照，不從任何庫再扣。

- 查重 `CYPInhibition.lean` 的 `competitive_Km_increases`、`competitive_preserves_Vmax` 及其前提與審查狀態。直接重用 `SaturablePass.removal_bounds` 和 `products` 控制兩種移除與產物帳。補上差式、界 0≤Δ≤R₀、零差條件以及對 J 的單調性。
- L=Km C+f A，J=Km C Iu/Ki。C 為正體積，Km 為正質量濃度，游離分率 f 非負，Iu 和 Ki 為同單位的游離抑制劑濃度與正競爭常數。Iu=Ki 會讓表觀 Km 加倍，卻通常不會使移除減半。可用 A=G=Km C=f=1、L=2、J=1 對照 1/3 與 1/4。Iu、Ki 同乘正數的不可識別性須明列。
- 不外推到跨步累積差、酵素誘導、特定抑制劑、人體效應或臨床交互作用。游離與總量、先前與當拍末值分別標示，抑制劑不因競爭而消耗。

### 第四十五批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/19d6239d45e57e25f34519fac9c1314a0f34225f/examples/formal/inhibition-loss.json) 交給同版 `nsforge derive`，核對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入可用量 A、驅動量 G、額外負荷 J、原始負荷 L。四者及輸出 Δ 都以 mg 計，對照兩臂只有 J 改變。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `inhibition-loss.json` · InhibitionLoss (available, drive, extra, load) | `cf2cfdd56d6eb9b064d1b8b3b1ede82433915e2571d91dd89f22a5455ca9f6cb` | `d83b7cb6e575015350439262e1222ad484498637be8d5c69a381d60931036a57` |

### 第四十五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/75e94421f7917f09fd778beb66d416121b1cf292/reviews/FluidKinetics.json)比對 21 個候選。另以相同工具鏈獨立核對原本待驗的 [CYPInhibition](../lean/CYPInhibition.lean#L100)，兩模組未共同匯入。`competitive_Km_increases` 要求 Km、Iu、Ki 皆正，`competitive_preserves_Vmax` 允許 Iu = 0，但須正基質濃度。後者只核對速率公式保留原 Vmax 參數。刪去與第一條命題完全相同的別名。模型中 1+Iu/Ki 乘在 Km，不能僅由代數推出人體 AUC 的變化。

- `InhibitionLoss.comparison` 分別把 L 與 L+J 交給 `SaturablePass.removal_bounds`，得到 0 ≤ Rᵢ ≤ R₀ ≤ A 及 0 ≤ Δ = R₀−Rᵢ ≤ R₀。零差恰在 A、G、J 至少一項為零時成立。
- 產物帳直接使用 `SaturablePass.products`。以上一條保證的兩個合法負荷為輸入，分別對非負、合計不超過一的產物份額求已歸屬量與未歸屬量，各自加上剩餘母物質恰為 A。Δ 不進帳，亦不扣除游離抑制劑。
- `extra_monotone` 在 A、G、L 相同時比較 J₁ ≤ J₂，對應的移除差額非減。若前一步已改變母物質存量，不能套用這項單步比較。
- `ratio_scale` 核對 L+J = Km(1+Iu/Ki)C + fA。Iu 與 Ki 同乘任意正數，Δ 不變，故不能只靠這筆差額分辨兩者。若 Iu = Ki，表觀 Km 加倍。預作例中的移除量由 1/3 變成 1/4，Δ = 1/12，保留原移除量的 3/4。

Iu 採該步給定的游離濃度，須與 Ki 使用相同濃度單位。總濃度、跨步更新、酵素誘導、臨床分類及特定製劑效果不在此證明範圍。

## 第四十六批預作清單

E.5 `intermediate-hydrolysis` 已預檢。對照有限反應池的一步順序轉移。P 是開步母藥加實際輸入，A、B、L 是開步兩種中間體與累計產物，均為非負 μmol。h、n 為母藥兩出口的非負無因次暴露。e、x 為 A 兩出口的暴露，y 為 B 的單一出口暴露。

- 重用 `MixedLevel.competing_exits` 三次。P′=P/(1+h+n)，H=hP′，N=nP′。A′=(A+H)/(1+e+x)，J=eA′，X=xA′。B′=(B+J)/(1+y)，Y=yB′。L′=L+H+X+Y。核對 J 與新匯出式一致，J 不超過 A+H。新增兩個相同結構單元的收支式 2P+A+B+L=2(P′+N)+A′+B′+L′。
- J 只來自中間體。同一 P、h、n 下，改變 e 不改變 P′ 或 H。若 h=0 而 A>0、e>0，J 仍可為正。若 e=0 則 J=0。確認既有 `DrugStability` 中同一物種的連續衰減與此分叉反應的差別，不重做一階衰減或 Arrhenius 溫度定理。
- 採用單步後向 Euler 與已給暴露。結構單元收支未涵蓋小分子、各原子與電荷平衡。未驗證 pH 及溫度參數、藥品製備、人體清除、效應或臨床交互作用。

### 第四十六批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/68c7a8dea03d8fa54c1244e5166e71ec8312a685/examples/formal/intermediate-hydrolysis.json) 交給同版 `nsforge derive`，核對兩個摘要及 `formal.lean` 的 NSForgeExport。依序輸入第一中間體 A、暴露 e、暴露 h、暴露 n、母物質 P、暴露 x。A、P 與輸出 J 以 μmol 計，暴露量為無因次。第二中間體 B、其出口暴露 y 與累計產物 L 只參與後段結算。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `intermediate-hydrolysis.json` · IntermediateHydrolysis (acrylate, esterase, hofmann, other, parent, secondary) | `2d3fba2ee02b4e9a29d1adab785bca8ac7eca85f06da961508f0b228e82deccd` | `41730940bdb93738aa2f2ad5534ae117a71b2655c0443707eb51a40fea751968` |

### 第四十六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/17e687bb1c87d484b8ee6cc5467845cb21ff8e48/reviews/FluidKinetics.json)比對 18 個候選。[DrugStability](../lean/DrugStability.lean#L135) 的 `sequential_degradation` 合併對同一物種先後作用的指數因子，`arrhenius_ratio` 處理溫度下的速率比。兩者仍待驗，這次沿用已核對的離散競爭出口。

- `IntermediateHydrolysis.transfer` 將展開的分母因式分解為 (1+e+x)(1+h+n)，核對原式及 J = e(A+hP′)/(1+e+x)。`parentPool` 的輸入只有 P、h、n。固定三者時，改變 e 不會改變 P′ 或 H = hP′。
- `unit_balance` 三度引用 `MixedLevel.competing_exits`，第三池另一出口取零。母物質為 P′+H+N=P。第一中間體為 A′+J+X=A+H，第二中間體為 B′+Y=B+J。各池的留存量和流出量均非負且不超過各自可用量，尤其 J ≤ A+H。累計產物增加 H+X+Y，所以 2P+A+B+L=2(P′+N)+A′+B′+L′。
- `stored_only` 對照 h = 0 時兩個合法輸入。若 A > 0 且 e > 0，J 仍為正。將 e 改為零，J 立即歸零。因此沒有本步新增量仍可能發生水解，不能將 J 算成母物質的另一筆移除。

這個收支只追蹤指定結構單元。未證完整分子質量、元素或電荷守恆，亦未驗證溫度、酸鹼、暴露參數及人體效應。

## 第四十七批預作清單

I.1 `tubular-exchange` 已預檢。單一時間步追蹤微量母藥。H 為已濾過量，B 為同一批血漿扣除過濾部分後可用的游離量，J 為由 B 分泌的量，0≤J≤B，三者以 μmol 表示。血側脈衝 P 和尿側脈衝 W 均為正 mL。正向、反向接觸體積 p、u 均為非負 mL。令 b=p/P，a=u/W。最後尿排量 U=[H+J+b(H+B)]/(1+a+b)。

- 直接用 `PhaseTransfer.donor_bounds`，以 donor=B−J、forward=b、receiver=H+J、backward=a 得有號轉移 δ。核對 U=H+J+δ，0≤U≤H+B。只有 U 離開系統。查重 `CarrierShare.withdrawal`、`RenalParent.mass_balance` 與 `RenalCapacity.filtration_balance` 的供體前提。
- 核對 U(J)−U(0)=J/(1+a+b) 及其界。固定 H、B、J、b 時提高 a 不增加 U。可取 H=B=P=1、W=p=u=J=1/2，得到 a=1、b=1/2、U=H、δ=−1/2。淨排出等於過濾不代表分泌為零。
- 核對 `AcidBase.lean` 的未電離比例定理與審查狀態，勿把未電離比例與蛋白游離分率混用。此式只驗已給的接觸體積與單步收支。無尿、缺少血側載體、尿液酸鹼檢驗、離子配對、人體清除與長期調節另列，不將零體積代入分母。

### 第四十七批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/17a0ecdfd54f1127e2f44976dfa6c8d018c14d38/examples/formal/tubular-exchange.json) 交給同版 `nsforge derive`，核對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 B、u、H、p、P、J、W。B、H、J 與輸出 U 以 μmol 計，u、p、P、W 以 mL 計，P 和 W 必須嚴格為正。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `tubular-exchange.json` · TubularExchange (available, backward, filtered, forward, peritubular, secreted, urine) | `3eefeddbfe05c04468bed0aa366e96cf4e4dc06e7e332176c592a2183a5beeb4` | `73065eb9e0789062b80c4e3da502b6131a43e95a222cd118d4c7a749bbe975e4` |

### 第四十七批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/4551a65b349e479545163bfaf5b187e8947d142d/reviews/FluidKinetics.json)比對 27 個候選。`RenalCapacity.filtration_balance` 限制過濾體積。`RenalParent.mass_balance` 已透過 `CarrierShare.withdrawal` 限制同批母物質的濾過量。這次從已給的 H、B 開始，必須先確保 B 已扣除先前濾過的份額。

- `TubularExchange.balance` 先將 J 從 B 轉到 H，再套用 `PhaseTransfer.donor_bounds`。兩向淨轉移滿足 −(H+J) ≤ δ ≤ B−J。核對原式及無因次比值形式，得到 U = H+J+δ，0 ≤ U ≤ H+B。血側餘量 B−J−δ 與 U 合計 H+B。只有 U 離開系統。
- `secretion_gain` 固定其餘所有輸入，核對 U(J)−U(0) = J/(1+a+b)。增量介於零與 J 之間，恰在 J = 0 時為零。`reverse_antitone` 固定 W 及其餘條件，提高逆向接觸體積 u 時，U 非增。
- `masked_secretion` 的合成例取 H=B=P=1、W=p=u=J=1/2，得到 δ = −1/2，U = H = 1。同樣的接觸條件下若關閉分泌，尿排量為 4/5。只比較 U 與 H 會漏掉這個差別。

另以同工具鏈分檔核對 [AcidBase](../lean/AcidBase.lean#L74)。弱酸和弱鹼在 pH=pKa 時的未電離比例皆為 1/2。兩個公式在此點的指數均為零，弱鹼的等式直接引用弱酸的證明。固定 pKa 時，弱鹼的未電離比例隨 pH 增加。這些結果只描述單質子模型的電離狀態。蛋白游離比例須另給，兩者不得混用。分檔驗證未共同匯入，也未證明 pH 決定實際接觸體積或人體尿排量。

## 第四十八批預作清單

J.1 `source-capacity` 已預檢。合成等溫氣源的可用壓頭 H≥0（mmHg），設定線性壓降係數 r>0 及二次阻力係數 k≥0。流量以 L STPD/min 計，兩係數分別以 mmHg/(L/min)、mmHg/(L/min)² 計。NSForge 只解 q(r+D)=2H。需另外證明 D=√(r²+4kH) 時，q 是 H=rq+kq² 的唯一非負根。

- 查重 `ValveFlow.capped` 的線性供應與 `ValveFlow.residual_strict` 的單調性前提。後者描述含順應性的節點，和本題的單一源不同。`AnionExchange` 及雙庫結合已有有理化處理，需核對物理可行域是否相同。優先用 Mathlib 根號平方及正域單調性。
- 確認零壓頭、k=0 的線性退化、壓頭增大時的流量單調性。對任意實送量 0≤x≤q 證明 rx+kx²≤H。實際流量還會受需求與存量限制，不能強迫壓降相等。
- 沿用 `PhaseVolume` 的氣液相存量界。下游壓力取上一步袋壓。定溫狀態曲線、殘氣截止、整步離散化及實機校準均需獨立檢查。此處不驗證具名器材、臨床用途或來源事件。

### 第四十八批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/5a4daa89a2c206ebead65abce9a3c6693022e067/examples/formal/source-capacity.json) 交給同版 `nsforge derive`，比對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 r、H、D。D 與 r 同單位。輸出為合成氣源的可達流量 q，單位為 L STPD/min。二次係數 k 經由 D 進入模型。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `source-capacity.json` · SourceCapacity (droop, head, radical) | `75b727a528f64abb8358d5b5ca3d408e2bcf70e22c73cde135506f4ca143aade` | `834594c87201809fbaa75fd03df6c16a090550fe25f045717b1993ebb7b30a74` |

### 第四十八批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/3597e0a5c1d15ce18d7fb8d70766e3b00c64b1d6/reviews/FluidKinetics.json)比對 18 個候選。C6、M8 均有有理化根，兩者的唯一性取決於雙庫供體可行域。`ValveFlow.residual_strict` 適用含順應性的節點。這次需在整個非負流量域檢查單一壓降函數。

- `SourceCapacity.unique_solution` 取 D = √(r²+4kH)，由 `Real.sq_sqrt` 和 q(r+D)=2H 得 D−r = 2kq。代回即得 rq+kq² = H。對 r > 0、k ≥ 0，壓降函數在非負域嚴格遞增，故 q 為唯一非負解。任給正數 D 只夠驗證有理式。
- `delivered` 證明若實送量 x 介於零與 q，則 0 ≤ rx+kx² ≤ H。固定壓頭時，以等效導度 2/(r+D) 套用 `ValveFlow.capped`，得到任意非負上限截頂後仍滿足壓降界。當上限小於 q 時，實送不會用盡可用壓頭。
- `head_strict` 固定 r 和 k，以壓降函數的嚴格次序反推 q 隨 H 嚴格增加。比較不同 H 時，D 也會改變，不能沿用固定導度的保序假設。`endpoints` 核對 q=0 恰在 H=0，且 k=0 時 q=H/r。
- 若另用兩相容積估計存量，直接引用 `PhaseVolume.inventory` 的正容積、正氣相密度及較大液相密度前提。總量須介於全氣相與全液相端點。低於全氣相端點時不能延用同一內插式。

以上只涵蓋單步給定壓頭的實數計算。未驗證氣源狀態曲線、殘氣、整步需求與存量更新、浮點精度或器材性能。

## 第四十九批預作清單

J.11 `source-margin` 已預檢。限抽象的合成混合氣體。兩個標示計量端的實送體積為 x、y，空氣 A、直接供應 F 和另加蒸氣 E，均為非負 mL STPD。空氣的氧分率 f∈[0,1]，標示分率條件 0<θ≤1。用 s∈{0,1} 表示兩種標示對物種的映射，O=x+s(y−x)，N=y+s(x−y)，T=x+y+A+F+E。

- 查重 `SourceCapacity.delivered`、`ValveFlow.capped`、`VaporSplit.split_bounds`、`PhaseVolume.inventory`。沿用供體和蒸氣的實送邊界。對原可用 y₀≥0，證明 y=min(y₀,x(1−θ)/θ) 是滿足 0≤y≤y₀ 且 θ(x+y)≤x 的最大值。這是標示層的數學限制。
- 驗證 O、N 非負，O+N=x+y。令 m=x−θ(x+y)，有號餘量 G=O+F+fA−θT=m+s(y−x)+(f−θ)A+(1−θ)F−θE。T>0 時 G≥0 等價於真實新鮮氣體的氧分率達 θ。T=0 時只報無氣體，沒有分率。
- 以兩種合成映射或額外蒸氣驗證 m=0 仍可能 G<0。各名稱只描述抽象輸入，無裝置故障操作、實際供氣保證、患者吸入或血液結果。

### 第四十九批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/a6f44151e6f10e513a1f5cb602f3a9fcd7b15945/examples/formal/source-margin.json) 交給同版 `nsforge derive`，核對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 A、F、x、f、y、s、θ、E。f、s、θ 無因次，其餘各體積與輸出 G 依同一 mL STPD 基準。x、y 為同一步的實送體積。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `source-margin.json` · SourceMargin (air, direct, first, fraction, second, swap, target, vapour) | `47206a24f4852f4fe36e589c21af958296d20894b34560166e1fe89b8e5366fc` | `47669545c0a97275379ab5d3d830ca215f932ea9e8d7938763fb4b39f403ec98` |

### 第四十九批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/f54ad26312562390c5e8b2c6735f6cfaa9c20955/reviews/FluidKinetics.json)比對 24 個候選。若上游採用 D4 容量或 N4 兩相存量，分別沿用 `SourceCapacity.delivered` 與 `PhaseVolume.inventory` 的合法輸入及供體界。V5 `VaporSplit.split_bounds` 限制的是分流比。此處以實際新增體積 E 入帳，須先完成流量和分率到同一步體積的換算。

- `SourceMargin.label_max` 沿用 `ValveFlow.capped` 的乘積截頂界。因 θ > 0，θ(x+y) ≤ x 等價於 y ≤ x(1−θ)/θ。加入供體上限 y₀ 後，兩者較小值符合條件且最大，包含 θ = 1 及 x = 0。
- `routing` 在整個 0 ≤ s ≤ 1 區間證 O、N 非負且 O+N = x+y。只用 s = 0、1 解讀兩個離散映射，依序給出 (x,y) 和 (y,x)。
- `margin` 驗證匯出平衡式及 G = m+s(y−x)+(f−θ)A+(1−θ)F−θE。當 T > 0，(O+F+fA)/T 介於零與一，且達到 θ 恰等於 G ≥ 0。T = 0 時氧體積與 G 皆為零。任意 z 都有 zT = 0，故無法由體積式確定分率，應報無氣體。
- `counterexample` 取合成體積 x = 2、y = 1、A = F = 0，θ = 2/3，兩標示的 m = 0。當 s = 0 且 E = 0，G = 0。改取 s = 1、E = 0 時 G = −1。若 s = 0、E = 1 則 G = −2/3。

僅核對合成流量的體積帳和抽象映射。未驗證實際供氣、器材行為、患者吸入或血液結果。

## 第五十批預作清單

K.6、B.11 `shock-pressure-pair` 已預檢。令 a、v 為兩個事先指定時點的組間平均動脈壓差（同一方向，mmHg），common=|a+v|，contrast=|a−v|。較大的絕對壓差 worst=(common+contrast)/2=max(|a|,|v|)。兩刻都在指定差距 ε 內，等價於 worst≤ε。ε≥0 由研究協定提供。

- NSForge 的 mmHg 模型與 `route-residual`（mL）有不同輸入語意及單位。預檢匯出的實數定義與 `BloodGas.lean` 的 `RouteResidual.NSForgeExport` 完全相同。重播並核對 `RouteResidual.worst`、`RouteResidual.cancellation` 的現有證書即可，不新增同義證明。a=−v≠0 時均差可為零。
- 上游阻力沿用 `shock-resistance` 與 `RenalBalance.step`、`endpoints`。數學端點的零阻力不代表電路允許。兩刻的差距不能保證全窗一致，也無法推出低壓、等量灌流、病因或治療。與同時刻控制組的降幅、真實事件、體液收支及混合情境均需另列。

### 第五十批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/7579151a671f366d54e2fb897a34221725111378/examples/formal/shock-pressure-pair.json) 交給同版 `nsforge derive`。核對兩個摘要及參數順序，去掉首行 import 後的 `NSForgeExport` 與既有 `RouteResidual` 命名空間內的定義逐字一致。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `shock-pressure-pair.json` · RouteResidual (common, contrast) | `6847af09b2afd56df47bff330f44884139da19065a8d348f3ebb502e2bd1237e` | `d23413c19b6ae1fcfb52ff876cbc48a3fef7a2dc6153c602960302cbe5a9218c` |

### 第五十批判讀

核對 [BloodGas.lean](../lean/BloodGas.lean#L164) 的來源 SHA-256 `a7ffae13da3d8016403f0a21d6afe9fb0460fd70dc1be9e45fe3e8cdf3dffdf4`、既有工具鏈報告、公理與[清冊](proofs.tsv)。沿用兩條已核證的實數命題，不新增宣告。Lean 的實數型別不記單位，請依模型摘要分開使用兩組輸入。

| 參數 | O5 氣體路由，mL STPD | S5 兩刻壓差，mmHg |
|---|---|---|
| a、v | 同一時段兩側的氣體殘差 | 第一與第二個指定時點的組間壓差，兩次都以相同組別順序相減 |
| common、contrast | 兩側殘差和與差的絕對值 | abs(a+v)、abs(a−v)，先相加或相減再取絕對值 |
| worst | 兩側較大的絕對體積殘差 | 兩刻較大的絕對壓差 |

- [RouteResidual.worst](../lean/BloodGas.lean#L176) 給出 worst = max(abs(a),abs(v))。由最大值的定義，worst ≤ ε 恰在兩刻絕對壓差都不超過 ε 時成立。協定須事先指定兩個時點及同單位的 ε ≥ 0。
- [RouteResidual.cancellation](../lean/BloodGas.lean#L212) 處理 a ≠ 0、v = −a。合成例取 +4 和 −4 mmHg，兩刻平均差為零，但 common = 0、contrast = 8、worst = 4 mmHg。

這兩筆組間壓差無法推斷時點間的軌跡，亦無法判定每組相對同時刻控制組是否低壓、灌流量是否相同或差異的成因。

## 第五十一批預作清單

C.8 `heme-contact` 已預檢。在固定體積、酸鹼條件與氧張力下做單一合成檢體的有限氣室接觸。只封閉 CO 收支。T、G 分別為步首血中總量（已含結合和溶解）與氣室總量，均按每 L 全血的 mmol 計。正的血相溶解容量 B、正的氣室容量 K、非負接觸量 λ（導通量乘步長）均為 mmol/(L·mmHg)。p、pg 是步末血側游離和氣側分壓，x 為步末結合量，J 為轉入血中的有號量。

- NSForge 解 J(K+λ)=λ(G−Kp)。重用 `TissueWater.relaxation_fraction` 的比例 α=λ/(K+λ)，令 T*=T+αG、κ*=B+αK。以 T* 和 κ* 沿用 `HemeCompetition.unique_solution` 與 `specimen_balance`。只用不可用位點以外的 A 求 x，x Po=M S p(A−x)。核對空位點、無血紅素與零接觸各自的前提。
- 核對消元與實體收支。T′=Bp+x=T+J，G′=(1−α)G+αKp=G−J，pg=G′/K，J=λ(pg−p)，−T≤J≤G。差壓非零才可由 J 及末壓差還原 λ。αKp 是有效項，不能當作實際氣室存量。不得假設 T−x≥0。
- 合成反例取 B=K=λ=1、A=2、MS/Po=1。步首 (T,G)=(0,5) 或 (5/2,0) 都有 T*=5/2、κ*=3/2、p=x=1，J 卻分別為 2 和 −1/2。僅有末結合量不識別交換方向。未涵蓋氧、碳、電荷聯立及呼吸輸運，無臨床外推。

### 第五十一批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/f784c131002780eccd50036fb49d0def66e90df2/examples/formal/heme-contact.json) 交給同版 `nsforge derive`，比對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 K、λ、G、p。K 和 λ 以 mmol/(L·mmHg) 計，G 和輸出 J 以每 L 全血的 mmol 計，p 為步末血側游離 CO 分壓，單位 mmHg。Lean 中以 c 表示 λ。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-contact.json` · HemeContact (capacity, contact, gas, pressure) | `11c045a7b2fe59ac300c358d83f854c213441e532b662cc24bd6666b6d12ecd3` | `28cb611a5bc7807671afddb17c489ac8ecdd60c1292fa6d9470ea90bfa0ad86e` |

### 第五十一批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/72766f84098023149596ad500ac1a4c1a72cb09a/reviews/FluidKinetics.json)比對 11 個候選。`PhaseTransfer` 可檢查線性雙向接觸，這裡還有非線性競爭結合。W1 的兩個同量綱參數改為 λ、K，保留非負與嚴格正的次序。M8 使用已扣除不可用位點的 A。

- `HemeContact.effective_binding` 取 α = λ/(λ+K)，由 `TissueWater.relaxation_fraction` 得 0 ≤ α < 1。令 T* = T+αG、κ* = B+αK，套用 `HemeCompetition.unique_solution` 取得唯一可行結合量 x。令 p = (T*−x)/κ*。A > 0 時直接用 `specimen_balance` 核對有效平衡與位點式，僅計可用位點。A = 0 時由界得到 x = 0，避免除以零位點。未占位量 A−x 非負。當 λ = 0，α = 0，氣室不參與平衡。
- `physical_balance` 核對 J = α(G−Kp) 及 J(K+λ) = λ(G−Kp)。還原氣室 G′ = (1−α)G + αKp 與血側 T′ = Bp+x。兩者非負且總量不變，−T ≤ J ≤ G。只記 αKp 會漏掉 (1−α)G。當 J > 0，x 可以超過期初血中總量 T。
- `direction` 使用上式的結果 J = λ(pg−p)，其中 pg = G′/K。接觸量嚴格正時，轉移方向隨末壓差。非零末壓差下可反解 λ = J/(pg−p)。零接觸或零末壓差都會使 J = 0，末壓相等時該交換式不能識別接觸量。
- `counterexample` 用 M8 的唯一性核對預作例。兩種期初分配皆有 x = p = 1，卻分別得到 J = 2 和 J = −1/2。末結合量與末血側游離分壓合在一起，仍不足以判斷交換方向。

這些前提只封閉單一檢體的 CO 帳。氧張力及未占位部分的氧合程度由外部給定。未驗證氧、二氧化碳與電荷聯解、呼吸運輸、跨步誤差或人體反應。

## 第五十二批預作清單

C.8 `heme-sensitivity` 已預檢。目標是同一合成血液檢體內的 CO、O₂、CO₂ 當量與兩相電荷聯解。M9 有效總量 Q=T*、有效容量 κ*、可用位點 A 固定，x 為 M8 結合量，F=Q−x 為有效游離量，U=A−x 為尚未被 CO 佔用的可用位點。給定條件飽和度 S、正氧張力 P，g=MS/(κ*P)≥0。每次重算競爭式 x=gFU。F 包含有效氣室項，不能替代血中溶解量。

- NSForge 解 L[1+g(F+U)]=x。輸入 bound、free、vacant 均為 mmol/L，g 為 L/mmol。輸出 response 為 mmol/L。重用 M8 可行根及 M9 兩庫。對同一 Q、A 比較微擾前後。g>0 時檢查對 log(g/g₀) 的局部響應，g=0 只取連續延拓值零。
- 重用 `HemeCompetition.unique_solution` 和 `HemeContact.effective_binding`。D=1+g(F+U)≥1，核對與 M8 判別式平方根一致。由 x=gFU 得 0≤L≤min(x,F,U)。對可行近似 y，核對 |y−x|≤|y−g(Q−y)(A−y)|。在同一 Q、A 下由兩可行根的有限差式或微分推得線性化係數。未驗微分時必須明示。
- 固定 pH、CO₂ 張力與材料，只改 P。若條件飽和度對 log(P/P₀) 的斜率 s 非負，結合氧 US 的對應局部斜率為 (U−L)s+SL≥0。可直接驗證此條件下的代數不等式。分開處理空位點與零親和力。此界無法保證多變量聯立系統唯一、迭代收斂或臨床有效。

### 第五十二批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/c14627f506b89a611e9265ed36d56b5cf644d517/examples/formal/heme-sensitivity.json) 交給同版 `nsforge derive`，核對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 x、F、g、U。x、F、U、輸出 L 以每 L 全血的 mmol 計，g 以 L/mmol 計。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-sensitivity.json` · HemeSensitivity (bound, free, g, vacant) | `f28b00def3e2d931b50ac45ebbeb5c95b9cf74bfc675022236b2050d172b29ad` | `a65696a8e417689adbaea210663be5e188795082d1545cb197938b012d50c4d4` |

### 第五十二批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/dcd5259e212ac480d35c94bafdad0bfe5ab0dd8b/reviews/FluidKinetics.json)比對 25 個候選。M8 唯一根證明裡的判別式等式抽出為 `HemeCompetition.root_factor`，兩處共用。`DivalentSites.residual_bound` 針對另一種雙金屬平衡，本題採單一親和力的有限差式。

- `HemeContact.effective_binding` 提供 Q=T+αG、κ* = B+αK 及符合 `HemeCompetition.physical` 的 x。每次更換候選狀態，須以當時的 g 求同一個根，再算 F=Q−x 和 U=A−x。`HemeSensitivity.response_bounds` 核對 D 即 M8 的判別式平方根，且 0 ≤ L ≤ min(x,F,U)。Q、A、g 任一為零時 x=L=0。缺少同根前提時不能用這項緊界。
- `residual_bound` 對 0 ≤ y ≤ min(Q,A) 分解 R(y) = (y−x)[1+g((Q−y)+(A−x))]。因方括號至少為一，|y−x| ≤ |R(y)|。這是實數內層誤差上界，未包含計算殘差本身的捨入誤差。
- `secant` 對同一 Q、A 的兩根得 (x₂−x₁)[1+g₂(F₂+U₁)] = (g₂−g₁)F₁U₁。`bound_continuous` 由有理式分母非零和平方根連續性得到根的連續性。`path_derivative` 取差商極限，對在零點附近非負、在零點可微的親和力路徑 g(t) 正式證明 x′(0)=g′(0)FU/D。
- `log_response` 取 g(t)=g exp(t)。g > 0 時 t 是對數親和力的增量，導數恰為 L。g = 0 時這是常數路徑，L 為連續延拓值零，不取 log(0)，也未聲稱對 g 本身的導數為零。
- `oxygen_slope` 令 P(t)=P₀ exp(t)，φ=M/(κ*P₀)≥0，g(t)=φS(t)exp(−t)。若 S 在零點附近非負、在零點可微且斜率 s ≥ 0，則結合氧 (A−x(t))S(t) 的導數為 (U−L)s+S(0)L ≥ 0。推導不除以 S(0)，包含零飽和情況。

以上是固定有效總量、可用位點和材料下的條件偏導。未驗證特定飽和曲線符合斜率假設、兩相電荷與多氣體聯立的唯一性、數值迭代收斂或人體效應。

## 第五十三批預作清單

C.8 `heme-redistribution` 已預檢。只處理單一合成血池在運輸結束後的 CO 重分配。反應步內沒有外部 CO 通量，使用步末體積。B、F、U 分別代表再平衡前已結合 CO、溶解 CO、未被 CO 佔用的可用位點，均以 mmol/L 全血計。A=B+U 已扣除 MetHb，Q=B+F。g 是更新後平衡狀態的條件競爭係數。令 x 為 M8 可行根，U′=A−x，δ=x−B。

- 先重用 M10 `HemeSensitivity.residual_bound` 的等式部分，取 y=B。NSForge 解 δ[1+g(F+U′)]=gFU−B，其中 bound=B、free=F、before=U、after=U′。此式依賴真實末位點，不能獨立指定 U′ 後宣稱再平衡。零親和力時 δ=−B。
- 新增義務為重分配帳。−B≤δ≤min(F,U)，δ 與 gFU−B 同號。結合、溶解、未佔用位點更新為 B+δ、F−δ、U−δ。識別結合與釋放的非負分量，切勿把內部反應計入外部輸入或流失。固定體積 V（L），每克 Hb 當量的位點數 a（mmol/g）為正，Δ=Vδ/a 表示 COHb 的克當量變化。功能 Hb 同量反向變化，總 Hb 不變。
- 逐池核對再加總。取兩個池，(B,F,U,g) 分別為 (0,2,2,1)、(2,0,0,1)，兩者均有 Q=A=2、x=1，卻分別結合和釋放 1 mmol/L。等體積時整體淨變化為零，兩池的反應均不可省略。僅作合成數學，不涵蓋外部氣體交換、人體反應或數值步進收斂。

### 第五十三批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ecb758c7b0535ca2e2f47171e9a0cfde5875af76/examples/formal/heme-redistribution.json) 交給同版 `nsforge derive`，比對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 U′、U、B、F、g。前四者與輸出 δ 以每 L 該池全血的 mmol 計，g 以 L/mmol 計。U 包含氧合與去氧的功能性位點。此處沒有氣相接觸，F 只計血中溶解 CO。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-redistribution.json` · HemeRedistribution (after, before, bound, free, g) | `425301914dfb60ac7d764468504f96b9c44935b473dae6610da79f2ae199ab1e` | `bf94a3a62f7b1011d2a1d0da4143f72f89a13f04a8c3d3b573f4a69a08ed01e3` |

### 第五十三批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/fa96d6231457de2fbee981b583cf6e7acaad5bc3/reviews/FluidKinetics.json)比對 33 個候選。先按同一池步末體積得到 B、F、U。若前一步有氧化還原，先以 `HemeRedoxShare.reaction_ledger` 處理位點，再使用當前有效位點。M9 取接觸量零時 α=0，M8 總量即 Q=B+F，位點 A=B+U。以更新後的 g 取得 `HemeCompetition.unique_solution` 的可行根。

- `HemeRedistribution.rebalance` 在 `HemeSensitivity.residual_bound` 第一段等式代入 y=B，反轉差額方向。核對 δ=x−B、−B ≤ δ ≤ min(F,U) 及三個末量 B+δ、F−δ、U−δ。必須使用同根的 U′=A−x。
- `direction` 核對 δ 與 gFU−B 同號，g=0 時 δ=−B。max(δ,0) 和 max(−δ,0) 為互斥的結合與釋放分量，兩者相減還原淨變化。這種單步拆分無法估計微觀正逆反應速率。
- `amount_balance` 取正體積 V（L）與正位點換算率 a（mmol/g Hb 當量）。內部轉移 Vδ mmol 使 COHb 增加 Vδ/a 克當量、功能性 Hb 同量減少。溶解量與結合量的總 CO 及包含其他固定形態的總 Hb 都不變。
- `counterexample` 兩個池在相同末根各有 +1 和 −1 mmol/L 的變化，總淨變化為零恰在兩池體積相同。另取 B=0、F=1、U=3、g=1，若誤填 U′=0，雖通過匯出前提，δ=3/2 已超過 F。

跨池總帳直接套用 [GasLedger.oxygen_four_stores](../lean/BloodGas.lean#L142)。各量先統一到 mmol，將 lung、inspired、expired、uptake 設為零，consumed 取外部輸入的負值。pumped、drained、returned 在各端使用相同量，故內部邊相消，三池總變化只剩外部輸入減 lost。每池內部的 Vδ 不得再列為外部量。[RouteResidual.cancellation](../lean/BloodGas.lean#L212) 提醒總量一致仍可能掩蓋逐池差異。這些是獨立模組的既有等式，未共同匯入，也未驗證數值輸運、肺部氣體交換或人體結果。

## 第五十四批預作清單

C.8 `heme-perfusion` 已預檢。先處理實際流經單一路徑的合成血批和一個有限氣室。V 為分流前整批血量（L），s 為旁路比例，v=V(1−s)。入口 (B,F) 是血中結合與溶解 CO，(x,d) 是接觸支出口的兩種濃度，均為 mmol/L。旁路保留入口組成。氧、二氧化碳與 CO 共用同一接觸血量，但三種庫存與膜係數獨立。

- NSForge 由整批混合後的存量解 J+V(B+F)=V[s(B+F)+(1−s)(x+d)]。輸出 uptake 為有號 mmol。先核對 J=v[(x−B)+(d−F)]。再分解兩種形態的轉移、旁路和交換量。零流或全旁路時 J=0，不求虛構的出口樣本，不除以 v。
- 對 v>0，將單一氣室的初量 G、容量 K、接觸量 D 各除以 v，重用 M9 的 `HemeContact.physical_balance` 及 `direction`。驗證 J=D(P−p)、G′=KP=G−J、−v(B+F)≤J≤G。P、p 為末氣側及血側游離分壓。針對氧及二氧化碳，重用 A4 `SeriesCapacity`，在相同單位下取有效容量 KD/(K+D)，檢查零傳導分支。分流與位點重分配不可當作新的氣相輸入。
- 合成反例以 V=2、s=1/2、B=F=0、x=d=1 計，沿用 M9 正向例的真實氣室 G=5、K=D=1。只有 1 L 接觸，J=2 mmol，若使用整批 V 會算成 4 mmol。另以結合增加量等於溶解減少量展示淨交換可為零。僅描述單次接觸，不推論動態氣路、跨步收斂或人體效度。

### 第五十四批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/479170ff0207ed64c7b8e41f86026d3f061406b2/examples/formal/heme-perfusion.json) 交給同版 `nsforge derive`，核對兩個摘要與 `formal.lean` 的 NSForgeExport。依序輸入 B、d、F、x、s、V。前四者以每 L 全血的 mmol 計，s 無因次，V 以 L 計。輸出 J 為整批當步轉移的有號 mmol，正值表示血側增加。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-perfusion.json` · HemePerfusion (bound, dissolved, free, occupied, shunt, volume) | `ae0d5f46f4e20d89e2f553c713836a5a4ad125a4d55503385ddb916acf4ff86d` | `0403624d80cd42184317fe8c9593a38013b3d43041fded5989fcfe8f42e7c5ab` |

### 第五十四批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/7266def8717788c83a83c97c716f3750cf075dd8/reviews/FluidKinetics.json)比對 28 個候選。M11 在總 CO 已定後分配兩種形態，本項還需把氣室與接觸支的交換列入總量。兩項不能各自再從氣相扣款。

- `HemePerfusion.parcel` 證旁路 Vs 與接觸量 v 合計 V。兩種形態的有號實量分別為 v(x−B)、v(d−F)，相加即 J。若 V = 0 或 s = 1，無論假設什麼出口值，J 都為零。故應直接略過接觸，不必產生虛構的出口讀值。
- `finite_contact` 要求 v > 0，血相溶解容量 β 正，d = βp，並滿足 M9 的有效平衡式。G、K、D 分別除以 v，β 已按每 L 表示。以 `HemeContact.physical_balance` 還原 J 和真實氣庫 KP = G−J，證 −v(B+F) ≤ J ≤ G，末氣庫加混合後血量所含 CO 等於初始總量。再由 `HemeContact.direction` 核對 D > 0 時 J 的方向取決於末端 P−p，D = 0 時 J = 0。
- `membrane` 對每一氣體分開取 K > 0、D ≥ 0，以 `SeriesCapacity.bounds` 的共同分率一得到 H = KD/(K+D)。令 P=(G+Dp)/(K+D)，則 J = D(P−p) = H(G/K−p)。D = 0 時 H、J 皆零。氧及二氧化碳可各以 mL STPD 和 mL STPD/mmHg 記帳，CO 用 mmol 和 mmol/mmHg。D 是整步接觸量，不再乘步長。
- `counterexample` 直接引用 M9 的正向例，1 L 接觸只轉入 2 mmol。若把旁路一併當成接觸量，會得到 4 mmol。另一例結合量增加與溶解量減少彼此抵消，J = 0。

單步結果要求三種氣體對應相同的接觸血量，各有獨立氣庫。未驗跨步路由、平行支路取用、氣體聯解唯一性、數值積分收斂或人體效應。

## 第五十五批預作清單

C.8 `heme-settlement` 已預檢。M12 接觸後，必須先核對能否把混合出口替換回已完成整步輸運的接收池。以同一種物質的實量表示，T 為輸運後池量，P 為已泵入的實量，M 為接觸後混回旁路的實量。三者非負。限定單一有限氣室，每筆交換只記一次，個別形態、池別與合計分開驗。

- NSForge 解 R+P=T+M。R 是有號候選量。已逐字比對 Lean 輸出與 `AtpRecovery.NSForgeExport` 相同，參數依序映射 M、P、T 到 glycolytic、hydrolysis、oxidative。重用 `AtpRecovery.storage` 的等式，取 prior=T+M。只共用實數代數與 mmol 單位，不套用 ATP 的臨床語意，也不取正部截斷。
- 補證 T=Q+P−L 時 R=Q+M−L，且 R≥0 ↔ P≤T+M ↔ L≤Q+M。用 M12 的 `HemePerfusion.parcel`、`finite_contact` 與 M11 的 `HemeRedistribution.amount_balance` 核對交換前後。血側只加 M−P，氣室扣同量，池內再分配不改變合計。沿用 `GasLedger.oxygen_four_stores` 核對同單位的四庫總帳。氧、二氧化碳與兩種 CO 形態各有獨立的非負條件。
- 反例取無 Hb 的合成血批。單位 mmol，P=152/1920，T=117/1920，M=32/1920。接觸量 v=1/10 L，入口溶解濃度 19/24 mmol/L，初氣量為零，K=D=3/4，溶解係數為 1，末血側分壓 1/6，交換 J=−1/16。氣室與出口皆非負，R 卻為 −3/1920。即使全域守恆也必須拒絕。另驗恰好歸零及無交換。未涵蓋數值積分收斂、多區通氣或臨床效度。

### 第五十五批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/1726ee46b0ed9542a5dbae9db4b1ff3956d2f4cd/examples/formal/heme-settlement.json) 交給同版 `nsforge derive`。核對下列兩個摘要後，將 `formal.lean` 與 M5 的 `atp-recovery.json` 匯出逐位元組比對。兩者 SHA-256 均為 `88a005c6e05bec244bcd7ece43b6188982ebf09ebd79ed192bc4b3d4455f30af`。新命名空間 `HemeSettlement` 直接使用原定義，保留獨立的輸入與模型摘要。M、P、T 分別為混合出口量、已泵入量、輸運後池量，皆為同一物質的 mmol。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `heme-settlement.json` · AtpRecovery (mixed, pumped, transported) | `81b617a1e360c2f84e4e269c7bbc72d48d15ba157f81ec47032355157e9e5c41` | `3800991011164ac593746b6927a4987ede990038a642639d15e8d76279e26564` |

### 第五十五批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/1845ac3b93ca94cc6c4c184ed76900fa6c364639/reviews/FluidKinetics.json)比對 17 個候選。M12 檢查氣室和出口血批。若泵入的物質已部分排出接收池，即使這兩端都可行，替換仍可能使接收池變負。

- `HemeSettlement.feasibility` 取 `AtpRecovery.storage` 的 prior = T+M，重用原式 R+P = T+M。設 Q 為期初池量，L 為排走量，若 T = Q+P−L，則 R = Q+M−L。非負等價於 P ≤ T+M，也等價於 L ≤ Q+M。等號表示剛好歸零，M = P 時池量維持 T。負值應拒絕，取正部會破壞守恆。
- `single_post` 由 `HemePerfusion.parcel` 取 J = M−P。M12 的 `finite_contact` 可給出 J ≤ G，保證末氣庫 G−J 非負。接收池另需 −T ≤ J。把同一筆 J 加到 T、從 G 減去，則 (G−J)+R = G+T。即使合計可行，各形態仍要分開查驗。
- `counterexample` 用 `finite_contact` 核實上列無 Hb 的合成反例。取 Q = 0、L = 35/1920、回流量 5/1920，四庫合計維持 1/5 mmol，但 R = −3/1920 mmol。
- 另可獨立代入 [四庫等式](../lean/BloodGas.lean#L142)。令 inspired = expired = 0、uptake = J、pumped = P、drained = L，則動脈項恰為 R。若有外加量 i，可取 consumed = −i，四庫合計增加 i−lost。逐池使用 [M11 形態換算](../lean/FluidKinetics.lean#L5153) 時須先滿足轉移界、正體積及正換算係數。形態間再分配不改變總量，無須再次登記 J。

以上是單步實數等式。各氣體及血紅素形態須各自使用一致單位，不得把不同成分或單位混加。未驗跨模組整合、數值積分、通氣控制或臨床效度。

## 第五十六批預作清單

C.8 `nitrogen-balance` 已預檢。M14 在單一剛性氣室引入四種乾氣的等量進出。先通氣，再沿用 M12、M13 接觸與單次回寫。只在沒有其他氮氣轉移的前提下，以氮氣作為獨立的收支檢查。各量均為合成 mL STPD。

- NSForge 以期初氮量 B、期末氮量 A、呼出氮量 E、吸入氮分率 f，解 B+Vf=E+A。f>0 時 V=(E+A−B)/f，且 E+A≥B 才有非負解。驗唯一性、定庫邊界 A=B 及 f=0 時反推不唯一或無解。零氮供氣仍能正向計算。這是暫態氮平衡，與血液的 Haldane 效應分開。
- 氣室原有 D>0，整步通過 V≥0。對任一氣種，初量 g≥0、吸入分率 q≥0。設 x 是被洗出的舊氣體積，0≤x≤min(D,V)。重用 `CarrierShare.withdrawal` 及 Mathlib 指數界，核對 x=D(1−exp(−V/D))。驗呼出 Eᵢ=xg/D+(V−x)q，期末 Aᵢ=(D−x)g/D+xq，兩者皆非負且合計 g+Vq。四種氣的初量總和為 D、分率和為一時，呼出總量為 V，通氣後的總量仍為 D。後續肺血接觸另記一次。
- 合成反例取 D=4、V=4 ln(2)、B=2、f=1/4。此時 x=2，A=3/2，E=1/2+ln(2)。忽略氣室庫存改變會多報 2 mL。另驗 f=0、B=A+E 時不只一個入量可行。以不除 f 的原式檢核極低氮分率，不能把病態的反推結果當作真值。未涵蓋多區肺、氮溶解或臨床資料。

### 第五十六批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/0a193eab7a8dc7daac4c2c474d63653efec09474/examples/formal/nitrogen-balance.json) 交給同版 `nsforge derive`。核對以下兩個摘要與 `formal.lean` 的 NSForgeExport。位置參數依序為末氮量 A、排出氮量 E、入口氮分率 f 和初氮量 B。只有 f 無因次，其餘與輸出 V 均以 mL STPD 計。V 是總吸入量。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `nitrogen-balance.json` · NitrogenBalance (ending, expired, fraction, opening) | `6f819fd0b2c1b3dd6b2ba43a273c9e999d102c7f9243edaab92cf3fc915e1b4f` | `8dcd7b4aa2b1e5727fd7895259b4cf2a73adb257e074022303cbe49fdc8e8799` |

### 第五十六批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/5d48a579302df0bdcfb814ec889500ef4c0e3a17/reviews/FluidKinetics.json)比對 24 個候選。給定連續均勻混合的指數洗出式，已有的先混後抽或先抽後混公式不能取代它。

- `NitrogenBalance.washout_bounds` 以 `Real.exp_le_one_iff`、`Real.exp_pos` 及 `Real.add_one_le_exp` 證 0 ≤ x ≤ V 且 x < D。V = 0 時 x = 0。V 可以大於 D。
- `species` 用 `CarrierShare.withdrawal` 取 fraction = 1，確保舊氣排出量介於零與初庫之間。另計進氣直接穿過及留存部分，逐種證非負和守恆。零流時無排出、庫存不變。
- `four_gases` 對同一 x 的四項求和，證總排出量為 V、總末量為 D。以非空末庫直接套用 `WetVolume.partial_pressures`，各項分壓加水汽壓為總壓。此處的末量是血液接觸前的乾氣庫，之後才依 M12 和 M13 結算每一氣體。
- `recovery` 以 B+Vf=E+A 驗證反推。當 0 < f ≤ 1，任何實數解都等於匯出值，非負恰等價於 B ≤ A+E。A=B 時得到 E/f。若 f=0，B=E+A 時所有入量都符合，否則無解。當 f 很小，直接用原式驗算已知入量，避免誤差被除法放大。
- `counterexample` 以 `Real.exp_log` 核實舊氣恰剩一半。暫態式還原 4 ln(2) mL，將末氮量誤設為初氮量則多報 2 mL。另取 f=0、B=2、E=1/2、A=3/2，任意總入量都符合同一氮平衡式。

前提為單一步驟的固定入口組成，氮量反推另假定氮無其他轉移。未從微分方程推導洗出式，也未驗浮點誤差、多區通氣、血液結合效應或臨床適用性。

## 第五十七批預作清單

C.8 `variant-oxygen` 已預檢。考慮同一合成檢體中三份可溶製備 HbA、HbF、未聚合 HbS，共用一個氧張力 P。各型功能容量 A、F、S 以 mL O₂ STPD 表示，分別乘上同一 P 下的飽和分率 a、f、s。V 是血液體積（mL），α 是每 mL 血液每 mmHg 的溶解氧量。逐型記錄 g 和每克容量，不能直接用質量比代替容量比。

- NSForge 由 Q−αVP=Aa+Ff+Ss 求總氧 Q。V、α 皆正，P、各容量非負，三個飽和分率均在 [0,1]。驗 αVP≤Q≤αVP+A+F+S。以 `FetalSaturation.mix_bounds` 重用容量加權，S=0 時退化為雙曲線。零容量時只剩溶解氧，總飽和度無定義。溶解量只計一次。
- 先查 Adair 結合多項式 Z(x)=Σ bᵢxⁱ（i=0…4，b₀=1，其餘正，x 為正比例縮放的 P）。飽和度為 Σ i bᵢxⁱ/(4Z)。對 0≤x<y，交叉相乘後可用 i>j 的 (i−j)bᵢbⱼ(yⁱxʲ−xⁱyʲ) 非負項配對，含嚴格正的 (1,0) 項。既有雙曲線 `FetalSaturation.strict_mono` 處理容量混合的單調性。固定材料與體積時，溶解項另給 |P−P′|≤|Q(P)−Q(P′)|/(αV)，即使完全無 Hb 仍成立。區分唯一性與數值迭代收斂。
- 合成反例以 a=1/4、f=1/2、s=3/4，三型各 1 g，容量分別為 1、5/4、3/2 mL O₂。結合總量 2 mL，容量加權 8/15，等質量平均卻是 1/2。若三型容量改取 (1,2,1) 或 (2,0,2)，兩組總容量與結合總量皆相同，單點無法辨識組成。不推論 HbS 聚合、臨床曲線、變異型 CO 親和力或動態酸鹼反應。

### 第五十七批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/bf6e9306435c6415c6ae7538b5bb96c501386a54/examples/formal/variant-oxygen.json) 交給同版 `nsforge derive`，核對下列兩個摘要與 `formal.lean` 的 NSForgeExport。位置參數依序為 A、F、P、a、f、s、α、S、V。氧量與各型功能容量均以 mL O₂ STPD 計，壓力為 mmHg，三個飽和度無因次。溶解係數 α 與檢體體積 V 分開記錄。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `variant-oxygen.json` · VariantOxygen (adult, fetal, pressure, sat_a, sat_f, sat_s, solubility, soluble, volume) | `8e0608ce07d543c617c0a1c4bfe43afebd955f672f9446a5db43c09f40781588` | `3c80cbb1d1d900a5dad878f36a2d1cd603bffc472e36b45e16307a9b1406268d` |

### 第五十七批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/1e60e08e4d5b7666bf5a59d4a38059ee75d7d6b2/reviews/FluidKinetics.json)比對 9 個候選。單一 Hb 濃度的既有證明使用固定常數和每 dL 基準。本項以整份檢體的實量計算，各型容量分開，總溶解量只加一次。

- `VariantOxygen.adair` 驗四階佔位式在非負張力上連續且嚴格遞增，起點為零，值域包含於 [0,1)。首階係數嚴格正，其餘三階只需非負。正的固定壓力縮放可併入各次係數。交叉乘積的差分解為張力差乘正因子，無須除以張力。
- `capacity` 直接驗匯出等式及上下界。總容量為零時僅剩 αVP，無須賦予總飽和度。`weighted` 要求總容量為正。當 A+F>0，兩次套用 `FetalSaturation.mix_bounds`，先取 F/(A+F)，再取 S/(A+F+S)。S=0 自動回到 H3 的雙曲線，A+F=0 則直接取 s。
- `pressure_bound` 在共用張力域內只要求各曲線不減。即使各型容量皆為零，正的 αV 仍使總氧嚴格遞增，兩次張力之差的絕對值不超過總氧差的絕對值除以 αV。此處三條曲線須在同一 P 評估，獨立給定三個飽和度僅足以驗正算式。
- `inverse` 對固定材料與體積、連續不減曲線及 u ≥ 0，套用 `intermediate_value_Icc`。當目標量在 [Q(0),Q(u)] 內，恰有一個 [0,u] 內的張力達標。上一項可用於從總氧殘差估計候選張力誤差，不保證迭代法收斂。
- `counterexample` 取合成多項式 Z=(1+P/r)⁴，r 分別為 120、40、40/3 mmHg。共同張力 40 mmHg 得到上述三個飽和度。等質量平均低估容量加權飽和度，而相同單點及總容量也不能唯一辨識組成。

只驗固定可溶製備的實數模型，未驗材料常數、跨池輸運、病理聚合、氧化與競爭結合或臨床適用性。

## 第五十八批預作清單

C.11 T3 `thermal-carbamate` 已預檢。區分兩個問題。獨立的氧合及去氧製備可在已知條件下校準位點，封閉全血則以同一批材料及固定總量求兩個溫度的讀值。校準用的 H、D 不必等於全血投影的末態。

- 端胺三態為中性 z、質子化 a、形成 carbamate 的 c。H 為細胞水中氫離子濃度（nmol/L），D 為同相溶解 CO₂（mmol/L）。由 a/z=H/Ka、c/z=Kc D/H 及獨立質子位點 u/(1−u)=H/Kb，分別還原 Ka=Hz/a、Kc=Hc/(Dz)、Kb=H(1−u)/u。氧合與去氧各一組。正值反推須檢查 H、D、a、c、z 為正且 0<u<1。比例等式本身允許 a=0。
- NSForge 解 r H₁ c₁ D₂ z₂=H₂ c₂ D₁ z₁，r=Kc₂/Kc₁。驗獨立等比例換算 H 和 D 不改變比值，互換兩溫時 r 取倒數。ΔT≠0 時 b=ln(r)/(ln(10)ΔT)，K(T)=K₃₇ exp(ln(10)b(T−37))。重用 Mathlib 指數與對數、既有 lognormal_ratio 的比值關係，核對反向及等溫不可辨識邊界。D=0 且 c=0 無法識別 Kc，若 c>0 則矛盾。無須重證全血模型。
- 合成純態例取 27、37 °C，(H,D) 分別為 (40,1)、(80,2)。氧合端 (z,a,c,u) 由 (1/2,1/4,1/4,1/3) 變為 (1/4,1/2,1/4,1/3)。c 相同，Kc 卻由 20 變為 40。去氧端由 (1/4,1/4,1/2,1/5) 變為 (1/3,1/3,1/3,1/2)，Kc 由 80 變為 40。兩個純端點按同一半權重混合後交換標籤，混合觀測不變。僅兩份不同溫度的混合血氣一般不足以還原各端點。另以 32 °C 作合成留出檢查。

### 第五十八批推導與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/02b7056ef5274da587d06bab0d340a52033731f7/examples/formal/thermal-carbamate.json) 交給同版 `nsforge derive`，核對下列兩個摘要與 `formal.lean` 的 NSForgeExport。兩溫須對應同一製備的同一純態。輸入依序為 c₁、c₂、D₁、D₂、H₁、H₂、z₁、z₂。D 以 mmol/L 細胞水計，H 以 nmol/L 細胞水計，兩個分率與輸出 r 皆無因次。

| 檔案與位置參數 | 輸入 SHA-256 | 模型 SHA-256 |
|---|---|---|
| `thermal-carbamate.json` · ThermalCarbamate (c_a, c_b, d_a, d_b, h_a, h_b, z_a, z_b) | `c97defbc7b807b145dd8af73ad230d733f69051b97033d230db3ee1457aa8809` | `7d47824e99a44e231294928f300313a415848ed58731f71d3f66131d88a4ff8a` |

### 第五十八批判讀

[查重審查](https://github.com/u9401066/nsforge-lean4-bridge/blob/1bf104f723ba7ab400573a0d083f4c66372dd1b7/reviews/FluidKinetics.json)比對 19 個候選。既有 [lognormal_ratio](../lean/PopPK.lean#L129) 的兩個前因子同取 K₃₇，指數分別代入 ln(10)b(T₂−37) 與 ln(10)b(T₁−37)，即為同一比值關係。該獨立模組仍待核證。本次直接引用 Mathlib 的 `Real.exp_sub`，無跨模組依賴。

- `ThermalCarbamate.site_constants` 要求正的三態分率 z+a+c=1，且另一位點 0<u<1。三個交叉乘式唯一決定正的 Ka、Kc、Kb，並還原 z 的配分式。用 `UnboundFraction.as_level` 核對 1−u，u 不列入三態分母。氧合、去氧兩端各自套用一次。
- `ratio` 核對匯出原式、正值、Kc₂/Kc₁、互換兩溫取倒數。兩次 H 共用一個正換算因子，兩次 D 共用另一個，比值不變。這不代表 Kc 數值本身不隨單位改變。僅反推比值時允許 c+z=1，此時不能同時恢復正的 Ka。
- `slope` 在 K₃₇、r 正且兩溫不同時，證十進對數斜率唯一，交換溫度與比值方向後斜率相同。中點常數為正，平方等於兩端乘積。若輸入為 pK 斜率，先變號再轉為這裡的定義。
- `degenerate` 在 D=0 時，c=0 允許任意 Kc，c>0 無解。D>0 且 c=0 時只能取 Kc=0，無正比值可供取對數。相同溫度時，r=1 允許任意斜率，其餘比值無解。
- `counterexample` 核對合成兩端的 Kc 比值 2 和 1/2，氧合端點在 32 °C 得 Kc²=800。半權重混合沿用 `FetalSaturation.mix_bounds`，對每一分率逐項交換標籤都不改變觀測。若只交換第一溫兩個端點，第二溫兩者的 Kc 同為 40，兩條純態比值就會對調。

此例只指出固定半權重混合分率不足以識別端點。沒有證明任意全血讀值都相同，也未驗兩溫血氣求解、近零濃度的數值穩定性或人體斜率。32 °C 為合成內插檢查，無獨立外部量測。

## 第五十九批預作清單

E.1 給藥紀錄與血漿採樣配對、K.3 成人基準資料來源。本批查重後保留三個既有數學對照，不增加定理或調高驗證等級。

- `delivery-offset` 的 `DeliveryOffset.exact_step`、`capped_balance` 和 `window` 分別涵蓋理想管路、受可用量限制的實際入帳及整段庫存差額。已知逐步接受量時沿用原收據。只給累積量時要求同一物質、單位及連續段落，保留段首值。若累積量不含直接注入，該量另記一次。若已含直接注入，必須先知道該分量才可分開。總和相同無法推出步首與步末之間的時間分配。
- `BolusExport` 與 `BiexpExport` 既有結果限指定模型和採樣假設。不得把多次給藥、推注前後不明的採樣或相同時點的衝突值當成既有定理中的獨立觀測。採血時點、報告可用時點及實際步長由資料層核對。
- K.3 逐欄保留實測、估計與基準的區別。資料來源、受試條件、部位、病理背景與原模型適用域屬觀測契約。形式代數無法判定這些外部前提。只有新增可明述且查無既有覆蓋的數學義務才另排證明。

## 第六十批預作清單

B.6、J.9 以同一採集的 ECG 搏界配對近遠端壓波、射血、呼吸及袖帶放氣。先核對既有證明與量測設計，無需新增物理方程。

- 用 NSForge `design` 的線性差分模型，令從近端到遠端的原始足點時間差為血管傳遞、時鐘偏移差與設備延遲差之和。三者以秒表示，同一方向取差。只有一筆腳差時秩為 1，變化 (1,−1,0) 不可見。若候選只分別量兩項偏移，需兩者齊備。共用時鐘或獨立合併校正時要另列已知條件。預檢輸入摘要 `327a8559b5326fe581e616a04b469905d6c9abbe9def4263528a2de81043386d`。
- 合成例原始差 18 ms，時鐘差 +4 ms、設備差 +3 ms。校時後 14 ms，校正設備後 11 ms。下游若另收設備差，輸入 14 ms 和 3 ms，避免扣兩次。反轉順序時三個有號差同時變號。跨窗重疊、不同採集、同步缺失、同名不同裝置與中途斷訊皆需保留來源和拒絕原因。
- 重用 `PulseVariation.lean` 的 `CRB.pulseVariation_bounds`、`PulseExport.scale_ambiguity` 及 `Windkessel.lean` 的 `CRB.windkessel_scaling`。正低壓和同尺度前提下的變異界、比例不變性和壓力不能唯一辨識流量的反例，都未證明兩軌對應同搏。設備、都卜勒獨立性與有效區間是資料審查條件。袖帶放氣區間和完整呼吸週期各自配對。

## 第六十一批預作清單

J.7 觀測血氧有效時段，B.1、B.4 對照容量事件與肺循環內轉移量。重用已核證的實數恆等式，觀測時序與來源另審。

- B.4 的 U、PA、PV 分別為中心上游、肺動脈及肺靜脈分庫，單位 mL。在沒有其他分庫外部支路的同一區間，Q 為有號回流，R 為右室實送，B 為肺床實送，L 為左室流出。ΔU=Q−R、ΔPA=R−B、ΔPV=B−L。代入 `GasLedger.oxygen_four_stores` 的實數參數 (U, PA, PV, 0, Q, 0, R, 0, B, L, 0, 0) 得總變化 Q−L。只重用轉移相消的代數。血容量和氧量的量測不可互換。B.1 計中心總量或三分庫和時擇一，外部輸入與失血分開記錄。
- NSForge `design` 已預檢，輸入摘要 `2811afb1442ddb12a268b7889886e9bb4720507c7fe86fa4dd1b455d32f88731`。已知 R、L 和總肺變化仍可沿 (ΔPA,ΔPV,R,B,L)=(−1,1,0,1,0) 變動。任一分庫變化可識別 B，重測總量無效。取起始各 100，Q=6、R=8、L=7。B=5 時為 (98,103,98)，B=6 時為 (98,102,99)。交換兩組庫量與流量，總殘差仍為零。重用 `RouteResidual.worst` 與 `RouteResidual.cancellation` 核對各庫。缺同搏有效邊界時不能按經過時間均攤整段流量。
- J.7 若前次值與目標已轉成 [0,1] 分率且 τ>0，則有效時步的理想更新 x′=x+Δt/(τ+Δt)·(y−x) 可重用 `LungRecruitment.implicit_step`、`LungRecruitment.no_overshoot`。未核證浮點或裝置演算法。失訊、未定標與重獲的歷史必須另記，稀疏顯示不能證明未失訊。功能性血氧和分率血氧依不同分母，不能直接合併驗收。

## 第六十二批預作清單

A.2 分支示蹤、A.4 肺葉位移與 A.5 區域實送量。先分辨採集可觀測性與守恆恆等式。以下均為合成量，沒有人體資料。

- A.2 以固定容積 D>0、單方向位移 V≥0、入口示蹤分率 q 不變、初始示蹤量 g≥0 為前提。D、V、g 用同一體積基準。重用 `NitrogenBalance.washout_bounds` 和 `NitrogenBalance.species`。舊氣排出體積 x=D(1−exp(−V/D))，流出示蹤量 E=xg/D+(V−x)q，末存量 A=(D−x)g/D+xq。E+A=g+Vq。V=0 時 E=0，不能求出口平均分率。D=0 的直通分支另審。原入口與庫內分率相同時改變 D 不影響出口分率。只量共同氣道不能替代對端分葉觀測。
- A.4 用 NSForge `design` 預檢五葉線性量測，輸入摘要 `59c9b8f8a28bc2be734079038b8ca45d40b8bb727d83d12327aa86467bc8a6a6`。同一時窗、同向位移按左上、左下、右上、右中、右下排列。假設各阻抗通道已有已知靈敏度並正規化至共同體積尺度。五葉總和與權重 (2,2,1,1,1) 的通道共兩個獨立觀測。左上加 δ、左下減 δ 保持兩讀值不變。增加權重 (2,1,0,0,0) 的通道，可由新增通道減原通道加總和求左上位移。原權重等比例重測無效。不能以口端潮氣量代替五葉位移和，不能從這個算例推出真實裝置靈敏度或空間配準。
- A.5 `FlowAllocation.exact_split` 僅保證總權重正且同一總流量按同一組比例分配時各項相加還原總量。外部阻斷、有限供體及逐區限量後應比對實際轉移收據。零權重總和、區域缺失、手術去除與零灌流分開。 `BreathTiming.phase_next` 僅涵蓋整數命令時鐘。兩者都沒有核證跨裝置同步、切除邊界或同時相的臨床量測。查重後沿用既有宣告。

## 第六十三批預作清單

C.10 同次採血的全血活化凝血時間（ACT）及血漿 anti-Xa。資料配對、截尾判讀、方法可比性各自檢查。以下是合成例，不含儀器標準或臨床閾值。

- 先排除不適用的舊命題。已核證的 `SaturablePass.removal_bounds` 約束固定條件下的單步底物轉移。`InhibitionLoss.comparison` 也有自己的動力學前提。兩者都不能將 ACT 秒數換算成 anti-Xa 活性，或由檢驗報告推定採血身分。未找到可直接覆蓋兩種檢驗配對的已核證宣告。
- NSForge `infer` 預檢輸入摘要 `d7701c653779acaf655ff88d7c39541d2ab2a95572ab81f4b1a02c5491b3cc79`。對同方法兩個獨立的右截尾結果 a>20 秒、b>30 秒，b>a 未定。例 (21,31) 及 (40,31) 給出相反順序。若 a=30 且 b>30 則可推出 b>a。若 b≥30 則允許相等。自相矛盾的前提應報衝突。保留嚴格與非嚴格界、量得的確值及無法判讀三種語意。失敗檢驗不能補作超時。這是有理線性算術的反例，沒有新增 Lean 宣告。
- 僅同一採血事件、明確基質、方法、儀器和時序的檢體可對照。兩個報告的可用時刻分開。僅在分析物、校正品、批次與協議一致時審查模型對同一檢體的 anti-Xa，保留標準範圍與設限狀態。無校正或超出標準範圍的模型輸出沒有可比的活性值，不能填零。待個別採血與獨立儀器資料。

## 第六十四批預作清單

H.4 刺激與直接行為、L.1 停輸和恢復區間、F.3 痛覺與呼吸、H.5 切皮運動及 G.3 同刺激反應預測。先分清量測、模型與可用時刻。以下只用合成秒數。

- NSForge `infer` 預檢摘要 `a432fad2b722ea6ba1dcf5488f40d17c2c491db8345a4308e66c6c093407f165`。在固定協定、可判讀且只有一次負轉正的假設下，轉換時刻 t∈(60.125,61] 秒。最後正實送步之後另觀察到完整零步，停送時刻只知 s∈[60,60.25] 秒。t−s∈(−0.125,1] 秒。可取 t=60.2、s=60.25 或 t=61、s=60.1，故不能判定 t>s。若 t>60.25 則必真，若只知 t≥60.25 則可相等。這不表示觀察者在 t 發問，也沒有核證單調恢復、精確停送或因果效應。
- `EffectLag.rk4_gap` 和 `EffectLag.falling_plasma_witness` 的已核證例子顯示，血漿濃度降為零後的一個指定 RK4 步，效應室仍可為正。停輸、零血漿、零效應與恢復反應都要分開記錄。給藥指令、實送結束、再次啟動、追蹤截止不可互換。
- `JunctionState.implicit_step`、`recovery_only`、`fast_product` 及 `ReceptorReserve.response_bounds`、`single_ligand` 限各自狀態和受體假設。查重未見直接核證肌鬆遮蔽狀態、病人行為或特定反應機率校準的既有宣告。按刺激 ID、方法與來源分開指令反應、回憶、自主呼吸、痛覺、切皮與運動可判讀性。肌群及四刺激時間各自保留，控制通氣量不可作自主呼吸標籤。模型機率不能補直接量測。這些觀測層問題不新增 Lean 定理。

## 第六十五批預作清單

J.10 四連刺激及腦電雙頻指數（BIS）、L.2 逆轉後各功能端點、L.3 復發追蹤。先核對量測能分辨什麼，再核對各次評估是否來自同一事件和預定條件。

- NSForge `infer` 合成預檢摘要 `e4526175f9745e25b0ac2957bc55d6d30c51d4bd2846513cce2582f161a61aed`。有效刺激、同一已校正通道、非負振幅，第一脈衝 T1 精確為 2 mV，第四脈衝僅知 0 ≤ v < 0.2 mV。令 2r = v，則 0 ≤ r < 0.1。r = 0 仍未決，(v,r) = (0,0) 和 (2/15,1/15) 均可行。非嚴格檢出界會允許等號。第一脈衝未測或為零不能照用，無效刺激也不能當限下振幅。先分肌電與張力、肌群、頻率、基線和裝置校準。
- `JunctionState.implicit_step`、`recovery_only`、`fast_product` 及 `EndplateShift.washout` 限於指定的快慢狀態模型。`BaselineDrift.sample_window` 與 `inverse_bounds` 限各自漂移和倒數界的前提。未見直接核證臨床檢出條件、BIS 校準或復發標籤的宣告。固定分母只需有理線性算術，無新 Lean 命題。
- 以明示逆轉實送事件及獨立評估窗分列手肌、膈肌、自主呼吸、氣道保護和指令回應。BIS 不替代行為。復發需要事先固定的定義、可比較的先前恢復和後續評估。若必訪中間窗缺件，即使末次評估正常也不能斷言無復發。不得以模型洗出曲線、控制通氣或自訂臨床閾值補齊。

## 第六十六批預作清單

A.9 低氧灌流反應、F.5 離體酵素洗出、F.6 毒蕈鹼受體器官反應、G.1 心室負荷與控氣試驗。先檢查可辨識性、分組與預測封存，再比較相同留出標籤上的預測。

- NSForge `infer` 合成預檢摘要 `fa9b6a7b5b22463108addeef5b83667b840d7018b358a178cb39539c8c22c124`。固定心室、收縮狀態及量法。收縮末跨壁壓 P = E max(V−V₀,0)，E ∈ [0.05,20] mmHg/mL，V₀ ∈ [−150,300] mL。已知 50 mL 時 80 mmHg，必有 V₀ < 50 mL。只在此點及更高容積的正壓支寫 P = EV+b，b = −EV₀。於 60 mL，(E,b) = (2,−20) 與 (2.1,−25) 分別預測 100 及 101 mmHg，單點無法決定。重複同一負荷也沒有新資訊。若另有 70 mL 時 120 mmHg 的精確訓練點，60 mL 時才可推出 100 mmHg。保留該點實測供留出對照。勿推至截斷支或含噪個體。
- 已查 `VascularGain.bounds`、`ReceptorReserve.single_ligand`、`JunctionState.recovery_only`、`ChemoReserve.saturation`、`EffectLag.rk4_gap` 與 `PressureIndex.common_units`。各限於原有數學前提，均不證明心室負荷辨識、製備獨立或留出有效性。固定容積之線性問題可直接核對，無須新增 Lean 宣告。
- 分清同人新負荷、新受試者、同製備新試次和獨立製備。低氧時間序列保留未評分的中間刺激，洗出分列定量失活比例與留出活性，M2 和 M3 各依自己的量測與對照。控氣試驗分開單藥與真實聯用，無聯用不能驗交互項。資料來源、版本、分組、預測與標籤封存次序不明者，列出缺件，不以訓練分數代替驗證。

## 第六十七批預作清單

A.8 笑氣切換、B.2 上下腔靜脈回流、E.4 灌流相關藥物動力學、H.1 動脈壓力反射。各自先核對同一事件的輸入、實測與預測時間窗。

- NSForge `infer` 合成預檢摘要 `2999becc2aa9e9f38240065e740bbfc599b6a83a94b23a159c9b410339978290`。固定共同上游、啟用雙支路且不含動態重分布。兩支導度 u、l 均為正，合計 0.1 至 10 L/min/mmHg。有效壓降分別為 6、3 mmHg 時只知 6u+3l = 4.5 L/min。換到 4、3 mmHg，總流量 q = 4u+3l。取 (u,l) = (1/2,1/2) 或 (5/8,1/4)，可得 3.5 或 3.25 L/min。原總量不能唯一決定新窗流量。第二窗若只同比例改變壓降，仍未辨識。另有相同導度下 6、6 mmHg 時 6 L/min 的獨立訓練窗才可推出 q = 3.5。保留目標窗實測作留出。
- 查重 `LungRecruitment.implicit_step`、`no_overshoot` 及 `RenalBalance.step`、`endpoints` 只支持其份額更新及分配前提。`PerfusedExchange.regional_balance`、`no_flow`、`SaturablePass.removal_bounds` 與 `NitrogenBalance.washout_bounds` 限各自單步交換、移除或乾氣假設。未見直接核證支路導度辨識、外壓來源及臨床留出獨立性的已鎖宣告。固定壓降用有理線性推論，不新增 Lean 命題。
- 有效壓降需有來源，不能由單一 CVP 反推非應力容量。氣體體積須同基準，避免重計失血。全血與血漿濃度須獨立標示。壓力反射區分同一壓力輸入的回放與各自閉環的預測。不得用不同刺激或同步不足的量測評同一誤差。

## 第六十八批預作清單

D.1 區域肌肉耗氧、D.5 鈣釋放與整體代謝、F.8 神經輔助藥物、F.9 不同暴露間隔下的適應。僅核對既有外部觀察與鎖定輸出。預先標示人或製備、時間窗、物種與單位。

- NSForge `infer` 合成預檢摘要 `56cd4677ca58baa6309a743787e243486355a6836298057b4451acbb2b627e0e`。同窗淨呼吸輸入 30 mL STPD O₂，假設沒有其他外部轉移，總庫增加 4。肌肉實耗 m、其他耗量 o 非負，故 m+o=26。獨立區域淨輸入 6，包含有號局部庫變化 d，故 m+d=6。局部庫已在總庫中，不重複扣除。預檢兩解 (m,o,d)=(5,21,1) 與 (4,22,2) 都成立。若有獨立證據 d=1 才能由此區域量得 m=5。不能把模型零局部庫的假設當成外部觀測。
- 查重 GasLedger.oxygen_four_stores 的同一筆內轉兩端相消，沒有另設局部肌肉氧庫。MuscleShare.allocation、PoolingBias.identity、BedUptake.minimum、AtpRecovery.storage、BedRecovery.fresh_deficit 及 credit 分別限於其分配、攝取與恢復條件。HeatLedger.balance 不能由熱反應標定鈣通道速率。UnboundFraction.as_level、MixedLevel.competing_exits、ReceptorReserve.single_ligand 及 JunctionState.implicit_step 不涵蓋製劑及臨床個體外推。使用既有有理線性推論，暫無須新增定理。
- 對照時分開開啟分率與同窗實際轉移量、游離與總濃度、不同對映體與途徑、指定刺激的序位反應與腦電指標。相同累積暴露要注明是實送量或哪一種積分。先取段首觀察，再推進該段，保留無適應基準。沒有時序與獨立量測時不從單一結果反推細胞歷程。

## 第六十九批預作清單

D.2 與 L.4 的多站位供氧協定，以及 J.8 與 K.4 的斷線讀值。兩者都要核對事件的實際發生窗、顯示時刻及最後一個有效窗。

- NSForge `infer` 合成摘要 `4972c9774a0ff261b6593d075a88339e3c981e2ce82c01ea9d5810e30302bfa0`。在完整 0.25 秒內，已知各互斥部位合計送達 5 mL STPD O₂。某站位 a、其餘部位 b 皆非負，a+b=5。該站位平均輸送率 q=240a mL/min。僅憑總量不能判定 q 是否達合成研究界 240。預檢 (a,b,q)=(1,4,240)、(239/240,961/240,239) 均成立。短缺面積各為 0 和 1/240 mL。不得從外部灌流與病人血流的重複總和推算站位量，不能把攝取量當輸送量。
- 重用 OxygenBalance.step、capped_credit、repayment_iff。各站先有非負期初欠量、短缺與餘量，回補效率介於 0 與 1，只能抵銷該站期初欠量。完整清償還需要本期沒有新增短缺。BedUptake.minimum 與 PoolingBias.identity 限定攝取前提，不證明供氧達標。逐站獨立保留不可回減的累積短缺和有條件可抵銷的餘額。研究界值須由呼叫者提供，跨界不表示已發生臨床損傷。
- OpticalSpan.span_bounds、inverse_iff 只核證有效雙點內插，不能從失聯的透光資料推論病人濃度。失聯與有流量但無同向轉移時，依延遲到達的樣本標記缺測，不能合併缺口兩側的半口呼氣。另列連線靜止、單通道超量程及重接。時序與來源屬整合核對，現有命題與固定時間窗有理推論足以支持本批數學部分。

## 第七十批預作清單

R11 核對 F.1 的有限多配體競爭，F.6 沿用同一空位方程。單步固定外部游離濃度，受體總量歸一化。自由濃度和解離常數同單位，時間用秒，解離速率用每秒。沒有有限配體庫的扣款，沒有從器官量測辨識微觀速率。

- 記起始空位 F 與占有 Bᵢ 非負，F+ΣBᵢ=1。令 zᵢ=h·koffᵢ、rᵢ=Cᵢ/Kdᵢ、aᵢ=zᵢ/(1+zᵢ)，Kdᵢ>0。末態 (1+Σaᵢrᵢ)F′=F+ΣaᵢBᵢ，Bᵢ′=(Bᵢ+zᵢrᵢF′)/(1+zᵢ)。消元後的兩項 aᵢBᵢ、aᵢrᵢF′ 之差給淨變化，不能當成實測單向總通量。
- NSForge 純量預檢輸入摘要 `277df816a32f2a17cfbcac9392c86ba1f0e880b58ce523cf75877223fcc18eaa`，Real/v1 模型摘要 `4a9259b64b3174d23a5a84498021fd0ef33fa51a004ce91eb37ed35c530b0670`。opening=F、released=ΣaᵢBᵢ、weight=Σaᵢrᵢ。推導驗收通過，匯出式已在本庫核證。另用未消元式作雙配體線性核對，摘要 `4e12f18b6f326e74cec0026cc45e0beaf2d8eb2e62d847e0f95303f048ae292f`。h=1/4、koff=(1,4)、r=(1,1)，(F,B₁,B₂)=(1/2,1/2,0) 時，末態為 (6/17,8/17,3/17)。
- 已有 MixedLevel.shared_plasma 可逐項代入 plasma=F、depot=B、forward=z、backward=z·r，覆蓋隱式步、非負與守恆。另有 MixedLevel.balance、JunctionState.implicit_step 與 DivalentSites.sites 可作純量或特例對照。既有來源的量綱不移植。重用有限和宣告，補匯出式與舊命題的對映。已索引來源與 Mathlib 未見直接覆蓋全正速率下的固定點等價，此次已補驗。對每個 zᵢ>0，固定點等價於 Bᵢ=rᵢF，故 F=1/(1+Σrᵢ)。時間為零時所有初態都固定，不可套用逆推。不同 koff 可有相同平衡而不同時序。

### 第七十批推導與重播

將 [固定純量輸入](https://github.com/u9401066/nsforge-mcp/blob/3dacf6b2a4b61dd034c25beaf7e8c59f108a716e/examples/formal/binding-vacancy.json) 交給同版 `nsforge derive`，核對前述兩個摘要與 `BindingVacancy` 內的 NSForgeExport。依次傳入 opening、released、weight，三者及輸出皆無因次。另用 `nsforge infer` 讀取[雙配體例](https://github.com/u9401066/nsforge-mcp/blob/3dacf6b2a4b61dd034c25beaf7e8c59f108a716e/examples/infer/dual-binding.json)。直接聯立 5u−f=2、2v−f=0、f+u+v=1 得 17f=6。這筆有理數對照不取代有限配體的證明。

[查重審查](../reviews/FluidKinetics.json)比對 18 個候選。雙配體平衡可參照 `DivalentSites.sites`，單配體可參照 `JunctionState.implicit_step`。前者沒有時間步，後者的空位是單一占有的補數。一般情況直接重用 [MixedLevel.shared_plasma](../lean/FluidKinetics.lean#L1069)，不引入其他模組。

- `BindingVacancy.scalar` 以 F+R 作為總量、1 作為基準值、W 作為額外權重，沿用 `MixedLevel.balance`。給定 F、R、W 非負且 F+R≤1，匯出值是空位方程唯一解，介於 0 和 F+R，W=0 時取上界。
- `competition_step` 代入 N2，先證 R≤ΣBᵢ，再驗全部分率非負、合計為 1、各自符合未消元的隱式式子。zᵢ=0 時該項不動，全部 zᵢ=0 時空位也不變。rᵢ=0 時仍有 Bᵢ′=Bᵢ/(1+zᵢ)，當步不必清空。
- `fixed_iff` 要求每個 zᵢ>0。動態步保持初值，若且唯若 F=1/(1+Σrᵢ) 且每個 Bᵢ=rᵢF。固定點不保證有限時間到達平衡。零時長時不能從初值不變推斷平衡。

本批只驗實數上的受體分率。未驗浮點近似、配體排序、器官輸出、特定受體的動力參數或人體反應。

## 第七十一批預作清單

B.7、B.8、D.3、H.6、J.14、K.2 的蒸發外流。每個時間窗追蹤同一筆皮膚失水 s 和氣道淨失水 a（mg），兩者非負。明示水密度 ρ>0（mg/mL）及潛熱係數 λ>0（J/mg）。外流 V=(s+a)/ρ，人體損失的潛熱 Q=λ(s+a)。兩者分別以負號入帳。這裡的 Q 不含顯熱或其他熱交換。

- NSForge 固定係數線性預檢。合成 λ=121/50、ρ=1000、Q=121/5 時，V=1/100 mL 可推出，輸入摘要 `fe9d2c62a1d31032e2e410aefc0034f6820d1c7f5f60bd1f37e10201ac4a951f`。同條件下 a=4 mg 未定，摘要 `a99f2e5a228bd81f27f1e798aec9ba0aaef8b90297e84a7cb57e19f4afbc4d5e`。例如 (s,a) 為 (6,4) 或 (11/2,9/2)。若另知當步加濕需求 7 mg、實際供回 3 mg，才有 a=4。呼出端捕捉 2 mg 屬裝置庫存，不能再次計入病人失水。
- 優先重用已檢的 OxygenBalance.step（純量餘額，prior=加濕需求，credit=實際供回，deficit=0），HeatLedger.balance（核心、周邊各扣當地潛熱，內轉相消），TissueWater.water_conserved（ve 取已扣水之間質容積）。只替換代數變數，不移植各原領域的生理意義。逐項核對前提、單位與原始宣告，勿為同一恆等式再立名。
- 新的交接義務是兩帳共用同一實際外流量、在有限供體內只扣一次、移除純水時非揮發溶質不隨流出。先限明示單一供體、無汗、能足量供應的模型。完全回收、無通氣、零損失、超額回收及供體不足分開驗收。複數供體分配、汗鹽與生理校準未指定。以上三項舊定理均不保證耦合時序或浮點程式正確。
- 純水外流濃縮可直接特化已檢的 RenalParent.concentration_change。用初始間質液量 I>0、流出量 0≤V<I、非揮發溶質質量 M≥0。取原定理的 V=I、W=F=流出量、f=r=0，移除的溶質為零，濃度增量為 M·V/(I(I−V))，兩者皆正時嚴格增加。這只比較外流的前後瞬間，後續跨膜交換另計。

### 第七十一批處置與重播

將 [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/fd5144ec4db088944dce64e4136b4f5e98e1919c/examples/infer/evaporation-volume.json) 交給同版 `nsforge infer`。原命題 100V=1 為 `supported`。只將命題換成 a=4 時為 `underdetermined`，兩個輸入摘要及見證如上。[補充案例](https://github.com/u9401066/nsforge-mcp/blob/fd5144ec4db088944dce64e4136b4f5e98e1919c/tests/test_evaporation_volume.py) 固定加濕需求 D=7 mg 並加入 a+R=D。當實際供回 R 分別為 3、7、8 mg，對 a=4 的判定依序為支持、反駁、前提不一致。再把呼氣捕捉的 2 mg 算進人體外流會得到 0.012 mL，與原式的 0.010 mL 矛盾。

核對[原清冊](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/docs/proofs.tsv)與下列四條已核證宣告。此處只作實數代換，沒有新增定理或共同匯入驗證。

| 宣告 | 代入與適用條件 |
|---|---|
| [OxygenBalance.step](../lean/FluidKinetics.lean#L401) | (credit, deficit, prior)=(R,0,D)，0≤R≤D，得 a+R=D 且 0≤a≤D。無通氣且 D=0 或完全供回時 a=0，皮膚仍可能失水。裝置另記庫存變化為捕捉量減去供回量。 |
| [HeatLedger.balance](../lean/Thermoregulation.lean#L133) | 同一窗以 J 計，將 coreIn 與 skinIn 分別設為其餘淨熱量減去 λa 與 λs。exchange 與 muscle 同量異號相消，蒸發對人體總熱的貢獻為 −λ(s+a)。顯熱另列，不能以人體總熱變化代替蒸發潛熱。 |
| [RenalParent.concentration_change](../lean/FluidKinetics.lean#L3170) | 取原式 (M,F,f,r,W,V)=(M,V,0,0,V,Ic)，Ic 是毛細管交換後、蒸發前的間質容積。M≥0 且 0≤V<Ic 時，純水出口保留 M，故濃度增加 M·V/[Ic(Ic−V)]，M 或 V 為零時不變。這是跨膜交換前的瞬時比較。 |
| [TissueWater.water_conserved](../lean/FluidKinetics.lean#L234) | 令 ve=Ic−V、vi=C₀，沿用相同的有號移水量 W。此式只保證兩個庫的內轉相消，沒有從守恆推出供體足量或交換後正體積。 |

**三個水庫的交接**　只看同一窗的這些流量，單位皆為 mL。令濾出 F、再吸收 Rcap、淋巴回流 L 對血漿的淨變化為 ΔP=Rcap+L−F。先得間質 Ic=I₀−ΔP，再扣一次純水，最後移水至細胞。於是 I₁=Ic−V−W、C₁=C₀+W，三帳相加為 ΔP+(I₁−I₀)+(C₁−C₀)=−V。若另以全血記帳，不重加其中的血漿量。其他外部流入、失血與尿量仍須另列。

同一筆 s+a 必須同時決定 V 與 Q。零總損失時兩者皆零。間質不足或低於另定的安全餘量時，應拒絕該窗，不能只截減水量卻照扣全部潛熱。這些交接條件須另驗。未涵蓋出汗與鹽分流失、多供體分配、變質量熱容、裝置回收效率、人體參數或浮點實作。

## 第七十二批預作清單

J.15 旁路血漿運送。以實際受理的全血量和血紅素量換算各段血漿載體。被動物種庫的收支可獨立於有無糖代謝及分區氧供觀測。需核對同時運送的物種仍使用同一時間窗、同一批載體。

- NSForge 線性預檢摘要 `d087295647ddc129b93792c9aedcdaa3ae574533f6ec7fbb692287fd57be0464`。合成例固定血比容 1/2，腔室期初 200 mL 全血，進出全血各 100 mL，對應血漿 0.1、0.05、0.05 L。病人來源 c=4、預充 p≥0 均為 mmol/L 血漿。抽走 w、先混後回流 r、病人淨增量 d 均為 mmol。20w=c，30r=p+10w，d=r−w。只知等體積交換，d=0 未定。p=1、4、7 分別得 d=−1/10、0、1/10。若血比容不同，連血漿進出等量也不能從全血等量推出。
- 優先重用 CarrierShare.withdrawal、MixingOrder.contrast 和 MixingOrder.direction。第一項取正載體分率一致的均勻庫，或直接以實際血漿為基準、分率取一。後兩項要在同一體積基準比較先混後抽與先抽舊液，差值不另入帳。p=1 時回流 1/10，抽舊液只得 1/20，順序差 +1/20，與病人淨增量異號。零入口不除以零，空庫不指定濃度。
- 待核對零流、不同預充、串聯次序、同量不同血紅素、成分有無及各腔正體積。不得以關閉某觀測器補造零溶質，亦不可把體內回流列為外部輸液。上述實數命題不驗證跨腔程式、通透性、實際膜表面吸附或臨床校準。

### 第七十二批處置與重播

以同版 `nsforge infer` 讀取[固定案例](https://github.com/u9401066/nsforge-mcp/blob/139c83deb78ffa50cb346b450b492ea57a18e173/examples/infer/plasma-exchange.json)，核對上列摘要。未給預充濃度時，p=4 可使 d=0，p=19 則使 d=1/2 mmol，因此判定為 `underdetermined`。[補充案例](https://github.com/u9401066/nsforge-mcp/blob/139c83deb78ffa50cb346b450b492ea57a18e173/tests/test_plasma_exchange.py) 分別指定 p=1、4、7 時，對 d=0 的判定為反駁、支持、反駁。指定 p=−1 與非負前提不一致。

查對[原清冊](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/docs/proofs.tsv)及以下三條已核證宣告。全程以 L 血漿、mmol 溶質及 mmol/L 血漿計算。記腔室期初血漿量為 V，入口血漿量為 I，混勻後抽取的血漿量為 Q。

1. [CarrierShare.withdrawal](../lean/FluidKinetics.lean#L2075) 要求非負庫存、正容積及抽量介於零和容積之間。病人供體若有 U≥I 的正血漿容積，以 (draw, fraction, stock, volume)=(I,1,Uc,U) 得 w=Ic。混勻腔則以 (Q,1,Vp+w,V+I) 得回流 r。只有均勻母庫與抽出批次共用同一個正載體分率時，才能用全血體積並約去該分率。抽空後沒有可定義的剩餘濃度。
2. [MixingOrder.contrast](../lean/FluidKinetics.lean#L2116) 取 (draw, incoming, inlet, opening, volume)=(Q,c,I,p,V)。要求 V>0、I≥0、0≤Q≤V+I、c,p≥0。混合濃度 (Vp+Ic)/(V+I) 介於兩來源之間，回流 r 不超過混合庫存。病人淨增 d=r−w，腔內餘量 Vp+w−r=Vp−d。兩者相加抵消的是內部轉移。
3. [MixingOrder.direction](../lean/FluidKinetics.lean#L2145) 比較的是 r−Qp=QI(c−p)/(V+I)。Q=0、I=0 或 c=p 時差值為零，否則同號於 c−p。I=0 時不可用 w/I 反推 c。Q>V 時先抽舊液不可實行，Qp 只作代數比較。

**兩個差值**　在 V=1/10、I=Q=1/20、c=4 的合成例，w=1/5，r=(p+2)/30。當 p=1 時，病人淨增為 r−w=1/10−1/5=−1/10 mmol，順序差則為 r−Qp=1/10−1/20=+1/20 mmol。後者只比較兩種抽取方式，不能再入帳。

三條定理均未核證血紅素與血漿量的換算、串聯腔室的時間順序或浮點誤差。每段須另核對當窗實際收受的載體和物種量，不能把缺少的濃度當作零。本次只重用既有宣告，未新增或聯合核證跨腔模型。

## 第七十三批預作清單

J.4 濕式鹼石灰吸收劑。先查既有代數，再核對每一反應的元素、電荷與單窗能量。區分電路的反應要求量及經供體限制後真正入帳的量。

- NSForge 線性預檢摘要 `e2e15ffb055d97dd7553f22fecd91644e3dd36d7eb92c1df6598451e09687f3a`。可接觸 CO₂、期初 NaOH、Ca(OH)₂、Na₂CO₃ 依序為 2、4、2、1 mmol。捕獲 x、再生 y 均非負，x≤2，y≤min(1+x,2)。期末 NaOH 為 4−2x+2y mmol。採用合成熱係數 3 和 2 J/mmol，q=3x+2y J。已知 NaOH 末量仍為 4，無法推得 q=0。應核對 x=y=0 和 x=y=1、超支及補測沉積量。以上只是計量必要條件，沒有指定速率或任何臨床材料數值。
- CO₂+2NaOH → Na₂CO₃+H₂O，Na₂CO₃+Ca(OH)₂ → CaCO₃+2NaOH。核對元素矩陣 A 和化學計量矩陣 S 的乘積 AS=0。優先查 Mathlib 的 Matrix.mulVec_mulVec、Matrix.mulVec_add、Matrix.zero_mulVec 以推得封閉邊界的 A(n+Sξ)=An。逐列精確整數核對與 Lean 宣告分開。這組中性式的電荷為零，另需帶電反應驗收。
- 檢查 MixedLevel.balance、MixedLevel.stock_bounds 的濕膜用途及 HeatLedger.balance 的界限。產水量與膜內保留量須分開。沉積、放熱及產水均取當窗增量，不能用累積量直接重算。元素守恆不驗證傳質速率、吸收劑溫度、材料參數或可用年限。

### 第七十三批處置與重播

[NSForge 固定案例](https://github.com/u9401066/nsforge-mcp/blob/099723d9c1620d51806251acd04478ef088d42a9/examples/infer/absorber-heat.json) 交給同版 `nsforge infer`，核對上列摘要。只知鹼量不變可得 x=y，q=0 為 `underdetermined`。例如 x=y=0 或 x=y=1 mmol 分別釋出 0 或 5 J。[補測條件](https://github.com/u9401066/nsforge-mcp/blob/099723d9c1620d51806251acd04478ef088d42a9/tests/test_absorber_heat.py) 使用同窗 CaCO₃ 的**新增量** y。給定 y=1 mmol 可排除 q=0 並推出 q=5 J，y=3 mmol 則超過可用的 Ca(OH)₂。捕獲不得預支再生鹼，計量可行也不保證動力學能到達。

#### 兩個匿名 Lean 範例

使用 Lean 4.36.0 及 [Mathlib 固定版](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L808-L919)。第 808、817 行的 `Matrix.zero_mulVec` 與 `Matrix.mulVec_add` 只需向量指標有限及非結合半環的運算律。第 914 行的 `Matrix.mulVec_mulVec` 還需乘法結合及兩個求和指標有限。第一例取共同前提 `NonUnitalSemiring R`，物種 I 和反應 J 有限，守恆項 K 不必有限。第二例直接以整數驗兩欄，無須挑一組反應量讓兩欄誤差相消。

物種順序為 CO₂、NaOH、Na₂CO₃、H₂O、Ca(OH)₂、CaCO₃。A 的各列依序為 C、Na、Ca、H、O 與形式電荷。S 的兩欄依序為捕獲、再生，消耗取負。將以下整段存成 `/tmp/absorber.lean`，於已備妥固定依賴的專案根目錄執行 `lake env lean -DautoImplicit=false --stdin < /tmp/absorber.lean`。兩例已在此版本局部通過型別檢查，未新增具名定理。

```lean
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix

example {R K I J : Type} [NonUnitalSemiring R] [Fintype I] [Fintype J]
    (A : Matrix K I R) (S : Matrix I J R) (n : I → R) (ξ : J → R)
    (h : A * S = 0) :
    A *ᵥ (n + S *ᵥ ξ) = A *ᵥ n := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, add_zero]

example :
    let A : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of ![
      ![1, 0, 1, 0, 0, 1], ![0, 1, 2, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1], ![0, 1, 0, 2, 2, 0],
      ![2, 1, 3, 1, 2, 3], ![0, 0, 0, 0, 0, 0]]
    let S : Matrix (Fin 6) (Fin 2) ℤ := Matrix.of ![
      ![-1, 0], ![-2, 2], ![1, -1], ![1, 0], ![0, -1], ![0, 1]]
    A * S = 0 := by
  intro A S
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, S, Matrix.mul_apply, Fin.sum_univ_succ]
```

第一例量化同一係數域中的 n、ξ、A、S。第二例只驗整數計量表，沒有把某次實數軌跡代入。若取實數步，需把矩陣係數一致地轉成實數。封閉範圍須包括供應的 CO₂、所有反應物、生成水及沉積物。有外部進出須另加邊界項。這六個中性分子的電荷列全為零，不能驗出離子價態誤植。可另以 Ca²⁺ + Cit³⁻ → CaCit⁻ 為對照，淨電荷差為 −1−2+3=0，若把產物誤寫成中性則差為 +1。此離子對照未包含在上述兩例。

#### 既有宣告可用的範圍

- [MixedLevel.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L729) 與 [stock_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L761) 延用 F3。期初額外膜液加本窗產水 x 折算的體積為 U≥0 mL，單一換算係數用 mL/mmol。取 (amount,base,extra)=(U,1,k)，其中 k 為非負排水率乘步長。留存量 L=U/(1+k)，排水 kL，兩者非負且 L+kL=U。基底膜不排，x 是產水量，不能再把 L 當作本窗新增的水。
- [HeatLedger.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Thermoregulation.lean#L133) 只消去兩個熱庫間同量異號的轉移。此處同窗釋熱為 hₓx+hᵧy，係數以 J/mmol 計，放熱取正。只記受理量對應的熱一次，與前後累積值之差核對。不能據此把釋熱直接算入人體，或宣稱已驗吸收罐溫度、動力學及環境熱平衡。

## 第七十四批預作清單

C.9、C.5 與 C.4。Ca²⁺、Mg²⁺ 競爭枸櫞酸根。先驗 Ca²⁺+Cit³⁻ ⇌ CaCit⁻ 與 Mg²⁺+Cit³⁻ ⇌ MgCit⁻ 各自的基團與電荷平衡。每一筆指同檢體的平衡濃度，不是時間窗的生成量。

- NSForge 線性預檢摘要 `db2da25bdd218c29633193a9d935a334265cc70441b2102fcfce92438d8746ab`。合成例不含蛋白位點，三種總量各為 1 mmol/L，測得游離枸櫞酸根 l=1/2。游離鈣 c、鎂 m 和兩配對量 a、b 均非負。c+a=m+b=l+a+b=1。固定價態的局部電荷貢獻 q=2c+2m−3l−a−b=1 mEq/L 時，a=1/6 未定。取 (a,b)=(1/6,1/3) 或 (1/3,1/6)，皆有相同總量及電荷。相應條件解離常數 (lc/a,lm/b)=(5/2,1) 或 (1,5/2) mmol/L。這兩例使用不同親和力。另測 c=5/6 或 2/3 即可區分。c=0 與總量矛盾。
- 查對 CitrateCharge.pair_invariant 能否交換金屬變數並逐次扣除同一份枸櫞酸根，另查 DivalentSites.sites 對兩個金屬共用有限位點的條件。已有矩陣乘法重用例可供比對。不可把固定解離常數下的唯一性推成未知參數仍可辨識。
- 有蛋白位點時，局部金屬貢獻另含蛋白結合的金屬，每種以 +2 記一次。蛋白本身的電荷另計。物種加總僅核對總量表示，不能再次加入緩衝帳。待查無供體、金屬互換、錯價與錯用檢體的反例。不推論完整電中性、pH 依賴解離、腎排出量或臨床效應。

### 第七十四批處置與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/c1340876828706a86da3f2593624e84fc3862636/examples/infer/citrate-pairs.json) 交給同版 `nsforge infer`，對照上列摘要。6a=1 為 `underdetermined`。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/c1340876828706a86da3f2593624e84fc3862636/tests/test_citrate_pairs.py) 再給定 6c=5、4、0 時，對原命題分別得到支持、反駁、前提不一致。線性限制不含質量作用式，兩組正的條件解離常數由兩個內點分別回算。

#### 同檢體的兩種電荷表示

取同一時點、同一體積基準。C、M、L 為總鈣、總鎂和總枸櫞酸根濃度，c、m、l 為各自游離量，u、v 為蛋白結合的鈣、鎂，a、b 為鈣、鎂各自與枸櫞酸根形成的配對量，均用 mmol/L。兩種配對各消耗一個金屬基團與一個枸櫞酸根基團，各自滿足 (+2)+(−3)=−1。把 CaCit 改為中性、把 MgCit 改為 −2，會分別產生 +1、−1 的電荷差。兩者可能相消，須逐欄核對。

[共用位點](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3245)給出 l+a+b=L、aKc=lc、bKm=lm。位點量非負，Kc、Km 嚴格為正。L=0 時兩配對量都為零，c=0 或 m=0 時對應配對量為零。下例對蛋白池 P 和枸櫞酸根池 L 各用一次該命題。從兩個金屬殘差為零得到 C=c+u+a、M=m+v+b。再用兩次[單金屬電荷不變式](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1537)，第二次交換金屬位置，只能使用剩餘 L−a。這個消元次序沒有指定結合反應的時間先後。

將以下匿名範例存為 `/tmp/citrate.lean`，在固定版 Bridge 根目錄以 `cat lean/FluidKinetics.lean /tmp/citrate.lean | lake env lean -DautoImplicit=false --stdin` 重播。已用 Lean 4.36.0 局部核對，不新增具名定理。

```lean

open DivalentSites CitrateCharge.NSForgeExport in
example (P L : Pool) (C M c m : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hC : residualCa P L C c m = 0) (hM : residualMg P L M c m = 0) :
    value C L.total M =
      2 * (c + m) + 2 * (ca P c m + mg P c m) -
      3 * vacant L c m - ca L c m - mg L c m := by
  obtain ⟨_, _, _, _, _, hu, hv, _⟩ := sites P hc hm
  obtain ⟨_, _, _, _, _, ha, hb, hsum, hL, _⟩ := sites L hc hm
  unfold residualCa at hC
  unfold residualMg at hM
  have hca : ca L c m ≤ C := by linarith only [hc, hu, hC]
  have hmg : mg L c m ≤ M := by linarith only [hm, hv, hM]
  have h : admissible C L.total M :=
    ⟨ha.trans hca, hb.trans hmg, L.supply⟩
  obtain ⟨_, hrem, h₁⟩ := CitrateCharge.pair_invariant h hca
    ⟨ha, by linarith only [hb, hsum.2]⟩
  let left := CitratePair.NSForgeExport.value (ca L c m) L.total
  have swap : admissible M left (C - ca L c m) :=
    ⟨hrem.2.1, hrem.1, hrem.2.2⟩
  have budget : mg L c m ≤ left := by
    unfold left CitratePair.NSForgeExport.value
    linarith only [hsum.2]
  have h₂ := (CitrateCharge.pair_invariant swap hmg ⟨hb, budget⟩).2.2
  calc
    _ = value M left (C - ca L c m) - ca L c m := by
      rw [h₁]
      unfold value left
      ring
    _ = _ := by
      rw [h₂]
      unfold value left CitratePair.NSForgeExport.value
      linarith only [hL, hC, hM]
```

兩種表示的共同結果是局部電荷貢獻 2(C+M)−3L = 2(c+m)+2(u+v)−3l−a−b，單位 mEq/L。蛋白本身的參考電荷另計。這兩種表示只能入帳一次。若三個物質殘差均按「分量和減總量」定義，兩種電荷的差為 2εC+2εM−3εL。只核對電荷可能漏掉互相抵消的金屬殘差，也不能證明取樣來自同一檢體。

[固定參數下的唯一性](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3396) 限同一組 P、L、各池正解離常數及相同 C、M。若有非負精確解，另一組非負候選的游離鈣鎂絕對誤差之和不超過兩個金屬殘差絕對值之和，故精確解至多一組。沒有證明解必存在、數值迭代收斂或親和力可由總量識別。上述配對量描述平衡分布，不能從中讀出單向通量或反應熱。

## 第七十五批預作清單

F.1、F.3、F.6、L.2 的單一競爭位點。先驗證在何種條件下可以把多配體的總占有率縮減為單一動態變數，並檢查此舉會遺失哪些效能資訊。輸入是每窗固定的外給游離濃度，沒有封閉藥物庫的假設。

- NSForge 線性預檢摘要 `1c27ca674bef990b11c726e27fec3dec1cd861c371e0a84d6bc95912c470707f`。兩個合成配體的游離濃度分別等於其正解離常數，解離率同為 4/s，時間窗 1/4 秒。第一個效能 1，第二個為 0。開場 x+y=1/2，末態 2u=x+f、2v=y+f、u+v+f=1，皆非負。末態總占有率固定為 5/8，訊號 u 是否等於 7/16 仍未定。開場 x=1/2 或 0 時，分別有 u=7/16 或 3/16。補測 x=3/4 與前提矛盾。
- 查 BindingVacancy.competition_step、BindingVacancy.fixed_iff、JunctionState.implicit_step。對有限個互斥配體，定義相對濃度 rᵢ=Cᵢ/Kdᵢ、R=Σrᵢ、G=Σeᵢrᵢ，eᵢ 為固定效能。T=ΣBᵢ、E=ΣeᵢBᵢ，Bᵢ 是當前占有份額，撇號代表更新後。在共同解離率 k 下 z=hk。已核 (1+z(1+R))T′=T+zR 與 (1+z)(R E′−G T′)=R E−G T。前式對應單步進入率 kR、恢復率 k。後式不除以 R，能容納零暴露。
- 另列時間為零、暴露為零、同平衡不同開場與解離率不等。不能用平均解離率替代異速配體。此縮減不證明受體轉導、構形開關、雙位點終板、有限供體包合、藥品參數或人體反應。

### 第七十五批處置與重播

將 [固定合成輸入](https://github.com/u9401066/nsforge-mcp/blob/7316e878a0d12266d0797c52e1f66ac27ec566ef/examples/infer/competitive-signal.json) 交給同版 `nsforge infer`，核對前述摘要。用 8u+8v=5 作命題可得到支持，但把它當成新增觀測後仍無法判定 16u=7。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/7316e878a0d12266d0797c52e1f66ac27ec566ef/tests/test_competitive_signal.py) 分別固定 4x=2、0、3，對應支持、反駁及前提不一致。這裡效能係數是 1 與 0，u 是效能加權後的訊號。

#### 同解離率下的有限和

下例只取一個時間窗。沿用 [BindingVacancy.competition_step](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L5897) 的共同末態空位 p 與各項末態 dᵢ。把逐項淨變化乘上固定權重再求和。設權重全為 1 得總占有式，取 eᵢ 得訊號式，消去共同項 z·p 後得交叉式。代數只需 eᵢ 為實數，將 E 解讀為介於 0 和 1 的加權占有率時另限 0≤eᵢ≤1。

將以下匿名範例存成 `/tmp/competition.lean`，在上述固定版 Bridge 根目錄執行 `cat lean/FluidKinetics.lean /tmp/competition.lean | lake env lean -DautoImplicit=false --stdin`。已用 Lean 4.36.0 核對，沒有新增具名宣告。

```lean

open BindingVacancy in
example {n : ℕ} (B r e : Fin n → ℝ) (F z : ℝ)
    (hf : 0 ≤ F) (hb : ∀ i, 0 ≤ B i) (hz : 0 ≤ z) (hr : ∀ i, 0 ≤ r i)
    (hs : F + ∑ i, B i = 1) :
    let exposure := fun _ : Fin n => z
    let p := NSForgeExport.value F (released B exposure) (weight exposure r)
    let d := occupied B exposure r p
    let T := ∑ i, B i
    let T' := ∑ i, d i
    let E := ∑ i, e i * B i
    let E' := ∑ i, e i * d i
    let R := ∑ i, r i
    let G := ∑ i, e i * r i
    (1 + z * (1 + R)) * T' = T + z * R ∧
    (1 + z) * E' = E + z * G * p ∧
    (1 + z) * (R * E' - G * T') = R * E - G * T := by
  intro exposure p d T T' E E' R G
  obtain ⟨_, _, hd, hp, _⟩ :=
    competition_step B exposure r hf hb (fun _ => hz) hr hs
  change p + T' = 1 at hp
  have weighted (w : Fin n → ℝ) :
      (1 + z) * (∑ i, w i * d i) =
        (∑ i, w i * B i) + z * p * (∑ i, w i * r i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : d i - B i = z * (r i * p - d i) := (hd i).2
    linear_combination w i * hi
  have ht : (1 + z) * T' = T + z * p * R := by
    simpa only [one_mul] using weighted (fun _ => 1)
  have he : (1 + z) * E' = E + z * p * G := weighted e
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ht + z * R * hp
  · linear_combination he
  · linear_combination R * he - G * ht
```

#### 縮減的適用條件

- 與 [JunctionState.implicit_step](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Nociception.lean#L244) 作代數對照，取 (dt,entry,prior,recovery)=(h,kR,T,k)。起始空位與占有份額非負且和為一，故 0≤T≤1。h、k、R 非負，分母 1+hk(1+R) 嚴格正。這個純量步給出同一個 T′，無法單獨給出 E′。兩模組沒有共同匯入。
- h=0 時全部份額不變。游離濃度全為零時 R=G=0，交叉式退化為 0=0，另外兩式仍給 T′=T/(1+z)、E′=E/(1+z)。若 eᵢ 全相同，E′=eT′。若不同，同一個 T 仍可能對應不同訊號。
- 固定游離濃度且每個解離接觸量為正時，[BindingVacancy.fixed_iff](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L5941) 給出完整狀態的靜態平衡，故 T*=R/(1+R)、E*=G/(1+R)。共同 z 下總占有偏差的單步因子為 1/[1+z(1+R)]，而 RE−GT 的因子為 1/(1+z)。合成例的兩個因子分別為 1/4、1/2。跨窗更換濃度或權重時，不能沿用上一窗的平衡或偏差。
- 反例把解離率改成每秒 1、4，時間仍為 1/4 秒，r₁=r₂=1。第一條配體式變為 5u=4x+f。相同初始總占有 1/2 下，x=1/2 與 0 分別得到末態總占有 11/17 與 19/34。故一般異速配體無法只靠 T、R 和固定平均解離率更新總量。此例未證明器官效應、作用速率可辨識性或浮點誤差界。


## 第七十六批預作清單

F.5 的一對一包合。在兩次平衡之間分別清除游離 A、游離 B 與 AB。要從端點區分「AB 被排除」與「清除後重新達平衡的淨包合」。不含每窗新輸入首次達平衡的變化。這和第七十五批的外給濃度邊界不同。

- NSForge 線性預檢摘要 `ce53f1b5aff76e4d1f28d8a79f05c51b02974bf4bfaa0582308d9f530da065e5`。合成例以 µmol 計，V Kd=1 µmol。兩藥各自總量從 2 降到 105/64，AB 從 1 降到 49/64。無輸入與交換。三項清除 a、b、c 各在 [0,2/5]。a+c=b+c=23/64，淨包合 n=c−15/64。只給端點時 n>0 未定。補測 64c 為 17、15、6 時方向分別為正、零、負。24 則不可行。另以精確分數驗平衡、單位及每一清除分率。
- 查 CitrateSpeciation.split_iff 的單庫拆分。若兩藥總清除 L₁、L₂ 已扣除淨交換，三種清除可獨立取至 u、v、w，待核 c 的可行區間為 [max(0,L₁−u,L₂−v),min(w,L₁,L₂)]。由 AB 末量減初量平移該區間得 n 的範圍。檢查空區間、單點及跨零。
- 查 HemeCompetition.unique_solution、HemeSensitivity.residual_bound、HemeRedistribution.rebalance 與 direction。取清除和交換後尚未重平衡的游離量 F、U 和複合量 W，同一容積且 Kd>0。映射至濃度或以 g=1/(V Kd) 直接核對量的代數。待驗 −W≤n≤min(F,U) 及 n 的符號與 FU−V Kd W 一致。只借用一對一可逆平衡，無人體速率、神經肌肉功能或浮點穩定性的推論。

### 第七十六批處置與重播

用 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/9103f85adf8cc0851cffcef349ffc4d50f7ad971/examples/infer/capture-clearance.json) 重播同版 `nsforge infer`。同一對端點既容許 64c=17 而 n>0，也容許 64c=15 而 n=0，故嚴格正的命題為 `underdetermined`。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/9103f85adf8cc0851cffcef349ffc4d50f7ad971/tests/test_capture_clearance.py) 另以精確分數檢查端點平衡及清除分率。當 64c=6 時 n=−9/64 µmol，方向相反。當 64c=24 時，單看 c 未超過 2/5，但兩種游離清除量皆須為負，故前提不一致。

#### 量的方向與兩個總清除量的交集

V 是同一個平衡池的體積（L），K 是正解離常數（µmol/L）。令 x 為再次平衡後的 AB 量（µmol），n=x−W。由濃度式 K(x/V)=((W+F−x)/V)((W+U−x)/V) 得量的方程 (VK)x=(W+F−x)(W+U−x)。把三種量均除以 VK 才得到無因次表示。不能只把濃度改成物質量而保留 K 的數值。

[可行根唯一性](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3892) 取兩個總量 W+F、W+U 和 g=1/(VK)。第一例從符合條件的根出發，沿用 [rebalance 與 direction](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L5087)。前者已使用 [residual_bound](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L4939) 的殘差恆等式。方向由 FU−VKW 的正負決定，即使 W=0 也不必除以 W。

第二例令 Δ 為兩次平衡的 AB 末量減初量，另扣已知的 AB 外部淨流入，故 n=Δ+c。a、b、c 依序是清除的游離 A、游離 B 和 AB。兩種總清除量 L₁、L₂ 都含 c。[split_iff](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3491) 處理單一配對總量與加權觀測。取其 T=S=L₁≥0、U=0、A=u、B=w、末項 b=c，得 [max(0,L₁−u),min(L₁,w)]。另一帳換 L₂ 與 v。這只是單帳代換，以下直接消去 a、b，證明兩帳的交集。令 Δ=0 即得 c 本身的區間。

將兩例一起存成 `/tmp/capture.lean`，於上述固定版 Bridge 執行 `cat lean/FluidKinetics.lean /tmp/capture.lean | lake env lean -DautoImplicit=false --stdin`。已用 Lean 4.36.0 核對，未新增具名定理。

```lean

example (V K F U W x : ℝ) (hv : 0 < V) (hk : 0 < K)
    (hf : 0 ≤ F) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hx : x ∈ Set.Icc 0 (min (W + F) (W + U)))
    (eq : V * K * x = (W + F - x) * (W + U - x)) :
    let n := x - W
    n ∈ Set.Icc (-W) (min F U) ∧
    (0 < n ↔ V * K * W < F * U) ∧
    (n = 0 ↔ F * U = V * K * W) ∧
    (n < 0 ↔ F * U < V * K * W) := by
  have hd := mul_pos hv hk
  have phys : HemeCompetition.physical (W + F) (W + U) (1 / (V * K)) x := by
    refine ⟨hx, ?_⟩
    rw [mul_assoc, ← eq, ← mul_assoc, one_div, inv_mul_cancel₀ hd.ne', one_mul]
  obtain ⟨ha, _, hnet, hlim, _⟩ :=
    HemeRedistribution.rebalance hw hf hu (one_div_pos.mpr hd).le phys
  obtain ⟨pos, zero, neg, _⟩ := HemeRedistribution.direction ha
  have scale : 1 / (V * K) * F * U = F * U / (V * K) := by ring
  rw [hnet, scale, lt_div_iff₀ hd, mul_comm W] at pos
  rw [hnet, scale, div_eq_iff hd.ne', mul_comm W] at zero
  rw [hnet, scale, div_lt_iff₀ hd, mul_comm W] at neg
  rw [hnet] at hlim
  exact ⟨hlim, pos, zero, neg⟩

example (L₁ L₂ u v w Δ n : ℝ) :
    (∃ a b c : ℝ, a ∈ Set.Icc 0 u ∧ b ∈ Set.Icc 0 v ∧ c ∈ Set.Icc 0 w ∧
      a + c = L₁ ∧ b + c = L₂ ∧ n = Δ + c) ↔
    n ∈ Set.Icc (Δ + max (max 0 (L₁ - u)) (L₂ - v))
                (Δ + min (min w L₁) L₂) := by
  have shift (lo hi : ℝ) : n ∈ Set.Icc (Δ + lo) (Δ + hi) ↔
      n - Δ ∈ Set.Icc lo hi := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  rw [shift]
  simp only [Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨a, b, c, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, h₁, h₂, h⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨⟨hc, ha'⟩, hb'⟩, ⟨hc', ha⟩, hb⟩
    refine ⟨L₁ - (n - Δ), L₂ - (n - Δ), n - Δ, ?_⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by ring, by ring, by ring⟩
```

**判讀區間**　下界高於上界表示無可行分解，相等時解唯一。上下界分居零的兩側時，淨包合與淨解離皆可能。合成例 c∈[0,23/64]，Δ=−15/64，故 n∈[−15/64,8/64] µmol。若個別上限另有共用限制、清除率已知或交換量未知，不能把這個只含獨立上限的區間當作該模型的精確可達範圍。

第一例的量界以非負供體及可行平衡根為前提。第二例只刻畫線性收支的可行性，不檢查輸入端點是否真的達平衡。n 是單次重平衡的有號淨變化，無法分辨同時發生的正逆反應總通量。


## 第七十七批預作清單

F.3、L.2 的呼吸拮抗輸入。逐段提供有來源的游離拮抗劑濃度與 Ki 之比 r，在呼吸控制器的 Hill 函數前調整單一靶藥輸入。無從總劑量推估 r，也不從第七十五批的受體占有率回填。

- NSForge 線性預檢摘要 `98877ef9ca7ad75806abfcd4489973c2ca9116cca8cb2fbd31ee6aa3b306be63`。兩個等長窗的效應室濃度除以 C50 為 x、y，外給比值 a、b 各在 [0,64]。合成觀測 x+y=17、x/(1+a)=y/(1+b)=1，命題 a>b 未定。補測 x=16、1、17/2、17，分別對應支持、反駁、相等、矛盾。
- 查 UnboundFraction.as_level、site_dependence。以 free=r、kd=1 核對係數 1/(1+r) 的範圍、零拮抗、正濃度時的嚴格單調與零濃度邊界。只借用代數。調整後濃度供控制器計算，原始效應室濃度保持原值。
- 另核時序反例。固定 (x,y)=(16,1)，依序給 (a,b)=(15,0) 得 (1,1)。只對調拮抗來源窗則得 (16,1/16)，已不滿足原逐窗觀測。若單藥未截斷的殘餘因子為 1/(1+q^(5/4))，兩組分別得到 (1/2,1/2) 與 (1/33,32/33)，等權平均相等。待核正數 z 與倒數的 1/(1+z) 互補，分開核對五次方及正四次根。不能由平均推回對齊，不能據此斷言完整控制器、呼吸量或人體反應相同。

### 第七十七批處置與重播

以同版 `nsforge infer` 讀取[兩窗合成輸入](https://github.com/u9401066/nsforge-mcp/blob/a0b77deabb727ce902cbcad4d462e63691028bf5/examples/infer/respiratory-shift.json)。因 1+a、1+b 均為正，逐窗觀測可寫成 x−a=1、y−b=1，故只知道 a+b=15。對 a>b 的判定為 `underdetermined`。[補測對照](https://github.com/u9401066/nsforge-mcp/blob/a0b77deabb727ce902cbcad4d462e63691028bf5/tests/test_respiratory_shift.py) 取 2x=17 時，a=b=15/2，嚴格大於被反駁，大於等於則成立。取 2x=34 時 y=0，要求 b=−1，與非負前提矛盾。

#### 位移與時序核對

設定 r 為同一部位、同一時間窗內的游離拮抗劑濃度除以正 Ki。分子分母須用相同濃度單位。把無因次的 (r,1) 代入 [UnboundFraction.as_level 與 site_dependence](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L789-L818)。第一例核對正係數不超過一、等效輸入介於 0 和原始 C 之間。r=0 時輸入不變，C=0 時任何 r 都輸出零。固定 C≥0 且 s>r≥0，嚴格衰減等價於 C>0。上限 64 是合成輸入的範圍，實數恆等式不依賴此上限。

第二例用 [Mathlib 的倒數和公式](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Basic.lean#L157) 驗證 z 與 1/z 的殘餘因子互補，限 z>0。第三例以 q 表示位移後再除以正 C50 的無因次輸入。取 q 的正四次根 t，先核 t⁴=q，再用 t⁵ 計算殘餘因子。三個正根分別為 1、2、1/2。這樣只需對具體有理數做整數次冪運算。

將以下三例存成 `/tmp/respiratory.lean`，於上述固定版 Bridge 執行 `cat lean/FluidKinetics.lean /tmp/respiratory.lean | lake env lean -DautoImplicit=false --stdin`。匿名範例已用 Lean 4.36.0 局部核對，未另立具名定理。

```lean

open UnboundFraction UnboundFraction.NSForgeExport in
example (C r : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ r) :
    value r 1 ∈ Set.Ioc 0 1 ∧
    C / (1 + r) ∈ Set.Icc 0 C ∧
    (r = 0 → C / (1 + r) = C) ∧
    (C = 0 → C / (1 + r) = 0) ∧
    (∀ s : ℝ, r < s → (C / (1 + s) < C / (1 + r) ↔ 0 < C)) := by
  have h : admissible r 1 := ⟨zero_lt_one, hr, by positivity⟩
  obtain ⟨_, _, _, hb, hz⟩ := as_level h
  have eq (a : ℝ) : C / (1 + a) = C * value a 1 := by
    rw [value, add_comm a, ← mul_div_assoc, mul_one]
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact ⟨mul_nonneg hc hb.1.le, mul_le_of_le_one_right hc hb.2⟩
  · intro hzero
    rw [eq, hz hzero, mul_one]
  · intro hzero
    rw [hzero, zero_div]
  · intro s hs
    rw [eq s, eq r]
    constructor
    · intro hlt
      exact hc.lt_of_ne (by rintro rfl; simp at hlt)
    · exact fun hpos => mul_lt_mul_of_pos_left (site_dependence h hs).2 hpos

example (z : ℝ) (hz : 0 < z) :
    1 / (1 + z) + 1 / (1 + 1 / z) = 1 := by
  rw [one_div_add_one_div (by positivity) (by positivity)]
  apply (div_eq_iff (by positivity)).mpr
  field_simp
  ring

example :
    let shifted := fun x r : ℝ => x / (1 + r)
    let residual := fun root : ℝ => 1 / (1 + root ^ 5)
    shifted 16 15 = 1 ^ 4 ∧ shifted 1 0 = 1 ^ 4 ∧
    shifted 16 0 = 2 ^ 4 ∧ shifted 1 15 = (1 / 2) ^ 4 ∧
    residual 1 = 1 / 2 ∧ residual 2 = 1 / 33 ∧ residual (1 / 2) = 32 / 33 ∧
    (residual 2 + residual (1 / 2)) / 2 = residual 1 ∧
    1 / (1 + (2 : ℝ) ^ 5 / (1 + 15)) ≠ residual 1 := by
  norm_num
```

**兩種錯誤**　只交換拮抗來源窗時，兩個殘餘因子由 1/2、1/2 變成 1/33、32/33。兩者等權平均都為 1/2，可見只驗平均會漏掉錯窗。若反而先對原始 x=16 取 5/4 次方，再除以 1+a=16，會得到殘餘因子 1/3，與正確的 1/2 不同。

上述反例只比較單藥、未截斷的 Hill 殘餘因子，未核證浮點冪函數、來源窗選擇、合併藥物、感測延遲、呼吸量或人體效果。等效輸入只供指定靶點的控制項使用，原始藥動量與受體動態分開保留。


## 第七十八批預作清單

D.1、D.3、G9。溫度與已指定的麻醉深度只調整未獨立建模的基礎耗氧需求。分清需求、供應限制下的實耗及實耗衍生的有氧熱。所有數值均為合成對照。

- B 是基準全身需求。M₀ 是另行建模的休息肌肉成本，M 是本步肌肉需求，S 是寒顫增量。同用 mL STPD O₂/min。令 N=B−M₀≥0、θ=q^((T−Tref)/10)（q>0）、d∈(0,1] 為獨立給定的深度剩餘比例。待核 D=θdN+S+M，及先縮放 B 再置換肌肉成本的錯式與 D 相差 (θd−1)M₀。無獨立肌肉帳時兩個 M 項皆置零。查 HeatLedger.shiver_bounds、balance 及既有 Q10 純量結果的溫度基準，勿將清除率數據或肌肉速率移作基礎代謝參數。
- NSForge 線性預檢摘要 `45959ffc48139e90a39667ed38a93e98ffcaffbe512c4412d1d7c82a381014ef`。令 B=250、M₀=50、S=20、M=80、q=2、T−Tref=−10 °C，得 D=100+100d。單庫供應上限及觀測實耗皆為 150，只得 D∈[150,200]，命題 D>150 未定。另有同需求且供應上限高於 200 的獨立窗，若實耗分別為 150、175、201，對應反駁、支持、矛盾。
- 查 BedUptake.minimum。取實耗 Y=min(D,C)，C≥0。若 Nθ>0，待核 Y=C 等價於 d≥(C−S−M)/(Nθ)。Y<C 時可唯一反算 d，N=0 時不可相除。對接每秒式須將每分鐘需求與容量同除 60。分床或分階段時各自求最小值，不能假定全身聚合後仍有單一可達上限。驗證為條件代數，不涵蓋經驗係數、數值近似、人體氧耗或完整熱平衡的正確性。

### 第七十八批處置與重播

用同版 `nsforge infer` 讀取[固定合成輸入](https://github.com/u9401066/nsforge-mcp/blob/9b9ac3f36060d28c49efa45e6c06f8e7e19c2eff/examples/infer/basal-demand.json)。當實耗達 150 的供應上限，d=1/2 和 3/4 都符合條件，前者恰好滿足需求，後者尚缺 25 mL STPD O₂/min。D>150 的判定為 `underdetermined`。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/9b9ac3f36060d28c49efa45e6c06f8e7e19c2eff/tests/test_basal_demand.py) 假設另一窗的需求完全相同、供應上限高於 200。此時實耗 150、175、200 分別給出 d=1/2、3/4、1。149 低於第一窗的需求下界，201 高於允許的需求上界。

#### 置換次序與反推條件

第一例以 [Mathlib 的實數冪正值](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L116) 處理一般 Tref。先從 B 扣掉 M₀，僅對 N=B−M₀ 作溫度及深度修正。若下游會扣掉 M₀ 再換成 M，則須先保留 M₀。以 d=3/4 的合成例，修正後 N 的需求為 75，保留休息肌肉後為 125，計入寒顫及置換後為 175。誤縮整個 B 再置換得到 575/4，少了 125/4。

第二例取 A=Nθ>0，S、M、C 均非負，d∈(0,1]。[BedUptake.minimum](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1796) 必須使用同一階段的需求、可提取容量及絕對差 |D−C|。容量達限時得 d 的下界。低於上限時，對任意觀測 y<C，候選 d 能重現該值若且唯若 d=(y−S−M)/A。若反算值不在允許範圍，該觀測不相容。

以下兩段匿名範例已用 Lean 4.36.0 局部核對。合併存成 `/tmp/basal.lean`，於上述固定版 Bridge 執行 `{ echo 'import Mathlib.Analysis.SpecialFunctions.Pow.Real'; cat lean/FluidKinetics.lean /tmp/basal.lean; } | lake env lean -DautoImplicit=false --stdin` 可重播。

```lean

example (B M₀ S M q T Tref d : ℝ) (hB : M₀ ≤ B) (hq : 0 < q)
    (hd : d ∈ Set.Ioc 0 1) :
    let θ := q ^ ((T - Tref) / 10)
    let N := B - M₀
    let D := N * θ * d + S + M
    0 < θ ∧ D ∈ Set.Icc (S + M) (N * θ + S + M) ∧
    (N * θ * d + M₀) + S - M₀ + M = D ∧
    (B * θ * d + S - M₀ + M) - D = (θ * d - 1) * M₀ ∧
    (N = 0 → D = S + M) := by
  intro θ N D
  have ht : 0 < θ := Real.rpow_pos_of_pos hq _
  have hn : 0 ≤ N * θ := mul_nonneg (sub_nonneg.mpr hB) ht.le
  refine ⟨ht, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold D
    linarith only [mul_nonneg hn hd.1.le]
  · unfold D
    linarith only [mul_le_of_le_one_right hn hd.2]
  · unfold D
    ring
  · unfold D N
    ring
  · intro h
    simp [D, h]

example (A S M C d : ℝ) (ha : 0 < A) (hs : 0 ≤ S) (hm : 0 ≤ M)
    (hc : 0 ≤ C) (hd : d ∈ Set.Ioc 0 1) :
    let D := A * d + S + M
    let Y := BedUptake.NSForgeExport.value C D |D - C|
    (Y = C ↔ (C - S - M) / A ≤ d) ∧
    (∀ y : ℝ, y < C → (Y = y ↔ d = (y - S - M) / A)) := by
  intro D Y
  have hD : 0 ≤ D := add_nonneg (add_nonneg (mul_nonneg ha.le hd.1.le) hs) hm
  have eq : Y = min D C := (BedUptake.minimum hc hD rfl).2.2.1
  rw [eq]
  constructor
  · rw [min_eq_right_iff, div_le_iff₀ ha]
    unfold D
    constructor <;> intro h <;> linarith
  · intro y hy
    have below : min D C = y ↔ D = y := by
      constructor
      · intro h
        rcases le_total D C with hle | hge
        · rwa [min_eq_left hle] at h
        · rw [min_eq_right hge] at h
          exact (hy.ne h.symm).elim
      · intro h
        rw [h, min_eq_left hy.le]
    rw [below, eq_div_iff ha.ne']
    unfold D
    constructor <;> intro h <;> linarith
```

**適用邊界**　Y=C 包含 D=C，不能據此斷定有缺氧。d 必須同時滿足 (0,1] 和推得的下界。下界大於 1 時無解，等於 1 時只剩 d=1。N=0 時 D=S+M，無從反推 d。q、Tref 或其他成本未知時也不能僅由耗氧觀測分離所有參數。

- [HeatLedger.shiver_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Thermoregulation.lean#L146) 只對非負寒顫上限與截在 [0,1] 的驅動給出增量界。[HeatLedger.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Thermoregulation.lean#L133) 只核對兩熱庫間的內部轉移相消。有氧產熱另依實耗計算。合成例在 1/4 秒內以每分鐘 150 的速率只用 5/8 mL STPD O₂，未滿足的需求不能另計成有氧熱。
- [PerioperativePK 的 Q10 公式](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/PerioperativePK.lean#L43-L45) 使用 37 °C 清除率基準。該模組三項相關命題在[原清冊](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/docs/proofs.tsv) 仍待核證，本例不依賴該模組，也不借用其參數。上述匿名例沒有核證溫度與麻醉深度的臨床估計方式、分床總供應、數值積分或完整熱反應。


## 第七十九批預作清單

並聯灌流床縮約與局部供氧。各床共享入口與出口，沒有新增儲血空間或額外分支。以下為合成對照。

- 權重 fᵢ>0 且總和 1，張力 tᵢ 初值 1，調節增益為零。當步倍率 rᵢ>0，有效導度 gᵢ=fᵢtᵢ/rᵢ，G=Σgᵢ，等效阻力 R*=R₀/G，分率 sᵢ=gᵢ/G。查 FlowAllocation.split_residual、exact_split，以流量參數 1、Q、1000QCa 分別核對分率、血流與供氧閉合。Q 用當步動脈實際流出量換算 L/min，Ca 用步初動脈 mL O₂/mL 血。供氧是分配診斷，不能重複扣氧。
- 腦、冠脈、其餘床 f=(1/8,1/4,5/8)。同質 r=(1,1,1) 應還原單床母循環。改 r=(1/2,2,1) 仍有 G=1，腦與冠脈流量互換。全取 r=2 時分率不變，等效阻力卻加倍。核對正流反例與零流極限，不以除以流量定義分率。
- NSForge 預檢摘要 `a97470c74cd4031f7b57d521d0474dacff178596099870190659338c29f9052c`。固定 Q=6、Ca=1/5，總供氧 1200 mL/min。由獨立等阻條件得 G=1。記 (b,k,o)=8g，o=5、b+k=3、1/2≤b≤2、1≤k≤4，則腦流 q=3b/4、腦供氧 d=200q。命題 d=150 未決。另知 k=2、1、3 分別為支持、反駁、前提矛盾。
- 直接重用既有實數定理。數值反例若需形式核對使用匿名例。未證浮點倒數與乘加誤差、逐拍歷程、調節回饋及人體灌流。

### 第七十九批處置與重播

用同版 `nsforge infer` 讀取[固定合成輸入](https://github.com/u9401066/nsforge-mcp/blob/b42455b113ffcf060dc9ecc6afc843ad558ba927/examples/infer/parallel-beds.json)，核對前述摘要。等效阻力等於正的基準阻力 R₀ 是獨立條件，不能從總流 Q 推得。這個條件使 G=1，因而 q=6b/8、d=150b。命題 d=150 為 `underdetermined`。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/b42455b113ffcf060dc9ecc6afc843ad558ba927/tests/test_parallel_beds.py) 中，k=2 或 1 分別給 d=150 或 300。k=3 則要求 b=0，違反下界。

#### 單床極限與局部反例

若所有床共享壓差 ΔP，每一床的流量為 ΔP·gᵢ/R₀，相加得到 Q=ΔP·G/R₀，故等效阻力為 R₀/G。即使 Q=0，只要 G>0 仍能用 gᵢ/G 定義分率。各 gᵢ 非負才可把這些權重解讀為非負分配。下例直接使用 [FlowAllocation.split_residual 與 exact_split](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/CardiacOutput.lean#L149-L157)。

- 若當步受理的動脈流出量為 V mL，步長 h>0 秒，則 Q=60V/(1000h) L/min。以步初動脈含氧量 Ca（mL O₂/mL 血）計，總供氧率為 1000QCa mL O₂/min。供氧分配既不代表實際攝取，也不另扣一次氧。Q=6、h=1/4 對應 V=25 mL。
- 第一例把 flow 依次取為 1、Q、1000QCa。若以共同的 p 近似 G⁻¹，分率和減一為 Gp−1。一般流量殘差為 (Gp−1)·flow，因此零流不能測出倒數誤差。
- 第二例固定 tᵢ=1 且所有倍率相同。任意正倍率 r 均保留 sᵢ=fᵢ，R*=rR₀。只有 r=1 時同時還原基準正阻力。第三例代入上列三床權重，固定總流後比較不同倍率。

將下列三段存成 `/tmp/beds.lean`，在上述固定版 Bridge 執行 `cat lean/CardiacOutput.lean /tmp/beds.lean | lake env lean -DautoImplicit=false --stdin`。已用 Lean 4.36.0 局部核對，未增加具名定理。

```lean

example {n : ℕ} (g : Fin n → ℝ) (Q Ca p : ℝ) (hg : 0 < ∑ i, g i) :
    let G := ∑ i, g i
    let s := fun i => g i * G⁻¹
    (∑ i, s i) = 1 ∧ (∑ i, s i * Q) = Q ∧
    (∑ i, s i * (1000 * Q * Ca)) = 1000 * Q * Ca ∧
    (∑ i, g i * p) - 1 = G * p - 1 ∧
    (Q = 0 → ∀ i, s i * Q = 0 ∧ s i * (1000 * Q * Ca) = 0) := by
  intro G s
  refine ⟨?_, FlowAllocation.exact_split g Q hg,
    FlowAllocation.exact_split g (1000 * Q * Ca) hg, ?_, ?_⟩
  · simpa only [mul_one] using FlowAllocation.exact_split g 1 hg
  · simpa only [mul_one] using FlowAllocation.split_residual g 1 p
  · intro hz i
    simp [hz]

example {n : ℕ} (f : Fin n → ℝ) (R r : ℝ) (hr : 0 < r)
    (hf : ∑ i, f i = 1) :
    let g := fun i => f i / r
    let G := ∑ i, g i
    0 < G ∧ R / G = R * r ∧ ∀ i, g i * G⁻¹ = f i := by
  intro g G
  have he : G = 1 / r := by
    unfold G g
    rw [← Finset.sum_div, hf]
  rw [he]
  refine ⟨one_div_pos.mpr hr, by rw [div_div_eq_mul_div, div_one], ?_⟩
  intro i
  rw [one_div, inv_inv]
  exact div_mul_cancel₀ _ hr.ne'

example :
    let G := fun a b c : ℝ => (1/8)/a + (1/4)/b + (5/8)/c
    let brain := fun a b c : ℝ => (1/8)/a / G a b c * (1000*6*(1/5))
    G 1 1 1 = 1 ∧ G (1/2) 2 1 = 1 ∧
    brain 1 1 1 = 150 ∧ brain (1/2) 2 1 = 300 ∧
    G 2 2 2 = 1/2 ∧ brain 2 2 2 = 150 ∧ 1 / G 2 1 1 = 16/15 := by
  norm_num
```

**判讀**　r=(1/2,2,1) 保留等效阻力及供氧總量，卻使腦與冠脈供氧從 (150,300) 換為 (300,150)。r=(2,2,2) 保留三個分率但等效阻力加倍。即使固定第三床，r=(2,1,1) 仍可在給定相同 Q 下得到 R*/R₀=16/15，所需壓差相應改變。這些實數核對只描述給定狀態的並聯縮約，沒有驗證任意初態、調節器更新、額外壓力支路、逐拍閉環或浮點累加。


## 第八十批預作清單

汗液水、蒸發潛熱與鈉鉀氯的單庫外流。沿用純水情境的病人端氣道淨失水 A、皮膚基礎蒸散 I 和同一水密度 ρ。S 是整窗排出的顯性汗水，η∈[0,1] 由外部指定，E=ηS、R=S−E 為蒸發和未蒸發量。各質量用 mg，ρ 用 mg/mL。潛熱 Q=λ(A+I+E)，總失水 W=(A+I+S)/ρ mL，差量 W−Q/(λρ)=R/ρ。未蒸發水已離開供體。汗鹽跟隨排出量 S，即使水全部蒸發，鹽仍留在體外。

- NSForge 線性預檢摘要 `d2d4ddd66d3040b40c182229897935c80d17bfee4cb9228ee4c1f53b818b7170`。合成窗 0.25 s，A=4、I=2、E=4、S≤8、ρ=1000，λ=2.42 J/mg，總潛熱 24.2 J。每公升汗水當量 Na、K、Cl 各 50、5、55 mmol。0.010≤W≤0.014，Na>0.3 µmol 未決。獨立測得總失水質量 10、12、14 mg 時，分別是反駁、反駁、支持。9、15 mg 矛盾。S=8 的三項損失為 0.4、0.04、0.44 µmol，換成 mmol 另除 1000。
- 查 RenalBalance.step 的剩餘量恆等式與 HeatLedger.balance 的內轉相消。UrinaryPotassium.charge_balance 取 b=f=p=0，僅重用三離子電中性代數。濃度由外部輸入，資料不符合簡化電荷條件就拒絕，不用電中性補測。以 M、U 表可用及流出 mmol，V、W 表 mL，0≤U≤M，0≤W<V，查 RenalParent.concentration_change 取 F=V、f=U/M、r=0（M=0 時取 f=0）。扣除後濃度變化為 (MW−UV)/(V(V−W)) mmol/mL，符號不固定。
- 水和各鹽先核對期初可用量扣既有回流的餘額，不得挪用本步濾出或後續跨膜回流。外流後再用 TissueKCl.balances 與 TissueWater.water_conserved。僅驗收代數，不把腎臟參數移作汗腺資料。未涵蓋出流液態顯焓、皮膚蓄積、混合焓、其他離子或臨床效力。

### 第八十批處置與重播

將 [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/1c3eff04b10b9c6cba2456e91d8c5d44c034aad2/examples/infer/sweat-loss.json) 交給同版 `nsforge infer`，核對前述摘要。相同蒸發潛熱允許 S=6 或 8 mg，鈉流失分別為 0.3 或 0.4 µmol，因此「超過 0.3」為 `underdetermined`。[補測對照](https://github.com/u9401066/nsforge-mcp/blob/1c3eff04b10b9c6cba2456e91d8c5d44c034aad2/tests/test_sweat_loss.py) 中，量到總失水 12 mg 恰為臨界點，大於不成立，大於等於則成立。辨識問題只給定熱量與獨立觀測，不影響已知 S、η 的前向計算。

#### 水、電荷與單一離子的濃度

1. 第一例借用 [RenalBalance.step](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L311)，取 filtered=S、fraction=η、available=S。剩餘量 R 代表已離開人體但未汽化的水。以 L 表正的潛熱係數 λ，正密度下只在 S=0 或 η=1 時，從潛熱換算的體積才等於總失水。η=0 時仍須扣除全部汗水與汗鹽。
2. 第二例借用 [UrinaryPotassium.charge_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L2867)。Na、K、Cl 均為獨立給定的 mmol/L 濃度，要求三者非負且 0≤K≤Cl。取相同水當量 s=S/ρ mL，則 Na·s、K·s、Cl·s 為 µmol，各除 1000 得 mmol。正出口時電荷相消等價於 Na+K=Cl。零出口時任意濃度都會給零流量，仍應單獨查組成。不能用此式補造缺測值。
3. 第三例借用 [RenalParent.concentration_change](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3170)。令 M f=U，代入 (M,V,f,0,W,V)。M=0 時必有 U=0，取 f=0，不做除法。V−W 必須嚴格為正。單一離子的濃度變化以 mmol/mL 計，轉 mmol/L 再乘 1000。該變化的符號取決於 MW−UV，不能只由失水量判定。

將三段匿名範例存成 `/tmp/sweat.lean`，於上述固定版 Bridge 執行 `cat lean/FluidKinetics.lean /tmp/sweat.lean | lake env lean -DautoImplicit=false --stdin`。已用 Lean 4.36.0 局部核對，未另立具名定理。

```lean

example (A I S η ρ L : ℝ) (hs : 0 ≤ S) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hρ : 0 < ρ) (hl : 0 < L) :
    let R := S - η * S
    let W := (A + I + S) / ρ
    let Q := L * (A + I + η * S)
    R ∈ Set.Icc 0 S ∧ W - Q / (L * ρ) = R / ρ ∧
    (W = Q / (L * ρ) ↔ S = 0 ∨ η = 1) := by
  intro R W Q
  obtain ⟨he, hb, _⟩ := RenalBalance.step (filtered := S) (fraction := η)
    ⟨hs, hη⟩ le_rfl
  unfold RenalBalance.NSForgeExport.satisfies at he
  have eq : R = RenalBalance.NSForgeExport.value S η := (eq_sub_of_add_eq he).symm
  have gap : W - Q / (L * ρ) = R / ρ := by
    unfold W Q R
    field_simp
    ring
  refine ⟨by rw [eq]; exact hb, gap, ?_⟩
  rw [← sub_eq_zero, gap, div_eq_zero_iff, eq, RenalBalance.NSForgeExport.value]
  simp only [hρ.ne', or_false, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

example (Na K Cl s : ℝ) (hk : K ∈ Set.Icc 0 Cl) :
    (Na + K = Cl ↔ Na = UrinaryPotassium.NSForgeExport.value 0 Cl 0 0 K) ∧
    (0 < s → (Na * s + K * s = Cl * s ↔ Na + K = Cl)) ∧
    (s = 0 → Na * s + K * s = Cl * s) := by
  obtain ⟨he, hu, _⟩ := UrinaryPotassium.charge_balance
    (show UrinaryPotassium.NSForgeExport.admissible 0 Cl 0 0 K from
      ⟨hk.1.trans hk.2, hk.1, hk.2, le_rfl, le_rfl, le_rfl⟩)
  refine ⟨⟨fun h => hu Na (by simpa using h), ?_⟩, ?_, ?_⟩
  · intro h
    rw [h]
    simpa [UrinaryPotassium.NSForgeExport.satisfies] using he
  · intro hs
    rw [← add_mul]
    exact ⟨mul_right_cancel₀ hs.ne', fun h => congrArg (· * s) h⟩
  · intro hz
    simp [hz]

example (M U V W : ℝ) (hu : U ∈ Set.Icc 0 M) (hw : W ∈ Set.Ico 0 V) :
    let Δ := (M - U) / (V - W) - M / V
    Δ = (M * W - U * V) / (V * (V - W)) ∧
    (0 < Δ ↔ U * V < M * W) ∧ (Δ = 0 ↔ M * W = U * V) ∧
    (Δ < 0 ↔ M * W < U * V) := by
  intro Δ
  have hm := hu.1.trans hu.2
  have hv := hw.1.trans_lt hw.2
  have hp := sub_pos.mpr hw.2
  obtain ⟨f, hf, hmul⟩ : ∃ f : ℝ, f ∈ Set.Icc 0 1 ∧ M * f = U := by
    rcases hm.eq_or_lt with hz | hpos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact le_antisymm hu.1 (hu.2.trans hz.ge)⟩
    · exact ⟨U / M, ⟨div_nonneg hu.1 hm, (div_le_one hpos).mpr hu.2⟩,
        mul_div_cancel₀ _ hpos.ne'⟩
  have h : RenalParent.NSForgeExport.admissible M V f 0 W V :=
    ⟨hm, hv, hw.1, hw.2, hw.2.le, le_rfl, hf.1, hf.2, le_rfl, zero_le_one,
      mul_ne_zero hv.ne' (sub_ne_zero.mpr hw.2.ne), hv.ne', hp.ne'⟩
  obtain ⟨_, _, _, diff, fact⟩ := RenalParent.concentration_change h
  simp only [RenalBalance.NSForgeExport.value, sub_zero, mul_one,
    hmul, mul_div_cancel_right₀ U hv.ne'] at diff
  have eq : Δ = (M * W - U * V) / (V * (V - W)) := by
    refine diff.symm.trans (fact.trans ?_)
    rw [sub_zero, mul_one, mul_sub, ← mul_assoc, hmul]
  have hd := mul_pos hv hp
  refine ⟨eq, ?_, ?_, ?_⟩
  · rw [eq, div_pos_iff_of_pos_right hd, sub_pos]
  · rw [eq, div_eq_iff hd.ne', zero_mul, sub_eq_zero]
  · rw [eq, div_lt_iff₀ hd, zero_mul, sub_neg]
```

**單窗界限**　[HeatLedger.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Thermoregulation.lean#L133) 只保證兩熱庫內轉相消，氣道與皮膚分別扣 λA、λ(I+E)。扣完全部外流水量及各自鹽量後，才將餘量交給 [TissueKCl.balances](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L3041) 和 [TissueWater.water_conserved](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L234)。二者分別處理成對內移的 KCl 和兩相水量。濃度比較限外流前後、內移之前。各庫供應充足、同窗順序、浮點精度與人體汗液組成均須另驗。


## 第八十一批預作清單

37 °C 的 Figge 血漿弱酸電荷。以同一強離子基準，給定 pH、PaCO₂、白蛋白及獨立的殘餘陰離子電荷 X，何時可條件反算無機磷濃度 p？只核數學關係，不把檢體回代等同於獨立驗證。

- 令 z=0.309 pH−0.469，H=0.0307 PaCO₂·10^(pH−6.10)，A=Alb·(0.123 pH−0.631)，Y=SID−H−A−X。PaCO₂ 用 mmHg，Alb 用 g/L，p 用 mmol/L，電荷用 mEq/L。pH 在 6.9–7.9 時 z>0，0≤Y≤15z 才有工作域內的解。查 OpticalSpan.span_bounds、inverse_iff，把 (y,r,s,z₀) 取成 (Y,1,15z,0)，fraction=p/15。只借用實數區間及唯一性。
- NSForge 線性預檢摘要 `0eb5bf8934ca7e2a0269016232c76458749b9eac487260d36a37f8367debdad6`。合成 pH=7.10、PaCO₂=50、Alb=40、SID4=140+4−104−2=38。H=15.35、A=9.692、z=1.7249。滿足 17249p+10000X=129580，命題 p>1.5 未決。另給 X=11.2331、9.5082、10.37065、13 時依序反駁、支持、剛好等於門檻而反駁、矛盾。
- 兩種 SID 基準分開。不能從同一份含 p 的檢體先算出 X，再把代回結果當作獨立磷測值。分開血氣及化學管的採集、可用時間和來源。未證經驗係數、浮點求解、樣本同步或臨床適用。

### 第八十一批處置與重播

[NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/149c3485feaf4a1c15bdcb3b077b7dda1d10c9af/examples/infer/figge-phosphate.json) 用同版 `nsforge infer` 得 `underdetermined`。令 D=SID−H−A。固定 D=12.958、z=1.7249，(p,X)=(2,9.5082) 與 (1.5,10.37065) 都閉合，對 p>1.5 給相反答案。這是合成辨識問題，1.5 只用於區分兩解。[獨立給定 X 的對照](https://github.com/u9401066/nsforge-mcp/blob/149c3485feaf4a1c15bdcb3b077b7dda1d10c9af/tests/test_figge_phosphate.py) 包含兩端。X=12.958 時 p=0，X=−12.9155 時 p=15。X=13 或 −13 時無域內解，不把結果截到邊界。

#### 條件反算的範圍

已核對 [OpticalSpan 原始宣告](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1393-L1419)。以下只重用比例區間。令 Y=D−X。當 z>0 時，任何滿足 zp=Y 的 p∈[0,15] 必使 0≤Y≤15z。反過來，只有在這個範圍內才呼叫 `span_bounds`，令零點為 0、滿刻度為 15z、參考值為 1，得 f=Y/(15z)∈[0,1]。`inverse_iff` 取 p/15，得到 zp=Y 當且僅當 p=15f=Y/z。零點和滿刻度分別取到 0 與 15，兩端都可行。

將下列匿名例存為 `/tmp/figge.lean`，在上述固定版 Bridge 執行 `{ sed -n '1,5p;1393,1419p' lean/FluidKinetics.lean; cat /tmp/figge.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部重播只取原檔匯入及完整 OpticalSpan 命名空間。四例依次核對參考係數的正界、解的存在與唯一性、同次回代與基準錯置、未給 X 的兩個有理解。

```lean

example (ph : ℝ) (h : ph ∈ Set.Icc (6.9 : ℝ) 7.9) :
    let z := 0.309 * ph - 0.469
    z ∈ Set.Icc (1.6631 : ℝ) 1.9721 ∧ 0 < z := by
  intro z
  unfold z
  rcases h with ⟨lo, hi⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

example (Y z : ℝ) (hz : 0 < z) :
    (∃! p : ℝ, p ∈ Set.Icc 0 15 ∧ z * p = Y) ↔ Y ∈ Set.Icc 0 (15 * z) := by
  constructor
  · rintro ⟨p, ⟨hp, rfl⟩, _⟩
    exact ⟨mul_nonneg hz.le hp.1, by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp.2 hz.le⟩
  · intro hy
    have hs : 0 < 15 * z := by positivity
    have h : OpticalSpan.NSForgeExport.admissible Y 1 (15 * z) 0 :=
      ⟨le_rfl, hs, hy.1, hy.2, zero_lt_one, le_rfl, (sub_pos.mpr hs).ne'⟩
    let f := OpticalSpan.NSForgeExport.value Y 1 (15 * z) 0
    obtain ⟨_, hf, _, _⟩ := OpticalSpan.span_bounds h
    have solve (p : ℝ) : z * p = Y ↔ p = 15 * f := by
      have eq := OpticalSpan.inverse_iff h (p / 15)
      rw [sub_zero, div_one, zero_add, show p / 15 * (15 * z) = z * p by ring,
        div_eq_iff (by norm_num : (15 : ℝ) ≠ 0), mul_comm _ (15 : ℝ)] at eq
      exact eq
    refine ⟨15 * f, ⟨?_, (solve _).mpr rfl⟩, fun p hp => (solve p).mp hp.2⟩
    exact ⟨mul_nonneg (by norm_num) hf.1, mul_le_of_le_one_right (by norm_num) hf.2⟩

example (D z p δ : ℝ) (hz : 0 < z) :
    let X := D - z * p
    (D - X) / z = p ∧ (D + δ - (X + δ)) / z = p ∧
    (D + δ - X) / z = p + δ / z := by
  intro X
  unfold X
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

example :
    let valid := fun p X : ℝ => p ∈ Set.Icc 0 15 ∧ X ∈ Set.Icc (-1000) 1000 ∧
      17249 * p + 10000 * X = 129580
    (∃ p X, valid p X ∧ 2 * p > 3) ∧ (∃ p X, valid p X ∧ ¬ 2 * p > 3) := by
  intro valid
  refine ⟨⟨2, 9.5082, ?_⟩, ⟨1.5, 10.37065, ?_⟩⟩ <;> norm_num [valid, Set.mem_Icc]
```

**獨立性與適用邊界**　若從同一份目標 p 算出 X=D−zp，任何 p 都會被原式精確還原。六離子基準比四離子多 δ=2(游離 Ca+游離 Mg)，D 和 X 必須同加 δ 才能保持 Y 不變。只換 D 會使反算值增加 δ/z。保留兩管各自的來源、採樣時間與報告可知時間。要作留出預測，X 必須獨立且在採氣前已知並凍結，選管和計算都不得讀取目標 p，亦不得透過同一化學管的其他配對洩漏。預測時所有輸入須已可知，目標尚未揭露。沒有獨立測得的 p 時只記條件推論，不計預測命中。這些來源與時序條件須另行查核。此處未證明 pH 反解、三解離常數模型、檢驗準確度或臨床效力。


## 第八十二批預作清單

同一手肌刺激的力與誘發電壓。四連刺激的完成列需保存四個原始時刻，各自比對力、電壓與相同來源的反應紀錄。不能由檢出次數或末首比回填缺少的脈衝。

- 已有 JunctionState、EndplateShift 處理上游狀態。第六十五批處理檢出界與比值。此處只核理想單拍投影，令 a∈[0,1] 為乘上肌力儲備前的有效活化。力 F=min(1,R a)，電壓 E=G min(1,max(0,(a−L)/(H−L)))。R>0、G>0、0≤L<H≤1。查 OpticalSpan.span_bounds 與 inverse_iff 的 0<r≤1 前提，在 L≤a≤H 時取 r=1，以 E/G 為比例。G 另以 mV 指定。界外截頂直接用 Mathlib，不重證整條神經肌肉路徑。
- NSForge 線性預檢摘要 `3db4ca824f810c30e69b0e297e4ecee9ed426cf8a49b90884fc1c8c0628d81a2`。合成例 R=2、G=2 mV、L=1/4、H=3/4。力達 1 只得 2a≥1，另有限定線性區間的獨立條件才可寫 E=4a−1。命題 8a≥5 未決。分別增補 E<1.5、E≤1.5、E=1.5、E=0.5，依序反駁、未決、支持、矛盾。
- 在完整截頂投影下 a=3/4 與 a=1 同得 F=1、E=2。即使有兩個通道仍不能普遍唯一反推。僅為固定校準下的代數界限，沒有驗證個體調參、實際檢出、儀器時鐘或可達性。

### 第八十二批處置與重播

[NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/929b302f7e4a1072d273e8242b1611a7538d4c2a/examples/infer/hand-activation.json) 以同版 `nsforge infer` 得 `underdetermined`。在力達上限且已知位於線性區的條件下，(a,E)=(5/8,3/2) 和 (9/16,5/4) 都可行。兩者都滿足 E≤1.5 mV，只有前者滿足 8a≥5。若讀值只知 E<1.5 mV，便排除了臨界點，此時必有 8a<5。若確知 E=1.5 mV，則 8a=5。若報 E=0.5 mV，與此區間的 E≥1 mV 矛盾。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/929b302f7e4a1072d273e8242b1611a7538d4c2a/tests/test_hand_activation.py) 將這些條件分開加入。限下值保留原始不等號，不能當作精確讀值。

#### 同拍校準與截頂

[OpticalSpan](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1393-L1419) 取 (y,r,s,z)=(a,1,H,L)。`span_bounds` 使線性區內的 f=(a−L)/(H−L) 落在 [0,1]，裁切不改變 f。`inverse_iff` 取比例 E/G，得到 a=L+(E/G)(H−L)。以 mV 表示的 G 可大於 1，直接代入 r 會破壞前提。若沒有獨立的線性區條件，a≤L 都給零電壓，a≥H 都給滿電壓，一般無法僅從讀值反推 a 恰等於端點。力達上限只能提供下界。

將匿名例存為 `/tmp/hand.lean`，在上述固定版 Bridge 執行 `{ sed -n '1,5p;1393,1419p' lean/FluidKinetics.lean; cat /tmp/hand.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對原檔匯入、完整 OpticalSpan 命名空間與以下四例。

```lean

example (a L H G E : ℝ) (hl : 0 ≤ L) (hw : L < H) (hg : 0 < G)
    (ha : a ∈ Set.Icc L H) :
    let f := (a - L) / (H - L)
    f ∈ Set.Icc 0 1 ∧
    (E = G * min 1 (max 0 f) ↔ L + E / G * (H - L) = a) := by
  intro f
  have h : OpticalSpan.NSForgeExport.admissible a 1 H L :=
    ⟨hl, hw, ha.1, ha.2, zero_lt_one, le_rfl, (sub_pos.mpr hw).ne'⟩
  have hf : f ∈ Set.Icc 0 1 := by
    simpa only [OpticalSpan.NSForgeExport.value, one_mul] using (OpticalSpan.span_bounds h).2.1
  refine ⟨hf, ?_⟩
  rw [max_eq_right hf.1, min_eq_right hf.2, mul_comm G f]
  simpa only [div_one, OpticalSpan.NSForgeExport.value, one_mul, div_eq_iff hg.ne'] using
    (OpticalSpan.inverse_iff h (E / G)).symm

example (a L H G R : ℝ) (hw : L < H) :
    let E := G * min 1 (max 0 ((a - L) / (H - L)))
    (min 1 (R * a) = 1 ↔ 1 ≤ R * a) ∧
    (a ≤ L → E = 0) ∧ (H ≤ a → E = G) := by
  intro E
  have hd := sub_pos.mpr hw
  refine ⟨min_eq_left_iff, ?_, ?_⟩
  · intro h
    unfold E
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le),
      min_eq_right zero_le_one, mul_zero]
  · intro h
    have hu := (one_le_div hd).mpr (show H - L ≤ a - L by linarith)
    unfold E
    rw [min_eq_left (hu.trans (le_max_right _ _)), mul_one]

example (a : ℝ) (ha : 1 ≤ 2 * a) (hs : a ∈ Set.Icc (1/4 : ℝ) (3/4)) :
    let E := 2 * min 1 (max 0 ((a - 1/4) / (3/4 - 1/4)))
    E = 4 * a - 1 ∧ (E < 1.5 ↔ 8 * a < 5) ∧
    (E = 1.5 ↔ 8 * a = 5) ∧ 1 ≤ E := by
  intro E
  obtain ⟨lo, hi⟩ := hs
  have eq : E = 4 * a - 1 := by
    unfold E
    rw [show (a - 1/4) / (3/4 - 1/4) = 2 * a - 1/2 by ring,
      max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  exact ⟨eq, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by linarith⟩

example :
    let readout := fun a : ℝ => (min 1 (2 * a), 2 * min 1 (max 0 ((a - 1/4) / (3/4 - 1/4))))
    readout (1/2) = (1, 1) ∧ readout (5/8) = (1, 1.5) ∧
    readout (3/4) = (1, 2) ∧ readout 1 = (1, 2) := by
  norm_num [min_def, max_def]
```

**適用邊界**　最後兩例固定預作清單的合成校準。a=3/4 與 a=1 產生完全相同的力與電壓。這只證明理想單拍投影未必可逆，不主張兩種活化都能由指定的上游狀態產生。四連刺激仍須逐拍比對手肌部位、原始時刻、來源與校準，保留未檢出和未測的區別。兩通道對應同一刺激，不能當成兩次獨立刺激。未以此驗證四拍同步、個人化參數或臨床恢復。


## 第八十三批預作清單

藥效反應的周轉延遲。將效應室濃度、瞬時 Hill 反應分率 f、下游延遲反應 z 及血管阻力分開記錄。這裡只討論無因次分率和倍率，不提供人體參數。

- 既有 LungRecruitment.implicit_step 與 no_overshoot 適用於以秒表示的 h≥0、τ>0 及 z,f∈[0,1]。檢查 z′=(τz+h f)/(τ+h) 的單步、零步、恆定目標殘差及單調界。再核對 g∈(−1,0] 下倍率 1+gz′ 的正值與次序，外部指定的這一通道只施加一次。這與濃度平衡、氣體反射分工不同，不重證原有更新。
- NSForge 線性預檢摘要 `bc4a75bc65c2deb8c20e3e331147189f5973ebb0d1a1cfd88fdb10d0252bb83d`。合成例 h=1/4 秒，兩個步長皆令 f=0，量到 z₁=1/4。取 y=τ z₀，把未知初值編成 0≤y≤τ，得 16y−4τ=1。問 τ≥1/2 秒未定。再量 z₂，用 (1/4−z₂)τ=z₂/4。依次給 1/8、3/16、1/6、1/4 應得到反駁、支持、恰等支持、矛盾。確認兩步辨識要求同一個 τ 及非退化讀值。
- 反例只涉及固定離散化且直接讀到內部狀態的合成實驗。不可把停止輸注等同於 f=0，亦不可由觀測壓力推斷 z 或臨床 τ。無個體識別、劑量選擇或臨床結局結論。

### 第八十三批處置與重播

[NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/1454258a09a1af585dc67145a0e649c110b77337/examples/infer/response-turnover.json) 以同版 `nsforge infer` 得 `underdetermined`。同一次 z₁=1/4 允許 (τ,y)=(1/2,3/16) 及 (3/8,5/32)，即 z₀ 分別為 3/8 與 5/12。兩者對 τ≥1/2 給出相反結論。

#### 負增益與衰減識別

取 [LungRecruitment](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Nociception.lean#L301-L348) 的 (dt,prior,target,tau)=(h,z,f,τ)。`implicit_step` 給單步收支、分率界及零步恆等，`no_overshoot` 給兩端之間的界和殘差倍率 τ/(h+τ)。因此固定 f 且 h>0 時，非零偏差每步縮小但不反向。通道倍率位於 [1+g,1]，下界嚴格為正。當 g<0，反應越大，倍率越低。g=0 則倍率恆為 1，不能從倍率識別 z。

本例固定 h=1/4 秒、f=0，τ 以秒計。第二至四例給出完整的合成可行域。

1. 已知 z₁=1/4 時，存在 z₀∈[0,1] 當且僅當 τ≥1/12。可取 z₀=(1+4τ)/(16τ)。這是初值上界帶來的限制。
2. 同一 τ 下再讀到 w=z₂，必須且只須 1/16≤w<1/4。此時唯一的 τ=w/(1−4w)，故 τ≥1/2 等價於 w≥1/6。w=1/16 可取 z₀=1，w=1/20 會要求 z₀=5/4，w=1/4 則無有限解。[補測案例](https://github.com/u9401066/nsforge-mcp/blob/1454258a09a1af585dc67145a0e649c110b77337/tests/test_response_turnover.py) 另列變換 τ、零步及恆定狀態的對照。

將以下四例存為 `/tmp/turnover.lean`，於上述固定版 Bridge 執行 `{ sed -n '1p;146,173p;301,348p' lean/Nociception.lean; cat /tmp/turnover.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對只取原檔匯入、StressDrive 和 LungRecruitment 兩個命名空間以及匿名例。

```lean

open LungRecruitment.NSForgeExport

example (h z f τ g : ℝ) (hh : 0 ≤ h) (ht : 0 < τ)
    (hz : z ∈ Set.Icc 0 1) (hf : f ∈ Set.Icc 0 1) (hg : g ∈ Set.Ioc (-1) 0) :
    let v := value h z f τ
    τ * (v - z) = h * (f - v) ∧ (h = 0 → v = z) ∧
    v ∈ Set.Icc (min z f) (max z f) ∧ f - v = τ / (h + τ) * (f - z) ∧
    0 < 1 + g ∧ 1 + g * v ∈ Set.Icc (1 + g) 1 ∧
    (∀ w : ℝ, v ≤ w → 1 + g * w ≤ 1 + g * v) ∧
    (g < 0 → ∀ w : ℝ, v < w → 1 + g * w < 1 + g * v) := by
  intro v
  have hd : admissible h z f τ :=
    ⟨hz.1, hz.2, hf.1, hf.2, hh, ht, (add_pos_of_nonneg_of_pos hh ht).ne'⟩
  obtain ⟨eq, hb, zero⟩ := LungRecruitment.implicit_step hd
  obtain ⟨bounds, gap⟩ := LungRecruitment.no_overshoot hd
  refine ⟨eq, zero, bounds, gap, by linarith [hg.1], ⟨?_, ?_⟩, ?_, ?_⟩
  · exact add_le_add_right (by simpa using mul_le_mul_of_nonpos_left hb.2 hg.2) _
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hg.2 hb.1)
  · exact fun w hw => add_le_add_right (mul_le_mul_of_nonpos_left hw hg.2) _
  · exact fun hn w hw => add_lt_add_right (mul_lt_mul_of_neg_left hw hn) _

example (τ : ℝ) (ht : 0 < τ) :
    (∃ z : ℝ, z ∈ Set.Icc 0 1 ∧ value (1/4) z 0 τ = 1/4) ↔ 1/12 ≤ τ := by
  have first (z : ℝ) : value (1/4) z 0 τ = 1/4 ↔ 16 * (τ * z) - 4 * τ = 1 := by
    rw [value, div_eq_iff (by positivity : (1:ℝ)/4 + τ ≠ 0)]
    constructor <;> intro he <;> linarith
  constructor
  · rintro ⟨z, hz, he⟩
    linarith [(first z).mp he, mul_le_of_le_one_right ht.le hz.2]
  · intro low
    refine ⟨(1 + 4 * τ) / 16 / τ, ⟨by positivity, (div_le_one ht).mpr (by linarith)⟩,
      (first _).mpr ?_⟩
    rw [mul_div_cancel₀ _ ht.ne']
    ring

example (w : ℝ) :
    (∃! τ : ℝ, 1/12 ≤ τ ∧ value (1/4) (1/4) 0 τ = w) ↔ w ∈ Set.Ico (1/16) (1/4) := by
  have step (τ : ℝ) (low : 1/12 ≤ τ) :
      value (1/4) (1/4) 0 τ = w ↔ τ * (1 - 4 * w) = w := by
    rw [value, div_eq_iff (by linarith : (1:ℝ)/4 + τ ≠ 0)]
    constructor <;> intro he <;> linarith
  constructor
  · rintro ⟨τ, ⟨low, he⟩, _⟩
    rw [← he, value]
    have hd : (0:ℝ) < 1/4 + τ := by linarith
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩
  · rintro ⟨lo, hi⟩
    have hd : 0 < 1 - 4 * w := by linarith
    have low : 1/12 ≤ w / (1 - 4 * w) := (le_div_iff₀ hd).mpr (by linarith)
    exact ⟨_, ⟨low, (step _ low).mpr (div_mul_cancel₀ w hd.ne')⟩,
      fun τ h => (eq_div_iff hd.ne').mpr ((step τ h.1).mp h.2)⟩

example (w : ℝ) (hw : w < 1/4) :
    1/2 ≤ w / (1 - 4 * w) ↔ 1/6 ≤ w := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - 4 * w)]
  constructor <;> intro he <;> linarith
```

**推論限制**　若兩步允許不同 τ，第二拍只約束後一步。若 h=0 或前態已等於目標，下一讀值相同也不提供時間常數資訊。停止輸注後效應室可能仍有藥物，不能據此假定 f=0。此處使用固定步長的實數更新與直接讀到的合成分率，未證明血壓可反算該分率、倍率在實際接線中只套用一次或個體藥效參數可識別。


## 第八十四批預作清單

同一研究終點的等效線。只取無因次非負座標 x、y 與合成係數 α≥0，固定驅動 u=x+y+αxy。此處不尋找給藥方案。

- 已查 lean/DoseResponseSurface.lean 內 loewe_isobole_ci 和 isobole_linear 的加成直線，僅涵蓋無交互作用的參照。一般情況核對 MixedLevel.balance，取 amount=u−x、base=1、extra=αx，前提是 0≤x≤u。檢查 y=(u−x)/(1+αx) 的非負性、上界、唯一性、端點與隨 x 的次序。x>u 時沒有非負解。兩軸任一為零時無法反推 α。
- NSForge 線性預檢摘要 `4dd79bdf1f33844ef6dd89d50f89cbc51cffff72a2db486da013b4904f2ce0c5`。固定 u=1、x=1/2，令 b=αy 且 0≤α≤40，得 2y+b=1、0≤b≤40y。問 4y≤1 未定。補 α=0、2、4、40，各得 y=1/2、1/4、1/6、1/42，若只補 y=1/50 則前提矛盾。核對換元還原與工作域。
- 同一終點同一斜率下，正向曲面可用於對照。僅保證實數驅動的等式，有限精度機率在尾端可能相同。不同刺激或不同正規化不可混用，不推斷個體效應、臨床協同或因果。

### 第八十四批處置與重播

[NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/42e86f7b422d0a0f6d12c25623394e1c0c29d923/examples/infer/stimulus-isobole.json) 以同版 `nsforge infer` 得 `underdetermined`。取 (y,b)=(1/42,20/21) 與 (3/8,1/4)，還原 α 分別為 40 和 2/3。兩者同樣滿足固定驅動，只有前者符合 4y≤1。[補充對照](https://github.com/u9401066/nsforge-mcp/blob/42e86f7b422d0a0f6d12c25623394e1c0c29d923/tests/test_stimulus_isobole.py) 中 α=2 時剛好等號成立，嚴格小於則不成立。y=1/50 要求 α=48，超過本例預先指定的 40。

#### 交互項與可行域

[原有 Loewe 兩條宣告](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/DoseResponseSurface.lean#L150-L170) 以兩個非零基準和組合指數 1 描述加成直線。對應本式的 α=0、u>0 且兩座標再除以 u。清冊中兩條皆為 `pending`，此處只用來辨明模型範圍。u=0 時非負解只有原點，不能除以 u。

採用已核證的 [MixedLevel.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L719-L736)。令 (amount,base,extra)=(u−x,1,αx)，分母至少為 1。沿用非負界與乘回原量的恆等式，在固定 u、α 下得到以下結論。

- 0≤x≤u 時有唯一解 y∈[0,u−x]。從 (0,u) 到 (u,0) 嚴格遞減。x>u 時沒有非負解。α、x、y 皆正時 y 嚴格小於加成直線的 u−x。
- 軸上 xy=0 時任意 α 都符合相同觀測。已知 u 且 xy≠0 時，α=(u−x−y)/(xy)。
- 在 u=1、x=1/2 的切片，消去 b 得完整區間 1/42≤y≤1/2。每個區間內的 y 都可取 b=1−2y。因 y>0，令 α=b/y 即還原原式，且 0≤α≤40。反向令 b=αy 即滿足線性約束。4y≤1 等價於 α≥2，4y<1 等價於 α>2。

將以下五例存為 `/tmp/isobole.lean`，於上述固定版 Bridge 執行 `{ sed -n '1,5p;135,179p;719,773p' lean/FluidKinetics.lean; cat /tmp/isobole.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對取原檔匯入、MixingReservoir 與首段 MixedLevel，以及匿名例。

```lean

open MixedLevel.NSForgeExport

example (u x α : ℝ) (ha : 0 ≤ α) (hx : x ∈ Set.Icc 0 u) :
    let y := value (u - x) 1 (α * x)
    y ∈ Set.Icc 0 (u - x) ∧ (x = 0 → y = u) ∧ (x = u → y = 0) ∧
    (∀ t : ℝ, x + t + α * x * t = u ↔ t = y) ∧
    (y = u - x ↔ α = 0 ∨ x = 0 ∨ y = 0) := by
  intro y
  have hn : 0 ≤ α * x := mul_nonneg ha hx.1
  have hd : 0 < 1 + α * x := by positivity
  have h : admissible (u - x) 1 (α * x) :=
    ⟨sub_nonneg.mpr hx.2, zero_lt_one, hn, hd.ne'⟩
  obtain ⟨he, hb, _⟩ := MixedLevel.balance h
  have eq : y * (1 + α * x) = u - x := he
  refine ⟨by simpa only [div_one] using hb, ?_, ?_, ?_, ?_⟩
  · intro hz
    simp [y, value, hz]
  · intro hu
    simp [y, value, hu]
  · intro t
    rw [show y = (u - x) / (1 + α * x) from rfl, eq_div_iff hd.ne']
    constructor <;> intro h' <;> linarith
  · rw [show y = u - x ↔ α * x * y = 0 by constructor <;> intro h' <;> linarith]
    simp only [mul_eq_zero, or_assoc]

example (u α : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ α) :
    StrictAntiOn (fun x => (u - x) / (1 + α * x)) (Set.Icc 0 u) ∧
    (∀ x y : ℝ, u < x → 0 ≤ y → x + y + α * x * y ≠ u) := by
  constructor
  · intro x hx t ht hxt
    have dx := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha hx.1)
    have dt := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha ht.1)
    dsimp
    rw [div_lt_div_iff₀ dt dx]
    linarith only [mul_pos (sub_pos.mpr hxt) (show 0 < 1 + α * u by positivity)]
  · intro x y hx hy
    have hp := mul_nonneg (mul_nonneg ha (hu.trans hx.le)) hy
    linarith

example (x y u α : ℝ) (h : x + y + α * x * y = u) :
    (x * y = 0 → ∀ β : ℝ, x + y + β * x * y = u) ∧
    (x * y ≠ 0 → (u - x - y) / (x * y) = α) := by
  constructor
  · intro hz β
    rw [mul_assoc, hz, mul_zero] at h ⊢
    exact h
  · intro hn
    rw [div_eq_iff hn]
    linarith

example (y : ℝ) :
    (∃ b : ℝ, 2 * y + b = 1 ∧ b ∈ Set.Icc 0 (40 * y)) ↔ y ∈ Set.Icc (1/42) (1/2) := by
  constructor
  · rintro ⟨b, eq, lo, hi⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨lo, hi⟩
    exact ⟨1 - 2 * y, by ring, by linarith, by linarith⟩

example (y b : ℝ) (he : 2 * y + b = 1) (hb : b ∈ Set.Icc 0 (40 * y)) :
    let α := b / y
    0 < y ∧ α ∈ Set.Icc 0 40 ∧ α * y = b ∧
    1/2 + y + α * (1/2) * y = 1 ∧
    (4 * y ≤ 1 ↔ 2 ≤ α) ∧ (4 * y < 1 ↔ 2 < α) := by
  intro α
  have hp : 0 < y := by linarith [hb.2]
  have eq : α * y = b := div_mul_cancel₀ b hp.ne'
  refine ⟨hp, ⟨div_nonneg hb.1 hp.le, (div_le_iff₀ hp).mpr hb.2⟩, eq, ?_, ?_, ?_⟩
  · linarith
  · unfold α
    rw [le_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  · unfold α
    rw [lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith
```

**適用邊界**　限同一刺激終點、固定正規化與斜率的實數驅動。兩個浮點機率相同，尤其在尾端，不能據此判定驅動相同。此處不涵蓋測值誤差、曲面參數估計或人體反應。


## 第八十五批預作清單

同一個呼吸窗的雙向乾氣帳。入口與回流要各自乘所屬方向的組成與換算因子。等量體積來回時，單一氣種可以有非零淨轉移。

- 預檢 NSForge 輸入摘要 `a02d27801960bda89d9c4444b529f03579f79f4f2194c15d1f89a37bf4d6a3d0`。合成兩氣種，送出 d 與回流 r 各在 0–100 mL BTPS，d=r。指定 STPD/BTPS 因子 4/5，氧分率分別為 2/5、3/10，得淨送氧 q mL STPD 滿足 25q−8d+6r=0。問 q>4 未決。補 d=25、50、75 各得 q=2、4、6，d=101 矛盾。另一氣種的淨量為 −q。此處的因子僅為合成對照。
- 查重 GasLedger.oxygen_four_stores 的同筆內轉消去、JunctionLeak.balance 的有號位移及 RouteResidual.cancellation 的相反偏差。給定同一氣種，袋端送出 D、回收 R，另一端收到 d、送回 r，皆換成同一乾氣體積。分開核對 D−d、r−R，不能僅看其合計。對外加氣、排放、吸收、漏失與期初期末存量各計一次，漏失若已含於對外排放不得另扣。檢查連續窗切分後中間存量相消。
- 核對實數恆等式及抵銷反例即可。沒有證明混合動力學、儀器校準、感測器同步或特定氣體的臨床攝取。缺少一方向或一邊界時無法由總量還原每一氣種。

### 第八十五批處置與重播

[NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/458dbbba911f3c1dc7d801b1307e891a318dad8e/examples/infer/bidirectional-gas.json) 以同版 `nsforge infer` 得 `underdetermined`。來回各 62.5 或 50 mL BTPS 的總體積淨差都為零，淨送氧卻分別為 5 和 4 mL STPD。[方向與組成對照](https://github.com/u9401066/nsforge-mcp/blob/458dbbba911f3c1dc7d801b1307e891a318dad8e/tests/test_bidirectional_gas.py) 顯示同量來回各 75 時，交換兩端組成可使淨送氧從 6 變成 −6。固定水準只用於合成例。若兩向換算因子不同，須先逐向換算，不能沿用共同的 4/5。

#### 同窗逐氣種的三庫與兩個接縫

所有量取自同一窗及同一乾氣成分。庫存變化 Δ 為末減初。袋端 B 使用 mL STPD，另兩庫 S、A 的原始量以 mL BTPS 表示，以下假定共用正換算因子 c。若條件變動，先把各筆流量與邊界庫存換為同一乾氣基準後取差，再令 c=1。

- B 的 F、D、R、P、E、C 分別為新氣、送出、回收、排放、環境損失與該氣種吸收量。
- 側腔 S 的 mp、mn 是自袋端收到、送回袋端，tp、tn 是送往氣道、從氣道收到，up、un 是環境進、出。側漏若已包含在 un 內不可重扣。僅在連通、up=0 且 loss=un≥0 時，第三例可直接套用 [JunctionLeak.balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1658)，以 mp−mn、tp−tn 表兩端有號位移。
- 氣道 A 的 ip、im 是吸氣流入、流出，xp、xm 是呼氣流入、流出。四個方向量各自取正。外部帳的氣道端只留 xp−im。

令流入過多為正，兩個接縫分別記 (d1,d2)=(D−c·mp,R−c·mn) 與 (d3,d4)=c·(tp−ip,tn−xm)。外部殘差等於三個局部殘差和加上 **d1−d2+d3−d4**。第四例借用 [GasLedger.oxygen_four_stores](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L142) 的同額消去，第四庫置零，把 D−R 與 c·(tp−tn) 當作內轉，再明列兩端差額。只是實數帳的代換，沒有假定各端讀值相等。

兩向同時高報 b 使 d1=d2=b，依 [RouteResidual.cancellation 與 worst](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L164-L218) 取有號對 (b,−b)，合計為零而最大絕對偏差仍為 |b|。第二個接縫同理。相鄰兩窗共用同一中間存量時可合併總帳，窗內的反向偏差仍可能被掩蓋。

以下五例存成 `/tmp/bidirectional.lean`。於上述固定版 Bridge 執行 `{ sed -n '1p;139,218p' lean/BloodGas.lean; sed -n '1646,1672p' lean/FluidKinetics.lean; cat /tmp/bidirectional.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對三個命名空間與匿名例。

```lean

example (v : ℝ) (hv : v ∈ Set.Icc 0 100) :
    let net := fun a b : ℝ => v * (4/5) * a - v * (4/5) * b
    let q := net (2/5) (3/10)
    q = 2 * v / 25 ∧ q ∈ Set.Icc 0 8 ∧ (4 < q ↔ 50 < v) ∧
    net (1 - 2/5) (1 - 3/10) = -q ∧ net (3/10) (2/5) = -q ∧
    net (2/5) (2/5) = 0 := by
  obtain ⟨lo, hi⟩ := hv
  dsimp
  exact ⟨by ring, ⟨by linarith, by linarith⟩, by constructor <;> intro h <;> linarith,
    by ring, by ring, by ring⟩

example (d r b : ℝ) (hb : b ≠ 0) :
    let D := d + b
    let R := r + b
    D - R = d - r ∧ (D - d) + (r - R) = 0 ∧
    max |D - d| |r - R| = |b| ∧ 0 < max |D - d| |r - R| := by
  intro D R
  obtain ⟨zero, eq, pos⟩ := RouteResidual.cancellation hb
  rw [(RouteResidual.worst b (-b)).2.2.1] at eq pos
  refine ⟨by unfold D R; ring, ?_⟩
  rw [show D - d = b by unfold D; ring, show r - R = -b by unfold R; ring]
  exact ⟨abs_eq_zero.mp zero, eq, pos⟩

example (mp mn tp tn ΔS loss : ℝ) (hl : 0 ≤ loss) :
    mp - mn + tn - tp - loss - ΔS = 0 ↔
    mp - mn = JunctionLeak.NSForgeExport.value loss (tp - tn) ΔS := by
  have h : JunctionLeak.NSForgeExport.admissible loss (tp - tn) ΔS := hl
  rw [← (JunctionLeak.balance h).2.2.2.2 (mp - mn)]
  constructor <;> intro he <;> linarith

example (F D R P E C ΔB mp mn tp tn up un ΔS ip im xp xm ΔA c : ℝ) :
    let rB := F + R - D - P - E - C - ΔB
    let rS := c * (mp - mn + tn - tp + up - un - ΔS)
    let rA := c * (ip + xp - im - xm - ΔA)
    let d1 := D - c * mp
    let d2 := R - c * mn
    let d3 := c * (tp - ip)
    let d4 := c * (tn - xm)
    F - P - E - C - ΔB + c * (up - un - ΔS - ΔA + xp - im) =
      rB + rS + rA + d1 - d2 + d3 - d4 := by
  dsimp
  have internal := GasLedger.oxygen_four_stores (-ΔB) (c * (up - un - ΔS))
    (c * (xp - im - ΔA)) 0 F (P + E + C) (D - R) 0 (c * (tp - tn)) 0 0 0
  calc
    _ = -ΔB + c * (up - un - ΔS) + c * (xp - im - ΔA) + 0 + F - (P + E + C) - 0 - 0 := by ring
    _ = _ := by rw [← internal]; ring

example (a b e transfer₁ transfer₂ : ℝ) :
    (transfer₁ - (b - a)) + (transfer₂ - (e - b)) = transfer₁ + transfer₂ - (e - a) := by
  ring
```

**適用邊界**　必須逐項確認來源、方向、基準與時間窗。缺測不等於零。側腔確實不存在時才可改用直接接縫，連通中斷或資料不足時只能核對已知部分。恆等式不驗證成分混合、儀器時序、逐步數值精度或肺泡攝取。


## 第八十六批預作清單

一個循環庫同時有外流與內部轉移時，末端量測能否分辨兩個出口？以下只用合成的同窗收據，數字不代表任何病人或臨床界線。

- NSForge 預檢摘要 `c35f22281454d32f0606bf326562cc8f08302ea5cad75e9b4c3500bc7b3cd111`。總流失 v=e+p=30 mL，外流 e、轉入心包 p 非負。固定混合比時失去的 Hb 為 h=3 g，v=10h。問 e>20 mL，兩種見證分別為 (21,9) 與 (20,10)。補上 p 的原始累計差可識別 e，只有心包末量時仍需知道起量與引流。引流不是循環庫第二次流失。
- 重用 RenalGlucose.donor_balance 的有界相減，核 e=min(外流額度,v)、p=v−e 及 0≤v≤兩出口額度和時的上下界。用同窗存量式 Δ循環=輸入−e−p、Δ心包=p−引流，合併後核內部轉移消去。需保留兩個局部差額，參照 RouteResidual.cancellation。只移用代數。
- Hb、血漿和因子各自按實際收支與單位核對。多拍混合損失按每拍濃度乘該拍流失體積相加，僅知道總量與末濃度不足以還原。游離鈣是分時點的濃度讀值，不能把它當作可直接相加的總鈣量。先找可重用宣告，僅以匿名例檢查缺口。沒有臨床驗收。

### 第八十六批預作補充

- 輸入端另核摘要 `6783c6dbf965609d15b7b304be02059862a3e4bd8b83549b6497d59bc64c2f1f`。合成總輸入 U=10 mL，Hb 輸入 I=34/25 g，紅血球內 Hb 密度 ρ=34/100 g/mL。清液 W、血品 V、上清 S 非負，W+V=10，V−S=I/ρ=4。指定上清因子濃度 2 nmol/mL，帶入量 F=2S。未給袋內 Hb 濃度與血品實量時，F>6 未決。V=4、7、10、11 分別對應零上清、臨界、成立及矛盾。帶入量與末端存量須分開。
- 查重 RenalCapacity.plasma_bounds、CarrierShare.withdrawal，檢查血漿與均勻混合的可用量界。令 μ=1/ρ，B、P、H 為循環血量、血漿量與 Hb，L、A、O 為失血、失血漿與失 Hb，q 為間質淨入，R 為尿水。考慮 e=P−B+μH 的兩端變化。核對 rB=U−L+q−R−ΔB、rH=I−O−ΔH、rP=W+S−A+q−R−ΔP 之間的恆等式 rP=rB−μrH−(U−W−V)−(V−μI−S)+(L−μO−A)−Δe。此處 e 是幾何差額，與前一例的外流變數獨立。

### 第八十六批處置與重播

同版 NSForge 的[流出分配](https://github.com/u9401066/nsforge-mcp/blob/1d4b8ca80e0b285fc4abbdefbd0ad615fb28d8ff/examples/infer/blood-partition.json)和[輸入分配](https://github.com/u9401066/nsforge-mcp/blob/1d4b8ca80e0b285fc4abbdefbd0ad615fb28d8ff/examples/infer/product-partition.json)以 `nsforge infer` 均得 `underdetermined`。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/1d4b8ca80e0b285fc4abbdefbd0ad615fb28d8ff/tests/test_blood_partition.py)分別補入轉移量與血品實量，區分嚴格門檻、等號與不可行輸入。

- **兩個出口**　外流與轉移 (e,p) 取 (21,9) 或 (20,10) mL，總失血皆 30 mL、失 Hb 皆 3 g，只有前者滿足 e>20。若另給非負額度 E、T，總流失 0≤v≤E+T，且規定外流優先，第一例用 [RenalGlucose.threshold、donor_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L571-L614) 代入可用量 E+T、取出量 v、扣回量 min(v,E)。轉移 p 僅在 v>E 時為正。
- **兩庫**　循環與心包初量分別為 100、6 mL，輸入 7 mL，兩例依序引流 4、5 mL，末量皆為 77、11 mL。已知心包增量和引流才能據此還原 p。兩庫合計減少 18 mL，不能從循環再扣引流。第二例用 [RouteResidual.cancellation、worst](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L164-L218) 核對高報轉移 b 時，兩庫殘差 −b、b 的和仍為零。
- **血品與上清**　第三例以 (V,ρ,I,1,1) 代入 [RenalCapacity.plasma_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L2785-L2821)。在 ρ>0、0≤I≤Vρ 下，S=V−I/ρ 落在 [0,V]，恰在 I=Vρ 時為零。第四例固定 I/ρ=4 mL，W+V=10 mL，故 W+S=6 mL。F=2S 落在 [0,12] nmol，F>6 等價於 V>7 mL。V=15/2 與 7 對應 F=7 與 6，V=11 與 W≥0 矛盾。
- **逐拍因子量**　第五例將 [CarrierShare.withdrawal](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L2065-L2100) 的比例設為 1。當拍抽出 A，剩餘 P，取樣前充分混合且 P+A>0，損失 nA/(P+A) 不超過原量 n。第七例起量 25 單位、血漿 25 mL，依序抽出 5、10 mL。第二抽之前補入 10 mL 無因子液體，或抽後補入含 10/3 單位的 10 mL 液體，末庫皆為 20 mL、濃度 2/3 單位/mL。損失分別為 35/3、15 單位，皆高於以末濃度反算的 10 單位。
- **同窗殘差**　第六例逐字採用預作補充的記號，μ=1/ρ 須於同窗一致，將 Hb 的 g 換成 mL。當總輸入、血品與失血的三項分配差額和 Δe 各自為零，可直接得到 rP=rB−μrH。此等式成立仍可能是輸入與流失的同額偏差抵銷，應保留各項。

以下七例存成 `/tmp/partition.lean`。在上述固定版 Bridge 執行 `{ sed -n '1,5p;135,179p;390,434p;571,614p;719,773p;2065,2100p;2785,2821p;2851p' lean/FluidKinetics.lean; sed -n '164,218p' lean/BloodGas.lean; cat /tmp/partition.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對所用宣告與匿名例。既有宣告的未用變數及戰術提示保留。

```lean

example (v E T : ℝ) (he : 0 ≤ E) (ht : 0 ≤ T) (hv : v ∈ Set.Icc 0 (E + T)) :
    let e := min E v
    let p := v - e
    e ∈ Set.Icc 0 E ∧ p ∈ Set.Icc 0 T ∧ e + p = v ∧
      (p = 0 ↔ v ≤ E) ∧ (0 < p ↔ E < v) := by
  intro e p
  obtain ⟨h, hz, hp⟩ := RenalGlucose.threshold hv.1 he
  obtain ⟨eq, hb, _⟩ := RenalGlucose.donor_balance h hv.2
  have hmin : e = min v E := min_comm _ _
  have hid : p = RenalGlucose.NSForgeExport.value v (min v E) := by
    unfold p
    rw [hmin]
    rfl
  refine ⟨⟨le_min he hv.1, min_le_left _ _⟩, ⟨hid.symm ▸ hb.1, ?_⟩, ?_, hid ▸ hz, hid ▸ hp⟩
  · rcases le_total E v with hle | hle
    · unfold p e
      rw [min_eq_left hle]
      linarith [hv.2]
    · unfold p e
      rwa [min_eq_right hle, sub_self]
  · rw [hid, hmin, add_comm]
    exact eq

example (U e p drain ΔB ΔS b : ℝ) (hb : ΔB = U - e - p) (hs : ΔS = p - drain)
    (hne : b ≠ 0) :
    let rB := U - e - (p + b) - ΔB
    let rS := p + b - drain - ΔS
    ΔB + ΔS = U - e - drain ∧ p = ΔS + drain ∧
      rB + rS = 0 ∧ 0 < max |rB| |rS| := by
  intro rB rS
  obtain ⟨zero, _, pos⟩ := RouteResidual.cancellation hne
  rw [(RouteResidual.worst b (-b)).2.2.1] at pos
  rw [show rB = -b by unfold rB; linarith, show rS = b by unfold rS; linarith]
  exact ⟨by linarith, by linarith, by rw [add_comm]; exact abs_eq_zero.mp zero,
    by rw [max_comm]; exact pos⟩

example (V ρ I : ℝ) (hv : 0 ≤ V) (hr : 0 < ρ) (hi : I ∈ Set.Icc 0 (V * ρ)) :
    V - I / ρ ∈ Set.Icc 0 V ∧ (V - I / ρ = 0 ↔ I = V * ρ) := by
  have h : RenalCapacity.NSForgeExport.admissible V ρ I 1 1 :=
    ⟨hv, hr, hi.1, hi.2, zero_le_one, le_rfl, zero_le_one, le_rfl, hr.ne'⟩
  obtain ⟨_, _, eq, hb, _, hz⟩ := RenalCapacity.plasma_bounds h
  rw [eq] at hz
  exact ⟨by simpa only [one_mul] using hb, by simpa using hz⟩

example (W V S F : ℝ) (hw : 0 ≤ W) (hs : 0 ≤ S) (hu : W + V = 10)
    (hv : V - S = (34/25) / (34/100)) (hf : F = 2 * S) :
    W + S = 6 ∧ V ∈ Set.Icc 4 10 ∧ F ∈ Set.Icc 0 12 ∧ (6 < F ↔ 7 < V) := by
  norm_num at hv
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by constructor <;> intro h <;> linarith⟩

example (n A P : ℝ) (hn : 0 ≤ n) (ha : 0 ≤ A) (hp : 0 ≤ P) (hv : 0 < P + A) :
    n * A / (P + A) ∈ Set.Icc 0 n ∧ (P = 0 → n * A / (P + A) = n) := by
  have h : CarrierShare.NSForgeExport.admissible A 1 n (P + A) :=
    ⟨hn, zero_lt_one, le_rfl, hv, ha, le_add_of_nonneg_left hp, hv.ne'⟩
  obtain ⟨_, eq, hb, _, full⟩ := CarrierShare.withdrawal h
  simp only [one_mul] at eq
  rw [eq]
  exact ⟨hb, fun hz => full (by rw [hz, zero_add])⟩

example (B₀ B₁ P₀ P₁ H₀ H₁ U W V S I O L A q R μ : ℝ) :
    let rB := U - L + q - R - (B₁ - B₀)
    let rH := I - O - (H₁ - H₀)
    let rP := W + S - A + q - R - (P₁ - P₀)
    let Δe := (P₁ - B₁ + μ * H₁) - (P₀ - B₀ + μ * H₀)
    rP = rB - μ * rH - (U - W - V) - (V - μ * I - S) + (L - μ * O - A) - Δe := by
  dsimp
  ring

example :
    let draw := fun n a v : ℝ => CarrierShare.NSForgeExport.value a 1 n v
    let n := 25 - draw 25 5 25
    let loss₁ := 25 - n + draw n 10 30
    let loss₂ := 25 - n + draw n 10 20
    loss₁ = 35/3 ∧ loss₂ = 15 ∧
      (25 - loss₁) / 20 = 2/3 ∧ (25 - loss₂ + 10/3) / 20 = 2/3 ∧
      15 * (2/3) < loss₁ ∧ loss₁ < loss₂ := by
  norm_num [CarrierShare.NSForgeExport.value]
```

**適用邊界**　以上只核對同一時間窗、同一單位及指定分配規則的實數帳。外流優先為額外假設。血品輸入的因子量不能取代末端因子存量，游離鈣濃度也不能當作總鈣量相加。沒有核證混合時序、實際血品組成、量測精度或臨床效度。


## 第八十七批預作清單

定時集尿的混合樣本與末拍讀值。前後兩拍的溶質量為 a、b mmol，尿量為 u、v mL，混合濃度以 mmol/L 計。僅當 u+v>0 時有 C=1000(a+b)/(u+v)。有尿而無該溶質可得零，零尿不給濃度。末拍無尿時也不能比較末拍濃度。

- 合成例兩拍各 0.25 秒、各排 0.25 mL，1≤80a≤3、40b=1，末拍固定 100 mmol/L。NSForge 預檢摘要 `e71869c282d58f0433c98b69221713ba88b15457e11d6574590f9b91a503f40c`。混合濃度是否較大未決。80a 分別為 1、2、3 時，得到 75、100、125 mmol/L。另核不等體積、零尿、某一拍僅排水及超界矛盾。
- 重用 MixedLevel.balance 的正分母與有界商，以及 MixedLevel.source_bounds 的體積加權上下界，核 v>0 且 u+v>0 時混合值與末值的差和 av−bu 同號。RenalBalance.step 可用於已知濾過與回收比例的非分泌通道。含分泌或交換時需另依實際端口分解，不能假設排出量皆不超過濾過量。以 RouteResidual.worst 檢查兩拍方向錯誤相消，分開當拍血漿扣量、排出量及其他途徑。不得將整窗血漿淨降視為排泄量。
- 逐物種核對，保留單位與時鐘。酸鹼貢獻、檢體 pH 與混合濃度各有定義，不將外給 pH 當作守恆物質加總。只核數學關係，無臨床驗證。
- UrinaryPotassium.charge_balance 的固定價態近似可逐拍加總。以 N、K、L、b、f、p 表示排出之鈉、鉀、氯、碳酸氫根、游離與二價陽離子配對的枸櫞酸量，核 N+K+2p=L+b+3(f+p)。這只是指定物種的電荷核對，不含未觀察離子。

### 第八十七批處置與重播

[NSForge 定時集尿輸入](https://github.com/u9401066/nsforge-mcp/blob/030796a84f5db7d05fd62732816c0773b4d683c0/examples/infer/urine-window.json) 以同版 `nsforge infer` 得 `underdetermined`。每拍 0.25 秒、各排 0.25 mL，末拍濃度 100 mmol/L 相同。首拍溶質 101/4000 或 1/40 mmol 時，混合值分別為 100.5 或 100 mmol/L。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/030796a84f5db7d05fd62732816c0773b4d683c0/tests/test_urine_window.py) 中固定 80a=1、2、3，對「混合值嚴格高於末拍」依序為假、假、真。80a=0 或 4 違反輸入範圍。

- **體積加權**　第一例將 [MixedLevel.source_bounds 和 balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L719-L757) 的 amount、base、extra 代入 1000(a+b)、u、v。兩拍均有尿且溶質非負，x、y 為各自濃度，混合值 c 在兩者之間。第二例只需 u≥0、v>0，即得 c−y 與 av−bu 同號。首項可代表末拍之前整段的合計。第七例 50、100 mmol/L 各占 0.25、0.75 mL，交換先後均得 87.5，等權平均卻是 75。
- **無尿**　第三例把無尿且無溶質的讀值記為 `none`，有尿而溶質為零記為 `some 0`。一拍無尿時以有尿的一拍作正分母，混合值仍有效。若末拍無尿，末拍比較無定義。第六例說明零體積卻報正量時沒有濃度能回乘還原，須另標資料矛盾，不能視為已確認的空樣本。
- **固定價態**　第四例對有限窗各拍使用 [UrinaryPotassium.charge_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L2855-L2885)。K、L 為鉀和氯，0≤K≤L；b、f、p 為非負的碳酸氫根、游離及配對枸櫞酸量，均用 mmol。每拍鈉 N=L−K+b+3f+p，L−K 已扣掉氯化鉀的共用氯。相加得 ΣN+ΣK+2Σp=ΣL+Σb+3(Σf+Σp)，兩端為 mEq。鈉、氯同增一個正偏差仍滿足此式，不能單靠電荷核實各物種。
- **逐拍收據**　第五例以實際血漿扣量、申報排出量、獨立尿帳增量，依序作前減後兩差。兩拍實量 a、b，分別申報 a+d、b−d。只要 d≠0，[RouteResidual.worst 和 cancellation](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L164-L218) 推出兩拍各有非零最大絕對差，即使每拍兩差相加、每項跨拍加總皆為零。核對扣量須隔離同拍其他出入，不能用整窗血漿淨降代替。

以下七例存成 `/tmp/urine.lean`。在上述固定版 Bridge 執行 `{ sed -n '1p;390,434p;571,614p;719,758p;773p;1476,1569p;2855,2885p;2966p' lean/FluidKinetics.lean; sed -n '164,218p' lean/BloodGas.lean; cat /tmp/urine.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對所用宣告及匿名例。

```lean

example {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    let x := 1000 * a / u
    let y := 1000 * b / v
    let c := 1000 * (a + b) / (u + v)
    c * (u + v) = 1000 * (a + b) ∧ c ∈ Set.Icc (min x y) (max x y) ∧
      (c - y) * (u + v) = u * (x - y) := by
  intro x y c
  have hx : x * u = 1000 * a := div_mul_cancel₀ _ hu.ne'
  have hy : y * v = 1000 * b := div_mul_cancel₀ _ hv.ne'
  obtain ⟨adm, bounds, _⟩ := MixedLevel.source_bounds hu hv.le
    (show 0 ≤ x by unfold x; positivity) (show 0 ≤ y by unfold y; positivity)
    (show 1000 * (a + b) = x * u + y * v by rw [hx, hy, mul_add])
  have eq : c * (u + v) = 1000 * (a + b) := (MixedLevel.balance adm).1
  refine ⟨eq, bounds, ?_⟩
  linear_combination eq - hx - hy

example {u v : ℝ} (a b : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    let gap := 1000 * (a + b) / (u + v) - 1000 * b / v
    let cross := a * v - b * u
    gap = 1000 * cross / (v * (u + v)) ∧
      (0 < gap ↔ 0 < cross) ∧ (gap = 0 ↔ cross = 0) ∧ (gap < 0 ↔ cross < 0) := by
  intro gap cross
  have hs : 0 < u + v := by positivity
  have hd := mul_pos hv hs
  have eq : gap = 1000 * cross / (v * (u + v)) := by
    unfold gap cross
    field_simp
    ring
  refine ⟨eq, ?_, ?_, ?_⟩
  · rw [eq, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1000)]
  · rw [eq, div_eq_zero_iff]
    simp [hd.ne']
  · rw [eq, div_lt_iff₀ hd, zero_mul]
    constructor <;> intro h <;> linarith only [h]

example {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) :
    let read := fun n w : ℝ => if 0 < w then some (1000 * n / w) else none
    read 0 0 = none ∧ read 0 u = some 0 ∧
      read (a + 0) (u + 0) = some (1000 * a / u) ∧
      read (0 + a) (0 + u) = some (1000 * a / u) := by
  intro read
  have same := (MixedLevel.balance (show MixedLevel.NSForgeExport.admissible (1000*a) u 0
    from ⟨by positivity, hu, le_rfl, by positivity⟩)).2.2 rfl
  have h : read (a + 0) (u + 0) = some (1000 * a / u) := by
    unfold read
    rw [ite_eq_left (by positivity : 0 < u + 0), add_zero a]
    exact congrArg some same
  exact ⟨by simp [read], by simp [read, hu], h, by rw [add_comm 0 a, add_comm 0 u]; exact h⟩

example (n : ℕ) (b L f p K : ℕ → ℝ) (bias : ℝ) (hb : 0 < bias)
    (h : ∀ i ∈ Finset.range n, UrinaryPotassium.NSForgeExport.admissible
      (b i) (L i) (f i) (p i) (K i)) :
    let N := fun i => UrinaryPotassium.NSForgeExport.value (b i) (L i) (f i) (p i) (K i)
    let pos := (∑ i ∈ Finset.range n, N i) + (∑ i ∈ Finset.range n, K i) +
      2 * (∑ i ∈ Finset.range n, p i)
    let neg := (∑ i ∈ Finset.range n, L i) + (∑ i ∈ Finset.range n, b i) +
      3 * ((∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, p i))
    pos = neg ∧ pos + bias = neg + bias ∧ pos < pos + bias := by
  intro N pos neg
  have eq : pos = neg := by
    have step := Finset.sum_congr (s₁ := Finset.range n) rfl
      (fun i hi => (UrinaryPotassium.charge_balance (h i hi)).1)
    simpa only [UrinaryPotassium.NSForgeExport.satisfies, Finset.sum_add_distrib,
      ← Finset.mul_sum] using step
  exact ⟨eq, by rw [eq], lt_add_of_pos_right _ hb⟩

example (a b d : ℝ) (hd : d ≠ 0) :
    let x := a - (a + d)
    let y := (a + d) - a
    let z := b - (b - d)
    let w := (b - d) - b
    x + y = 0 ∧ z + w = 0 ∧ x + z = 0 ∧ y + w = 0 ∧
      0 < max |x| |y| ∧ 0 < max |z| |w| := by
  intro x y z w
  have hp := (RouteResidual.cancellation hd).2.2
  rw [(RouteResidual.worst d (-d)).2.2.1] at hp
  rw [show x = -d by unfold x; ring, show y = d by unfold y; ring,
    show z = d by unfold z; ring, show w = -d by unfold w; ring]
  exact ⟨neg_add_cancel _, add_neg_cancel _, neg_add_cancel _, add_neg_cancel _,
    by rw [max_comm]; exact hp, hp⟩

example {a : ℝ} (h : 0 < a) : ¬ ∃ c : ℝ, c * 0 = 1000 * a := by
  rintro ⟨c, hc⟩
  rw [mul_zero] at hc
  linarith

example :
    let mix := fun a b u v : ℝ => MixedLevel.NSForgeExport.value (1000 * (a+b)) u v
    mix (1/80) (3/40) (1/4) (3/4) = 175/2 ∧
    mix (3/40) (1/80) (3/4) (1/4) = 175/2 ∧ ((50:ℝ) + 100) / 2 < 175/2 := by
  norm_num [MixedLevel.NSForgeExport.value]
```

**適用邊界**　只在已知濾過量非負、未超出供體且回收率介於 0 與 1 的單純回收通道使用 [RenalBalance.step](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L311)。含分泌或被動交換時另核供體與有號轉移，不能沿用該排出上界。上述加總只限同窗、同物種與相符單位。未測離子、酸鹼貢獻、檢體 pH、收集完整性及數值精度未由此證明。


## 第八十八批預作清單

同一支管的壓降與 Reynolds 數能否互相決定？在一個已知氣體體積基準和固定幾何下，分開核對方向壓降與氣體物性。全部為合成例。

- NSForge 預檢 `7349c018c6986ce017b9eb53ef74a3e55ff604c24d9e30038bb9e3dd56becbc9`。矩形 4×12 mm，通流面積 A=48 mm²，水力直徑 D=6 mm。取同基準有號體積流量 q=Q=1/2 L/s，方向 Rohrer 係數 K₁=2 cmH₂O·s/L、K₂=4 cmH₂O·s²/L²，Δp=K₁q+K₂|q|q=2 cmH₂O。密度 ρ∈[4/5,8/5] kg/m³，動力黏度 u=20 μPa·s。以指定單位的數值算 v=1000Q/A m/s，Re=10⁶ρ|Q|D/(Au)=3125ρ。Re>3750 未決。ρ=6/5、7/5、9/5 分別臨界、成立、矛盾。3750 只取合成參照，不能標記真實流態。
- 預檢 `4df1bae7f34992184def4488498ee0df49ce13034b68f0b1e66bdf5563a1a0a7`。u∈[15,25]，正分母下 Re>3750 化成 50ρ−3u>0。固定 ρ=6/5，比較 u=19、20、21。兩物性等比改變時 Re 不變。相同物性下流量反向、方向係數改變可以使 Re 相同但壓降幅值不同，零流時無法用壓差除流量。
- 查重 WetResistance.passive，只在同一點取非負有效阻力 K₁+K₂|q|。SourceCapacity.unique_solution 可用於 K₁>0、K₂≥0 的單方向壓降反解，不外推到全零係數。WetVolume.roundtrip 限乾氣量與已知溫壓及水汽的換算；若體積條件不同，核對換算的正值與符號，不能直接把設定流量當局部實際流量。先重用原壓降，禁止重複施加阻力。

### 第八十八批處置與重播

[固定黏度](https://github.com/u9401066/nsforge-mcp/blob/38d76591b94017e586a8f2abf41c006233387b90/examples/infer/airway-reynolds.json)與[兩物性未知](https://github.com/u9401066/nsforge-mcp/blob/38d76591b94017e586a8f2abf41c006233387b90/examples/infer/airway-viscosity.json)以同版 `nsforge infer` 均得 `underdetermined`。在預作矩形管的固定點，壓降皆為 2 cmH₂O。第一組令 u=20，ρ 取 3751/3125 或 6/5，Re 分別為 3751 或 3750。第二組令 u=15，ρ 取 91/100 或 9/10，一樣分居嚴格比較的兩側。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/38d76591b94017e586a8f2abf41c006233387b90/tests/test_airway_reynolds.py)另由 SI 單位檢查截面與換算。

- **局部流速與物性**　Q 是物性所對應截面的有號 L/s。A 以 mm²、D 以 mm、ρ 以 kg/m³、動力黏度 u 以 μPa·s 表示，四者皆正。前兩例核對 v=1000Q/A，Re=ρ|v|(D/1000)/(u/10⁶)。氣流反向或 ρ 和 u 同乘正數時 Re 不變，僅零流時為零。A=48、D=6、Q=1/2 時，(Re−3750)u=1250(50ρ−3u)。只有在 u>0 時可直接沿用不等號；u=0 不可代入。
- **管段壓降**　q 是校準體積基準下的流量。第三例在固定工作點以 dry=r+k|q|、flow=q、gain=wet=0 套 [WetResistance.passive](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1572-L1596)，r、k 為該方向的非負 Rohrer 係數。Δp·q≥0，q=0 時 Δp=0，不能由 Δp/q 反推阻力。只有同一組係數的反向壓降必等幅反號。
- **單方向反解**　第四例取 H=|Δp|、r>0，依 [SourceCapacity.unique_solution 與 endpoints](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L4558-L4644) 還原 |q|=2H/(r+√(r²+4kH))。k=0 時為 H/r。第五例改取 r=0、k>0，用 Mathlib 的 `sq_eq_sq₀` 在非負幅值上核唯一性。兩係數全零時，流量幅值 1 和 2 的壓降同為零。不能將含其他壓降的總壓頭直接代入。
- **體積基準與方向**　第六例假設同一時段、同量乾氣，標準乾流量大小為 |q|c，c>0。以 [WetVolume.roundtrip](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L822-L855) 代入 273.15 K、760 mmHg，絕對溫度 T>0、總壓 P 與水汽分壓 e 滿足 P>e≥0。還原方向後 Q(P−e)273.15/(760T)=qc，同向且零流保持。未提供條件時，不由設定流量推測 Q。
- **兩個反例**　第七例取 Q=q，正向與反向的 (r,k) 分別為 (2,4) 和 (4,8)。在 q=±1/2 時 Re 同為 3750，壓降卻為 2 與 −4。若兩支管各有上述流量，合流為零也不能推出任一支管的 Re 為零。

以下七例存成 `/tmp/airway.lean`。於上述固定版 Bridge 執行 `{ sed -n '1p;822,855p;876p;1572,1596p;4558,4595p;4621,4644p' lean/FluidKinetics.lean; cat /tmp/airway.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對上述宣告與匿名例，保留既有匯出條件未引用 x1 的提示。

```lean

example (Q : ℝ) {A D ρ u t : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hr : 0 < ρ) (hu : 0 < u) (ht : 0 < t) :
    let v := 1000 * Q / A
    let re := fun q r m : ℝ => 10^6 * r * |q| * D / (A * m)
    re Q ρ u = ρ * |v| * (D / 1000) / (u / 10^6) ∧
    re (-Q) ρ u = re Q ρ u ∧ re Q (t*ρ) (t*u) = re Q ρ u ∧
    0 ≤ re Q ρ u ∧ (re Q ρ u = 0 ↔ Q = 0) := by
  intro v re
  refine ⟨?_, by simp [re], ?_, by unfold re; positivity, ?_⟩
  · unfold re v
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    field_simp
  · unfold re
    field_simp
  · simp [re, ha.ne', hd.ne', hr.ne', hu.ne']

example (ρ : ℝ) {u : ℝ} (hu : 0 < u) :
    let re := 10^6 * ρ * |(1:ℝ)/2| * 6 / (48*u)
    (re - 3750) * u = 1250 * (50*ρ - 3*u) ∧
    (3750 < re ↔ 0 < 50*ρ - 3*u) ∧ (u = 20 → re = 3125*ρ) := by
  intro re
  have eq : (re - 3750) * u = 1250 * (50*ρ - 3*u) := by
    unfold re
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    field_simp
    ring
  refine ⟨eq, ?_, by intro h; rw [h] at eq; linarith only [eq]⟩
  rw [← sub_pos, ← mul_pos_iff_of_pos_right hu, eq,
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 1250)]

example (q : ℝ) {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) :
    let dp := fun x : ℝ => x * (r + k * |x|)
    0 ≤ dp q * q ∧ dp (-q) = -dp q ∧ dp 0 = 0 ∧
    (q ≠ 0 → dp q / q = r + k * |q|) := by
  intro dp
  have h : WetResistance.NSForgeExport.admissible (r+k*|q|) q 0 0 :=
    ⟨by positivity, le_rfl, le_rfl, zero_le_one⟩
  refine ⟨?_, by simp [dp], by simp [dp], fun hq => mul_div_cancel_left₀ _ hq⟩
  simpa only [WetResistance.NSForgeExport.value, zero_mul, zero_add, mul_one,
    mul_comm (r+k*|q|) q] using (WetResistance.passive h).2.1

example (q : ℝ) {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    let H := |q * (r + k * |q|)|
    let mag := SourceCapacity.NSForgeExport.value r H (SourceCapacity.radical r k H)
    |q| = mag ∧ (H = 0 ↔ q = 0) ∧ (k = 0 → mag = H / r) := by
  intro H mag
  have hh : 0 ≤ H := abs_nonneg _
  obtain ⟨_, _, _, _, _, unique, _⟩ := SourceCapacity.unique_solution hr hk hh
  obtain ⟨hz, linear⟩ := SourceCapacity.endpoints hr hk hh
  have eq : |q| = mag := by
    apply unique _ (abs_nonneg _)
    unfold H
    rw [abs_mul, abs_of_pos (show 0 < r + k * |q| by positivity)]
    ring
  exact ⟨eq, hz.symm.trans ((congrArg (· = 0) eq.symm).to_iff.trans abs_eq_zero), linear⟩

example {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) :
    (k * x^2 = k * y^2 ↔ x = y) ∧ (0:ℝ) * 1^2 = 0 * 2^2 := by
  exact ⟨(mul_right_inj' hk.ne').trans (sq_eq_sq₀ hx hy), by norm_num⟩

example (q : ℝ) {c P T e : ℝ} (hc : 0 < c) (hp : e < P) (he : 0 ≤ e) (ht : 0 < T) :
    let wet := WetVolume.NSForgeExport.value (|q| * c) P (27315/100) 760 T e
    let Q := if q < 0 then -wet else wet
    Q * (P-e) * (27315/100) / (760*T) = q*c ∧
      (q = 0 → Q = 0) ∧ (q ≠ 0 → 0 < Q*q) := by
  intro wet Q
  have h : WetVolume.NSForgeExport.admissible (|q| * c) P (27315/100) 760 T e :=
    ⟨by positivity, hp, he, ht, by norm_num, by norm_num,
     (mul_pos (by norm_num) (sub_pos.mpr hp)).ne'⟩
  obtain ⟨_, back, pos, zero⟩ := WetVolume.roundtrip h
  refine ⟨?_, ?_, ?_⟩
  · change wet * (P-e) * (27315/100) / (760*T) = |q| * c at back
    unfold Q
    split
    next hn => rw [abs_of_neg hn, neg_mul] at back; rw [neg_mul, neg_mul, neg_div, back, neg_neg]
    next hn => rwa [abs_of_nonneg (le_of_not_gt hn)] at back
  · intro hq
    have hz : wet = 0 := zero (by simp [hq])
    simp [Q, hz]
  · intro hq
    have hw : 0 < wet := pos.mpr (mul_pos (abs_pos.mpr hq) hc)
    unfold Q
    split
    next hn => exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hw) hn
    next hn => exact mul_pos hw (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hq))

example :
    let dp := fun q r k : ℝ => q * (r + k * |q|)
    let re := fun q : ℝ => 10^6 * (6/5) * |q| * 6 / (48*20)
    dp (1/2) 2 4 = 2 ∧ dp (-1/2) 4 8 = -4 ∧
    re (1/2) = 3750 ∧ re (-1/2) = 3750 ∧ re (1/2 + -1/2) = 0 := by
  norm_num
```

**適用邊界**　只核實數代換和指定條件下的可辨識性。壓降只計一次，不能用 Re 再扣一次。3750 是合成比較值。這些例子未辨識流態、轉捩、實際管腔幾何或方向係數，也未驗證動態求根、局部流速量測或臨床適用性。

## 第八十九批預作清單

已知凝血反應前後各自由態與複合物存量，能否還原每條反應的進度？先核對合成反例與守恆，不推定真實製劑或病人參數。只計模型內的當量。

- 以 nmol 計，H、A、P 代表可結合位點、抑制劑和中和劑，HA、HP 為複合物，X、Xa、AX 為未活化、活化及被捕捉的因子當量。先以 a 移交 X 到 Xa，再按 x、y、z、w、n、t 六項非負增量，分別作 H+A→HA 及逆向、H+P→HP 及逆向、A+Xa→AX、HA+Xa→H+AX。核對 H+HA+HP、A+HA+AX、P+HP、X+Xa+AX。逐種核對淨變化，不能以四項總額相符代替。考慮共同消耗同一供體的合計界，區分外來進出與內部轉移。
- NSForge 預檢 `681e339cb24b0409fb7e9a206435f2fa8d6c1cf7ace476adc95d539065bd8619`。y=z=w=0，x=t、x+n=1、n+t=1，詢問 t>1/2 未決。取 1 L、1/4 s，初始 H=A=HA=64、X=12、Xa=63，其餘為零，a=1。合成速率 kₓ=kₜ=θ/1024、kₙ=(1−θ)/1024（nM⁻¹ s⁻¹），其餘為零。單次顯式步進給出 x=t=θ、n=1−θ。比較 θ=0、1/2、1 的相同末態和 θ=2 的矛盾。若允許逆向解離，要改核 x−y，不能僅看 x。
- 查重鎖版 SaturablePass.removal_bounds（僅限有驅動、正分母的有界移交公式）、RenalGlucose.donor_balance（供體總扣量已知）、CarrierShare.withdrawal（均勻混合）、RouteResidual.cancellation。Coagulation 內 ACT 簡化規則不提供這六個反應進度。優先用匿名例重播，列出逐物種端點能辨識的組合及缺失資訊。不推定元素、電荷或熱量守恆，不外推連續解、真實速率或治療效果。

### 第八十九批處置與重播

**逐種端點仍不足以還原各反應。** [固定問題](https://github.com/u9401066/nsforge-mcp/blob/6fd3227427b22d0ce2afac58a08e6deba0a1d66c/examples/infer/inhibition-extents.json)以同版 `nsforge infer` 得 `underdetermined`。在無解離和中和的假設下，(x,n,t)=(3/4,1/4,3/4) 與 (1/2,1/2,1/2) 都符合觀察，只有前者滿足 2t>1。[合成案例](https://github.com/u9401066/nsforge-mcp/blob/6fd3227427b22d0ce2afac58a08e6deba0a1d66c/tests/test_inhibition_extents.py)另列有解離時的測量限制。

- **邊界先結算。** 各量用同基準的 nmol 當量，先逐種計 Δ=末量−初量−外加量+外失量。第一例查 [CarrierShare.withdrawal](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L2065-L2100) 的均勻抽取，母體與抽出部分具有相同正載體分率，體積正且抽出量在零與總體積間。X 是邊界結算後的存量。另以 [SaturablePass.removal_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L1019-L1041) 取可用量 X、無因次驅動 d≥0、負荷 1，得 a=Xd/(1+d)∈[0,X]。若直接指定 a，只需檢查此區間。a 在六項轉移之前自 X 移入 Xa 一次。
- **同供體先合計。** 第二例用 [RenalGlucose.donor_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/FluidKinetics.lean#L571-L597) 的 recovered=0，filtered 取同一步的總扣量。H、A、P、HA、HP、Xa+a 依序須能支應 x+z、x+n、z、y+t、w、n+t。非負反應進度下，先扣再加可保證八種末量非負且四個當量總額逐一相等。這些界限用在每次同時取樣的顯式步，跨多步回收再用時不能沿用初始存量限制總流量。
- **可辨識組合。** 第三例的八維淨變化依序為 H、A、P、HA、HP、X、Xa、AX。兩組進度給出相同 Δ，當且僅當 a=−ΔX、x−y−t=ΔHA、z−w=ΔHP、n+t=ΔAX 這四個組合各自相同。故外部進出已知且另得 x−y 便可用 t=x−y−ΔHA 分解該路徑，若 y 未知，單獨測得 x 一般不足。
- **反例。** 第四例代入預作的體積與時間，θ∈[0,1] 均給同一末態，涵蓋 0、1/2、1。第五例在 ΔHA=0、ΔAX=1 時核對淨結合界，θ=2 會使 n<0。第六例允許解離並固定 x=1，取 y=n=1−θ、t=θ。y=0 或 1 分別令 t=1 或 0，同時維持端點。第七例取 A=1、x=y=n=1，末量為零卻曾要求扣 2。同一例用 [RouteResidual.cancellation](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L164-L218) 核對 Xa 與 AX 的相反誤差。少記一次原生捕捉使兩者各差 +1、−1，X 來源總額仍會相符。

查過臨床索引、上游來源與 Mathlib。鎖版 `Coagulation` 的 ACT 簡式待核，未找到可直接涵蓋此六項反應的端點等價命題。以下七例存成 `/tmp/inhibition.lean`。於上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;390,408p;434p;571,598p;614p;719,737p;761,773p;1019,1042p;1061p;2065,2100p' lean/FluidKinetics.lean; sed -n '164,218p' lean/BloodGas.lean; cat /tmp/inhibition.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對原宣告和七例，保留既有匯出未引用 x1 的提示。

```lean

example {draw fraction stock volume X d : ℝ}
    (hw : CarrierShare.NSForgeExport.admissible draw fraction stock volume)
    (hX : 0 ≤ X) (hd : 0 ≤ d) :
    let lost := CarrierShare.NSForgeExport.value draw fraction stock volume
    let a := X * d / (d + 1)
    0 ≤ stock - lost ∧ a ∈ Set.Icc 0 X ∧ (a = 0 ↔ X = 0 ∨ d = 0) := by
  have h : SaturablePass.NSForgeExport.admissible X d 1 :=
    ⟨hX, one_pos, hd, (by positivity : 0 < d + 1).ne'⟩
  exact ⟨sub_nonneg.mpr (CarrierShare.withdrawal hw).2.2.1.2,
    (SaturablePass.removal_bounds h).2⟩

example (H A P HA HP X Xa AX a x y z w n t : ℝ)
    (ha : a ∈ Set.Icc 0 X) (hAX : 0 ≤ AX)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (c₁ : x + z ≤ H) (c₂ : x + n ≤ A) (c₃ : z ≤ P)
    (c₄ : y + t ≤ HA) (c₅ : w ≤ HP) (c₆ : n + t ≤ Xa + a) :
    let h := H - (x + z) + y + w + t
    let i := A - (x + n) + y
    let p := P - z + w
    let b := HA - (y + t) + x
    let c := HP - w + z
    let u := X - a
    let v := Xa + a - (n + t)
    let r := AX + n + t
    (0 ≤ h ∧ 0 ≤ i ∧ 0 ≤ p ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r) ∧
    h + b + c = H + HA + HP ∧ i + b + r = A + HA + AX ∧
    p + c = P + HP ∧ u + v + r = X + Xa + AX := by
  have keep {s q : ℝ} (hq : 0 ≤ q) (hs : q ≤ s) : 0 ≤ s - q := by
    have hadm : RenalGlucose.NSForgeExport.admissible q 0 := ⟨hq, le_rfl, hq⟩
    simpa only [RenalGlucose.NSForgeExport.value, sub_zero] using
      (RenalGlucose.donor_balance hadm hs).2.2.1
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (keep (add_nonneg hx hz) c₁) hy) hw) ht
  · exact add_nonneg (keep (add_nonneg hx hn) c₂) hy
  · exact add_nonneg (keep hz c₃) hw
  · exact add_nonneg (keep (add_nonneg hy ht) c₄) hx
  · exact add_nonneg (keep hw c₅) hz
  · exact keep ha.1 ha.2
  · exact keep (add_nonneg hn ht) c₆
  · exact add_nonneg (add_nonneg hAX hn) ht
  all_goals ring

example (a x y z w n t a' x' y' z' w' n' t' : ℝ) :
    let net := fun (i j k l m r s : ℝ) =>
      (-j+k-l+m+s, -j+k-r, -l+m, j-k-s, l-m, -i, i-r-s, r+s)
    net a x y z w n t = net a' x' y' z' w' n' t' ↔
      a = a' ∧ x-y-t = x'-y'-t' ∧ z-w = z'-w' ∧ n+t = n'+t' := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h₁, h₂, h₃, _, h₄⟩
    exact ⟨neg_injective h₃, h₁, h₂, h₄⟩
  · rintro ⟨rfl, h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith, h₁, h₂, rfl, by linarith, h₃⟩

example (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) :
    let x := θ / 1024 * (1/4) * 64 * 64
    let n := (1-θ) / 1024 * (1/4) * 64 * (63+1)
    let t := θ / 1024 * (1/4) * 64 * (63+1)
    x = θ ∧ n = 1-θ ∧ t = θ ∧
    0 ≤ x ∧ 0 ≤ n ∧ 0 ≤ t ∧ x ≤ 64 ∧ x+n ≤ 64 ∧ t ≤ 64 ∧ n+t ≤ 63+1 ∧
    (64-x+t, 64-x-n, (0:ℝ), 64+x-t, (0:ℝ), (12-1:ℝ), 63+1-n-t, n+t) =
      (64, 63, 0, 64, 0, 11, 63, 1) := by
  obtain ⟨hl, hu⟩ := hθ
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | trivial | linarith

example (x y n t : ℝ) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (he : x-y = t) (hb : n+t = 1) :
    x-y ∈ Set.Icc 0 1 ∧ x-y ≠ 2 ∧ (2*t > 1 ↔ x-y > 1/2) ∧
      (x = 1 → (y = 0 ↔ t = 1) ∧ (y = 1 ↔ t = 0)) := by
  rw [he]
  exact ⟨⟨ht, by linarith⟩, by linarith, by constructor <;> intro h <;> linarith,
    fun h => ⟨by constructor <;> intro h' <;> linarith,
      by constructor <;> intro h' <;> linarith⟩⟩

example (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) :
    let x := (1 : ℝ)
    let y := 1-θ
    let n := 1-θ
    let t := θ
    0 ≤ y ∧ 0 ≤ n ∧ 0 ≤ t ∧ x+n ≤ 64 ∧ y+t ≤ 64 ∧ n+t ≤ 63+1 ∧
      x-y-t = 0 ∧ n+t = 1 ∧ (64-x+y+t, 64-x+y-n, 64+x-y-t, 63+1-n-t) =
      (64, 63, 64, 63) := by
  obtain ⟨hl, hu⟩ := hθ
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals linarith

example :
    let A := (1 : ℝ)
    let x := (1 : ℝ)
    let y := (1 : ℝ)
    let n := (1 : ℝ)
    0 ≤ A-x+y-n ∧ A < x+n ∧
      |n + -n| = 0 ∧ 0 < RouteResidual.NSForgeExport.value |n + -n| |n - -n| := by
  have h := RouteResidual.cancellation (a := 1) one_ne_zero
  exact ⟨by norm_num, by norm_num, h.1, h.2.2⟩
```

**適用邊界**　上述結果限於合成實數模型和指定分組。X 的當量未計活化碎片，未核元素、電荷或熱量守恆。端點核對不能保證數值積分、實際反應速率、製劑效價或臨床效果。

## 第九十批預作清單

同一心搏的 QT 能否決定 JT 或向前射出的血量？先區分可由時間差推得的間期與獨立的機械觀測。以下均為合成資料，未採用診斷閾值。

- 在同時鐘且順序正確的起點 Q、交界 J、終點 T，間期以 ms 記，QRS=1000(J−Q)，JT=1000(T−J)，QT=1000(T−Q)。NSForge design 預檢 `ae295fdad391d2ccee4f2e49496fdfb793dc78588cb8c5474367974d3aca8451` 的狀態依序為 QRS、JT、實射量（mL）。只知 QT，變動 (−1,1,0) 不可見。QT 同為 340 ms，QRS/JT 可以是 100/240 或 140/200。候選 QRS 寬度和實射量中，僅前者可單獨補足 JT。
- 預檢 `f940b0c158823d293b3a4abbfdf0bf56c49ff970603ecf012ac4619ef7f6a467`。已有 QT、QRS，仍可令實射量獨立改變。補測 JT 不能代替同一搏的實射量。原模型沒有額外電機耦合方程。沒有前向流量的已觀測零值、未完成的機械窗及無資料要分開，兩次 R 峰間的總流量也須與特定搏次的實際輸出區分。
- 查重 `HeatLedger.hidden_exchange` 的和不變性與 Mathlib 的減法消去律。核對共用時鐘平移、偏移不一致、間期相加及錯配反例。若 P 缺失，不設定 PR=0。只在同一來源、時間區段和連續兩次 R 取樣配對，時鐘重啟後相同樣本號不足以配對。體型尺度的平均每搏量公式不證明任何單一心搏有射血。實數等式無法保證事件偵測、配對正確或臨床適用。

### 第九十批處置與重播

**同一搏的 QT 和 QRS 足以決定 JT，三個電氣間期都已知仍不能決定向前射出的血量。** 兩個 [NSForge 合成案例](https://github.com/u9401066/nsforge-mcp/blob/86a24657bbdf70e74d5fdb7f0963f9378c1253f3/tests/test_beat_design.py)採用狀態 (QRS, JT, 實射量)，單位為 (ms, ms, mL)。同版 `nsforge design` 在各自候選集合均回傳 `additional_measurements`，各缺一項。

| 目標 | 已有觀測 | 秩 | 觀測不變的方向之一 | 最少補測與還原 |
|---|---|---:|---|---|
| [JT](https://github.com/u9401066/nsforge-mcp/blob/86a24657bbdf70e74d5fdb7f0963f9378c1253f3/examples/design/beat-jt.json) | QT | 1 | (−1,1,0) | 補 QRS，JT=QT−QRS。只補實射量仍有歧義。 |
| [實射量](https://github.com/u9401066/nsforge-mcp/blob/86a24657bbdf70e74d5fdb7f0963f9378c1253f3/examples/design/beat-forward.json) | QT、QRS | 2 | (0,0,1) | 補同一搏完整射血窗的前向量。補 JT 只會得到相依行。 |

- **時間差與偏移。** 第一、二例以秒記 Q、J、T，使用 Mathlib 的 `sub_add_sub_cancel`、`sub_sub_sub_cancel_right`、`add_sub_add_right_eq_sub`。若三個時間分別偏移 u、v、w 秒，QT 不變只要求 w=u。QRS 與 JT 各自不變才等價於 u=v=w。間期相加成立仍無法排除 J 單獨偏移。
- **位移與錯配。** 第三例重用 [HeatLedger.hidden_exchange](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Thermoregulation.lean#L138-L143) 的實數加法，取 core=QRS、skin=JT、shift=s，單位全為 ms。正間期下，−JT<s<QRS 且 s≠0 即能移動交界並保持總長。第四例將 J 從 1.10 移至 1.14 秒，s=−40。若誤用另一搏的 140 ms 寬度，原搏 JT 會從 240 誤報為 200，即使兩搏 QT 同為 340 ms。
- **缺值與實測零。** 第五例只在有同搏心房起點 P 時取 PR=1000(Q−P)。無 P 保留缺值，有 P 且 P=Q 才得到數學上的零。是否有合法、已傳導的配對仍須另判。第六例中同一組電氣標記配上 1/4 秒完整機械窗，常流 0 與 200 mL/s 得 0 與 50 mL。只示範這個未指定電機耦合式的模型，不能把失聯、未完成或觀測不到的窗算成零。
- **身份與可用性。** 第七例以 (來源、時鐘區段、R 樣本號、下一 R 樣本號) 作鍵。來源應能區分受測者、採集、裝置、通道、部位及時鐘校準。重設時鐘後重複號碼或僅一端相同都不構成同一鍵。第八例將完整、同窗、順序正確與兩 R 峰連續列為 valid 的外部判準，再要求同鍵的有效候選唯一，使用 `ExistsUnique.unique`。連續 R 峰的樣本號不必相差一。重複候選、時間不確定和截斷的標記均不能靠兩個相等的時間值補足。
- **歸屬。** 第九例再用和不變性。若 R 到下一 R 的總量 V 可分成指定搏次與其他來源兩部分，(V,0) 和 (0,V) 總量相同。沒有獨立的歸屬條件，僅有窗總量不能充當該搏實射量。

查過臨床索引、清冊、Mathlib 與上游索引，未見直接提供電機耦合的已核命題。體型尺度的 `strokeVolume_eq` 仍待核，且不涉及單搏時標。以下九例存成 `/tmp/beat.lean`，於上述固定版 Bridge 執行 `{ sed -n '1p;130p;138,143p;152p' lean/Thermoregulation.lean; cat /tmp/beat.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對原宣告與匿名例。

```lean

example (Q J T c : ℝ) (hq : Q < J) (ht : J < T) :
    let ms := fun (a b : ℝ) => 1000 * (b-a)
    0 < ms Q J ∧ 0 < ms J T ∧
    ms Q T = ms Q J + ms J T ∧ ms Q T - ms Q J = ms J T ∧
    (ms (Q+c) (J+c), ms (J+c) (T+c), ms (Q+c) (T+c)) =
      (ms Q J, ms J T, ms Q T) := by
  dsimp only
  refine ⟨mul_pos (by norm_num) (sub_pos.mpr hq), mul_pos (by norm_num) (sub_pos.mpr ht),
    ?_, ?_, ?_⟩
  · rw [add_comm, ← mul_add, sub_add_sub_cancel]
  · rw [← mul_sub, sub_sub_sub_cancel_right]
  · simp only [add_sub_add_right_eq_sub]

example (Q J T u v w : ℝ) :
    let ms := fun (a b : ℝ) => 1000 * (b-a)
    (ms (Q+u) (J+v) - ms Q J = 1000*(v-u)) ∧
    (ms (J+v) (T+w) - ms J T = 1000*(w-v)) ∧
    (ms (Q+u) (T+w) = ms Q T ↔ w = u) ∧
    (ms (Q+u) (J+v) = ms Q J ∧ ms (J+v) (T+w) = ms J T ↔ u = v ∧ v = w) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

example (qrs jt s : ℝ) (hs : s ≠ 0) (lo : -jt < s) (hi : s < qrs) :
    0 < qrs-s ∧ 0 < jt+s ∧ (qrs-s)+(jt+s) = qrs+jt ∧
      qrs-s ≠ qrs ∧ jt+s ≠ jt := by
  obtain ⟨same, diff⟩ := HeatLedger.hidden_exchange qrs jt hs
  exact ⟨sub_pos.mpr hi, by linarith, same, diff, fun h => hs (by linarith)⟩

example :
    let ms := fun (a b : ℝ) => 1000 * (b-a)
    let marks := fun (j : ℝ) => (ms 1 j, ms j 1.34, ms 1 1.34)
    marks 1.10 = (100,240,340) ∧ marks 1.14 = (140,200,340) ∧
      ms 1 1.34 - ms 1 1.14 ≠ ms 1.10 1.34 := by
  norm_num

example (Q : ℝ) (p : Option ℝ) :
    let pr := fun (onset : Option ℝ) => onset.map (fun t => 1000*(Q-t))
    (pr p = none ↔ p = none) ∧ (pr p = some 0 ↔ p = some Q) := by
  cases p <;> simp [sub_eq_zero, eq_comm]

example (dt : ℝ) (hd : 0 < dt) :
    let observed := fun (qrs jt _volume : ℝ) => (qrs + jt, qrs, jt)
    observed 100 240 (0*dt) = observed 100 240 (200*dt) ∧
      0*dt ≠ 200*dt ∧ (dt = 1/4 → 200*dt = 50) ∧
      some (0*dt) ≠ (none : Option ℝ) := by
  exact ⟨rfl, by linarith, by intro h; linarith, by simp⟩

example {S : Type} (s s' : S) (e e' i j i' j' : ℕ) :
    ((s,e,i,j) = (s',e',i',j') ↔ s = s' ∧ e = e' ∧ i = i' ∧ j = j') ∧
      (s,e,i,j) ≠ (s,e+1,i,j) ∧ (s,e,i,j) ≠ (s,e,i,j+1) := by
  simp

example {B K : Type} (key : B → K) (valid : B → Prop) (k : K)
    (unique : ∃! b, valid b ∧ key b = k)
    (b c : B) (hb : valid b ∧ key b = k) (hc : valid c ∧ key c = k) :
    b = c := by
  exact unique.unique hb hc

example (V : ℝ) (hV : 0 < V) :
    (V - V, 0 + V) ≠ (V, 0) ∧ (V - V) + (0 + V) = V + 0 := by
  obtain ⟨same, diff⟩ := HeatLedger.hidden_exchange V 0 hV.ne'
  exact ⟨fun h => diff (congrArg Prod.fst h), same⟩
```

**適用邊界**　局部核對涵蓋實數等式、反例和有條件的身份推論。未證明候選搜尋程序、波形偵測、時間同步、事件的唯一存在、精度誤差或臨床意義。配對前要另查量測品質、來源與機械窗的完整性。

## 第九十一批預作清單

三個血量庫的首末存量與所有外部交換量都已知，能否唯一還原同窗泵出量？先看有向容積收支，尚未給定完整壓流關係。全部數值為合成例。

- 同窗有向積分量以 mL 計。P 由中心庫流至動脈庫，D 由動脈流至靜脈，R 由靜脈回到中心。輸入 I 和流失 L 都在靜脈端。三庫變化為 A=P−D、V=D−R+I−L、C=R−P。NSForge infer 預檢 `3e128ece1419f1cff605115622d08ea988abd7c0db470b352e99ba213507e459` 固定 I=3、L=2、(A,V,C)=(2,−1,0)、20≤D≤26，詢問 P>25 未決。D=23 和 24 都可行。另核等號、域外矛盾與反向傳輸。
- NSForge design 預檢 `e2b47599e471d22e63f7be7d69822ad63a3f988a82a159c64b281bf258a26264`。三個內部量同加 δ 不會改變任何庫的淨量。已知外部輸入及流失時，追加 D 或 R 任一個即可還原 P。追加總變化或邊界淨量無效。不由帳務歧義推論完整初值問題無唯一解。
- 查重 `FlowAllocation.exact_split` 的比例加總及 `RouteResidual.cancellation` 的錯路相消。三點對稱 Laplacian 不足以描述有向泵與外部交換。用 Mathlib 有限和換序核對任意有限庫及有向內邊的總帳。再核對三庫單步、帶權中間階、方向誤接及循環差。每條內邊使用同一受理量一進一出，外部交換只計一次。代數不保證每庫非負、積分收斂或實際病人生理反應。

### 第九十一批處置與重播

**三庫的觀測可固定流量差，仍留下沿閉環共同增減的自由度。** [定界問題](https://github.com/u9401066/nsforge-mcp/blob/8c15a67a84ad55e1fbca102c647e1a62ac02c297/examples/infer/loop.json)以同版 `nsforge infer` 得 `underdetermined`。兩組 (P,D,R)=(25,23,25) 和 (26,24,26) mL 均符合三庫變化，只有後者滿足 P>25。[選測設計](https://github.com/u9401066/nsforge-mcp/blob/8c15a67a84ad55e1fbca102c647e1a62ac02c297/examples/design/loop.json)以 `nsforge design` 得秩 7、未觀測維數 1，按 (P,D,R,I,L,A,V,C) 排序的不可見方向為 (1,1,1,0,0,0,0,0)，最少補一個內部量。兩個問題的限制不同，設計問題允許帶號量，未使用 D 的區間。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/8c15a67a84ad55e1fbca102c647e1a62ac02c297/tests/test_loop_design.py)保留正反向與等號測例。

- **有限有向網路。** 第一例用 Mathlib `Finset.sum_comm` 交換庫和內邊的加總次序。每條邊以同一符號基準在起點扣 debit、終點加 credit。全體末量減首量再減外部淨輸入，恰為各邊 credit−debit 之和。相同受理量一進一出即可抵銷，容許平行邊及負值。總差為零不能倒推每條邊皆正確。
- **單步與中間階。** 第二例用 [FlowAllocation.exact_split](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/CardiacOutput.lean#L145-L159)，總導度為正且分支以精確倒數分配 D，則三庫合計 A+V+C=I−L。物理解釋另要求每支導度非負。第三例將每階的三個淨變化與邊界量同乘該階權重後求和，仍保有這項恆等。用速率時應把步長納入權重後才得到 mL。不同支路採不同中間態或權重時須另證。
- **補測原理。** 第四例在 I、L 固定時證明三庫淨變化相等，當且僅當三條內邊同加某個 δ。第五例給出一般判準。若多量得 M=αP+βD+γR，沿環位移使 M 改變 (α+β+γ)δ。係數和非零時 P=(M+βA−γC)/(α+β+γ)，取 D 或 R 即得 P=A+D 或 P=R−C。係數和為零的線性量仍看不見環流。另量 A+V+C 或 I−L 都不能打破原歧義。
- **界與誤接。** 第六例在指定合成條件下得 22≤P≤28，且 P>25 當且僅當 D>23。D=23 剛好取等，23.5 超過，26.01 不可行。第七例將 D 的記帳方向顛倒，庫變化減原預期的動脈與靜脈殘差為 2D、−2D，中心不變。用 [RouteResidual.cancellation](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/BloodGas.lean#L164-L218) 可見 D 非零時兩者合計雖為零，最大絕對殘差仍為正。第八例以 D=23 得 +46、−46 mL。另取 (−3/2,−4,5) 時 C=13/2，補測 R 不可漏減 C。若初始靜脈庫只有 1/2 mL，下降 1 mL 會使末量為負，故代數可行不能代替供體界。

查過臨床清冊、Mathlib 和上游索引。三點對稱 Laplacian 的列和與無向圖關聯矩陣的度數皆不能直接核對這組有向轉移。以下八例存成 `/tmp/loop.lean`，於上述固定版 Bridge 執行 `{ sed -n '1p;145,159p' lean/CardiacOutput.lean; sed -n '164,218p' lean/BloodGas.lean; cat /tmp/loop.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對原宣告與匿名例。

```lean

example {N E : Type} [Fintype N] [DecidableEq N] [Fintype E]
    (src dst : E → N) (debit credit : E → ℝ) (opening boundary closing : N → ℝ)
    (post : ∀ i, closing i = opening i + boundary i +
      (∑ e, if dst e = i then credit e else 0) -
      (∑ e, if src e = i then debit e else 0)) :
    (∑ i, closing i) - (∑ i, opening i) - (∑ i, boundary i) =
      ∑ e, (credit e - debit e) ∧
    ((∀ e, credit e = debit e) →
      (∑ i, closing i) = (∑ i, opening i) + ∑ i, boundary i) := by
  have once (atNode : E → N) (q : E → ℝ) :
      (∑ i : N, ∑ e, if atNode e = i then q e else (0 : ℝ)) = ∑ e, q e := by
    rw [Finset.sum_comm]
    simp
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => post i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    once dst credit, once src debit] at total
  constructor
  · rw [Finset.sum_sub_distrib, total]
    ring
  · intro h
    rw [total, funext h, add_sub_cancel_right]

example {n : ℕ} (g : Fin n → ℝ) (P D R I L : ℝ) (hg : 0 < ∑ i, g i) :
    let branches := ∑ i, (g i * (∑ j, g j)⁻¹) * D
    (P - branches) + (D - R + I - L) + (R - P) = I - L := by
  dsimp only
  rw [FlowAllocation.exact_split g D hg]
  ring

example {S : Type} [Fintype S] (w P D R I L : S → ℝ) :
    let weighted := fun (f : S → ℝ) => ∑ s, w s * f s
    weighted (fun s => P s - D s) +
      weighted (fun s => D s - R s + I s - L s) +
      weighted (fun s => R s - P s) = weighted (fun s => I s - L s) := by
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

example (P D R I L P' D' R' : ℝ) :
    let net := fun (p d r : ℝ) => (p-d, d-r+I-L, r-p)
    net P D R = net P' D' R' ↔
      ∃ δ : ℝ, P' = P + δ ∧ D' = D + δ ∧ R' = R + δ := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨ha, _, hc⟩
    exact ⟨P'-P, by ring, by linarith, by linarith⟩
  · rintro ⟨δ, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

example (P D R α β γ : ℝ) :
    let A := P-D
    let C := R-P
    let meter := fun (p d r : ℝ) => α*p + β*d + γ*r
    P = A+D ∧ P = R-C ∧
    (α+β+γ ≠ 0 → P = (meter P D R + β*A - γ*C)/(α+β+γ)) ∧
    (∀ δ : ℝ, meter (P+δ) (D+δ) (R+δ) = meter P D R ↔ α+β+γ = 0 ∨ δ = 0) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, ?_⟩
  · intro hn
    rw [eq_div_iff hn]
    ring
  · intro δ
    rw [← sub_eq_zero, ← mul_eq_zero]
    ring_nf

example (P D R : ℝ) :
    (P-D = 2 ∧ D-R+3-2 = -1 ∧ R-P = 0 ∧ D ∈ Set.Icc 20 26) ↔
    (P = D+2 ∧ R = P ∧ 22 ≤ P ∧ P ≤ 28 ∧
      (25 < P ↔ 23 < D) ∧ (25 = P ↔ 23 = D)) := by
  constructor
  · rintro ⟨ha, _, hc, hl, hu⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩
  · rintro ⟨ha, hc, hl, hu, _⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

example (P D R I L : ℝ) (h : D ≠ 0) :
    let a := (P - (-D)) - (P - D)
    let v := (-D - R + I - L) - (D - R + I - L)
    a = 2*D ∧ v = -(2*D) ∧ |a+v| = 0 ∧
      0 < RouteResidual.NSForgeExport.value |a+v| |a-v| := by
  intro a v
  have ha : a = 2*D := by unfold a; ring
  have hv : v = -(2*D) := by unfold v; ring
  have hc := RouteResidual.cancellation (mul_ne_zero two_ne_zero h)
  rw [ha, hv]
  exact ⟨rfl, rfl, hc.1, hc.2.2⟩

example :
    let net := fun (p d r : ℝ) => (p-d, d-r+3-2, r-p)
    net 25 23 25 = (2,-1,0) ∧ net 26 24 26 = (2,-1,0) ∧
    net 25 (-23) 25 = (48,-47,0) ∧
    net (-3/2) (-4) 5 = (5/2,-8,13/2) ∧
    (26.01 : ℝ) ∉ Set.Icc 20 26 ∧ (1/2 : ℝ) + (-1) < 0 := by
  norm_num
```

**適用邊界**　有限和與代入均採精確實數。各庫須採同窗、同單位、同一轉移定義，邊界流量只算一次。未證明壓流定律、初值問題的解或其唯一性、離散法收斂、浮點精度、個體循環或臨床適用性。

## 第九十二批預作清單

有限容積庫由被動阻力連接。只觀察壓差的衰減曲線，能否知道阻力和瞬時流量？先從兩庫封閉的縮約極限入手，再查一般被動網路。沒有引用臨床測量。

- 線性工作段採用庫壓 pᵢ=pₑᵢ+(Vᵢ−V₀ᵢ)/Cᵢ，容積 mL、順應性 mL/mmHg、壓力 mmHg。兩庫均在非應力容積以上，外壓固定且無額外源匯。R>0 用 mmHg·min/L，壓差 d=p₁−p₂，有號流量 d/R 用 L/min。Ceq=C₁C₂/(C₁+C₂)。對秒求導 d′=−1000d/(60 R Ceq)。時間常數 τ=60 R Ceq/1000 秒。
- NSForge design 正單項式預檢 `51a5713b333af89ff858e86ea79c08564c2ec87be9ddff00377c2fc995010df3`。觀測 `decayTime` 使用換算後的 1000τ/60，另給定同一時點的正壓差。R 倍增，Ceq 和流量減半仍有相同觀測。已知的候選中，額外獨立取得 Ceq 或流量任一即可求 R，再給衰減率無效。若知道初始容積、外壓與非應力容積也會增加資訊。零流與逆向案例須脫離正域另驗。
- 取外壓相等、V₀=0，一組 C₁=C₂=10、V=(110,90)、R=1，另一組 C₁=C₂=5、V=(55,45)、R=2。初壓差同為 2 mmHg，τ 均為 0.3 秒。兩條 R=2 的並聯支路等效一條 R=1。兩庫外壓同幅平移不影響被動流量。單側外壓增加可使流向改變。
- 查重鎖版 `CRB.windkessel_scaling`、`EffectLag.rk4_gap`、第九十一批有限邊換序及 Mathlib 平方非負。映射 RK4 至 d、零目標、z=h/τ，核對 h=0.05 的一步倍率與過大步長反例。另核每條被動邊壓差乘流量非負，總耗散只適用於相符壓力和被動邊，不涵蓋主動泵、切換、外功與任意非線性網路的穩定性。

### 第九十二批處置與重播

**相同的壓差衰減可以對應兩倍的瞬時流量。** [選測設計](https://github.com/u9401066/nsforge-mcp/blob/9c1ee6f7f7a88c86d56dfc2452a3fb70bdd62dfa/examples/design/relaxation.json)以該版 `nsforge design` 得 `additional_measurements`，秩 3、未觀測維數 1。對 (R,Ceq,d,流量) 的 log₂ 比值為 (1,−1,0,−1)。[合成對照](https://github.com/u9401066/nsforge-mcp/blob/9c1ee6f7f7a88c86d56dfc2452a3fb70bdd62dfa/tests/test_relaxation_design.py)另列正域外的零流與逆向情形。

- **兩庫與連續解。** 第一例假設兩庫容積導數分別為 −q 和 q，q=1000(d/R)/60 用 mL/s，C、D 為兩庫正順應性。固定外壓與非應力容積下，Mathlib 的微分規則給出 d′=−d/τ，τ=60 R Ceq/1000>0 秒，Ceq=CD/(C+D)。第二例將 d(0)−d(t) 代入已收錄的 [infusion_unique](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/DosingKinetics.lean#L65-L89)，取 R₀=d(0)/τ、V=1、k=1/τ，得到 d(t)=d(0)exp(−t/τ)。此處只用線性方程的數學內容。該定理要求方程在每個實數時刻成立，僅有一段量測或有限工作段時不能直接引用這個唯一性結論。
- **縮放與補測。** 第三例在 [CRB.windkessel_scaling](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/Windkessel.lean#L6-L13) 取 C=60 Ceq/1000、Q=Pv=0、P=d。令 Ceq 乘 k>0、R 除以 k，保留壓差導數和時間常數，流量乘 k。取 k=1/2 即得設計中的方向。第四例在嚴格正域核對 R=`decayTime`/Ceq 或 R=d/流量。獨立量得 Ceq 或同時點同支路的正流量即可消除此歧義。`decayTime`=1000τ/60，`decayRate`=60/(1000τ) 僅為其倒數。物理衰減率以每秒表示為 1/τ。既知初始絕對容積與外壓等額外資料須另列觀測。
- **方向與離散步。** 第五例核對共同平移、並聯與清單的兩組數值。兩組初流量為 2 和 1 L/min。第一組第二庫外壓若增加 2 或 4 mmHg，流量變為 0 或 −2 L/min。第六例給出每階同一帶號移量 δ mL 進出兩庫後的壓差 d−δ/Ceq。因此按相同階壓力計算兩側搬運時，可用 [EffectLag.rk4_gap](https://github.com/u9401066/nsforge-lean4-bridge/blob/ed527d62aba8bad89991702469065302a40590e3/lean/EffectSiteBoundedness.lean#L170-L183) 的零目標步，令 z=h/τ。第七例核對 τ=0.3 秒時，h=0.05 秒的倍率為 26329/31104，零保持零、反向取負。h=0.9 秒則倍率為 11/8，正阻力仍可能伴隨數值放大。
- **網路耗散。** 第八例沿用[上批有限和換序](#第九十一批處置與重播)，在同一時刻用各庫壓力加權。任意有向邊可有正、零或負流量。若 q 表示 L/min、net 表示各庫淨流入 L/min，每條邊有壓差乘流量等於 Rq²≥0，故 ∑pᵢ netᵢ=−∑Rq²≤0，單位 mmHg·L/min。改用 mL/s 時兩側同乘 1000/60。這一步不要求單純圖或無平行邊。

已查臨床清冊、外部來源索引與 Mathlib。`WetResistance.passive` 處理單邊阻力，未含多庫功率換序。以下八例存成 `/tmp/relaxation.lean`，於上述固定版 Bridge 執行 `{ sed -n '1,16p;32,40p;49,89p;102,103p' lean/DosingKinetics.lean; sed -n '3,15p' lean/Windkessel.lean; sed -n '170,183p;192p' lean/EffectSiteBoundedness.lean; cat /tmp/relaxation.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對上述宣告與匿名例。

```lean

example (v w : ℝ → ℝ) (a b x y t R C D : ℝ) (hr : 0 < R) (hc : 0 < C) (hd : 0 < D) :
    let gap := fun s => (a + (v s - x) / C) - (b + (w s - y) / D)
    let q := 1000 * (gap t / R) / 60
    let τ := 60 * R * (C * D / (C + D)) / 1000
    HasDerivAt v (-q) t → HasDerivAt w q t →
      0 < τ ∧ HasDerivAt gap (-gap t / τ) t := by
  intro gap q τ hv hw
  have hs := add_pos hc hd
  refine ⟨by unfold τ; positivity, ?_⟩
  have h := (((hv.sub_const x).div_const C).const_add a).sub
    (((hw.sub_const y).div_const D).const_add b)
  have he : -gap t / τ = -q / C - q / D := by
    unfold q τ
    field_simp
    ring
  rw [he]
  exact h

open ClinicalReuse.RepeatedDosing in
example (d : ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (h : ∀ t, HasDerivAt d (-d t / τ) t) (s : ℝ) :
    d s = d 0 * Real.exp (-(s / τ)) := by
  have hd (t : ℝ) : HasDerivAt (fun u => d 0 - d u)
      ((d 0 / τ) / 1 - (1 / τ) * (d 0 - d t)) t := by
    convert (h t).const_sub (d 0) using 1
    ring
  have hi := infusion_unique (R₀ := d 0 / τ) (V := 1) (k := 1 / τ)
    (by positivity) one_ne_zero hd (sub_self _) s
  have he : (d 0 / τ) / (1 / τ * 1) = d 0 := by field_simp
  simp only [infusionConc, he, show 1 / τ * s = s / τ by ring] at hi
  linarith

example (R c d k slope : ℝ) (hr : 0 < R) (hk : 0 < k)
    (h : (60 * c / 1000) * slope = -d / R) :
    (60 * (k*c) / 1000) * slope = -d / (R/k) ∧
      (R/k) * (k*c) = R*c ∧ d / (R/k) = k * (d/R) := by
  have hs := CRB.windkessel_scaling (P := d) (Pv := 0) (Q := 0)
    (C := 60*c/1000) (dP := slope) hr hk (by simpa [neg_div] using h)
  simp only [mul_zero, sub_zero, zero_sub] at hs
  refine ⟨?_, by field_simp, by field_simp⟩
  rw [neg_div]
  linear_combination hs

example (R c d : ℝ) (hr : 0 < R) (hc : 0 < c) (hd : 0 < d) :
    let τ := 60 * R * c / 1000
    1000 * τ / 60 = R * c ∧ 1000 * τ / 60 / c = R ∧
      d / (d/R) = R ∧ (R*c)⁻¹ = 60 / (1000 * τ) := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp

example (p q a : ℝ) :
    (p+a - (q+a)) = p-q ∧ (p-q)/2 + (p-q)/2 = (p-q)/1 ∧
      ((110:ℝ)/10 - (2+90/10))/1 = 0 ∧ ((110:ℝ)/10 - (4+90/10))/1 = -2 ∧
      ((110:ℝ)/10 - 90/10)/1 = 2 ∧ ((55:ℝ)/5 - 45/5)/2 = 1 ∧
      60 * (1:ℝ) * (10*10/(10+10))/1000 = 3/10 ∧
      60 * (2:ℝ) * (5*5/(5+5))/1000 = 3/10 := by
  norm_num

example (p q V W a b C D δ : ℝ) (hc : 0 < C) (hd : 0 < D) :
    (p + (V-δ-a)/C) - (q + (W+δ-b)/D) =
      ((p + (V-a)/C) - (q + (W-b)/D)) - δ/(C*D/(C+D)) := by
  have hs := add_pos hc hd
  field_simp
  ring

example (d : ℝ) :
    EffectLag.step d 0 ((1/20)/(3/10)) = d * (26329/31104) ∧
    EffectLag.step d 0 ((9/10)/(3/10)) = d * (11/8) ∧
    EffectLag.step (-d) 0 ((1/20)/(3/10)) = -EffectLag.step d 0 ((1/20)/(3/10)) ∧
    EffectLag.step 0 0 ((1/20)/(3/10)) = 0 := by
  have h (x z : ℝ) := EffectLag.rk4_gap x 0 z
  simp only [sub_zero] at h
  simp only [h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

example {N E : Type} [Fintype N] [DecidableEq N] [Fintype E]
    (src dst : E → N) (p : N → ℝ) (R q : E → ℝ) (hR : ∀ e, 0 < R e)
    (hq : ∀ e, q e = (p (src e) - p (dst e)) / R e) :
    let net := fun i => (∑ e, if dst e = i then q e else 0) -
      (∑ e, if src e = i then q e else 0)
    (∀ e, 0 ≤ (p (src e) - p (dst e)) * q e) ∧
      (∑ i, p i * net i) = -(∑ e, R e * (q e)^2) ∧ (∑ i, p i * net i) ≤ 0 := by
  intro net
  have edge (e : E) : (p (src e) - p (dst e)) * q e = R e * (q e)^2 := by
    rw [(eq_div_iff (hR e).ne').mp (hq e) |>.symm]
    ring
  have pos (e : E) := mul_nonneg (hR e).le (sq_nonneg (q e))
  have once (f : E → N) :
      (∑ i, p i * ∑ e, if f e = i then q e else 0) = ∑ e, p (f e) * q e := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  have h : (∑ i, p i * net i) = -(∑ e, R e * (q e)^2) := by
    simp only [net, mul_sub, Finset.sum_sub_distrib, once]
    simp_rw [← edge, sub_mul]
    rw [Finset.sum_sub_distrib, neg_sub]
  refine ⟨fun e => (edge e).symm ▸ pos e, h, ?_⟩
  rw [h]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun e _ => pos e)
```

**適用邊界**　兩庫的微分和移量公式採線性工作段，各階均須另查庫存及工作段限制。耗散恆等式只計同組壓力驅動的被動邊，未計主動泵、切換或外功。以上不保證非線性網路穩定、任意步長可用、浮點精度或個別臨床參數可識別。

## 第九十三批預作清單

固定負電荷會令兩側的可透離子總濃度不同。檢查兩個等體積、固定水量、理想稀溶液庫，每庫體積 v L。只准單價陽、陰離子透過，內側另有不可透的負電荷，無其他帶電成分。固定電荷量以負電荷當量的**正大小** Xv 表示，X≥0。總可透陰離子量為 Tv、陽離子量為 (T+X)v，T>0。濃度用 mmol/L，電荷以單價當量計。

- 外側兩離子各 y，內側陰離子 T−y、陽離子 T−y+X。將電中性和兩個總量代入理想 Gibbs–Donnan 濃度積條件，得 (T−y)(T−y+X)=y²。NSForge graph 單列預檢通過，決策摘要 `b146329ad406b64f00ee388fc19b2303b6de190e7175f00c2e0148df7caf3c41`。後續核唯一解、正性、雙側電中性、兩庫總量，以及可透粒子濃度內減外 X²/(2T+X)。固定電荷當量不能直接換算不可透粒子數。
- 合成例 T=120、X=60，預期內側陽、陰離子各 108、48，外側各 72，兩側乘積均為 5184。無固定電荷時兩側濃度相等。另以獨立求根核對。排除無鹽、體積自由變動、多價鹽、活度修正及主動幫浦。未推斷血漿膠體壓或淨水流。
- 於 `5d511e466dc00e3853ed5d95a0cdbf69bafd7b5f` 查本庫 Lean、來源索引及 Mathlib，另用 NSForge proof-search 比對展開前的濃度積，未定位直接同型命題，仍可能有不同寫法。現有 `TissueWater.full_equilibrium` 調水量以平衡濃度，不能移用作固定水量的離子平衡證明。優先採用 Mathlib 的正分母消去及有序域法則，以局部例核對，避免重建通用求解器。

### 第九十三批處置與重播

**在等體積、固定水量且理想單價鹽的模型裡，固定負電荷使內側多出的可透粒子濃度恰為 X²/(2T+X)。** 取 T>0、X≥0，每庫 v>0 L。X 是負電荷當量的正大小或零。T 和 X 均按單庫體積換算，單位 mmol/L。若另量得可透陰、陽離子總量 M 和 P，輸入前須核對 P−M=vX，兩側體積也須相等。

[完整推導圖](https://github.com/u9401066/nsforge-mcp/blob/d5519103fa2c1fe936be91f536aacf38c6c94005/examples/graph/donnan.jsonl)依[同版說明](https://github.com/u9401066/nsforge-mcp/blob/d5519103fa2c1fe936be91f536aacf38c6c94005/docs/formula-graph.md)重播，四列均 accepted，決策摘要 `4ef1a9d39df154793842f6c6ed7073e3b13ca36162022efc6ed6777773185c11`。這涵蓋後三列，與預作時的單列摘要區分。[合成測例](https://github.com/u9401066/nsforge-mcp/blob/d5519103fa2c1fe936be91f536aacf38c6c94005/tests/test_donnan.py)另以有理數重播、夾根並檢查不可行輸入。各列的 `formal.status` 仍為 `unchecked`。以下核對四式組合後的實數命題。

- **來源與唯一性。** 外側兩種離子各為 y，內側陰、陽離子為 a、c。第一例由 a+y=T、c−a=X、ac=y² 推回四條原式及總量差。第二例證四式同時成立當且僅當 (y,a,c,e) 依序取圖中四個值。先消去兩側 y²，之後用 X+2T、X+T 及 a+c+2y 皆正逐一確定解。e 指可透粒子濃度內減外。
- **同離子與反離子。** 第三例以 [UnboundFraction.as_level](https://github.com/u9401066/nsforge-lean4-bridge/blob/5d511e466dc00e3853ed5d95a0cdbf69bafd7b5f/lean/FluidKinetics.lean#L789-L806) 及其所用的 `MixedLevel.balance` 核對 a=y·T/(X+T)。只取 free=X、kd=T 的比值界。0<a≤y<T，y≤c。X>0 時 a<y<c，X=0 時皆為 T/2。第四例核對 a=T²/(2T+X)、c=(T+X)²/(2T+X)、兩種離子總量、電中性及濃度積。
- **可測限制。** 第五例在兩項濃度和已知時證 e=X²/(2T+X)≥0，且 e=0 當且僅當 X=0。此分式等於 a+c−2y 又等價於 ac=y²，因此不能略過平衡假設直接套用。第六例以正 v 消去總量式中的體積因子。第七例核對 T=120、X=60 得 (y,a,c,e)=(72,48,108,12)。T=X=0 時原乘積式對任意實數 y 成立，已失去單靠該式的唯一性。T=1 時誤填 X=−1 或 −2 會令不同分母為零。無鹽和負 X 均應在運算前排除。

查重涵蓋臨床索引、Lean 清冊、上游候選與 Mathlib。NSForge 以未展開的濃度積檢索 2,230 筆本庫宣告無命中，不能排除其他表述。`TissueWater.full_equilibrium` 以水量改變平衡濃度，`AnionExchange.unique_solution` 處理帶水合參數的交換量，均未直接涵蓋本題。以下七例存成 `/tmp/donnan.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;719,736p;773p;777,806p;818p' lean/FluidKinetics.lean; cat /tmp/donnan.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對。

```lean

example (v T X y a c : ℝ) (ha : a+y = T) (hc : c-a = X) (hp : a*c = y^2) :
    (T-y)*(T-y+X) = y*y ∧ (T+X)*a = T*y ∧ c-a = X ∧
      (c+a+2*y)*(a+c-2*y) = X*X ∧ (v*c+v*y) - (v*a+v*y) = v*X := by
  rw [← ha, ← hc]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> linarith only [hp]

example (T X y a c e : ℝ) (ht : 0 < T) (hx : 0 ≤ X) :
    let Y := T*(X+T)/(X+2*T)
    let A := Y*T/(X+T)
    let C := A+X
    let E := X^2/(A+C+2*Y)
    ((T-y)*(T-y+X) = y*y ∧ (T+X)*a = T*y ∧ c-a = X ∧ (c+a+2*y)*e = X*X) ↔
      y = Y ∧ a = A ∧ c = C ∧ e = E := by
  intro Y A C E
  have hs : 0 < X+T := by positivity
  have hd : 0 < X+2*T := by positivity
  have hy : 0 < Y := by unfold Y; positivity
  have ha : 0 < A := by unfold A; positivity
  have he : 0 < A+C+2*Y := by unfold C; positivity
  have h₁ : (T-y)*(T-y+X) = y*y ↔ y = Y := by
    unfold Y
    rw [eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]
  have h₂ : (T+X)*a = T*Y ↔ a = A := by
    unfold A
    rw [eq_div_iff hs.ne']
    constructor <;> intro h <;> linarith only [h]
  have h₃ : c-A = X ↔ c = C := by unfold C; constructor <;> intro h <;> linarith
  rw [h₁]
  apply and_congr_right
  intro ey
  rw [ey, h₂]
  apply and_congr_right
  intro ea
  rw [ea, h₃]
  apply and_congr_right
  intro ec
  unfold E
  rw [ec, eq_div_iff he.ne']
  constructor <;> intro h <;> linarith only [h]

example (T X : ℝ) (ht : 0 < T) (hx : 0 ≤ X) :
    let y := T*(X+T)/(X+2*T)
    let a := y*T/(X+T)
    let c := a+X
    0 < a ∧ a ≤ y ∧ y < T ∧ y ≤ c ∧
      (X = 0 → a = y ∧ y = c ∧ y = T/2) ∧
      (0 < X → a < y ∧ y < c) := by
  intro y a c
  have hd : 0 < X+2*T := by positivity
  have hy : 0 < y := by unfold y; positivity
  have hs : 0 < X+T := by positivity
  obtain ⟨_, _, _, hb, hz⟩ := UnboundFraction.as_level (free := X) (kd := T)
    ⟨ht, hx, hs.ne'⟩
  have ha : a = y * UnboundFraction.NSForgeExport.value X T := by
    unfold a UnboundFraction.NSForgeExport.value
    ring
  have hyt : y < T := (div_lt_iff₀ hd).mpr (by nlinarith [sq_pos_of_pos ht])
  have hcy : c-y = X*(X+T)/(X+2*T) := by
    unfold c a y
    field_simp
    ring
  have hay : y-a = X*T/(X+2*T) := by
    unfold a y
    field_simp
    ring
  refine ⟨ha.symm ▸ mul_pos hy hb.1, ?_, hyt, ?_, ?_, ?_⟩
  · rw [ha]
    exact mul_le_of_le_one_right hy.le hb.2
  · apply sub_nonneg.mp
    rw [hcy]
    positivity
  · intro h
    have eq : a = y := by rw [ha, hz h, mul_one]
    refine ⟨eq, by unfold c; rw [eq, h, add_zero], ?_⟩
    unfold y
    rw [h]
    field_simp
    ring
  · intro h
    constructor
    · apply sub_pos.mp
      rw [hay]
      positivity
    · apply sub_pos.mp
      rw [hcy]
      positivity

example (T X : ℝ) (ht : 0 < T) (hx : 0 ≤ X) :
    let y := T*(X+T)/(X+2*T)
    let a := y*T/(X+T)
    let c := a+X
    a = T^2/(2*T+X) ∧ c = (T+X)^2/(2*T+X) ∧
      a+y = T ∧ c+y = T+X ∧ c-a-X = 0 ∧ y-y = 0 ∧ a*c = y^2 := by
  intro y a c
  have hd : 0 < X+2*T := by positivity
  have hs : 0 < X+T := by positivity
  have hd' : 0 < 2*T+X := by positivity
  unfold c a y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

example (T X y a c : ℝ) (ht : 0 < T) (hx : 0 ≤ X)
    (ha : a+y = T) (hc : c+y = T+X) :
    let e := X^2/(a+c+2*y)
    e = X^2/(2*T+X) ∧ 0 ≤ e ∧ (e = 0 ↔ X = 0) ∧
      (e = a+c-2*y ↔ a*c = y^2) := by
  intro e
  have hd : 0 < 2*T+X := by positivity
  have h : a+c+2*y = 2*T+X := by linarith
  have H : a+c+2*y ≠ 0 := h.symm ▸ hd.ne'
  have hx' : X = c-a := by linarith
  unfold e
  refine ⟨by rw [h], div_nonneg (sq_nonneg _) (h.symm ▸ hd.le), ?_, ?_⟩
  · simp [div_eq_zero_iff, H]
  · rw [div_eq_iff H, hx']
    constructor <;> intro he <;> linarith only [he]

example (v T X a c y : ℝ) (hv : 0 < v) :
    (v*a + v*y = v*T ∧ v*c + v*y = v*(T+X)) ↔
      (a+y = T ∧ c-a = X) := by
  rw [← mul_add, ← mul_add, mul_right_inj' hv.ne', mul_right_inj' hv.ne']
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

example (y : ℝ) :
    ((120:ℝ)*(60+120)/(60+2*120) = 72 ∧ (72:ℝ)*120/(60+120) = 48 ∧
      (48:ℝ)+60 = 108 ∧ (48:ℝ)*108 = 72^2 ∧ (60:ℝ)^2/(48+108+2*72) = 12) ∧
    (0-y)*(0-y+0) = y*y ∧ (1:ℝ)+(-1) = 0 ∧ (-2:ℝ)+2*1 = 0 := by
  norm_num
```

**適用邊界**　濃度積是理想平衡假設。固定電荷當量不決定不可透粒子數。以上未推斷滲透壓、淨水流、達平衡時間或臨床作用，也未涵蓋自由水量、多價鹽、主動輸運、活度修正或浮點溢位。

## 第九十四批預作清單

量得體重及一個消失速率，能否還原基準清除率？以 [Anderson 與 Holford 2008](https://doi.org/10.1146/annurev.pharmtox.48.113006.094708) 摘要明列的 70 kg、清除率次方 0.75 及容積次方 1 作體型單因子假設。所有參數為正。沒有套用於特定人、藥物或成熟度校正。

- 令 s=W/Wref，CL=CLref·s^(3/4)，V=Vref·s，單室 k=CL/V=kref·s^(−1/4)。單位分別為 kg、L/min、L、1/min。正四次根 t 對應 s=t⁴，故 CL/CLref=t³，V/Vref=t⁴，k/kref=1/t。檢查正根唯一、基準還原、兩體型比及根實作等價性。只在單室一階消失模型下將 k 當成可直接觀測的速率，不套用到多室終末斜率。
- NSForge design 正單項式預檢 `54ede065a720d48490fcfa61bd6938f0a62cc8a2a0cd46f85d2773382537bf39`，秩 5，保留一維。以 s 與 k 為觀測，同時將兩個基準與兩個現值加倍並不改變 k。候選中獨立取得現值 CL、現值 V、基準 V 任一有用。再取得時間常數 1/k 無用。若基準參數由外部給定，則不屬於此反求問題。
- 查重固定版 `cc9ce5e861badbe74ec6e0fae39327dad1f16fb9` 的 CovariateModelBuilding.powerModel、powerModel_pos、powerModel_mono、powerModel_at_ref，以及 OrganOnChipPKScaling 同型冪律。優先局部核對前者與 Mathlib 正實數冪，避免重證單調性。單一體型假設不能驗證體重可用區間、兒童成熟度、脂肪比例或任何用藥方案。

### 第九十四批處置與重播

**只量體重和單室消失速率，仍差一個獨立的絕對尺度。** [選測設計](https://github.com/u9401066/nsforge-mcp/blob/e49b5698b28b60f623fc6c350bf84352691e6fc5/examples/design/allometry.json)在同版執行 `nsforge design`，正量模型秩 5，未觀測維數 1。依 (s,CLref,Vref,CL,V,k) 排序的 log₂ 比值為 (0,1,1,1,1,0)。[精確分數對照](https://github.com/u9401066/nsforge-mcp/blob/e49b5698b28b60f623fc6c350bf84352691e6fc5/tests/test_allometry_design.py)另核對體型比、補測與正根限制。

- **定義與基準。** 清單所稱 CovariateModelBuilding 是檔名。[powerModel](https://github.com/u9401066/nsforge-lean4-bridge/blob/cc9ce5e861badbe74ec6e0fae39327dad1f16fb9/lean/CovariateModelBuilding.lean#L44-L45) 是根命名空間的宣告。第一例用定義等價連到 [allometricBridge](https://github.com/u9401066/nsforge-lean4-bridge/blob/cc9ce5e861badbe74ec6e0fae39327dad1f16fb9/lean/OrganOnChipPKScaling.lean#L45-L46) 與作用於比值的 `allometric`。直接引用 `powerModel_pos`、`powerModel_mono` 和 `powerModel_at_ref`。正基準參數和正體重下，正次方隨體重嚴格增加，在參照體重處回到基準值。
- **比值與正根。** [allometric_ratio_cross](https://github.com/u9401066/nsforge-lean4-bridge/blob/cc9ce5e861badbe74ec6e0fae39327dad1f16fb9/lean/AllometricScaling.lean#L70-L73) 展開只是兩項相乘的交換律。第二例用 Mathlib `Real.div_rpow` 取消共同參照和基準，得到兩個體重的預測比 (u/w)^b。第三例取 s=W/Wref>0，核對 t=√(√s) 是唯一正四次根，√s·t=t³=s^(3/4)，1/t=s^(−1/4)。只給 t⁴=s 仍有負根。
- **單室與補測。** 第四例將 [predict_ratio](https://github.com/u9401066/nsforge-lean4-bridge/blob/cc9ce5e861badbe74ec6e0fae39327dad1f16fb9/lean/InterspeciesScaling.lean#L189-L199) 的共同參數取 1，只比較兩個倍率，再乘 CLref/Vref。該恆等式在實數上成立，解讀為單室速率時要求 CLref、Vref>0。第五例核對 k=(CLref/Vref)/t 及各項補測，獨立知道 CL、V 或 Vref 之一時分別用 CL/t³、kV/t³ 或 k·Vref·t 還原 CLref。兩個基準同乘任一正 m 都保留 k 和時間常數 1/k。
- **對照。** 第六例以兩個正四次根 a、b 核對清除率、容積、消失速率比 (b/a)³、(b/a)⁴、a/b。第七例取 t=6/5，基準 (2,8) 與 (4,16) 的 k 同為 5/24 min⁻¹，時間常數同為 24/5 分鐘。這組資料僅供合成反例。

查過臨床索引、完整清冊、外部來源候選及 Mathlib。下列七例存成 `/tmp/allometry.lean`，在上述固定版 Bridge 執行以下片段。僅拼接所需宣告及較窄的 Mathlib 匯入。四份模組的清冊狀態維持 `pending`。本次以 Lean 4.36.0 核對片段，五條具名定理的公理均為 `propext`、`Classical.choice`、`Quot.sound`。`allometric_ratio_cross` 原始宣告有三個未引用正值前提的提示。

```sh
{
 echo 'import Mathlib.Tactic'
 echo 'import Mathlib.Analysis.SpecialFunctions.Pow.Real'
 sed -n '34,36p;44,45p;70,74p;81,89p;142,146p' lean/CovariateModelBuilding.lean
 sed -n '24p;70,73p' lean/AllometricScaling.lean
 sed -n '45,46p' lean/OrganOnChipPKScaling.lean
 sed -n '54,55p;189,199p' lean/InterspeciesScaling.lean
 cat /tmp/allometry.lean
} | lake env lean -DautoImplicit=false --stdin
```

```lean

example (a w u r b : ℝ) (ha : 0 < a) (hw : 0 < w) (hu : 0 < u) (hr : 0 < r)
    (hb : 0 < b) (hlt : w < u) :
    powerModel a w r b = allometricBridge a w r b ∧
    powerModel a w r b = allometric a (w/r) b ∧
    0 < powerModel a w r b ∧ powerModel a w r b < powerModel a u r b ∧
    powerModel a r r b = a :=
  ⟨rfl, rfl, powerModel_pos a w r b ha hw hr,
    powerModel_mono a w u r b ha hw hu hr hb hlt, powerModel_at_ref a r b hr⟩

example (a w u r b : ℝ) (ha : 0 < a) (hw : 0 < w) (hu : 0 < u) (hr : 0 < r) :
    powerModel a u r b / powerModel a w r b = (u/w)^b := by
  unfold powerModel
  rw [mul_div_mul_left _ _ ha.ne',
    ← Real.div_rpow (div_pos hu hr).le (div_pos hw hr).le, div_div_div_cancel_right₀ hr.ne']

example (s : ℝ) (hs : 0 < s) :
    let t := √(√s)
    0 < t ∧ t^4 = s ∧ (∀ z : ℝ, 0 < z → z^4 = s → z = t) ∧
      t = s^(1/4 : ℝ) ∧ √s * t = t^3 ∧ t^3 = s^(3/4 : ℝ) ∧
      s^(-(1/4 : ℝ)) = 1/t := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have h₂ : t^2 = √s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h₄ : t^4 = s := by rw [show t^4 = (t^2)^2 by ring, h₂, Real.sq_sqrt hs.le]
  have hq : t = s^(1/4 : ℝ) := by
    unfold t
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    norm_num
  refine ⟨ht, h₄, ?_, hq, ?_, ?_, ?_⟩
  · intro z hz eq
    exact (pow_left_inj₀ hz.le ht.le (by decide : (4:ℕ) ≠ 0)).mp (eq.trans h₄.symm)
  · rw [← h₂]
    ring
  · rw [hq, ← Real.rpow_mul_natCast hs.le]
    norm_num
  · rw [Real.rpow_neg hs.le, hq, one_div (s^(1/4 : ℝ))]

example (cl v w r : ℝ) (hw : 0 < w) (hr : 0 < r) :
    powerModel cl w r (3/4) / powerModel v w r 1 =
      (cl/v) * (w/r)^(-(1/4 : ℝ)) := by
  have h := predict_ratio 1 w r (3/4) 1 one_pos hw hr
  simp only [predictHuman, one_mul, show (3/4:ℝ)-1 = -(1/4) by norm_num] at h
  unfold powerModel
  rw [← h]
  ring

example (cl v t m : ℝ) (hc : 0 < cl) (hv : 0 < v) (ht : 0 < t) (hk : 0 < m) :
    let C := cl * t^3
    let V := v * t^4
    let rate := C / V
    0 < rate ∧ rate = (cl/v)/t ∧ C/t^3 = cl ∧ rate*V/t^3 = cl ∧
      rate*v*t = cl ∧ (m*cl*t^3)/(m*v*t^4) = rate ∧
      ((m*cl*t^3)/(m*v*t^4))⁻¹ = rate⁻¹ := by
  intro C V rate
  have hp : 0 < rate := by unfold rate C V; positivity
  have same : (m*cl*t^3)/(m*v*t^4) = rate := by
    unfold rate C V
    field_simp
  refine ⟨hp, ?_, ?_, ?_, ?_, same, congrArg Inv.inv same⟩ <;>
    dsimp [rate, C, V] <;> field_simp

example (cl v a b : ℝ) (hc : 0 < cl) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    (cl*b^3)/(cl*a^3) = (b/a)^3 ∧ (v*b^4)/(v*a^4) = (b/a)^4 ∧
    ((cl*b^3)/(v*b^4))/((cl*a^3)/(v*a^4)) = 1/(b/a) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

example :
    (6/5 : ℝ)^4 = 1296/625 ∧
    2*(6/5 : ℝ)^3/(8*(6/5)^4) = 5/24 ∧
    4*(6/5 : ℝ)^3/(16*(6/5)^4) = 5/24 ∧
    (5/24 : ℝ)⁻¹ = 24/5 ∧ (6/5 : ℝ)/(4/5) = 3/2 := by
  norm_num

end

#print axioms powerModel_pos
#print axioms powerModel_mono
#print axioms powerModel_at_ref
#print axioms allometric_ratio_cross
#print axioms predict_ratio
```

**適用邊界**　只核對給定次方、共同基準及精確正實數的推論。跨物種與晶片來源只取代數形式，未驗證外推。多室終末斜率不能直接代入單室 k。未涵蓋次方估計、身體組成、成熟度、數值近似、個體藥動學或劑量。

## 第九十五批預作清單

研究問題為油氣分配係數較大時，達相同動作端點所需的最低肺泡分壓是否通常較低。只檢查可觀測量、條件和數學，無臨床樣本。經驗相關不保證任何兩種氣體有相同的油相指標，亦不構成作用機轉證明。

- 同一明示油種與溫度、同物種和匹配的族群、刺激、動作端點、背景用藥及氣體分壓規約下，取兩筆不同氣體的正數資料。油氣分配係數 λ 無量綱，MAC 以分率 f 記，分率所對應的參照壓 P 以 mmHg 記，p=fP。令 R=λᵦpᵦ/(λₐpₐ)，只把 R=1 當精確反比的對照。固定 λ 時 p 愈低代表效力愈高。不能混入血氣分配、辛醇水分配、清醒或不同刺激端點。
- NSForge design 預檢 `bb0d216be4713a1f65036f552e7417f64d332c1c79d4c645ed634c15bd73d5ed`。已知兩個 λ、f 仍有兩維自由度。只須知道壓力比就能重建 R，若兩筆 P 都已知也可以。同壓須有依據。固定其他數值而將 Pₐ 減半，R 加倍。重算 f 比不能補上分壓。
- 查重 `c19ba9d3625dff39996aa268662416dd90dec0c3` 的 VolatileAnesthetic.lean。PressureIndex.common_units 核對的是相加指標，lower_mac_more_potent 比較同一給定濃度的比值。保留單位消去與正分母的通用規則，不能把血氣分配直接換成油氣分配。檢查 R 的共同換算不變性、對調取倒數、精確反比與方向相符的區別及分率排序可以被壓力顛倒的反例。
- 合成 A、B、C 的油氣係數為 50、100、200，分率 0.04、0.02、0.0125，參照壓皆 760。分壓遞減但乘積依次為 1520、1520、1900 mmHg。若 A 改用 400 而 B 用 1000，兩者分壓改為 16、20 mmHg，分率大小仍然相反。沒有以此估計相關強度或臨床容許。

### 第九十五批處置與重播

**分壓隨油氣分配係數遞減，仍可能偏離精確反比。** 在清單的匹配前提下，以 A、B 記兩筆正油氣分配係數，f、g 為 MAC 分率，P、Q 為各自的正參照壓。令 p=fP、q=gQ、R=Bq/(Ap)。R 無量綱。所有壓力計算須採同一單位，分率 0.04 對應 4%。

[選測設計](https://github.com/u9401066/nsforge-mcp/blob/3e301c010e62f091d628968589c6886445a9d3f9/examples/design/oil.json)以同版 `nsforge design` 得秩 6、未觀測維數 2。已知 A、B、f、g 後，獨立知道 Q/P 即可識別 R。若無此比值，列出的候選中須取兩筆參照壓。[精確分數對照](https://github.com/u9401066/nsforge-mcp/blob/3e301c010e62f091d628968589c6886445a9d3f9/tests/test_oil_design.py)另核單筆壓力與倒置分率比仍不足。

- **壓力比與單位。** 第一例給出 R=(B/A)(g/f)(Q/P)。對調兩筆得 1/R。P 減半而 Q 固定時，R 加倍。以 [PressureIndex.common_units](https://github.com/u9401066/nsforge-lean4-bridge/blob/c19ba9d3625dff39996aa268662416dd90dec0c3/lean/VolatileAnesthetic.lean#L147-L159) 的第一項取 (Bg)Q/((Af)P)，第二項分子置零，兩壓同乘正 k 時比值不變。第二例固定係數與分率，兩次 R 相同當且僅當壓力比相同。這也說明絕對壓力仍可有共同倍數的不確定性。
- **排序與效力指標。** 第三例核對 q<p 當且僅當 Q/P<f/g，等壓時才可直接按分率比較。第四例給出 R=1 當且僅當 q/p=A/B，而 q<p 只要求 R<B/A。取 B>A 時，精確反比推出 q<p。此時 [lower_mac_more_potent](https://github.com/u9401066/nsforge-lean4-bridge/blob/c19ba9d3625dff39996aa268662416dd90dec0c3/lean/VolatileAnesthetic.lean#L127-L132) 對共同正比較壓 c 給出 c/q>c/p。此處只用正實數比值。B=A 時，R=1 僅表示分壓相等。
- **三筆及反例。** 第五例對三筆正乘積 x、y、z 核對相鄰比相乘為 z/x。第六例在共同參照壓 760 mmHg 下得到依序下降的分壓，油氣係數乘分壓依序為 1520、1520、1900 mmHg，兩個相鄰比為 1 與 5/4。第七例沿用前兩個分率 0.04、0.02，改用 400、1000 mmHg，分壓變成 16、20 mmHg，排序反轉。R=5/2，對調後為 2/5。若同換成 cmHg 仍為 5/2，若只把第二筆換算而直接相除，則誤得 1/4。

查過臨床索引、清冊、上游候選與 Mathlib。`VolatileParams.lambda` 與吸收相關定理使用血氣分配係數，不能據此推出油氣關係。以下七例存成 `/tmp/oil.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;44p;90,93p;127,132p;147,159p' lean/VolatileAnesthetic.lean; cat /tmp/oil.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對通過，原宣告 `lower_mac_more_potent` 有一項未直接引用 `hMAC₂` 的提示。

```lean

example (A B f g P Q k : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hf : 0 < f) (hg : 0 < g) (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k) :
    let R := B*(g*Q)/(A*(f*P))
    0 < R ∧ R = (B/A)*(g/f)*(Q/P) ∧ A*(f*P)/(B*(g*Q)) = R⁻¹ ∧
    B*(g*(k*Q))/(A*(f*(k*P))) = R ∧ B*(g*Q)/(A*(f*(P/2))) = 2*R := by
  intro R
  have hu := PressureIndex.common_units (B*g) 0 Q (A*f) 1 P P hk
  unfold R
  refine ⟨by positivity, ?_, (inv_div _ _).symm, ?_, ?_⟩
  · ring
  · simpa only [macFraction, zero_mul, zero_div, add_zero, mul_assoc] using hu
  · ring

example (A B f g P Q P' Q' : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hf : 0 < f) (hg : 0 < g) (_hp : 0 < P) (_hp' : 0 < P') :
    B*(g*Q)/(A*(f*P)) = B*(g*Q')/(A*(f*P')) ↔ Q/P = Q'/P' := by
  have hm : B/A*(g/f) ≠ 0 := by positivity
  rw [show B*(g*Q)/(A*(f*P)) = B/A*(g/f)*(Q/P) by ring,
      show B*(g*Q')/(A*(f*P')) = B/A*(g/f)*(Q'/P') by ring]
  exact mul_right_inj' hm

example (f g P Q : ℝ) (hp : 0 < P) (hg : 0 < g) :
    (g*Q < f*P ↔ Q/P < f/g) ∧ (g*P < f*P ↔ g < f) := by
  rw [div_lt_div_iff₀ hp hg, mul_comm Q g]
  exact ⟨Iff.rfl, mul_lt_mul_iff_left₀ hp⟩

example (A B p q c : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    let R := B*q/(A*p)
    (R = 1 ↔ q/p = A/B) ∧ (R < B/A ↔ q < p) ∧
    (A < B → R = 1 → q < p ∧ c/q > c/p) := by
  intro R
  have hi : R = 1 ↔ q/p = A/B := by
    unfold R
    rw [div_eq_one_iff_eq (mul_pos ha hp).ne', div_eq_div_iff hp.ne' hb.ne', mul_comm q]
  have hd : R < B/A ↔ q < p := by
    unfold R
    rw [div_lt_div_iff₀ (mul_pos ha hp) ha, show B*q*A = B*(A*q) by ring,
        mul_lt_mul_iff_right₀ hb, mul_lt_mul_iff_right₀ ha]
  refine ⟨hi, hd, ?_⟩
  intro h he
  have hqp := hd.mp (he.trans_lt ((one_lt_div ha).mpr h))
  exact ⟨hqp, lower_mac_more_potent c q p hc hq hp hqp⟩

example (x y z : ℝ) (hy : 0 < y) : y/x * (z/y) = z/x := by
  rw [mul_comm, div_mul_div_cancel₀ hy.ne']

example :
    let p := (1/25:ℝ)*760
    let q := (1/50:ℝ)*760
    let r := (1/80:ℝ)*760
    q < p ∧ r < q ∧ 50*p = 1520 ∧ 100*q = 1520 ∧ 200*r = 1900 ∧
      100*q/(50*p) = 1 ∧ 200*r/(100*q) = 5/4 ∧ 100*q/(50*(p/2)) = 2 := by
  norm_num

example :
    let f := (1/25:ℝ)
    let g := (1/50:ℝ)
    g < f ∧ f*400 = 16 ∧ g*1000 = 20 ∧ f*400 < g*1000 ∧
      100*(g*1000)/(50*(f*400)) = 5/2 ∧ 50*(f*400)/(100*(g*1000)) = 2/5 ∧
      100*(g*100)/(50*(f*40)) = 5/2 ∧ 100*(g*100)/(50*(f*400)) = 1/4 := by
  norm_num
```

**適用邊界**　正值與匹配條件須由輸入來源確認。實數恆等式無法驗證油種、溫度、族群、刺激或端點可比性。這些合成值沒有提供相關強度、機轉、臨床閾值、用藥或混合氣體效應的證據。

## 第九十六批預作清單

可逆平衡 P+A⇌PA、P+B⇌PB。兩個配體共享單一均質蛋白位點。全部濃度與正解離常數用 µmol/L 表示。守恆加上自由位點的求根殘差能不能辨認配體分配錯置？只檢查合成濃度，不預設真實親和力、電荷或體內反應時間。

- 給定非負游離濃度 p、a、b 和複合物 u、v。總庫存為 a+u、b+v、p+u+v。質量作用殘差 rA=KA·u−p·a 和 rB=KB·v−p·b，單位 (µmol/L)²。取總量 6、6、8，p=2，KA=1、KB=4。正確 (u,v)=(4,2)，若改為 (2,4) 並各自扣回庫存，三份總量及自由位點全部相同，兩式殘差卻是 −6 和 12。
- 固定 p 且給定兩份配體與總位點庫存時，任一結合量的誤差會傳至另一筆。NSForge infer 合成預檢 `c1f15baf1089ec9e68aa3742ecdaaac34475707b2d81165bfa71c3a7b2f83d05`，將兩殘差絕對值各限 1/8 時，48u≤193 被支持。另檢查下界、端點可達、單用 A 的較寬界和只看庫存的非唯一性。數值只供檢查代數，沒有臨床容許意義。
- 查重固定版 `571612a6c827f6d24df51972ba901ddfd61c45a5` 的 FluidKinetics.lean。重用 DivalentSites.sites 的一對一位點恆等式及 UnboundFraction.as_level 的正分母。DivalentSites.unique_solution 使用由自由濃度推回複合物後的配體庫存殘差，不能直接當作任意讀值的質量作用殘差界。另核對固定 p 下 rA=(KA+p)(u−p(a+u)/(KA+p)) 及 B 的對應式，配合 u+v 固定以較緊一側限制另一側。不將代數同型外推成金屬電荷或臨床機制。

### 第九十六批處置與重播

**三份庫存與空位方程都吻合，仍可能把兩個配體的結合量互換。** [同版 NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/517c2d18dad9a933e9c500f0f9bd7a85b2f27553/examples/infer/protein.json)以 `nsforge infer` 支持 48u≤193。反命題與 `boundSites`、`lowB`、`totalB` 三條約束已不相容，故此上界可以完全由 B 側和共享庫存推出。[分數測例](https://github.com/u9401066/nsforge-mcp/blob/517c2d18dad9a933e9c500f0f9bd7a85b2f27553/tests/test_protein_inference.py)另檢查移除約束、端點及交換分配。

- **從游離量回算。** 第一例沿用[第七十四批](#第七十四批處置與重播)用過的 [DivalentSites.sites](https://github.com/u9401066/nsforge-lean4-bridge/blob/571612a6c827f6d24df51972ba901ddfd61c45a5/lean/FluidKinetics.lean#L3245-L3254)，把單一池的 `kc,km` 對應 KA、KB，`vacant,ca,mg` 對應 p、u、v。由非負游離量計算出的分配同時具有兩式零殘差和正確的位點總量。只重用一對一競爭的代數。對獨立填入的 u、v 仍須逐式核對。
- **固定 p 的誤差。** 令 U=p(a+u)/(KA+p)、V=p(b+v)/(KB+p)。第二例以 [UnboundFraction.as_level](https://github.com/u9401066/nsforge-lean4-bridge/blob/571612a6c827f6d24df51972ba901ddfd61c45a5/lean/FluidKinetics.lean#L789-L806) 核對游離比例 KA/(KA+p) 與對應游離量。rA=(KA+p)(u−U)，故 |rA|≤ε 等價於 |u−U|≤ε/(KA+p)。同一例換 B 即得 |v−V|≤δ/(KB+p)。殘差及限值為 (µmol/L)²，除以正濃度才得到 µmol/L。
- **共同條件。** 第三例假定 p+u+v=S，則 (u−U)+(v−V)=−(p+U+V−S)。再要求 p 是自由位點方程的精確根，兩筆誤差才互為相反數，兩殘差限值等價於 |u−U|≤min(ε/(KA+p),δ/(KB+p))。根有偏差時須保留原式的右側。此界只對給定 p 比較回算值，不估計 p 本身的誤差。
- **緊界及可達性。** 第四例對清單的數值求得 rA=3(u−4)、rB=−6(u−4)。僅驗 A 時 u 可在 4±1/24 之間，兩式均驗時縮至 [191/48,193/48]。第五例以 (a,b,u,v)=(2−d,4+d,4+d,2−d) 構造整段，d=±1/48 與 d=±1/24 分別達到兩組界線。超出較窄範圍時 B 失敗。
- **分配反例。** 第六例取任意 0≤x≤6、u=x、v=6−x。第四例中的位點方程全部通過，x=4 時兩殘差為零，x=2 時為 −6、12。第七例去掉共享位點總量約束後，取 u=4+1/24、v=2 即可同時通過兩個殘差限制，卻有 48u>193。

已查臨床索引、Lean 清冊、上游候選與 Mathlib。`ProteinBinding` 以給定游離比例分帳，`BindingVacancy.fixed_iff` 限正暴露的動態不動點，`DivalentSites.unique_solution` 使用按游離量重建的兩池庫存殘差，皆無法直接界定獨立讀值的質量作用殘差。以下七例存成 `/tmp/protein.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;390,407p;434p;571,597p;614p;719,736p;773p;777,806p;818p;1476,1499p;1521p;3218,3307p;3411p' lean/FluidKinetics.lean; cat /tmp/protein.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過，既有 `sites` 證明保留一處可簡化戰術串接的提示。

```lean

open DivalentSites in
example (S : Pool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := vacant S a b
    let u := ca S a b
    let v := mg S a b
    S.kc*u - p*a = 0 ∧ S.km*v - p*b = 0 ∧
      p + p*(a+u)/(S.kc+p) + p*(b+v)/(S.km+p) = S.total := by
  intro p u v
  obtain ⟨_, _, _, _, hf, _, _, _, hs, hu, hv, _⟩ := sites S ha hb
  have hp : 0 ≤ p := hf.1
  have hK := add_pos_of_pos_of_nonneg S.ca_pos hp
  have hL := add_pos_of_pos_of_nonneg S.mg_pos hp
  change u*S.kc = p*a at hu
  change v*S.km = p*b at hv
  have eu : p*(a+u)/(S.kc+p) = u := by
    rw [div_eq_iff hK.ne']
    linear_combination -hu
  have ev : p*(b+v)/(S.km+p) = v := by
    rw [div_eq_iff hL.ne']
    linear_combination -hv
  rw [eu, ev]
  exact ⟨by rw [mul_comm S.kc, hu, sub_self], by rw [mul_comm S.km, hv, sub_self], hs⟩

example (p K a u ε : ℝ) (hp : 0 ≤ p) (hK : 0 < K) :
    let U := p*(a+u)/(K+p)
    let r := K*u - p*a
    a+u-U = (a+u)*UnboundFraction.NSForgeExport.value p K ∧
      UnboundFraction.NSForgeExport.value p K ∈ Set.Ioc 0 1 ∧
      r = (K+p)*(u-U) ∧ (|r| ≤ ε ↔ |u-U| ≤ ε/(K+p)) := by
  intro U r
  have h := add_pos_of_pos_of_nonneg hK hp
  have h' := add_pos_of_nonneg_of_pos hp hK
  have hf := (UnboundFraction.as_level (free := p) (kd := K) ⟨hK, hp, h'.ne'⟩).2.2.2.1
  have eq : r = (K+p)*(u-U) := by
    unfold U r
    field_simp
    ring
  refine ⟨?_, hf, eq, ?_⟩
  · unfold UnboundFraction.NSForgeExport.value U
    field_simp
    ring
  · rw [eq, abs_mul, abs_of_pos h, le_div_iff₀ h, mul_comm]

example (p u v U V S K L ε δ : ℝ) (hp : 0 ≤ p) (hK : 0 < K) (hL : 0 < L)
    (hs : p+u+v = S) :
    (u-U) + (v-V) = -(p+U+V-S) ∧
    (p+U+V = S →
      ((|(K+p)*(u-U)| ≤ ε ∧ |(L+p)*(v-V)| ≤ δ) ↔
        |u-U| ≤ min (ε/(K+p)) (δ/(L+p)))) := by
  have h := add_pos_of_pos_of_nonneg hK hp
  have h' := add_pos_of_pos_of_nonneg hL hp
  refine ⟨by linarith, ?_⟩
  intro eq
  have hv : v-V = -(u-U) := by linarith
  rw [hv, abs_mul, abs_mul, abs_neg, abs_of_pos h, abs_of_pos h',
    le_min_iff, le_div_iff₀ h, le_div_iff₀ h', mul_comm (K+p), mul_comm (L+p)]

example (a b u v : ℝ) (hA : a+u = 6) (hB : b+v = 6) (hs : u+v = 6) :
    2 + 2*(a+u)/(1+2) + 2*(b+v)/(4+2) = 8 ∧
    u-2*a = 3*(u-4) ∧ 4*v-2*b = -6*(u-4) ∧
    (|u-2*a| ≤ 1/8 ↔ u ∈ Set.Icc (4-1/24) (4+1/24)) ∧
    ((|u-2*a| ≤ 1/8 ∧ |4*v-2*b| ≤ 1/8) ↔ u ∈ Set.Icc (191/48) (193/48)) := by
  simp only [Set.mem_Icc, abs_le]
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
    constructor <;> intro h <;> and_intros <;> linarith

example (d : ℝ) (hd : |d| ≤ 1/24) :
    let u := 4+d
    let v := 2-d
    let a := 2-d
    let b := 4+d
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+u = 6 ∧ b+v = 6 ∧ 2+u+v = 8 ∧
      u-2*a = 3*d ∧ 4*v-2*b = -6*d ∧ |u-2*a| ≤ 1/8 ∧
      (|4*v-2*b| ≤ 1/8 ↔ |d| ≤ 1/48) := by
  simp only [abs_le] at hd ⊢
  and_intros <;> first | linarith | (constructor <;> intro h <;> constructor <;> linarith)

example (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 6) :
    let u := x
    let v := 6-x
    let a := 6-x
    let b := x
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+u = 6 ∧ b+v = 6 ∧ 2+u+v = 8 ∧
    (x = 4 → u-2*a = 0 ∧ 4*v-2*b = 0) ∧
    (x = 2 → u-2*a = -6 ∧ 4*v-2*b = 12) := by
  simp only [Set.mem_Icc] at hx
  dsimp only
  and_intros <;> first | linarith | (intro he; constructor <;> linarith)

example :
    let u := (4+1/24:ℝ)
    let v := (2:ℝ)
    let a := 6-u
    let b := 6-v
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ a+u = 6 ∧ b+v = 6 ∧
      |u-2*a| ≤ 1/8 ∧ |4*v-2*b| ≤ 1/8 ∧ 2+u+v ≠ 8 ∧ 48*u > 193 := by
  norm_num
```

**適用邊界**　使用同一體積基準、正解離常數與非負濃度。未識別真實親和力、反應速率或體內達平衡所需時間，亦未涉及蛋白電荷、浮點求根收斂或臨床容許。

## 第九十七批預作清單

一個神經肌肉接合處的乙醯膽鹼（ACh）有可釋放庫 R 與裂隙庫 C。取同一時間窗的實量，單位 pmol。合成補充 F 是外來量，釋放 L 是庫間移動，水解 H 與逸散 E 分開離開裂隙。R₁=R₀+F−L，C₁=C₀+L−H−E。合帳時 L 抵消。按肌肉分帳，未觸發時的假想釋放不能入帳。酵素活性只改變水解率，這裡未把酵素算成消耗物。

- 先清舊裂隙時，H≤C₀，E=0。若改為刺激後再清，H+E≤C₀+L。預檢 NSForge infer 摘要 `0f743ebea23219d81a0d8bc079f90878a4dfa67ae93cf447d4a7f5d393f02a1e`，觀測 R₀=64、C₀=0、F=0、R₁=60、C₁=2，只能推出 L=4、H+E=2，H>E 未定。補測 H=0、1、2、3 可查嚴格界和矛盾。同例若要求先清且只扣舊庫，結果應不相容。
- 在合成恆定速率假設下，令 h、e 為非負水解及逸散率乘時間步。z=h+e，取 φ(z)=(1−exp(−z))/z，φ(0)=1。刺激後可用 M=C₀+L。H=Mhφ、E=Meφ，末量 M exp(−z)。若 dt=1/4 秒，兩率取 ln2、3 ln2 每秒，交換後仍有相同時程與末量，但 1/2、3/2 pmol 的去向互換。若總率為零，兩項皆零。
- 查重固定版 `3c03a7890a5cb9b94705c44a3cbf5740a34da1db`。FluidKinetics.lean 的 NitrogenBalance.washout_bounds 可取 D=1、V=z 核指數移出分率，RenalGlucose.donor_balance 可核供體限量。MixedLevel.competing_exits 的隱式步僅適用於先清舊庫的相應有理式。Nociception.lean 的 JunctionState、EndplateShift 處理其他狀態。另查共用轉帳抵消、兩出口的上界和半步合併。數學等式不保證級數近似、浮點精度、人體速率或反應強度。

### 第九十七批處置與重播

**兩庫末量能確定總移出量，卻無法區分水解和逸散。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/be8c916ba23519c9acdffe42d66bed9a000abbe1/examples/infer/cleft.json)與上列摘要相同。執行 `nsforge infer`，在 F=0 下得到 L=4、H+E=2 pmol。H>E 為 `underdetermined`，兩組見證 (H,E) 為 (2,0) 與 (1,1)。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/be8c916ba23519c9acdffe42d66bed9a000abbe1/tests/test_cleft_inference.py)另查補測、次序與對調速率。線性推理只使用量的約束與已知比例，指數關係另行核對。

- **兩庫先後順序。** 第一例兩次用 [RenalGlucose.donor_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/3c03a7890a5cb9b94705c44a3cbf5740a34da1db/lean/FluidKinetics.lean#L583-L597)。以 R+F、C+L 為各次可用量，分別扣 L、H+E。兩筆 L 必須同窗同量，合帳得 R₁+C₁+H+E=R+C+F。第二例另取**先清舊庫**的隱式步，用 [MixedLevel.competing_exits](https://github.com/u9401066/nsforge-lean4-bridge/blob/3c03a7890a5cb9b94705c44a3cbf5740a34da1db/lean/FluidKinetics.lean#L1185-L1198) 代入 (C,h,0)，此時 H=hC/(1+h)≤C，清完才加 L。若 C=0，末量只能是 L。此有理式不適用於下方指數步。
- **識別條件。** 第三、四例核對給定首末量後的完整可行域。任意 F≥0 皆可取 L=4+F、H∈[0,2+F]、E=2+F−H。測得 F=0 時，H>E 等價於 H>1。補測 H=0 或 1 均反駁，2 支持，3 使資料不相容。舊庫為空且只先清舊庫的分支亦不相容。
- **刺激後的兩個出口。** 第五例由 Mathlib 的指數導數和差商極限定理核對 φ(0)=1 的連續延拓。第六例以 [NitrogenBalance.washout_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/3c03a7890a5cb9b94705c44a3cbf5740a34da1db/lean/FluidKinetics.lean#L5417-L5432) 代入 D=1、V=z，得 0<φ≤1。對 M=C+L≥0，兩出口合計不超過 M，剩餘 M exp(−z)。總暴露為零時兩出口皆零，不能解釋本例的庫存下降。M>0 時 H>E 等價於 h>e。若 M=0，兩出口恆為零。
- **分段與反例。** 第七例核對指數倍增與 φ 的半步恆等式。固定速率、中途無新事件時，第一次出口 Mhφ(z/2)/2 加上第二次 M exp(−z/2)hφ(z/2)/2 恰為 Mhφ(z)，逸散同理。第八例採清單的四分之一秒，t 表示經過的步長倍數。互換 h、e 使整條庫存曲線一致，末量仍為 2，(H,E) 由 (1/2,3/2) 變成 (3/2,1/2) pmol。故即使補測刺激後的中間庫存，仍無法區分這兩組速率。

已查臨床索引、清冊、外部候選與 Mathlib。[JunctionState 與 EndplateShift](https://github.com/u9401066/nsforge-lean4-bridge/blob/3c03a7890a5cb9b94705c44a3cbf5740a34da1db/lean/Nociception.lean#L244) 處理可用率及電位，無法代替 ACh 實量帳。內移抵消沿用[第九十一批](#第九十一批處置與重播)的同筆轉帳條件。以下八例存為 `/tmp/cleft.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;3,5p;135,145p;179p;390,407p;434p;571,597p;614p;719,736p;761,773p;1180,1200p;5407p;5417,5432p;5533p' lean/FluidKinetics.lean; cat /tmp/cleft.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {R C F L H E : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C) (hf : 0 ≤ F)
    (hl : L ∈ Set.Icc 0 (R + F)) (hh : 0 ≤ H) (he : 0 ≤ E) (hb : H + E ≤ C + L) :
    R + F - L ∈ Set.Icc 0 (R + F) ∧ C + L - (H + E) ∈ Set.Icc 0 (C + L) ∧
    R + F - L + (C + L - (H + E)) + H + E = R + C + F := by
  exact ⟨(RenalGlucose.donor_balance (filtered := R + F) (recovered := L)
    ⟨add_nonneg hr hf, hl⟩ le_rfl).2.1,
    (RenalGlucose.donor_balance (filtered := C + L) (recovered := H + E)
    ⟨add_nonneg hc hl.1, add_nonneg hh he, hb⟩ le_rfl).2.1, by ring⟩

example {C h L : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ h) :
    let old := C / (1 + h)
    h * old ∈ Set.Icc 0 C ∧ old + L = C + L - h * old ∧ (C = 0 → old + L = L) := by
  intro old
  obtain ⟨_, _, b, _, eq, _⟩ := MixedLevel.competing_exits hc hh (le_refl (0 : ℝ))
  simp only [MixedLevel.NSForgeExport.value, add_zero, zero_mul] at b eq
  exact ⟨b, by unfold old; linarith, by intro hz; simp [old, hz]⟩

example {F L H E : ℝ} (hr : 64 + F - L = 60) (hc : L - H - E = 2)
    (hh : 0 ≤ H) (he : 0 ≤ E) :
    L = 4 + F ∧ H + E = 2 + F ∧ (F = 0 →
      H ∈ Set.Icc 0 2 ∧ (H > E ↔ H > 1) ∧ ¬(H ≤ 0 ∧ E = 0)) := by
  refine ⟨by linarith, by linarith, fun hf => ⟨⟨hh, by linarith⟩, ?_, ?_⟩⟩
  · constructor <;> intro <;> linarith
  · rintro ⟨_, _⟩
    linarith

example {F H : ℝ} (hf : 0 ≤ F) (hh : H ∈ Set.Icc 0 (2 + F)) :
    let L := 4 + F
    let E := 2 + F - H
    L ∈ Set.Icc 0 (64 + F) ∧ 0 ≤ E ∧ H + E ≤ L ∧ 64 + F - L = 60 ∧
    L - H - E = 2 ∧ (H > E ↔ 2 * H > 2 + F) := by
  intro L E
  unfold E L
  obtain ⟨_, _⟩ := hh
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by ring, by ring,
    by constructor <;> intro <;> linarith⟩

open Filter Topology in
example : Tendsto (fun z : ℝ => (1 - Real.exp (-z)) / z) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun z : ℝ => 1 - Real.exp (-z)) 1 0 := by
    simpa [id] using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

example {M h e : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h) (he : 0 ≤ e) :
    let z := h + e
    let φ := if z = 0 then 1 else (1 - Real.exp (-z)) / z
    let H := M * h * φ
    let E := M * e * φ
    φ ∈ Set.Ioc 0 1 ∧ 0 ≤ H ∧ 0 ≤ E ∧ H + E ≤ M ∧ M - (H + E) = M * Real.exp (-z) ∧
    (0 < M → (H > E ↔ h > e)) ∧ (z = 0 → H = 0 ∧ E = 0) := by
  intro z φ H E
  have hz : 0 ≤ z := add_nonneg hh he
  have hp : φ ∈ Set.Ioc 0 1 := by
    unfold φ
    split_ifs with hn
    · exact ⟨zero_lt_one, le_rfl⟩
    have ht := lt_of_le_of_ne hz (Ne.symm hn)
    have hw := (NitrogenBalance.washout_bounds (D := 1) zero_lt_one hz).1.2
    rw [one_mul, div_one] at hw
    exact ⟨div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))) ht,
      (div_le_one ht).mpr (hw.trans (min_le_right _ _))⟩
  have heq : z * φ = 1 - Real.exp (-z) := by
    unfold φ
    split_ifs with hn
    · simp [hn]
    · field_simp
  have hs : M - (H + E) = M * Real.exp (-z) := by
    unfold H E
    rw [← add_mul, ← mul_add, mul_assoc, show h + e = z from rfl, heq]
    ring
  refine ⟨hp, mul_nonneg (mul_nonneg hm hh) hp.1.le, mul_nonneg (mul_nonneg hm he) hp.1.le,
    sub_nonneg.mp (hs.symm ▸ mul_nonneg hm (Real.exp_pos (-z)).le), hs, ?_, ?_⟩
  · intro hm'
    exact (mul_lt_mul_iff_left₀ hp.1).trans (mul_lt_mul_iff_right₀ hm')
  · intro hn
    unfold z at hn
    simp [H, E, show h = 0 by linarith, show e = 0 by linarith]

example (z : ℝ) :
    let φ := fun x : ℝ => if x = 0 then 1 else (1 - Real.exp (-x)) / x
    φ z = φ (z / 2) * (1 + Real.exp (-(z / 2))) / 2 ∧
    Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
  intro φ
  have he : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨?_, he⟩
  by_cases hz : z = 0
  · norm_num [φ, hz]
  · have hn : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
    simp only [φ, ite_eq_right hz, ite_eq_right hn, he]
    field_simp
    ring

example :
    let h := Real.log 2 / 4
    let e := 3 * Real.log 2 / 4
    let φ := (1 - Real.exp (-(h + e))) / (h + e)
    (∀ t : ℝ, 4 * Real.exp (-((h + e) * t)) = 4 * Real.exp (-((e + h) * t))) ∧
    4 * Real.exp (-(h + e)) = 2 ∧ 4 * h * φ = 1 / 2 ∧ 4 * e * φ = 3 / 2 := by
  intro h e φ
  have hz : h + e = Real.log 2 := by unfold h e; ring
  have hn := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  refine ⟨fun t => by rw [add_comm h e], ?_⟩
  unfold φ
  rw [hz, Real.exp_neg, Real.exp_log (by norm_num)]
  unfold h e
  constructor
  · norm_num
  constructor <;> field_simp <;> ring
```

**適用邊界**　一次只核對同一接合處、同一時窗的實際釋放量。無刺激時須另依事件記錄令 L=0。此處未由庫存推導觸發機制、酵素活性、肌力或人體速率，亦未驗證近零級數截斷與浮點計算。

## 第九十八批預作清單

磷酸鹽三階解離。設 x₀、x₁、x₂、x₃ 依序為 H₃PO₄、H₂PO₄⁻、HPO₄²⁻、PO₄³⁻ 的實讀濃度（mmol/L）。給定游離氫 h 與 K₁、K₂、K₃（nmol/L）。總磷 T=Σxᵢ，負電荷大小 Q=x₁+2x₂+3x₃（mEq/L）。三個帶符號殘差 rᵢ=Kᵢxᵢ₋₁−h xᵢ。檢查總磷與電荷是否足以確認三式，以及額外量哪兩態可以查明。Q 與相同 h 下扣除參照的差額分開。

- NSForge infer 預檢摘要 `1a49d425dbc99a56a1be64f3dd44e1fe0583c0b6ba0e3063cb5819ab5a6b38bf`。T=3.89185435188，Q=6.56373305564，四態非負，h=100，第二式是否成立仍未定。取 K=(12200000,219,0.00166)。從 (0.00001,1.22,2.6718,0.00004435188) 加上 0.00001·(1,−1,−1,1)，核對同 T、Q 但三式各異的兩個內點。再核補測兩端時的支持、反駁與不相容。
- 查重版 `97d95dc0fcb735204c085d20d1bfca6143f9ab66` 的 lean/FluidKinetics.lean 中 PhosphateCharge.speciation 已有四態總量、三階質量作用與電荷，unique_value 針對差額。沿用既有常數及正值條件，補任意實讀量同總磷同電荷的自由度、兩端補測及逐式回推的唯一性。僅在同一體積、固定 h 與固定表觀常數下推理，不涵蓋病人酸鹼判讀、活度或錯合反應。

### 第九十八批處置與重播

**總磷 T 和電荷大小 Q 都吻合，三個解離式仍可能全部不符。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/bee8c189aad10eaceb49951e3e9e0e97694efe18/examples/infer/phosphate.json)與上列摘要相同。`nsforge infer` 對 219x₁=100x₂ 回傳 `underdetermined`。其中支持見證 x₁=x₂=0 顯示中間一式可以成立，兩端卻均不符。以下用嚴格正的讀值檢查三式，並對照[同版分數測例](https://github.com/u9401066/nsforge-mcp/blob/bee8c189aad10eaceb49951e3e9e0e97694efe18/tests/test_phosphate_inference.py)。

- **補測哪些量？** 第一至三例把同 T、Q 的兩組讀值相減，四態差必恰為 (u,−2u+v,u−2v,v)。在正內點可沿兩個方向小幅改變分配。若任兩種不同物種的讀值均相同，六種配對都迫使四態完全相同。因此，給定相容的 T、Q 與兩端 x₀、x₃，即可算出 x₁=2T−Q−2x₀+x₃、x₂=Q−T+x₀−2x₃。必須另外確認非負。此結論只談識別，不假定平衡。
- **合成反例。** 第四、五例取清單的第一組四態為原點。當 u、v 均屬 (−0.00001,0.00001] 時，四態均正且 T、Q 固定。下表列 rᵢ=Kᵢxᵢ₋₁−h xᵢ，單位為 (nmol/L)(mmol/L)，數值同 (µmol/L)²。只補原點的 x₀ 或 x₃ 時，仍可分別令 v 或 u 增加 0.00001，使第二式失敗。取 (u,v)=(0.00000419,0.00000538) 則 r₂ 仍為零，另兩式失敗。

| u、v（mmol/L） | r₁ | r₂ | r₃ | 同時補測該列兩端後的判斷 |
|---|---:|---:|---:|---|
| 0、0 | 0 | 0 | 0 | 逐式支持 |
| 0.00001、0.00001 | 122.001 | −0.00119 | −0.0010000166 | 逐式反駁，再強制三式皆成立即不相容 |

- **反過來給定平衡條件。** 第六例用 [PhosphateCharge.speciation](https://github.com/u9401066/nsforge-lean4-bridge/blob/97d95dc0fcb735204c085d20d1bfca6143f9ab66/lean/FluidKinetics.lean#L2706-L2732) 取得存在性及正向解。對任何總量等於 T 且三式成立的讀值，消元得 D x₀=h³T，D=h³+K₁h²+K₁K₂h+K₁K₂K₃>0。再以正 h 逐式消去，四態均與原解相同。這個方向無須測 Q。由 [unique_value](https://github.com/u9401066/nsforge-lean4-bridge/blob/97d95dc0fcb735204c085d20d1bfca6143f9ab66/lean/FluidKinetics.lean#L2684-L2702) 得同 h 下參照總量 B 的差額 ΔQ=Q−zB。數學順序 (a,b,c)=(K₁,K₂,K₃)，既有匯出呼叫尾端依序為 a,c,b。
- **空庫。** 第七例即使不假設平衡，T=0 加上非負已足以令四態與 Q 全為零。此時不可用 Q/T 回算 z。若又有正 B，依既有 `charge_bounds`，ΔQ<0。

已核對臨床索引、清冊、外部候選與 Mathlib。既有 `hydrogen_antitone` 限於固定常數的平衡平均電荷，無法直接用於任意四態的反應殘差。將以下七例存成 `/tmp/phosphate.lean`，於上述固定版 Bridge 執行 `{ sed -n '1p;719,736p;773p;2663,2732p;2779p' lean/FluidKinetics.lean; cat /tmp/phosphate.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example (x₀ x₁ x₂ x₃ T Q : ℝ) :
    x₀ + x₁ + x₂ + x₃ = T ∧ x₁ + 2*x₂ + 3*x₃ = Q ↔
    x₁ = 2*T - Q - 2*x₀ + x₃ ∧ x₂ = Q - T + x₀ - 2*x₃ := by
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

example (u s t v : ℝ) (ht : u+s+t+v = 0) (hq : s+2*t+3*v = 0) :
    s = -2*u+v ∧ t = u-2*v ∧
    ((u = 0 ∧ s = 0) ∨ (u = 0 ∧ t = 0) ∨ (u = 0 ∧ v = 0) ∨
     (s = 0 ∧ t = 0) ∨ (s = 0 ∧ v = 0) ∨ (t = 0 ∧ v = 0) →
      u = 0 ∧ s = 0 ∧ t = 0 ∧ v = 0) := by
  refine ⟨by linarith, by linarith, ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

example (a b c h u v : ℝ) :
    let s := -2*u + v
    let t := u - 2*v
    u+s+t+v = 0 ∧ s+2*t+3*v = 0 ∧
    a*u-h*s = (a+2*h)*u-h*v ∧
    b*s-h*t = -(2*b+h)*u+(b+2*h)*v ∧
    c*t-h*v = c*u-(2*c+h)*v := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

example {u v : ℝ} (hu : u ∈ Set.Ioc (-0.00001) 0.00001)
    (hv : v ∈ Set.Ioc (-0.00001) 0.00001) :
    let x₀ := 0.00001 + u
    let x₁ := 1.22 - 2*u + v
    let x₂ := 2.6718 + u - 2*v
    let x₃ := 0.00004435188 + v
    0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
    x₀ + x₁ + x₂ + x₃ = 3.89185435188 ∧ x₁ + 2*x₂ + 3*x₃ = 6.56373305564 ∧
    12200000*x₀ - 100*x₁ = 12200200*u - 100*v ∧
    219*x₁ - 100*x₂ = -538*u + 419*v ∧
    0.00166*x₂ - 100*x₃ = 0.00166*u - 100.00332*v := by
  obtain ⟨_, _⟩ := hu
  obtain ⟨_, _⟩ := hv
  dsimp only
  repeat' apply And.intro
  all_goals (norm_num; linarith)

example :
    let r := fun u v : ℝ =>
      (12200200*u - 100*v, -538*u + 419*v, 0.00166*u - 100.00332*v)
    r 0 0 = (0, 0, 0) ∧
    r 0.00001 0.00001 = (122.001, -0.00119, -0.0010000166) ∧
    (r 0 0.00001).2.1 > 0 ∧ (r 0.00001 0).2.1 < 0 ∧
    (r 0.00000419 0.00000538).2.1 = 0 ∧ (r 0.00000419 0.00000538).1 ≠ 0 ∧
    (r 0.00000419 0.00000538).2.2 ≠ 0 := by
  norm_num

open PhosphateCharge in
example {h a b c T B x₀ x₁ x₂ x₃ : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 ≤ T) (hr : 0 ≤ B)
    (hs : x₀+x₁+x₂+x₃ = T) (h₁ : h*x₁ = a*x₀) (h₂ : h*x₂ = b*x₁) (h₃ : h*x₃ = c*x₂) :
    let k := T / den h a b c
    x₀ = k*h^3 ∧ x₁ = k*(a*h^2) ∧ x₂ = k*(a*b*h) ∧ x₃ = k*(a*b*c) ∧
    x₁+2*x₂+3*x₃ = z h a b c*T ∧
    NSForgeExport.value B T h a c b = x₁+2*x₂+3*x₃ - z h a b c*B := by
  intro k
  obtain ⟨_, _, _, _, ps, p₁, p₂, p₃, pq⟩ := speciation hh ha hb hc ht
  have hd : 0 < den h a b c := by unfold den; positivity
  have elim {w x y t : ℝ} (s : w+x+y+t = T) (i : h*x = a*w)
      (j : h*y = b*x) (l : h*t = c*y) : den h a b c*w = h^3*T := by
    unfold den
    linear_combination h^3*s - (h^2+b*h+b*c)*i - (h^2+c*h)*j - h^2*l
  have e₀ : x₀ = k*h^3 :=
    mul_left_cancel₀ hd.ne' ((elim hs h₁ h₂ h₃).trans (elim ps p₁ p₂ p₃).symm)
  have e₁ : x₁ = k*(a*h^2) := mul_left_cancel₀ hh.ne' (by rw [h₁, e₀]; exact p₁.symm)
  have e₂ : x₂ = k*(a*b*h) := mul_left_cancel₀ hh.ne' (by rw [h₂, e₁]; exact p₂.symm)
  have e₃ : x₃ = k*(a*b*c) := mul_left_cancel₀ hh.ne' (by rw [h₃, e₂]; exact p₃.symm)
  have eq : x₁+2*x₂+3*x₃ = z h a b c*T := by rw [e₁, e₂, e₃]; exact pq
  refine ⟨e₀, e₁, e₂, e₃, eq, ?_⟩
  rw [(unique_value hh ha hb hc ht hr).2.2.2, eq, mul_sub]

example {x₀ x₁ x₂ x₃ : ℝ} (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁)
    (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (hs : x₀+x₁+x₂+x₃ = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₁+2*x₂+3*x₃ = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
```

**適用邊界**　限相同體積基準、固定正 h 與三個正表觀解離常數。用同一平衡模型算出的 Q、ΔQ 不能當作兩筆獨立補測。以上為精確實數關係，未驗證浮點容差、反應速率、活度校正、金屬錯合或臨床酸鹼判讀。

## 第九十九批預作清單

固定材料及酸鹼、溫度與效應物條件。以有效氧壓 p 和四個累積係數 aⱼ 構成 Adair 權重 w₀=1、wⱼ=aⱼpʲ。xⱼ 是帶 j 個氧的條件分率，j=0…4。核對 xⱼΣw=wⱼ，並核對總有效位點 N 對應的四聚體當量 Nxⱼ/4 與結合氧 ΣjNxⱼ/4。外部氧壓持定，未給定閉合氧庫。只處理功能位點的等效組合。

- NSForge infer 預檢摘要 `e07144dde8529ce234ff2e11a13afe131e997c8765ba7035b2d644f7d8d3ec3f`。假設五分率非負，零至三階原點矩依次為 1、2、5、14。詢問 x₂=3/8，仍未定。取 p=64 mmHg、aⱼ=binom(4,j)/64ʲ，原分配 (1,4,6,4,1)/16，加 t·(1,−4,6,−4,1)/16。查 t 的可行範圍、分率界、補測一態的唯一性與正內點反例。固定材料對數壓變化下的局部斜率可由變異數計算。要區分單點、局部導數與整條曲線。
- 查重版 `70256ff0a3a6a2567efb29b484f7dce1e39f92b1` 的 lean/FluidKinetics.lean 已有 VariantOxygen.adair 及混合氧量，NSForge 已有 variant-oxygen。只補五態識別、共同縮放、庫存及物種比例核對。當 p=0 或 N=0 時避免除以它們。共同縮放不得改變分率。未主張辨認變體、單鏈排列、個體親和力或非理想溶液。

### 第九十九批處置與重播

**同一氧壓下，平均佔位、變異數和第三階矩都相同，仍可能有不同的五態分配。** [同版 NSForge 輸入](https://github.com/u9401066/nsforge-mcp/blob/05ca9ce1b9426a1a1deabe475a6404297c25440f/examples/infer/adair.json)的摘要與清單相符。執行 `nsforge infer` 對 x₂=3/8 回傳 `underdetermined`，兩組正內點見證對應 t=0、−1/2，x₂ 分別為 3/8、3/16。[分數與符號測例](https://github.com/u9401066/nsforge-mcp/blob/05ca9ce1b9426a1a1deabe475a6404297c25440f/tests/test_adair_inference.py)另查兩端、殘差容許值、變更材料與另一個氧壓。

- **分率與數量。** 第一至三例沿用 [VariantOxygen.adair 和 capacity](https://github.com/u9401066/nsforge-lean4-bridge/blob/70256ff0a3a6a2567efb29b484f7dce1e39f92b1/lean/FluidKinetics.lean#L5553-L5604)。p≥0、a₁>0、其餘係數非負，Z=Σw>0。各分率 xⱼ=wⱼ/Z，Σx=1，Σjxⱼ=4S，p=0 時 x₀=1。令 N≥0 為仍有功能的位點量，yⱼ=Nxⱼ/4。則 4Σy=N，結合氧 Σjyⱼ=NS，空位量 N(1−S)。若 N=0，實量皆零，不用 0/0 推回實測分率。總氧另加溶解量 αVP。第三例要求 N 已換成同一氧量單位，P 為溶解項對應的物理氧壓，可與決定 S 的有效氧壓不同。
- **共同縮放。** 第四例局部記號 p 為修正前分子，q>0，有效壓 u=p/q。取正尺度 L，例如 30 mmHg。令 x=p/(p+Lq)、z=Lq/(p+Lq)，則 pz=Lxq，x≥0、z>0。取 βⱼ=aⱼLʲ、β₀=1，齊次權重 βⱼxʲz⁴⁻ʲ=z⁴aⱼuʲ，全體同乘 z⁴ 不影響分率。aⱼ 已含簡併數。此 x 與條件分率 xⱼ 不同。
- **固定材料的正式導數。** 第五例用 Mathlib 的冪次、除法及鏈式微分。A=Σjwⱼ、B=Σj²wⱼ，固定累積係數時 pZ′=A、pA′=B，故 pS′(p)=[B/Z−(A/Z)²]/4=Var(j)/4。也核對 t↦S(p exp t) 在 0 的導數。p=0 只指常數路徑，未取 log 0。既有 [HemeSensitivity.oxygen_slope](https://github.com/u9401066/nsforge-lean4-bridge/blob/70256ff0a3a6a2567efb29b484f7dce1e39f92b1/lean/FluidKinetics.lean#L5033-L5041) 另考慮競爭結合物重排，不能把條件飽和度斜率當成重排後的氧量斜率。
- **同矩分配。** 第六、七例以 t=16x₄−1 反解四個線性條件，恰得清單的單參數族。非負等價於 −1≤t≤1。五分率下界皆為 0，上界依序為 1/8、1/2、3/4、1/2、1/8，分別在兩端達到。各分率對 t 都是一對一，量得其中任一態即可定出全部。二、三階矩是額外條件，無法單靠位點總數和結合氧讀出。
- **殘差與可達界。** 第八例只取 N=8，y=2x，排序為 (a,b,c,b,a)。以固定的二項式材料、p=64 mmHg 查 rⱼ=jyⱼ−(5−j)yⱼ₋₁，得 (−t,3t,−3t,t)。四項絕對值皆≤1/8 等價於 |t|≤1/24，只核首尾則為 |t|≤1/8。代入 x₄=(1+t)/16 得 [23/384,25/384] 與 [7/128,9/128]，兩組端點都落在原可行族內且能達到。t=1/2 給 y=(3,4,18,4,3)/16，各態皆正，位點與結合氧仍為 8、4，卻未通過比例核對。
- **跨壓力比較。** 若允許另一種材料，以各分率除以 x₀ 取得在 64 mmHg 的新相對權重，再逐項除以 64ʲ 得累積係數。t=0、1/2 給出的兩種材料都有 S=1/2、Var(j)=1、pS′=1/4。第九例核對兩條曲線在 32 mmHg 分別為 1/3、53/163。若容量為 1、α=1/40000、V=100 且 P=p，總氧各再加 2/25。這是更換係數後的比較，不能據此讓原材料的殘差合格。
- **比例式的反向核對。** 第十例的 (a,b,c,d) 代表 β₁ 至 β₄，均須正。若給定 4Σy=N 且 Dⱼ=zβⱼ₋₁yⱼ−xβⱼyⱼ₋₁ 全為零，逐項代換得 yⱼ=y₀βⱼ(x/z)ʲ，總量即唯一決定 y₀。只除以正值，x=0 時允許僅剩 y₀。合成二項式材料在 64 mmHg 有 Dⱼ=zβⱼ₋₁rⱼ/j，兩種殘差的數值限不能直接互換。

已核對臨床索引、清冊、外部候選和 Mathlib。以下十例存成 `/tmp/adair.lean`。在上述固定版 Bridge，若尚缺局部導數模組，可先取 `lake exe cache get Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.Pow`。核對命令為 `{ echo 'import Mathlib.Analysis.Calculus.Deriv.Pow'; echo 'import Mathlib.Analysis.Calculus.Deriv.Inv'; sed -n '1p;3,4p;5538,5604p;5704p' lean/FluidKinetics.lean; cat /tmp/adair.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
open VariantOxygen

example {a b c d p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ p) :
    let Z := 1 + a*p + b*p^2 + c*p^3 + d*p^4
    let x := fun w : ℝ => w / Z
    (∀ w : ℝ, 0 ≤ w → 0 ≤ x w ∧ Z * x w = w) ∧
    x 1 + x (a*p) + x (b*p^2) + x (c*p^3) + x (d*p^4) = 1 ∧
    x (a*p) + 2*x (b*p^2) + 3*x (c*p^3) + 4*x (d*p^4) = 4*curve a b c d p ∧
    curve a b c d p ∈ Set.Ico 0 1 ∧
    (p = 0 → x 1 = 1 ∧ curve a b c d p = 0) := by
  intro Z x
  have hz : 0 < Z := by unfold Z; positivity
  obtain ⟨h₀, hs, _⟩ := adair ha hb hc hd
  refine ⟨fun w hw => ⟨div_nonneg hw hz.le, mul_div_cancel₀ _ hz.ne'⟩, ?_, ?_, hs p hp, ?_⟩
  · unfold x
    simp only [← add_div]
    exact div_self hz.ne'
  · unfold x
    change _ = 4*((a*p + 2*b*p^2 + 3*c*p^3 + 4*d*p^4)/(4*Z))
    field_simp
  · intro h
    simp [x, Z, h, h₀]

example {N x₀ x₁ x₂ x₃ x₄ S : ℝ} (hx : x₀+x₁+x₂+x₃+x₄ = 1)
    (hs : x₁+2*x₂+3*x₃+4*x₄ = 4*S) :
    let y := fun x => N*x/4
    4*(y x₀+y x₁+y x₂+y x₃+y x₄) = N ∧ y x₁+2*y x₂+3*y x₃+4*y x₄ = N*S ∧
    4*y x₀+3*y x₁+2*y x₂+y x₃ = N*(1-S) ∧ (N = 0 → ∀ x, y x = 0) := by
  intro y
  unfold y
  refine ⟨?_, ?_, ?_, by intro h; simp [h]⟩
  · linear_combination N*hx
  · linear_combination N/4*hs
  · linear_combination N*hx - N/4*hs

example {N S P α V : ℝ} (hn : 0 ≤ N) (hs : S ∈ Set.Icc 0 1) (hp : 0 ≤ P)
    (ha : 0 < α) (hv : 0 < V) :
    NSForgeExport.value N 0 P S 0 0 α 0 V = α*V*P + N*S := by
  have hx : NSForgeExport.admissible N 0 P S 0 0 α 0 V :=
    ⟨hv, ha, hp, hn, le_rfl, le_rfl, hs.1, hs.2, le_rfl, zero_le_one, le_rfl, zero_le_one⟩
  simpa using (capacity hx).2.2.2 rfl

example {p q x z L : ℝ} (hz : 0 < z) (hq : 0 < q) (eq : p*z = L*x*q)
    (a b c d w Z : ℝ) :
    let u := p/q
    let k := z^4
    a*L*x*z^3 = k*(a*u) ∧ b*L^2*x^2*z^2 = k*(b*u^2) ∧
    c*L^3*x^3*z = k*(c*u^3) ∧ d*L^4*x^4 = k*(d*u^4) ∧ (k*w)/(k*Z) = w/Z := by
  intro u k
  have hu : u = L*x/z := by
    rw [div_eq_div_iff hq.ne' hz.ne']
    exact eq
  rw [hu]
  refine ⟨?_, ?_, ?_, ?_, mul_div_mul_left _ _ (show k ≠ 0 from pow_ne_zero _ hz.ne')⟩
  all_goals unfold k; field_simp
open VariantOxygen

example {a b c d p : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ p) :
    let Z := 1 + a*p + b*p^2 + c*p^3 + d*p^4
    let A := a*p + 2*b*p^2 + 3*c*p^3 + 4*d*p^4
    let B := a*p + 4*b*p^2 + 9*c*p^3 + 16*d*p^4
    let V := B/Z - (A/Z)^2
    p * deriv (curve a b c d) p = V/4 ∧
    HasDerivAt (fun t => curve a b c d (p * Real.exp t)) (V/4) 0 := by
  intro Z A B V
  have hz : 0 < Z := by unfold Z; positivity
  let f := fun x : ℝ => a*x + 2*b*x^2 + 3*c*x^3 + 4*d*x^4
  let g := fun x : ℝ => 1 + a*x + b*x^2 + c*x^3 + d*x^4
  have dx := hasDerivAt_id' p
  have df : HasDerivAt f (a + 4*b*p + 9*c*p^2 + 16*d*p^3) p := by
    convert (((dx.const_mul a).add ((dx.pow 2).const_mul (2*b))).add
      ((dx.pow 3).const_mul (3*c))).add ((dx.pow 4).const_mul (4*d)) using 1
    norm_num
    ring
  have dg : HasDerivAt g (a + 2*b*p + 3*c*p^2 + 4*d*p^3) p := by
    convert ((((dx.const_mul a).const_add 1).add ((dx.pow 2).const_mul b)).add
      ((dx.pow 3).const_mul c)).add ((dx.pow 4).const_mul d) using 1
    norm_num
    ring
  have h := df.fun_div (dg.const_mul 4) (show 4*g p ≠ 0 from (mul_pos (by norm_num) hz).ne')
  have hs : HasDerivAt (curve a b c d) (deriv (curve a b c d) p) p :=
    h.differentiableAt.hasDerivAt
  have id : p * deriv (curve a b c d) p = V/4 := by
    change p * deriv (fun x => f x / (4*g x)) p = _
    rw [h.deriv]
    change p * ((_ * (4*Z) - A * _) / (4*Z)^2) = _
    unfold V
    field_simp
    unfold Z A B
    ring
  refine ⟨id, ?_⟩
  have de : HasDerivAt (fun t => p * Real.exp t) p 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul p
  rw [← id, mul_comm p]
  exact (show HasDerivAt (curve a b c d) (deriv (curve a b c d) p) (p * Real.exp 0)
    from by simpa using hs).comp 0 de

example {x₀ x₁ x₂ x₃ x₄ : ℝ} (m₀ : x₀+x₁+x₂+x₃+x₄ = 1)
    (m₁ : x₁+2*x₂+3*x₃+4*x₄ = 2) (m₂ : x₁+4*x₂+9*x₃+16*x₄ = 5)
    (m₃ : x₁+8*x₂+27*x₃+64*x₄ = 14) :
    let t := 16*x₄-1
    x₀ = (1+t)/16 ∧ x₁ = (4-4*t)/16 ∧ x₂ = (6+6*t)/16 ∧
    x₃ = (4-4*t)/16 ∧ x₄ = (1+t)/16 := by
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

example (t : ℝ) :
    let a := (1+t)/16
    let b := (4-4*t)/16
    let c := (6+6*t)/16
    a+b+c+b+a = 1 ∧ b+2*c+3*b+4*a = 2 ∧ b+4*c+9*b+16*a = 5 ∧ b+8*c+27*b+64*a = 14 ∧
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ↔ t ∈ Set.Icc (-1) 1) ∧
    (t ∈ Set.Icc (-1) 1 → a ≤ 1/8 ∧ b ≤ 1/2 ∧ c ≤ 3/4) ∧
    (∀ u : ℝ, a = (1+u)/16 ∨ b = (4-4*u)/16 ∨ c = (6+6*u)/16 → t = u) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨_, _, _⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, _⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro u (_ | _ | _) <;> linarith

example (t : ℝ) :
    let a := 2*((1+t)/16)
    let b := 2*((4-4*t)/16)
    let c := 2*((6+6*t)/16)
    let r₁ := b - 4*a
    let r₂ := 2*c - 3*b
    let r₃ := 3*b - 2*c
    let r₄ := 4*a - b
    (r₁, r₂, r₃, r₄) = (-t, 3*t, -3*t, t) ∧
    4*c - 6*b = 2*r₂ ∧ 6*b - 4*c = 2*r₃ ∧
    (|r₁| ≤ 1/8 ∧ |r₄| ≤ 1/8 ↔ |t| ≤ 1/8) ∧
    (|r₁| ≤ 1/8 ∧ |r₂| ≤ 1/8 ∧ |r₃| ≤ 1/8 ∧ |r₄| ≤ 1/8 ↔ |t| ≤ 1/24) := by
  intro a b c r₁ r₂ r₃ r₄
  have e₁ : r₁ = -t := by unfold r₁ b a; ring
  have e₂ : r₂ = 3*t := by unfold r₂ c b; ring
  have e₃ : r₃ = -3*t := by unfold r₃ b c; ring
  have e₄ : r₄ = t := by unfold r₄ a b; ring
  refine ⟨by rw [e₁,e₂,e₃,e₄], by unfold r₂; ring, by unfold r₃; ring, ?_, ?_⟩
  · simp [e₁, e₄]
  · rw [e₁, e₂, e₃, e₄, abs_neg, neg_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
    constructor
    · rintro ⟨_, _, _, _⟩
      linarith
    · intro _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

example :
    let s₁ := curve (4/64) (6/64^2) (4/64^3) (1/64^4)
    let s₂ := curve ((4/3)/64) (6/64^2) ((4/3)/64^3) (1/64^4)
    s₁ 64 = 1/2 ∧ s₂ 64 = 1/2 ∧ s₁ 32 = 1/3 ∧ s₂ 32 = 53/163 := by
  norm_num [curve]

example {x z a b c d y₀ y₁ y₂ y₃ y₄ N : ℝ} (hx : 0 ≤ x) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : 4*(y₀+y₁+y₂+y₃+y₄) = N)
    (h₁ : z*y₁ = x*a*y₀) (h₂ : z*a*y₂ = x*b*y₁)
    (h₃ : z*b*y₃ = x*c*y₂) (h₄ : z*c*y₄ = x*d*y₃) :
    let r := x/z
    let Z := 1 + a*r + b*r^2 + c*r^3 + d*r^4
    y₀ = (N/4)/Z ∧ y₁ = y₀*a*r ∧ y₂ = y₀*b*r^2 ∧
    y₃ = y₀*c*r^3 ∧ y₄ = y₀*d*r^4 := by
  intro r Z
  have hz' : 0 < Z := by unfold Z r; positivity
  have e₁ : y₁ = y₀*a*r := by
    apply mul_left_cancel₀ hz.ne'
    rw [h₁]
    unfold r
    field_simp

  have e₂ : y₂ = y₀*b*r^2 := by
    apply mul_left_cancel₀ (mul_pos hz ha).ne'
    rw [h₂, e₁]
    unfold r
    field_simp
  have e₃ : y₃ = y₀*c*r^3 := by
    apply mul_left_cancel₀ (mul_pos hz hb).ne'
    rw [h₃, e₂]
    unfold r
    field_simp
  have e₄ : y₄ = y₀*d*r^4 := by
    apply mul_left_cancel₀ (mul_pos hz hc).ne'
    rw [h₄, e₃]
    unfold r
    field_simp
  refine ⟨(eq_div_iff hz'.ne').mpr ?_, e₁, e₂, e₃, e₄⟩
  rw [e₁, e₂, e₃, e₄] at hs
  unfold Z
  linear_combination hs/4
```

**適用邊界**　氧壓由外界持定，總氧量按固定體積及容量換算，沒有封閉外界氧庫的收支假設。五態只代表有效位點的四聚體當量，不識別實際單鏈排列、反應速率、混合材料比例、病人親和力或浮點誤差。以總位點替代仍有功能的位點會改變實量尺度。

## 第一百批預作清單

固定一個紅血球相的氫濃度 H 與溶解 CO₂ 濃度 D。兩個條件態分別為去氧態與氧合態。每態端胺的游離、質子化及氨基甲酸鹽分率 z、a、c 之和為 1，另有一個獨立質子位點占比 u。三式為 Ka·a=H·z、Kc·D·z=H·c、Kb·u=H·(1−u)。給定混合權重 W，觀察值為 (1−W)·去氧態值 + W·氧合態值。W 是端基混合權重，未假定等於血液氧飽和度。

- NSForge infer 預檢摘要 `7f9ff9208a4413ab62408fb58c27e0f0fdb13fc8707feb394e33a014008f9e74`。合成例 H=40 nmol/L，D=1 mmol/L，W=1/2。兩態各 z=u=1/2、a,c≥1/8，混合後 a=c=1/4，無法識別哪一態 c 較大。兩態固定 Ka=80、Kc=20、Kb=40（Ka、Kb 用 nmol/L，Kc 用 nmol/mmol）時各 a=c=1/4。將 c 改為 3/8、1/8，兩個 a 對調，混合碳與質子電荷貢獻均不變。查同權重再量的限制、獨立純態讀值及不同權重下能否重建。變動權重時須保持純態條件，不能把不同溫度或 pH 當成同一組未知數。
- 查重版 `574684b97053daa02ff1b679871ed2621ccca21b` 的 lean/FluidKinetics.lean 已有 ThermalCarbamate.site_constants、退化情形、counterexample 的等權交換性與 HemeWeight.mix_bounds、identify_weights、singular_ambiguity。兩權重取 (1−W,W) 可直接沿用線性辨識定理。NSForge 已有 thermal-carbamate、heme-weight。只補混合識別、反例、電荷與碳分項，分辨兩相每公升水與每公升全血。限條件平衡，未從此推出有限水合、交換速率、人體常數或全血酸鹼診斷。

### 第一百批處置與重播

**等權混合可同時掩蓋兩態的端胺誤差和碳分配誤差。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/9f451f4a3fc7ce673d045094b7db53a7c4d32eb7/examples/infer/carbamate.json)與上列摘要相同，尚未加入固定常數的三式。`nsforge infer` 對去氧態 c 是否較大回傳 `underdetermined`，見證為 (3/8,1/8) 與 (1/4,1/4)。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/9f451f4a3fc7ce673d045094b7db53a7c4d32eb7/tests/test_carbamate_inference.py)另查純態補測、同權重矛盾、固定常數與可變常數。

- **兩次量測。** 第一、二例把 [HemeWeight.identify_weights 與 singular_ambiguity](https://github.com/u9401066/nsforge-lean4-bridge/blob/574684b97053daa02ff1b679871ed2621ccca21b/lean/FluidKinetics.lean#L3775-L3815) 的兩列係數取 (1−w,w)、(1−v,v)，其餘貢獻為零。行列式 v−w。權重不同時，同一觀測項的兩個純態分率可從兩筆相容讀值反解。重複權重無法保證唯一，若讀值相異則無解。第三例用 `FetalSaturation.mix_bounds` 及 [ThermalCarbamate.counterexample](https://github.com/u9401066/nsforge-lean4-bridge/blob/574684b97053daa02ff1b679871ed2621ccca21b/lean/FluidKinetics.lean#L5826-L5853) 核對 W=0、1 各自僅讀出一態，W=1/2 時互換兩態不影響觀察值。
- **常數是否相同？** 第四、五例用 [site_constants](https://github.com/u9401066/nsforge-lean4-bridge/blob/574684b97053daa02ff1b679871ed2621ccca21b/lean/FluidKinetics.lean#L5719-L5748) 及 `degenerate`。合成條件下任一 c∈[1/8,3/8] 皆能取 a=1/2−c，得到唯一對應 (Ka,Kc,Kb)=(20/a,80c,40)。c 依序為 1/8、1/4、3/8 時，常數為 (160/3,10,40)、(80,20,40)、(160,30,40)。若 H、z 正而 D=0，則 c=0 且此式不識別 Kc。若再要求 D、Kc 正，則 c 不可能為零。
- **逐態殘差。** 第六例證兩態若都用 (80,20,40)，即使未先指定 z、u，各態也只能有 z=u=1/2、a=c=1/4。第七例取 c 去氧、氧合分別為 1/4+t、1/4−t，兩個 a 反向變動，|t|≤1/8。去氧態三式左減右為 (−80t,−40t,0) nmol/L，氧合態相反。t=1/8 時兩態各有兩項不符，按半權混合後三項全零。此錯置無法作為同一組常數的另一個平衡解。
- **補測的可行域。** 第八例固定第一筆半權混合讀值為 1/4。改用 W≠1/2、讀得 y，當且僅當 |y−1/4|≤|1−2W|/8 時存在唯一可行 t=(y−1/4)/(1−2W)。W=1/4 時 y=3/16、1/4、5/16 分別給 t=−1/8、0、1/8，僅最後一個支持嚴格大於。W 越接近半權，讀值偏差對 t 的影響越大。
- **位點與電荷。** 第九例以每公升全血 N mmol 端基計。令 M 表示按 W 混合後再乘 N，X=M(c)、A=M(a)、U=M(u)。M(z)+A+X=N，獨立質子位點不納入此和。只有 X 含這筆碳，對負電荷大小的有號貢獻為 X−A−U。若 N=0，實量全為零。合成例 N=8、W=1/2 時，X=2、A=2、U=4 mmol/L 全血，電荷項為 −4 mEq/L，均與 t 無關。
- **兩相換算。** 第十、十一例令 wp、wr 為每公升全血的血漿水、細胞水公升數。dp、dr 與 bp、br 分別為各相每公升水的溶解 CO₂ 和碳酸氫鹽，n 是每公升細胞水的端基量，wr·n=N。故 T=wp(dp+bp)+wr(dr+br)+X。取合成血紅素 14.34496 g/dL、紅血球內濃度 35.8624 g/dL，兩相水比例 0.90、0.75，得 wp=0.54、wr=0.30。以 1.25 mL/g 和 22.414 mL/mmol 換算 N=8。兩相各取 D=0.025×40=1、B=800D/40=20 mmol/L 相水，得 T=19.64 mmol/L 全血。CO₂ 另取 22.26 mL/mmol，含量 0.4371864 mL/mL，100 mL 對應 1.964 mmol 或 43.71864 mL STPD。

已查臨床索引、清冊、外部候選與 Mathlib。以下十一例存成 `/tmp/carbamate.lean`，在上述固定版 Bridge 執行 `{ sed -n '1,2p;5p;719,736p;773p;777,806p;818p;1347,1372p;1389p;3683,3691p;3775,3815p;5709,5748p;5777,5855p' lean/FluidKinetics.lean; cat /tmp/carbamate.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {w v : ℝ} (hn : v ≠ w) (x y s t : ℝ) :
    ((1-w)*x + w*y = s ∧ (1-v)*x + v*y = t) ↔
    x = (s*v-w*t)/(v-w) ∧ y = ((1-w)*t-s*(1-v))/(v-w) := by
  have det : (1-w)*v-w*(1-v) = v-w := by ring
  have hd : (1-w)*v-w*(1-v) ≠ 0 := det.symm ▸ sub_ne_zero.mpr hn
  simpa only [HemeWeight.NSForgeExport.value, mul_zero, sub_zero, add_zero, det] using
    HemeWeight.identify_weights hd 0 0 s t x y

example {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    ∃ x y : ℝ, x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
      (x, (0 : ℝ)) ≠ (0, y) ∧ (1-w)*x = w*y := by
  have hu : 1-w ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
  obtain ⟨x, y, hx, hy, hne, he, _⟩ :=
    HemeWeight.singular_ambiguity hu hw hu hw (by ring) 0 0
  exact ⟨x, y, hx, hy, hne, by simpa [HemeWeight.NSForgeExport.value] using he⟩

example {x y w : ℝ} (hx : x ∈ Set.Icc (1/8) (3/8)) (hy : y ∈ Set.Icc (1/8) (3/8))
    (hw : w ∈ Set.Icc 0 1) (he : (1-1/2)*x + (1/2)*y = 1/4) :
    let t := (1-w)*x+w*y
    x+y = 1/2 ∧ t ∈ Set.Icc (1/8) (3/8) ∧ t-1/4 = (w-1/2)*(y-x) ∧
    (w = 0 → t = x) ∧ (w = 1 → t = y) ∧
    FetalSaturation.NSForgeExport.value y x (1/2) = 1/4 := by
  intro t
  have hb : ∀ z : ℝ, z ∈ Set.Icc (1/8) (3/8) → z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro z ⟨_, _⟩
    exact ⟨by linarith, by linarith⟩
  have h (f : ℝ) (hf : f ∈ Set.Icc 0 1) :
      FetalSaturation.NSForgeExport.admissible x y f :=
    ⟨(hb x hx).1, (hb x hx).2, (hb y hy).1, (hb y hy).2, hf⟩
  obtain ⟨eq, bt, _, e₀, e₁⟩ := FetalSaturation.mix_bounds (h w hw)
  change FetalSaturation.NSForgeExport.value x y w = t at eq
  obtain ⟨_, _, _, _, _, _, swap⟩ := ThermalCarbamate.counterexample
  refine ⟨by linarith, ?_, ?_, fun z => eq.symm.trans (e₀ z), fun z => eq.symm.trans (e₁ z), ?_⟩
  · rw [← eq]
    exact ⟨(le_min hx.1 hy.1).trans bt.1, bt.2.trans (max_le hx.2 hy.2)⟩
  · unfold t
    linear_combination he
  · rw [← swap x y (hb x hx) (hb y hy)]
    exact (show FetalSaturation.NSForgeExport.value x y (1/2) = (1-1/2)*x + (1/2)*y
      from (FetalSaturation.mix_bounds (h (1/2) ⟨by norm_num, by norm_num⟩)).1).trans he

example {c : ℝ} (hc : c ∈ Set.Icc (1/8) (3/8)) :
    let a := 1/2-c
    ∀ A C B : ℝ, A*a = 40*(1/2) ∧ C*(1*(1/2)) = 40*c ∧ B*(1/2) = 40*(1-1/2) ↔
      A = 20/a ∧ C = 80*c ∧ B = 40 := by
  intro a
  obtain ⟨hl, hu⟩ := hc
  have he := (ThermalCarbamate.site_constants (H := 40) (D := 1) (z := 1/2) (u := 1/2)
    (a := a) (c := c) (by norm_num) (by norm_num) (by norm_num) (by unfold a; linarith)
    (by linarith) (by unfold a; ring) ⟨by norm_num, by norm_num⟩).2.2.2.1
  simpa only [show 40*(1/2 : ℝ) = 20 by norm_num,
    show 40*c/(1*(1/2)) = 80*c by ring,
    show 40*(1-(1/2 : ℝ))/(1/2) = 40 by norm_num] using he

example {H z K : ℝ} (hh : 0 < H) (hz : 0 < z) (hk : 0 < K) (D : ℝ) :
    (∀ c, K*(0*z) = H*c ↔ c = 0) ∧ (0 < D → K*(D*z) ≠ H*0) := by
  obtain ⟨az, ac, _⟩ := ThermalCarbamate.degenerate hh hz hk
  exact ⟨fun c => az c K, fun hd he => hk.ne' ((ac D K hd).mp he)⟩

example {z a c u : ℝ} :
    (z+a+c = 1 ∧ 80*a = 40*z ∧ 20*(1*z) = 40*c ∧ 40*u = 40*(1-u)) ↔
      z = 1/2 ∧ a = 1/4 ∧ c = 1/4 ∧ u = 1/2 := by
  constructor
  · rintro ⟨_, _, _, _⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

example (t : ℝ) :
    let c := fun v : ℝ => 1/4+v
    let a := fun v : ℝ => 1/4-v
    let r := fun v : ℝ => (80*a v - 40*(1/2), 20*(1*(1/2)) - 40*c v, (40 : ℝ)*(1/2)-40*(1-1/2))
    let m := fun w : ℝ => (1-w)*c t+w*c (-t)
    (c t ∈ Set.Icc (1/8) (3/8) ↔ |t| ≤ 1/8) ∧ (c t > c (-t) ↔ t > 0) ∧
    m (1/2) = 1/4 ∧ m (1/4) = 1/4+t/2 ∧
    8*((a t+a (-t))/2) = 2 ∧ 8*m (1/2) = 2 ∧
    8*(m (1/2)-(a t+a (-t))/2-1/2) = -4 ∧
    r t = (-80*t, -40*t, 0) ∧ r (-t) = (80*t, 40*t, 0) := by
  dsimp only
  refine ⟨?_, ?_, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
  · rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> intro <;> linarith
  all_goals simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩

example {w : ℝ} (hw : w ≠ 1/2) (y : ℝ) :
    (∃! t : ℝ, |t| ≤ 1/8 ∧ (1-w)*(1/4+t)+w*(1/4-t) = y) ↔
      |y-1/4| ≤ |1-2*w|/8 := by
  have hn : 1-2*w ≠ 0 := by intro h; apply hw; linarith
  have he (t : ℝ) : (1-w)*(1/4+t)+w*(1/4-t) = y ↔ t = (y-1/4)/(1-2*w) := by
    rw [eq_div_iff hn]
    constructor <;> intro h <;> linarith
  simp_rw [he]
  have b : |(y-1/4)/(1-2*w)| ≤ 1/8 ↔ |y-1/4| ≤ |1-2*w|/8 := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hn)]
    ring_nf
  constructor
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    exact b.mp ht
  · exact fun h => ⟨_, ⟨b.mpr h, rfl⟩, fun _ ht => ht.2⟩

example {z₀ a₀ c₀ u₀ z₁ a₁ c₁ u₁ : ℝ} (w N : ℝ)
    (h₀ : z₀+a₀+c₀ = 1) (h₁ : z₁+a₁+c₁ = 1) :
    let M := fun x y : ℝ => N*((1-w)*x+w*y)
    M z₀ z₁ + M a₀ a₁ + M c₀ c₁ = N ∧
    M c₀ c₁ - M a₀ a₁ - M u₀ u₁ = M (c₀-a₀-u₀) (c₁-a₁-u₁) ∧
    (N = 0 → ∀ x y, M x y = 0) := by
  intro M
  unfold M
  refine ⟨?_, by ring, by intro h; simp [h]⟩
  linear_combination N*(1-w)*h₀ + N*w*h₁

example {wp wr dp dr bp br n N c V : ℝ} (hn : wr*n = N) :
    let T := wp*dp + wr*dr + wp*bp + wr*br + N*c
    T = wp*(dp+bp) + wr*(dr+br+n*c) ∧
    (V/1000*T)*22.26 = V*(22.26*T/1000) := by
  intro T
  refine ⟨?_, by ring⟩
  unfold T
  rw [← hn]
  ring

example :
    let hct : ℝ := 14.34496/35.8624
    let N : ℝ := 10*14.34496*1.25/22.414
    let wp := (1-hct)*0.9
    let wr := hct*0.75
    let D : ℝ := 0.025*40
    let B := 800*D/40
    let X := N*(1/4)
    let T := wp*D + wr*D + wp*B + wr*B + X
    N = 8 ∧ wp = 0.54 ∧ wr = 0.30 ∧ D = 1 ∧ wp*B = 10.8 ∧ wr*B = 6 ∧
    X = 2 ∧ T = 19.64 ∧ 22.26*T/1000 = 0.4371864 ∧
    100*T/1000 = 1.964 ∧ 100*(22.26*T/1000) = 43.71864 := by
  norm_num
```

**適用邊界**　W 為已知混合權重，介於 0 與 1。兩筆讀值必須保持相同純態、溫度、H、D 和材料常數。各相水量只乘一次。這是條件快照，未證成封閉碳庫、完整酸鹼平衡、有限接觸時間下的反應進度、人體常數或臨床容許。

## 第一百零一批預作清單

合成反應池內有母藥 P、丙烯酸酯中間物 A、醇中間物 B、已形成的 laudanosine L，單位 µmol。每窗實送 D、母藥 Hofmann 反應 H、其他母藥移出 N、中間物水解 J、兩個次級出口 X、Y 皆非負。P₁=P₀+D−H−N，A₁=A₀+H−J−X，B₁=B₀+J−Y，L₁=L₀+H+X+Y。母藥及移出母藥各帶兩個結構單元，其餘各一。N 未指定代謝去向。

- NSForge infer 預檢摘要 `57b1a02d53cc97170d2c97e4675e4e95e41b1d81b50b9de2376cbd619030db7d`。若 P₀+D=12，其他起量為零，四個末量依序為 4、1、1、6，則 H=N=4、X=3−J、Y=J−1。查 X>Y 的嚴格界與補測 J 的可行域。固定四個末量及結構單元收支，仍能把次級出口的順序反轉。
- 固定每窗長度、溫度、pH 與材料，五個無量綱負荷依序為 h、n、e、x、y，出口皆以供體末量乘負荷計算。取 h=n=1、e=3/2 或 5/2、x=3−e、y=e−1，次窗 D=0。核 B₂=7/12+1/e 與辨識限制。若已給定各負荷，另驗用五筆實際出口和末量逐式核對能否抓出錯置。供體末量為零時不能反推負荷。
- 查重版 `3d2f7322e093ef35958bb167598f99c27f42e89a` 的 lean/FluidKinetics.lean 已有 IntermediateHydrolysis.transfer、unit_balance、stored_only 和 MixedLevel.competing_exits，NSForge 已有 intermediate-hydrolysis。直接重用這些單窗結果。只處理反應池及合成量的辨識，不推定完整元素、電荷、酵素動力學或人體清除。

### 第一百零一批處置與重播

**四個末庫加結構單元總帳，仍不足以判定哪個次級出口較大。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/cc10f5b5cbf102ed814d471b5858028afdd1f4ab/examples/infer/hydrolysis.json)的摘要與清單相符。執行 `nsforge infer`，X>Y 為 `underdetermined`。見證 (J,X,Y)=(1,2,0) 與 (2,1,1) 都滿足觀察值。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/cc10f5b5cbf102ed814d471b5858028afdd1f4ab/tests/test_hydrolysis_inference.py)另用既有 [J 的符號推導](https://github.com/u9401066/nsforge-mcp/blob/cc10f5b5cbf102ed814d471b5858028afdd1f4ab/examples/formal/intermediate-hydrolysis.json)核對第二個時窗。以下量以 µmol 記，負荷為無量綱。

- **守恆能推回什麼？** 第一例的 P、A、B、L 代表四庫各自的變化量。已知同窗實送 D，則 H=(ΔA+ΔB+ΔL)/2，N=D−ΔP−H。要求 H、N 非負，水解量 J 可取 [max(0,ΔB), H−ΔA] 任意值，X=H−ΔA−J、Y=J−ΔB。區間為空便不相容。這是僅用四式與通量非負時的充要條件，仍須另查實際庫存與反應條件。
- **補一條出口。** 第二例代入清單的合成量。H=N=4、X=3−J、Y=J−1。故量到 J、X、Y 任一項即決定其餘兩項。J 在 [1,2) 時支持 X>Y，J=2 時同量，J 在 (2,3] 時順序反轉，0 或 4 均不相容。2×12=2×(4+N)+1+1+6 對整段成立。N 攜出的兩個結構單元不可遺漏。
- **可達性與第二窗。** 第三、四例用 [IntermediateHydrolysis.transfer、unit_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/3d2f7322e093ef35958bb167598f99c27f42e89a/lean/FluidKinetics.lean#L4387-L4442)，沿用 `MixedLevel.competing_exits` 的隱式分帳。匯出的參數依序是 A₀、e、h、n、P₀+D、x。令 h=n=1、x=3−e、y=e−1，任意 e∈[1,3] 皆能達到相同的第一窗末庫 (4,1,1,6)，五路通量為 (4,4,e,3−e,e−1)。保持負荷不變，下一步不補母藥，則 P₂=4/3、A₂=7/12、B₂=7/12+1/e。第五例證明僅在 B₂∈[11/12,19/12] 時存在唯一可行 e=1/(B₂−7/12)。
- **其他兩窗設計。** 第六例只借用 [HemeWeight.identify_weights](https://github.com/u9401066/nsforge-lean4-bridge/blob/3d2f7322e093ef35958bb167598f99c27f42e89a/lean/FluidKinetics.lean#L3775-L3793) 的實數線性式，兩列取 (A₁,−B₁)、(A₂,−B₂)。相同負荷時各步 ΔBᵢ=Aᵢe−Bᵢy，行列式 B₁A₂−A₁B₂ 非零便能反解 e、y。若只知兩個速率恆定，窗長各自為正，可改以 ΔBᵢ/Δtᵢ 反解速率。兩列成比例不保證識別，近奇異亦不保證穩定。這裡每窗恰為一個後向 Euler 步。多步窗若有共同速率，需改用各步末供體量乘步長後求和。
- **零供體與上限。** 第七、八例核對出口 q=kM，M 為供體末量。若 M>0，則 k=q/M。若 M=0，q 必為零，不能由此辨識 k。給定 0≤k≤K，非負 M 的精確可行條件為 0≤q≤KM。第九例用 [stored_only](https://github.com/u9401066/nsforge-lean4-bridge/blob/3d2f7322e093ef35958bb167598f99c27f42e89a/lean/FluidKinetics.lean#L4446-L4456) 區分空母藥庫和空水解供體。即使母藥為零，A₀>0、e>0 仍有 J>0。
- **固定負荷查錯置。** 第十例核對 e=3/2、5/2 時 B₂ 依次為 5/4、59/60。若負荷確定為第一組，卻報第二組第一步通量，以實報量減負荷乘供體末量，母藥兩項皆為零，J、X、Y 三項依序為 1、−1、1。這組讀值能通過四庫及單元收支，無法通過五路逐筆核對。

已查臨床索引、清冊、外部候選及 Mathlib。將以下十例存成 `/tmp/hydrolysis.lean`，於上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;719,736p;761,773p;1180,1200p;3683,3691p;3775,3793p;3815p;4374,4458p' lean/FluidKinetics.lean; cat /tmp/hydrolysis.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。原 `transfer` 證明保留一處可簡化戰術串接的提示。

```lean
example (P A B L D H N J X Y : ℝ) :
    (P = D-H-N ∧ A = H-J-X ∧ B = J-Y ∧ L = H+X+Y ∧
      0 ≤ H ∧ 0 ≤ N ∧ 0 ≤ J ∧ 0 ≤ X ∧ 0 ≤ Y) ↔
    (H = (A+B+L)/2 ∧ N = D-P-H ∧ 0 ≤ H ∧ 0 ≤ N ∧
      J ∈ Set.Icc (max 0 B) (H-A) ∧ X = H-A-J ∧ Y = J-B) := by
  rw [Set.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨_, _, _, _, hh, hn, hj, _, _⟩
    exact ⟨by linarith, by linarith, hh, hn, ⟨⟨hj, by linarith⟩, by linarith⟩,
      by linarith, by linarith⟩
  · rintro ⟨_, _, hh, hn, ⟨⟨hj, _⟩, _⟩, _, _⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, hh, hn, hj,
      by linarith, by linarith⟩

example {H N J X Y : ℝ} (hp : 12-H-N = 4) (ha : H-J-X = 1) (hb : J-Y = 1)
    (hl : H+X+Y = 6) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    H = 4 ∧ N = 4 ∧ J ∈ Set.Icc 1 3 ∧ X = 3-J ∧ Y = J-1 ∧
    (X > Y ↔ J < 2) ∧ (X = Y ↔ J = 2) ∧ 2*12 = 2*(4+N)+1+1+6 := by
  refine ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith,
    ?_, ?_, by linarith⟩
  all_goals constructor <;> intro <;> linarith

open IntermediateHydrolysis

example {e : ℝ} (he : e ∈ Set.Icc 1 3) :
    let P := parentPool 12 1 1
    let A := (0+1*P)/(1+(e+(3-e)))
    let J := NSForgeExport.value 0 e 1 1 12 (3-e)
    let B := (0+J)/(1+(e-1))
    let L := 0+1*P+(3-e)*A+(e-1)*B
    P = 4 ∧ A = 1 ∧ J = e ∧ B = 1 ∧ L = 6 ∧
    (1*P, 1*P, J, (3-e)*A, (e-1)*B) = (4, 4, e, 3-e, e-1) := by
  intro P A J B L
  have ep := lt_of_lt_of_le zero_lt_one he.1
  have hx := sub_nonneg.mpr he.2
  have h : NSForgeExport.admissible 0 e 1 1 12 (3-e) :=
    ⟨by norm_num, le_rfl, zero_le_one, zero_le_one, ep.le, hx, by positivity⟩
  have hp : P = 4 := by norm_num [P, parentPool]
  have ha : A = 1 := by unfold A; rw [hp]; ring
  have hj : J = e := (transfer h).2.trans (by change e*A = e; rw [ha, mul_one])
  have hb : B = 1 := by unfold B; rw [hj, zero_add, show 1+(e-1) = e by ring, div_self ep.ne']
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩ :=
    unit_balance h (B := 0) le_rfl (L := 0) le_rfl (sub_nonneg.mpr he.1)
  change 2*12+0+0+0 = 2*(P+1*P)+A+B+L at hu
  exact ⟨hp, ha, hj, hb, by linarith only [hu,hp,ha,hb], by simp [hp,ha,hj,hb]⟩

example {e : ℝ} (he : e ∈ Set.Icc 1 3) :
    let P := parentPool 4 1 1
    let A := (1+1*P)/(1+(e+(3-e)))
    let J := NSForgeExport.value 1 e 1 1 4 (3-e)
    let B := (1+J)/(1+(e-1))
    P = 4/3 ∧ A = 7/12 ∧ J = e*(7/12) ∧ B = 7/12+1/e ∧
    A*e - B*(e-1) = B-1 ∧ e = 1/(B-7/12) := by
  intro P A J B
  have ep := lt_of_lt_of_le zero_lt_one he.1
  have hx := sub_nonneg.mpr he.2
  have h : NSForgeExport.admissible 1 e 1 1 4 (3-e) :=
    ⟨by norm_num, zero_le_one, zero_le_one, zero_le_one, ep.le, hx, by positivity⟩
  have hp : P = 4/3 := by norm_num [P, parentPool]
  have ha : A = 7/12 := by unfold A; rw [hp]; ring
  have hj : J = e*(7/12) :=
    (transfer h).2.trans (by change e*A = _; rw [ha])
  have hb : B = 7/12+1/e := by
    unfold B
    rw [hj, show 1+(e-1) = e by ring]
    field_simp
    ring
  refine ⟨hp, ha, hj, hb, ?_, ?_⟩
  · rw [ha, hb]
    field_simp
    ring
  · rw [hb, add_sub_cancel_left, one_div, one_div, inv_inv]

example (B : ℝ) :
    (∃! e : ℝ, e ∈ Set.Icc 1 3 ∧ B = 7/12+1/e) ↔ B ∈ Set.Icc (11/12) (19/12) := by
  have inv {e : ℝ} (he : 0 < e) (hb : B = 7/12+1/e) : e = 1/(B-7/12) := by
    rw [hb, add_sub_cancel_left, one_div, one_div, inv_inv]
  constructor
  · rintro ⟨e, ⟨⟨h,h'⟩, eq⟩, _⟩
    have hp := lt_of_lt_of_le zero_lt_one h
    exact ⟨by linarith [one_div_le_one_div_of_le hp h'],
      by linarith [one_div_le_one_div_of_le zero_lt_one h]⟩
  · rintro ⟨h, h'⟩
    have hp : 0 < B-7/12 := by linarith
    refine ⟨1/(B-7/12), ⟨⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [one_div, one_div, inv_inv]; ring
    · exact fun _ he => inv (lt_of_lt_of_le zero_lt_one he.1.1) he.2

example (A₁ B₁ A₂ B₂ s t e y : ℝ) (hd : B₁*A₂-A₁*B₂ ≠ 0) :
    let d := B₁*A₂-A₁*B₂
    (A₁*e-B₁*y = s ∧ A₂*e-B₂*y = t) ↔
    e = (B₁*t-s*B₂)/d ∧ y = (A₁*t-s*A₂)/d := by
  intro d
  have eq : A₁*(-B₂)-(-B₁)*A₂ = d := by unfold d; ring
  have h := HemeWeight.identify_weights (eq.symm ▸ hd : A₁*(-B₂)-(-B₁)*A₂ ≠ 0) 0 0 s t e y
  simp only [HemeWeight.NSForgeExport.value, mul_zero, sub_zero, add_zero, eq,
    show s*(-B₂)-(-B₁)*t = B₁*t-s*B₂ by ring] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h

example {M q k : ℝ} :
    (M = 0 → (q = k*M ↔ q = 0)) ∧
    (0 < M → (q = k*M ↔ k = q/M)) := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  rw [eq_div_iff h.ne', eq_comm]

example {M K : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (q : ℝ) :
    (∃ k ∈ Set.Icc (0 : ℝ) K, q = k*M) ↔ q ∈ Set.Icc 0 (K*M) := by
  constructor
  · rintro ⟨k, ⟨hn, hu⟩, rfl⟩
    exact ⟨mul_nonneg hn hm, mul_le_mul_of_nonneg_right hu hm⟩
  · rintro ⟨hn, hu⟩
    rcases hm.eq_or_lt with he | hp
    · rw [← he, mul_zero] at hu
      exact ⟨0, ⟨le_rfl, hk⟩, by rw [zero_mul]; exact le_antisymm hu hn⟩
    · exact ⟨q/M, ⟨div_nonneg hn hm, (div_le_iff₀ hp).mpr hu⟩, (div_mul_cancel₀ _ hp.ne').symm⟩

example {A e n x : ℝ} (ha : 0 < A) (he : 0 < e) (hn : 0 ≤ n) (hx : 0 ≤ x) :
    0 < NSForgeExport.value A e 0 n 0 x ∧ NSForgeExport.value A 0 0 n 0 x = 0 := by
  obtain ⟨_, _, pos, zero⟩ := stored_only (P := 0) le_rfl ha hn he hx
  exact ⟨pos, zero A 0 n 0 x⟩

example :
    let r := fun J : ℝ => (J-(3/2)*1, (3-J)-(3/2)*1, (J-1)-(1/2)*1)
    7/12+1/(3/2 : ℝ) = 5/4 ∧ 7/12+1/(5/2 : ℝ) = 59/60 ∧
    r (3/2) = (0,0,0) ∧ r (5/2) = (1,-1,1) := by
  norm_num
```

**適用邊界**　只核指定反應池與兩種計數單元。假如中間物或 L 有額外來源、分布或清除，須先重列收支。沒有從末庫推定身體條件、完整元素和電荷、實際酵素活性或臨床劑量。

## 第一百零二批預作清單

兩個等價 GABA 位點、一個互斥的調節位點、開閉兩構形。在固定游離濃度 G、M、F 下，依構形 o、s，已結合的 GABA 數 j=0、1、2，以及空位 e、midazolam m、flumazenil f 分成 18 組。構形權重 λ 分別為 1、L，重數 c=(1,2,1)。各組未歸一權重 λ·cⱼ·(G/KG)ʲ·h，h 依調節位點為 1、M/KM、F/KF。KG 和 KM 隨構形而異，KF 共用。保持正解離常數與非負自由濃度。

- NSForge infer 預檢摘要 `01bf91556dd3e1fcf44916c3f76ea0680f980381d76a9a778c1de8981566704c`。G=M=F=1 µM，各 Kd=1 µM，L=1。給定 18 個非負分率及所有兩兩邊際，各邊際取平衡解 p=cⱼ/24 的值。再固定 24o1m=24o1f=2、24o0e=1，詢問 24o0m=1，仍未定。令 t=24o0m−1，查開構形矩陣 [[1,1+t,1−t],[2,2,2],[1,1−t,1+t]]/24、閉構形換成 −t，核全解區間、正反例、補測與退化情形。
- 查重版 `da1fe3f372269bf9431d50877d4036285a6a4222` 的 lean/FluidKinetics.lean 中 DivalentSites.sites 和 UnboundFraction.as_level 已有互斥配分及兩權重歸一。另查 NSForge gaba-gate。補兩個等價位點的重數、構形比例、開態總和、各項交叉乘積與混合邊際反例。用平衡比值檢查 12 條 GABA、12 條調節及 9 條構形關係，不據此推定速率、有限藥物耗損或病人反應。

### 第一百零二批處置與重播

**所有二維邊際吻合，仍可能同時錯配 GABA 結合、調節配體和構形。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/9014165d0d8c186151c1394bba2c5d042b1bac6d/examples/infer/gaba-states.json)與上列摘要相同。執行 `nsforge infer`，24o0m=1 為 `underdetermined`，兩組正內點見證分別取 t=0 和 t=1/2。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/9014165d0d8c186151c1394bba2c5d042b1bac6d/tests/test_gaba_states_inference.py)以精確矩陣核對 21 條邊際式的秩為 14，加三個指定格後升至 17。此線性問題尚未假定各邊已達平衡。

- **一列、一欄。** 第一例把 [DivalentSites.sites](https://github.com/u9401066/nsforge-lean4-bridge/blob/da1fe3f372269bf9431d50877d4036285a6a4222/lean/FluidKinetics.lean#L3245-L3254) 的兩種配體映為 M、F，以每列空格 v 乘 1+M/KM+F/KF 作該列總分率。空位共用，M、F 互斥。每構形各三列，故有 12 條調節式 KM·pₘ=M·pₑ、KF·p_f=F·pₑ。第二例沿 GABA 數讀一欄，v 是該欄零結合格。兩個等價位點給 (v,2vg,vg²)，g=G/KG，故 KG·p₁=2G·p₀、2KG·p₂=G·p₁。兩構形各三欄，共 12 條。兩類殘差都以 µM 表示。交叉式只乘濃度，自由配體為零時相應結合分率為零。
- **整體歸一。** 第三例逐構形加總九格，得 λ(1+g)²(1+m+f)/Z，其中 m=M/KM、f=F/KF，λ 為 1 或 L>0。第四例以 [UnboundFraction.as_level](https://github.com/u9401066/nsforge-lean4-bridge/blob/da1fe3f372269bf9431d50877d4036285a6a4222/lean/FluidKinetics.lean#L789-L806) 對應 [gaba-gate](https://github.com/u9401066/nsforge-mcp/blob/9014165d0d8c186151c1394bba2c5d042b1bac6d/examples/formal/gaba-gate.json) 的 kd=O、free=S，O、S 為已含 λ 的開、閉權重，Z=S+O。18 格合計為 1，兩構形的精確分率均正。
- **九條構形式。** 第五例令 Ko、Ks 為兩構形 KG，Ro、Rs 為兩構形 KM，所有濃度及 K 先取相對 1 µM 的數值。i 只在 m 欄為 1，其他欄為 0。對每一格有 KsʲRsⁱpₛ=L KoʲRoⁱpₒ。共同因子 C 含重數和 1/Z，在 f 欄另含共用的 F/KF。無需除以任何自由濃度或狀態分率。
- **完整可行域。** 第六例令 a 至 i 依列排列為 24 倍的開構形格，用三個已知格與行列和消去。第七例核對所有行列和及配對式，任一格從 cⱼ 增加 r，閉構形同一格就減少 r。故清單中的 t 參數涵蓋全部解，非負等價於 −1≤t≤1，嚴格正等價於 −1<t<1。48o0m=n 時 t=n/2−1，正好 0≤n≤4 可行。其中任一構形的 j=0 或 2、調節位為 m 或 f 共八格，其值各自足以決定 t。其餘十格保持常數。這個單格結論需要原先的三筆指定讀值。
- **相消反例。** 第八例在單位濃度、單位解離常數和 L=1 的條件下，開態 m 欄的兩個 GABA 殘差都是 −t/12，開態第零列 m 格的調節殘差為 t/24，該格構形殘差為 −t/12。對應的 f 格各自相反，其餘格按 0、t、−t 代入。三類各自加總都為零，然而 t≠0 時每一類均有失配。補驗 o0m=o0e 即迫使 t=0。t=1/2 的正內點有相同開態比例 1/2、平均 GABA 結合數 1、調節三項各 1/3，卻無法滿足這組固定常數的平衡式。
- **反推條件。** 第九例取 (G,M,F)=(2,3,1)、兩個 KG 為 (1,2)、兩個 KM 為 (3,6)、KF=2，濃度單位均 µM。L=3 時 O=45/2、S=24，開態比例 15/31。第十至十二例反向用每欄兩條 GABA 式和每列調節式，由兩個零結合空格 v、u 重建其餘格。最後一例 O、S 改指未乘 λ 的兩個正配分和。由 u=Lv 與總和 vO+uS=1 得 v=1/(O+LS)>0，故 L=u/v。要從交叉式回推個別 K，須有正結合分率。配體為零時該配體的 K 不由這筆讀值決定。

已查臨床索引、清冊、外部候選及 Mathlib。`BindingVacancy.fixed_iff` 有非零暴露的動態前提，這裡僅用靜態分配。將以下十二例存成 `/tmp/gaba-states.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;390,407p;434p;571,597p;614p;719,736p;773p;777,806p;818p;1476,1499p;1521p;3218,3307p;3411p' lean/FluidKinetics.lean; cat /tmp/gaba-states.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過，既有 `sites` 證明保留一處可簡化戰術串接的提示。

```lean
example {v M F K R : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ M) (hf : 0 ≤ F)
    (hk : 0 < K) (hr : 0 < R) :
    let m := v*(M/K)
    let f := v*(F/R)
    v+m+f = v*(1+(M/K+F/R)) ∧ 0 ≤ m ∧ 0 ≤ f ∧ K*m = M*v ∧ R*f = F*v ∧
    (m = 0 ↔ v = 0 ∨ M = 0) ∧ (f = 0 ↔ v = 0 ∨ F = 0) := by
  intro m f
  let P : DivalentSites.Pool := ⟨v*(1+(M/K+F/R)), K, R, by positivity, hk, hr⟩
  obtain ⟨_, _, hd, he, _, h₁, h₂, _, hs, e₁, e₂, _⟩ := DivalentSites.sites P hm hf
  have h0 : DivalentSites.vacant P M F = v :=
    he.trans (mul_div_cancel_right₀ _ hd.ne')
  have hm' : DivalentSites.ca P M F = m := by
    unfold DivalentSites.ca
    rw [h0, mul_div_assoc]
  have hf' : DivalentSites.mg P M F = f := by
    unfold DivalentSites.mg
    rw [h0, mul_div_assoc]
  rw [hm'] at h₁
  rw [hf'] at h₂
  rw [hm', hf', h0] at hs
  rw [hm', h0, mul_comm m, mul_comm v] at e₁
  rw [hf', h0, mul_comm f, mul_comm v] at e₂
  exact ⟨hs, h₁, h₂, e₁, e₂, by simp [m, hk.ne'], by simp [f, hr.ne']⟩

example {G K v : ℝ} (hg : 0 ≤ G) (hk : 0 < K) (hv : 0 ≤ v) :
    let p := 2*v*(G/K)
    let q := v*(G/K)^2
    0 ≤ p ∧ 0 ≤ q ∧ v+p+q = v*(1+G/K)^2 ∧
    K*p = 2*G*v ∧ 2*K*q = G*p ∧
    (p = 0 ↔ v = 0 ∨ G = 0) ∧ (q = 0 ↔ v = 0 ∨ G = 0) ∧
    (0 < p → K = 2*G*v/p) := by
  intro p q
  have h : K*p = 2*G*v := by unfold p; field_simp
  refine ⟨by unfold p; positivity, by unfold q; positivity, by unfold p q; ring, h, ?_,
    by simp [p,hk.ne'], by simp [q,hk.ne'], fun hp => (eq_div_iff hp.ne').mpr h⟩
  unfold p q
  field_simp

example (g m f L Z : ℝ) :
    let p := fun v : ℝ => L*v/Z
    let row := fun r : ℝ => p r + p (r*m) + p (r*f)
    row 1 + row (2*g) + row (g^2) = L*(1+g)^2*(1+(m+f))/Z := by
  dsimp only
  ring

example {O S : ℝ} (ho : 0 < O) (hs : 0 < S) :
    let gate := UnboundFraction.NSForgeExport.value S O
    gate = O/(S+O) ∧ gate ∈ Set.Ioo 0 1 ∧ 0 < S/(S+O) ∧ gate + S/(S+O) = 1 := by
  intro gate
  have hz := add_pos hs ho
  have h := (UnboundFraction.as_level (free := S) (kd := O) ⟨ho,hs.le,hz.ne'⟩).2.2.2.1
  refine ⟨rfl, ⟨h.1, (div_lt_one hz).mpr (lt_add_of_pos_left O hs)⟩, div_pos hs hz, ?_⟩
  unfold gate UnboundFraction.NSForgeExport.value
  rw [← add_div, add_comm O S, div_self hz.ne']

example {Ko Ks Ro Rs : ℝ} (ho : 0 < Ko) (hs : 0 < Ks) (hr : 0 < Ro) (ht : 0 < Rs)
    (G M C L : ℝ) (j i : ℕ) :
    let p := fun k r : ℝ => C*(G/k)^j*(M/r)^i
    Ks^j*Rs^i*(L*p Ks Rs) = L*Ko^j*Ro^i*p Ko Ro := by
  dsimp only
  simp only [div_pow]
  field_simp

example (a b c d e f g h i : ℝ)
    (r₀ : a+b+c=3) (r₁ : d+e+f=6)
    (c₀ : a+d+g=4) (c₁ : b+e+h=4) (c₂ : c+f+i=4)
    (ha : a=1) (he : e=2) (hf : f=2) :
    let t := b-1
    b = 1+t ∧ c = 1-t ∧ d = 2 ∧ g = 1 ∧ h = 1-t ∧ i = 1+t ∧ g+h+i=3 := by
  dsimp only
  exact ⟨by ring, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

example (t : ℝ) :
    let a := 1+t
    let b := 1-t
    1+a+b = 3 ∧ 2+2+2 = (6:ℝ) ∧ 1+b+a = 3 ∧ 1+2+1 = (4:ℝ) ∧
    a+2+b = 4 ∧ b+2+a = 4 ∧ (0 ≤ a ∧ 0 ≤ b ↔ t ∈ Set.Icc (-1) 1) ∧
    (0 < a ∧ 0 < b ↔ t ∈ Set.Ioo (-1) 1) ∧
    (∀ w r s : ℝ, (w+r)+s = 2*w ↔ s = w-r) ∧
    (∀ u : ℝ, a = 1+u ∨ b = 1-u → t = u) ∧
    (∀ n : ℝ, 48*(a/24) = n ↔ t = n/2-1) := by
  dsimp only
  refine ⟨by ring, by norm_num, by ring, by norm_num, by ring, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  · rw [Set.mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  · intro w r s
    constructor <;> intro <;> linarith
  · rintro u (_ | _) <;> linarith
  · intro n
    constructor <;> intro <;> linarith

example (t : ℝ) :
    let p := fun v : ℝ => (1+v)/24
    let q : ℝ := 2/24
    let G₁ := fun v => q - 2*p v
    let G₂ := fun v => 2*p (-v) - q
    let M := fun v => p v - p 0
    let L := fun v => p (-v) - p v
    G₁ t = -t/12 ∧ G₂ t = -t/12 ∧ M t = t/24 ∧ L t = -t/12 ∧
    G₁ t + G₁ (-t) = 0 ∧ G₂ t + G₂ (-t) = 0 ∧
    M t + M (-t) = 0 ∧ L t + L (-t) = 0 ∧ (p t = p 0 ↔ t = 0) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | ring1 | constructor <;> intro <;> linarith

example :
    let Z := fun g m f : ℝ => (1+g)^2*(1+(m+f))
    let O := Z (2/1) (3/3) (1/2)
    let S := 3 * Z (2/2) (3/6) (1/2)
    O = 45/2 ∧ S = 24 ∧ UnboundFraction.NSForgeExport.value S O = 15/31 := by
  norm_num [UnboundFraction.NSForgeExport.value]

example {G K v p q : ℝ} (hk : 0 < K)
    (h₁ : K*p = 2*G*v) (h₂ : 2*K*q = G*p) :
    p = 2*v*(G/K) ∧ q = v*(G/K)^2 := by
  have h : p = 2*v*(G/K) := by
    apply mul_left_cancel₀ hk.ne'
    rw [h₁]
    field_simp
  refine ⟨h, mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) hk).ne' ?_⟩
  rw [h₂,h]
  field_simp

example {K M v p : ℝ} (hk : 0 < K) (h : K*p = M*v) :
    p = v*(M/K) ∧ (0 < p → K = M*v/p) ∧ (M = 0 → p = 0) := by
  refine ⟨mul_left_cancel₀ hk.ne' ?_, fun hp => (eq_div_iff hp.ne').mpr h, ?_⟩
  · rw [h]
    field_simp
  · intro hm
    rw [hm, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hk.ne'

example {O S L v u : ℝ} (ho : 0 < O) (hs : 0 < S) (hl : 0 < L)
    (h : u = L*v) (ht : v*O + u*S = 1) :
    v = 1/(O+L*S) ∧ 0 < v ∧ L = u/v := by
  have hz := add_pos ho (mul_pos hl hs)
  have hv : v = 1/(O+L*S) := by
    rw [h] at ht
    apply (eq_div_iff hz.ne').mpr
    linear_combination ht
  have hp := hv.symm ▸ one_div_pos.mpr hz
  exact ⟨hv, hp, (eq_div_iff hp.ne').mpr h.symm⟩
```

**適用邊界**　18 格按等價位點的結合數分組，沒有辨識兩個 GABA 位點各自的身分。交叉式檢查條件分率，未證結合與解離速率、有限藥物庫消耗、離子通量、人體反應或浮點誤差。

## 第一百零三批預作清單

局部鈉通道的兩構形 R、H 各有未結合位點及已結合位點，單位 µmol。先按目標分率 p、時間常數 τ，在各條鏈以共同分母 τ+Δt 分別移動 R·p·Δt 及 H·(1−p)·Δt 的份額。接著從兩個已結合庫釋放 rᵢ=Bᵢuᵢ/(1+uᵢ)，uᵢ 是解離率乘步長。A、B 為釋放後兩庫可用位點，L=D+rR+rH 為可用自由藥量。k=結合率·Δt·帶電分率/體積，再結合量分別是 A、B 乘 kL/[1+k(L+A+B)]。

- 查重版 `d52a2af764b5e0bc4a16ed40bc120c5b03da9d31`。重用 lean/FluidKinetics.lean 的 PhaseTransfer.donor_bounds 及 SaturablePass.removal_bounds，分別核兩個構形方向、兩路解離、結合及同一藥物供體上界。分向量是離散步內分解，不代表量到了通道分子實際跳轉次數。
- NSForge infer 預檢摘要 `c416a6e750c607dc236b58242cbb571689da46560ba162236502fc661f3a3b9e`。四庫各 1/4，兩鏈目標 1/2，親和比 1，D=1，帶電分率 1/2，體積 1/100 L，Δt=1/4 s。兩路各自淨量為零，兩路釋放量相同，另限單路釋放 t 在 [1/16,1/8]，詢問總釋放 >3/16，仍未定。核端點及等號，解離率 4t/(1/4−t)，結合率 (2/25)t/(1/4−2t²)。只將初始可用藥 D 換為零的第二份相同製備，預期每路淨結合 −t/(1+2t+8t²)，查單調與可行範圍。只有相同起始位點和相同參數的製備可作比較。

### 第一百零三批處置與重播

**兩路淨結合都為零，仍可能有解離和再結合。** [NSForge 線性輸入](https://github.com/u9401066/nsforge-mcp/blob/157b908b631662b6bb444d37a5a19c61bcda6445/examples/infer/sodium-cycle.json)與清單摘要相符。`nsforge infer` 對總釋放量是否嚴格大於 3/16 µmol 回傳 `underdetermined`，見證為單路 t=1/8 和 3/32。後者恰為等號。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/157b908b631662b6bb444d37a5a19c61bcda6445/tests/test_sodium_cycle_inference.py)另核兩端、補測矛盾及兩份相同製備的有理式。

- **兩條閘門鏈。** 第一例用 [TissueWater.relaxation_fraction](https://github.com/u9401066/nsforge-lean4-bridge/blob/d52a2af764b5e0bc4a16ed40bc120c5b03da9d31/lean/FluidKinetics.lean#L205-L213) 得 α=Δt/(Δt+τ)∈[0,1)，再以 [PhaseTransfer.donor_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/d52a2af764b5e0bc4a16ed40bc120c5b03da9d31/lean/FluidKinetics.lean#L1129-L1158) 代入正向 pΔt/τ、反向 (1−p)Δt/τ。兩個方向 R·p·α、H·(1−p)·α 分別受起始供體限制，其差等於淨額。未結合與已結合兩條鏈各用自己的目標分率和起量，合計四個方向。合成例另取 τ=Δt=1/4 秒，每方向 1/16 µmol。
- **兩路解離和共同供體。** 第二、三例沿用 [SaturablePass.removal_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/d52a2af764b5e0bc4a16ed40bc120c5b03da9d31/lean/FluidKinetics.lean#L1029-L1041) 的實數關係。存量以 µmol 計，驅動及負荷均無因次。兩個閘門後已結合庫各代入 (C,u,1) 得釋放量。之後以 (A,kL,1+k(A+B)) 和 (B,kL,1+k(A+B)) 核再結合量 a、b，合計恰等於代入 (L,k(A+B),1+kL) 的結果。因此 a≤A、b≤B、a+b≤L 且 aB=bA。L、k 或 A+B 為零即無再結合。第四例核對四個末庫及藥庫非負，並保留總位點、游離加已結合藥量。D 是此子步開始前的實際可用量。
- **零淨量的可行族。** 第五、六例中單路釋放量 t∈[1/16,1/8] 是額外限制。兩路各自解離和再結合都等於 t，總釋放嚴格超過 3/16 等價於 t>3/32。補測 t=1/32 或 5/32 與此先驗衝突。每個合法 t 都可取解離率 4t/(1/4−t) 和結合率 (2/25)t/(1/4−2t²)，兩分母皆正，代入 k 後在 D=1 時得到同一淨結果。這是改變速率得到的解族，未聲稱已知同一組速率時仍有多解。
- **第二份製備。** 只把初始 D 從 1 改為 0，保留同樣的已結合藥量。因此 L=2t 仍為正。第七例用交叉乘積中的 (y−x)(1−8xy)>0 證明單路淨結合 n(t)=−t/(1+2t+8t²) 嚴格遞減。由連續性與 Mathlib 的區間像定理，恰好 [−1/11,−2/37] µmol 中每個讀值各對應一個合法 t。嚴格門檻轉為 n(t)<−12/161。這要求相同起始位點、速率、體積、帶電分率及步長。
- **重複用藥物庫的反例。** 第八例另取 A=B=2、L=1 µmol、k=2 µmol⁻¹。共同計算只結合 8/11 µmol。各路分開使用整個 L，分母各自只看一個位點庫，會合計 8/7 µmol，超出供應。第九例取共同分率 s，若 L>0，則 L−s(L+A+B)>0 且 k=s/[L−s(L+A+B)]。從觀測量取得 s 仍須至少一個正的可用位點庫。回推結合率另須正步長、正帶電分率和已知正體積。

已核對臨床索引、清冊、外部候選及 Mathlib。`BindingVacancy.competition_step` 的共用空位和外給配體條件無法取代本題的有限藥庫。沿用上游 [phase-transfer](https://github.com/u9401066/nsforge-mcp/blob/157b908b631662b6bb444d37a5a19c61bcda6445/examples/formal/phase-transfer.json) 和 [saturable-pass](https://github.com/u9401066/nsforge-mcp/blob/157b908b631662b6bb444d37a5a19c61bcda6445/examples/formal/saturable-pass.json) 的比例代數，未沿用質量單位。將以下九例存成 `/tmp/sodium-cycle.lean`，在上述固定版 Bridge 執行 `{ echo 'import Mathlib.Topology.Order.IntermediateValue'; sed -n '1p;135,145p;179p;185,193p;205,213p;295p;1019,1041p;1061p;1117,1158p;1178p' lean/FluidKinetics.lean; cat /tmp/sodium-cycle.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {R H p dt τ : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ H) (hp : p ∈ Set.Icc 0 1)
    (hd : 0 ≤ dt) (ht : 0 < τ) :
    let α := dt/(dt+τ)
    let f := R*p*α
    let b := H*(1-p)*α
    let net := PhaseTransfer.NSForgeExport.value R (p*dt/τ) H ((1-p)*dt/τ)
    f ∈ Set.Icc 0 R ∧ b ∈ Set.Icc 0 H ∧ net = f-b ∧
    0 ≤ R-net ∧ 0 ≤ H+net ∧ (R-net)+(H+net) = R+H := by
  intro α f b net
  have hu : α ∈ Set.Ico 0 1 := (TissueWater.relaxation_fraction hd ht).2.2.1
  have hq : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have bound (x y : ℝ) (hx : 0 ≤ x) (hy : y ∈ Set.Icc 0 1) :
      x*y*α ∈ Set.Icc 0 x :=
    ⟨mul_nonneg (mul_nonneg hx hy.1) hu.1,
      (mul_le_of_le_one_right (mul_nonneg hx hy.1) hu.2.le).trans
        (mul_le_of_le_one_right hx hy.2)⟩
  have hf := div_nonneg (mul_nonneg hp.1 hd) ht.le
  have hb := div_nonneg (mul_nonneg hq.1 hd) ht.le
  have h : PhaseTransfer.NSForgeExport.admissible R (p*dt/τ) H ((1-p)*dt/τ) :=
    ⟨hr, hh, hf, hb, by positivity⟩
  refine ⟨bound R p hr hp, bound H (1-p) hh hq, ?_, (PhaseTransfer.donor_bounds h).2.2⟩
  unfold net PhaseTransfer.NSForgeExport.value f b α
  rw [show p*dt/τ+(1-p)*dt/τ+1 = (dt+τ)/τ by field_simp; ring]
  field_simp

open SaturablePass.NSForgeExport

example {C u : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) :
    let r := value C u 1
    r ∈ Set.Icc 0 C ∧ (1+u)*r = C*u ∧ (r = 0 ↔ C = 0 ∨ u = 0) ∧
    (0 < C → r < C ∧ u = r/(C-r)) := by
  intro r
  obtain ⟨eq, b, z⟩ := SaturablePass.removal_bounds
    (show admissible C u 1 from ⟨hc,zero_lt_one,hu,by positivity⟩)
  change 1*r = u*(C-r) at eq
  refine ⟨b, by linarith, z, ?_⟩
  intro hp
  have hl : r < C := by
    unfold r value
    rw [div_lt_iff₀ (by positivity : 0 < u+1)]
    linarith
  exact ⟨hl, (eq_div_iff (sub_pos.mpr hl).ne').mpr (by linarith)⟩

example {A B L k : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (hk : 0 ≤ k) :
    let Z := 1+k*(L+A+B)
    let a := value A (k*L) (1+k*(A+B))
    let b := value B (k*L) (1+k*(A+B))
    a ∈ Set.Icc 0 A ∧ b ∈ Set.Icc 0 B ∧ a+b ∈ Set.Icc 0 L ∧
    Z*a = A*(k*L) ∧ Z*b = B*(k*L) ∧ a*B = b*A ∧
    (a+b = 0 ↔ L = 0 ∨ k = 0 ∨ A+B = 0) := by
  intro Z a b
  have hz : 0 < Z := by unfold Z; positivity
  have h (v : ℝ) (hv : 0 ≤ v) := (SaturablePass.removal_bounds
    (show admissible v (k*L) (1+k*(A+B)) from ⟨hv,by positivity,by positivity,by positivity⟩)).2.1
  obtain ⟨_, bd, zero⟩ := SaturablePass.removal_bounds
    (show admissible L (k*(A+B)) (1+k*L) from ⟨hl,by positivity,by positivity,by positivity⟩)
  have e₁ : k*L+(1+k*(A+B)) = Z := by unfold Z; ring
  have e₂ : k*(A+B)+(1+k*L) = Z := by unfold Z; ring
  have eq : a+b = value L (k*(A+B)) (1+k*L) := by
    unfold a b value
    rw [e₁,e₂,← add_div]
    ring
  rw [← eq] at bd zero
  rw [mul_eq_zero] at zero
  refine ⟨h A ha, h B hb, bd, ?_, ?_, ?_, zero⟩
  · unfold a value; rw [e₁, mul_div_cancel₀ _ hz.ne']
  · unfold b value; rw [e₁, mul_div_cancel₀ _ hz.ne']
  · unfold a b value; ring

example (P Q R H D : ℝ) {r h a b : ℝ} (hr : r ∈ Set.Icc 0 R) (hh : h ∈ Set.Icc 0 H)
    (ha : a ∈ Set.Icc 0 (P+r)) (hb : b ∈ Set.Icc 0 (Q+h)) (hd : a+b ≤ D+r+h) :
    let fr := P+r-a
    let fh := Q+h-b
    let br := R-r+a
    let bh := H-h+b
    let drug := D+r+h-(a+b)
    0 ≤ fr ∧ 0 ≤ fh ∧ 0 ≤ br ∧ 0 ≤ bh ∧ 0 ≤ drug ∧
    fr+br+fh+bh = P+R+Q+H ∧ drug+br+bh = D+R+H := by
  dsimp only
  exact ⟨sub_nonneg.mpr ha.2, sub_nonneg.mpr hb.2,
    add_nonneg (sub_nonneg.mpr hr.2) ha.1, add_nonneg (sub_nonneg.mpr hh.2) hb.1,
    sub_nonneg.mpr hd, by ring, by ring⟩

example {t h a b : ℝ} (hr : a-t = 0) (hh : b-h = 0) (hs : t-h = 0)
    (hl : 16*t ≥ 1) (hu : 8*t ≤ 1) :
    t ∈ Set.Icc (1/16) (1/8) ∧ h = t ∧ a = t ∧ b = t ∧ t+h-a-b = 0 ∧
    (t+h > 3/16 ↔ t > 3/32) ∧ (t+h = 3/16 ↔ t = 3/32) := by
  refine ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  all_goals constructor <;> intro <;> linarith

example {t : ℝ} (ht : t ∈ Set.Icc (1/16) (1/8)) :
    let off := 4*t/(1/4-t)
    let onRate := (2/25)*t/(1/4-2*t^2)
    let k := onRate*(1/4)*(1/2)/(1/100)
    let A := 1/4+t
    let bind := fun D : ℝ => value A (k*(D+2*t)) (1+k*(2*A))
    0 < off ∧ 0 < onRate ∧ value (1/4) (off*(1/4)) 1 = t ∧
    bind 1 = t ∧ bind 0 - t = -t/(1+2*t+8*t^2) := by
  intro off onRate k A bind
  obtain ⟨h₁,h₂⟩ := ht
  have hp : 0 < t := by linarith
  have hf : 0 < 1/4-t := by linarith
  have hg : 0 < 1/4-2*t^2 := by nlinarith
  have ho : 0 < off := by unfold off; positivity
  have hn : 0 < onRate := by unfold onRate; positivity
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 < A := by unfold A; positivity
  have he : k*(1/4-2*t^2) = t := by
    have eq : onRate*(1/4-2*t^2) = (2/25)*t := div_mul_cancel₀ _ hg.ne'
    unfold k
    linear_combination (25/2)*eq
  refine ⟨ho,hn,?_,?_,?_⟩
  · unfold value
    rw [div_eq_iff (by positivity : off*(1/4)+1 ≠ 0)]
    have eq : off*(1/4-t) = 4*t := div_mul_cancel₀ _ hf.ne'
    linear_combination eq/4
  · unfold bind value
    rw [div_eq_iff (by positivity : k*(1+2*t)+(1+k*(2*A)) ≠ 0)]
    unfold A
    linear_combination he
  · unfold bind value
    rw [sub_eq_iff_eq_add, div_eq_iff (by positivity : k*(0+2*t)+(1+k*(2*A)) ≠ 0)]
    unfold A
    field_simp
    ring_nf
    nlinarith [congrArg (fun x => x * (t^2)) he]

example :
    let n := fun x : ℝ => -x/(1+2*x+8*x^2)
    StrictAntiOn n (Set.Icc (1/16) (1/8)) ∧
    n '' Set.Icc (1/16) (1/8) = Set.Icc (-1/11) (-2/37) ∧ n (3/32) = -12/161 := by
  intro n
  have ha : StrictAntiOn n (Set.Icc (1/16) (1/8)) := by
    intro x hx y hy hxy
    have xp : 0 < x := by linarith [hx.1]
    have yp : 0 < y := by linarith [hy.1]
    unfold n
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have he : 0 < 1-8*x*y := by nlinarith [mul_le_mul hx.2 hy.2 yp.le (by norm_num)]
    linarith [mul_pos (sub_pos.mpr hxy) he]
  have hc : ContinuousOn n (Set.Icc (1/16) (1/8)) := by
    have den : Continuous (fun x : ℝ => 1+2*x+8*x^2) := by fun_prop
    apply continuousOn_id.neg.div den.continuousOn
    intro x hx
    have : 0 < x := by linarith [hx.1]
    change 1+2*x+8*x^2 ≠ 0
    positivity
  refine ⟨ha, ?_, by norm_num [n]⟩
  rw [hc.image_Icc_of_antitoneOn (by norm_num) ha.antitoneOn]
  norm_num [n]

example :
    (1/4:ℝ)*(1/2)*(1/4)/(1/4+1/4) = 1/16 ∧
    value 2 (2*1) (1+2*(2+2)) + value 2 (2*1) (1+2*(2+2)) = 8/11 ∧
    value 2 (2*1) (1+2*2) + value 2 (2*1) (1+2*2) > 1 := by
  norm_num [value]

example {k L A B : ℝ} (hk : 0 ≤ k) (hl : 0 < L) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let s := k*L/(1+k*(L+A+B))
    0 < L-s*(L+A+B) ∧ k = s/(L-s*(L+A+B)) := by
  intro s
  have hz : 0 < 1+k*(L+A+B) := by positivity
  have eq : L-s*(L+A+B) = L/(1+k*(L+A+B)) := by
    unfold s
    field_simp
    ring
  rw [eq]
  refine ⟨div_pos hl hz, ?_⟩
  unfold s
  field_simp
```

**適用邊界**　只處理給定目標分率的離散閘門與局部藥量。方向額不識別微觀轉移次數。未驗證跨膜交換、鈉離子或質子收支、完整熱力學詳細平衡、人體速率、病人反應或浮點容差。

## 第一百零四批預作清單

固定外部條件的 NMDA 四態為閉 C、開 O、阻斷 B、陷閉 T。兩個閘門半步各有 C⇄O 與 T⇄B，中間整步僅 O⇄B，合計五筆有向淨移轉。一步兩態的轉移機率為前進與後退率各除以總率，再乘 1−exp(−總率·時間)。兩個機率 f、g 只描述該段起訖。淨移轉為起始兩庫乘 f、g 的差，並非微觀往返次數。游離 ketamine 為外給濃度。

- NSForge infer 預檢摘要 `e34dd62a59c1c3a17b5ae3c21d645c91a8c82fdca99811830213aa544458a76a`。步長 1/4 s，兩種開閉閘門率均為 4 ln 2 每秒，閘門半步兩方向機率各 1/4。初始 C=O=1/2，B=T=0。觀察第一整步末 (C,O,B,T)=(15,13,3,1)/32，只能得中間阻斷機率 f=1/4，另限解除機率 g∈[1/4,1/2]。在相同條件下再走一步，中間 O=27/64、B=5/64，阻斷的淨量 z 由 64z=27f−5g 決定。詢問 256z>19，仍未定。核全段候選及補測第二步前後 B+T 的差、零暴露、供體為零及退化。
- 查重版 `ce3dea4a508dd604ea740e976a866289d5da273a`，優先以 lean/FluidKinetics.lean 中 NitrogenBalance.washout_bounds 代入 D=1、V=總率·時間，配合既有混合或供體界。檢查機率和小於 1、逆用 −ln(1−f−g) 的條件。不得以電流直接代替阻斷量，不推及獨立製備與人體劑量。

### 第一百零四批處置與重播

**第一步四態末值相同，第二步的阻斷總分率可以區分解除機率。** [固定版 NSForge 輸入](https://github.com/u9401066/nsforge-mcp/blob/450a580779648adc20f63d0306a7c26e2e05022e/examples/infer/nmda-cycle.json)摘要符合清單。線性查詢 `256z₂ > 19` 回傳 `underdetermined`。兩個見證 g=1/4、2/5 各給 256z₂=22、19，後者恰為等號。[同版合成測例](https://github.com/u9401066/nsforge-mcp/blob/450a580779648adc20f63d0306a7c26e2e05022e/tests/test_nmda_cycle_inference.py)另核 g=1/2、門控錯置及補測不相容情形。

- **兩態端點機率。** 速率 a、b 非負且以每秒計，h 為非負秒數。第一例以 D=1、V=(a+b)h 重用 [NitrogenBalance.washout_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ce3dea4a508dd604ea740e976a866289d5da273a/lean/FluidKinetics.lean#L5417-L5432) 的無因次指數界，得 f+g=1−exp(−V)<1。總率為零時明定 f=g=0，與 Lean 對零分母的值一致。零時長也使兩者為零，不能據此推回速率。第二及末例以 Mathlib 的 `Real.exp_log`、`Real.log_exp` 核雙向換算。h>0 且 0<f+g<1 時，總率 r=−ln(1−f−g)/h，兩率為 rf/(f+g)、rg/(f+g)。f+g=1 無有限解。
- **四態依序更新。** 第三例核對兩個閘門率各 4 ln 2 時，每個 1/8 秒半步的 p=q=1/4。此機率小於單向率乘時長。第四例先按 C→O、T→B 計算 x、y，再讓 O+x 與 B+y 以 f、g 交換 z，最後按更新後兩對庫量算 u、v。對任一對端點機率 i、j，取 d=1−i−j>0，以 i/d、j/d 代入 [PhaseTransfer.donor_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/ce3dea4a508dd604ea740e976a866289d5da273a/lean/FluidKinetics.lean#L1129-L1158)，恰得淨額 Ai−Dj。這個代換保留供體界，不能直接把速率乘時長當作兩個參數。五筆移轉合成後各庫非負、總分率不變，Δ(B+T)=z、Δ(O+B)=x+y+u+v。
- **第二步補測。** 第五至八例取首步期初 (C,O,B,T)=(1/2,1/2,0,0)。中間 B 為零，首步 z₁=1/8 只給 f=1/4。次步結合前 O、B 分別為 27/64、5/64。兩步期間速率與步長相同時，從第二步前後 B+T 的差 z₂ 取得 g=(27f−64z₂)/5。先驗 g∈[1/4,1/2] 對應的可達域恰為 17≤256z₂≤22，嚴格門檻成立恰在 g<2/5。補測 16/256、23/256 皆與先驗衝突。一般兩列中間庫量 (O,B)、(P,Q) 若 OQ−PB≠0，兩筆淨交換量至多容許一對機率。仍須檢查非負與機率和。
- **錯置和零暴露。** 第九例將第一個閘門額加 1/64、末個同向額減 1/64，維持中間阻斷淨額。各末庫照舊，第一個閘門、結合與末個閘門三式卻都不符。第十例在進入率為零時核 z=−Bg，B 限於第一半步後的阻斷開態。若期初全陷閉，先開出 1/4 才能解除，故 z=−g/4。結合前兩庫皆空時淨額為零。

查過臨床索引、完整清冊、外部候選與 Mathlib，未見已涵蓋此五筆順序和兩步補測的同式。以下十一例沿用上述固定版 Bridge，存成 `/tmp/nmda-cycle.lean` 後執行 `{ sed -n '1p;5p;135,145p;179p;1019,1041p;1061p;1117,1158p;1178p;5407p;5417,5432p;5533p' lean/FluidKinetics.lean; cat /tmp/nmda-cycle.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    let w := 1 - Real.exp (-((a+b)*h))
    let f := a*w/(a+b)
    let g := b*w/(a+b)
    0 ≤ f ∧ 0 ≤ g ∧ f+g = w ∧ f+g < 1 ∧
      (f+g = 0 ↔ a+b = 0 ∨ h = 0) ∧ (a = 0 → f = 0) := by
  intro w f g
  have hw := NitrogenBalance.washout_bounds (D := 1) zero_lt_one
    (mul_nonneg (add_nonneg ha hb) hh)
  simp only [div_one, one_mul] at hw
  have hw0 : 0 ≤ w := hw.1.1
  have he : f+g = w := by
    unfold f g
    rcases (add_nonneg ha hb).eq_or_lt with hz|hp
    · rw [← hz, div_zero, div_zero, add_zero]
      exact (hw.2.2 (by rw [← hz, zero_mul])).symm
    · rw [← add_div, ← add_mul, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨by unfold f; positivity, by unfold g; positivity, he, he.trans_lt hw.2.1, ?_, ?_⟩
  · rw [he, show w = 1 - Real.exp (-((a+b)*h)) from rfl, sub_eq_zero, eq_comm,
        Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero]
  · intro hz
    simp [f,hz]

example {f g h : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 < h)
    (hp : 0 < f+g) (hu : f+g < 1) :
    let r := -Real.log (1-(f+g))/h
    let a := r*f/(f+g)
    let b := r*g/(f+g)
    let w := 1 - Real.exp (-((a+b)*h))
    0 < r ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b = r ∧ w = f+g ∧
      a*w/(a+b) = f ∧ b*w/(a+b) = g := by
  intro r a b w
  have hd := sub_pos.mpr hu
  have hr : 0 < r := div_pos (neg_pos.mpr (Real.log_neg hd (by linarith))) hh
  have ht : a+b = r := by
    unfold a b
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hp.ne']
  have hw : w = f+g := by
    unfold w
    rw [ht, show r*h = -Real.log (1-(f+g)) from div_mul_cancel₀ _ hh.ne',
        neg_neg, Real.exp_log hd]
    ring
  refine ⟨hr, by unfold a; positivity, by unfold b; positivity, ht, hw, ?_, ?_⟩
  · rw [ht, hw, show a*(f+g) = r*f from div_mul_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ hr.ne']
  · rw [ht, hw, show b*(f+g) = r*g from div_mul_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ hr.ne']

example :
    let rate := 4*Real.log 2
    let w := 1-Real.exp (-((rate+rate)*(1/8)))
    rate*w/(rate+rate) = 1/4 ∧
    (1:ℝ)/4 < rate*(1/8) ∧
    1-Real.exp (-(rate*(1/4))) = 1/2 := by
  intro rate w
  have h : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < rate := by unfold rate; positivity
  have e : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hw : w = 1/2 := by
    unfold w
    rw [show (rate+rate)*(1/8) = Real.log 2 by unfold rate; ring, e]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]
    field_simp
    ring
  · have x := Real.add_one_lt_exp (neg_ne_zero.mpr h.ne')
    rw [e] at x
    unfold rate
    linarith
  · rw [show rate*(1/4) = Real.log 2 by unfold rate; ring, e]
    norm_num

example {C O B T p q f g : ℝ} (hc : 0 ≤ C) (ho : 0 ≤ O) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q < 1)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hfg : f+g < 1) :
    let x := C*p-O*q
    let y := T*p-B*q
    let z := (O+x)*f-(B+y)*g
    let u := (C-x)*p-(O+x-z)*q
    let v := (T-y)*p-(B+y+z)*q
    let c := C-x-u
    let o := O+x-z+u
    let b := B+y+z+v
    let t := T-y-v
    z ∈ Set.Icc (-(B+y)) (O+x) ∧ 0 ≤ c ∧ 0 ≤ o ∧ 0 ≤ b ∧ 0 ≤ t ∧
      c+o+b+t = C+O+B+T ∧ b+t-(B+T) = z ∧ o+b-(O+B) = x+y+u+v := by
  intro x y z u v c o b t
  have pair {A D i j : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hi : 0 ≤ i)
      (hj : 0 ≤ j) (hij : i+j < 1) :
      let n := A*i-D*j
      n ∈ Set.Icc (-D) A ∧ 0 ≤ A-n ∧ 0 ≤ D+n := by
    let d := 1-(i+j)
    have hd : 0 < d := sub_pos.mpr hij
    have h : PhaseTransfer.NSForgeExport.admissible A (i/d) D (j/d) :=
      ⟨hA,hD,by positivity,by positivity,by positivity⟩
    obtain ⟨lim,lo,up,_⟩ := (PhaseTransfer.donor_bounds h).2
    have e : PhaseTransfer.NSForgeExport.value A (i/d) D (j/d) = A*i-D*j := by
      unfold PhaseTransfer.NSForgeExport.value
      rw [show i/d+j/d+1 = 1/d by
        field_simp
        unfold d
        ring]
      field_simp
    rw [e] at lim lo up
    exact ⟨lim,lo,up⟩
  obtain ⟨_,hC,hO⟩ := pair hc ho hp hq hpq
  obtain ⟨_,hT,hB⟩ := pair ht hb hp hq hpq
  obtain ⟨lim,hO',hB'⟩ := pair hO hB hf hg hfg
  obtain ⟨_,hu,hw⟩ := pair hC hO' hp hq hpq
  obtain ⟨_,hv,hk⟩ := pair hT hB' hp hq hpq
  refine ⟨lim,hu,hw,hk,hv,?_,?_,?_⟩ <;> simp only [c,o,b,t] <;> ring

example {f g : ℝ} :
    let p : ℝ := 1/4
    let x := (1/2)*p-(1/2)*p
    let y := 0*p-0*p
    let z := (1/2+x)*f-(0+y)*g
    let u := (1/2-x)*p-(1/2+x-z)*p
    let v := (0-y)*p-(0+y+z)*p
    let C := 1/2-x-u
    let O := 1/2+x-z+u
    let B := y+z+v
    let T := 0-y-v
    let m := O+(C*p-O*p)
    let n := B+(T*p-B*p)
    (B+T = 1/8 ↔ 4*f = 1) ∧
    (4*f = 1 → z = 1/8 ∧ u = 1/32 ∧ v = -1/32 ∧
      C = 15/32 ∧ O = 13/32 ∧ B = 3/32 ∧ T = 1/32 ∧
      m = 27/64 ∧ n = 5/64 ∧ 64*(m*f-n*g) = 27*f-5*g) := by
  dsimp
  constructor
  · constructor <;> intro e <;> linarith
  · intro e
    rw [show f = 1/4 by linarith]
    norm_num
    ring

example {z : ℝ} :
    let f : ℝ := 1/4
    let g := (27*f-64*z)/5
    ((∃ r ∈ Set.Icc (1/4:ℝ) (1/2), 64*z = 27*f-5*r) ↔
      z ∈ Set.Icc (17/256) (22/256)) ∧
    (∀ r : ℝ, 64*z = 27*f-5*r ↔ r = g) ∧
    (z ∈ Set.Icc (17/256) (22/256) → 0 < f+g ∧ f+g < 1) ∧
    (256*z > 19 ↔ g < 2/5) ∧ (256*z = 19 ↔ g = 2/5) := by
  dsimp [Set.mem_Icc]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rintro ⟨r,⟨h₁,h₂⟩,e⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(27*(1/4)-64*z)/5,⟨?_,?_⟩,?_⟩ <;> linarith
  · intro r
    constructor <;> intro e <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith
  all_goals constructor <;> intro e <;> linarith

example {O B P Q f g i j : ℝ} (h : O*Q-P*B ≠ 0)
    (hr : O*f-B*g = O*i-B*j) (hs : P*f-Q*g = P*i-Q*j) :
    f = i ∧ g = j := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination Q*hr - B*hs
  · apply mul_left_cancel₀ h
    linear_combination P*hr - O*hs

example :
    let z := fun g : ℝ => (27*(1/4)-5*g)/64
    256*z (1/4) = 22 ∧ 256*z (2/5) = 19 ∧ 256*z (1/2) = 17 ∧
      1/8+z (1/4) = 27/128 ∧ 1/8+z (1/2) = 49/256 ∧
      256*z (1/4) > 19 ∧ ¬256*z (2/5) > 19 := by
  norm_num

example :
    let x : ℝ := 1/64
    let z : ℝ := 1/8
    let u := 1/32-x
    let v : ℝ := -1/32
    let c := 1/2-x
    let o := 1/2+x
    0 ≤ c ∧ 0 ≤ o-z ∧ c-u = 15/32 ∧ o-z+u = 13/32 ∧
      z+v = 3/32 ∧ -v = 1/32 ∧
      x ≠ (1/2-1/2)/4 ∧ z ≠ o/4 ∧ u ≠ (c-(o-z))/4 := by
  norm_num

example {O B f g : ℝ} (hg : 0 < g) :
    (O*0-B*g = -(B*g)) ∧ (O*f-0*g = O*f) ∧ ((0:ℝ)*f-0*g = 0) ∧
    (0:ℝ)*0-(1/4)*g = -g/4 ∧ (0:ℝ)*0-(1/4)*g ≠ -g := by
  refine ⟨by ring,by ring,by ring,by ring,by linarith⟩

example {a b h : ℝ} (hr : 0 < a+b) (hh : 0 < h) :
    let w := 1-Real.exp (-((a+b)*h))
    let f := a*w/(a+b)
    let g := b*w/(a+b)
    let r := -Real.log (1-(f+g))/h
    r = a+b ∧ r*f/(f+g) = a ∧ r*g/(f+g) = b := by
  intro w f g r
  have hw : 0 < w := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr hh)))
  have he : f+g = w := by
    unfold f g
    rw [← add_div, ← add_mul, mul_div_cancel_left₀ _ hr.ne']
  have eq : r = a+b := by
    unfold r
    rw [he, show 1-w = Real.exp (-((a+b)*h)) by unfold w; ring,
      Real.log_exp, neg_neg, mul_div_cancel_right₀ _ hh.ne']
  refine ⟨eq,?_,?_⟩
  · rw [eq,he]
    unfold f
    field_simp
  · rw [eq,he]
    unfold g
    field_simp
```

**適用邊界**　給定游離濃度與固定外部條件，分率只描述受體。淨交換無法計數微觀往返，未由分率推算藥物耗量。電流不能直接替代 B+T，獨立製備也不能直接串成兩個連續步。未證四態連續方程的精確聯解、浮點誤差、人體速率或臨床劑量。

## 第一百零五批預作清單

兩條依序執行的體外交換路由可讓主庫末量等於初量，仍須使用第一路完成後的主庫來計算第二路。核對候選庫、承認的出入量與整窗守恆。若任一段拒絕，整窗狀態含已使用的收據集合皆維持原值。這是條件式模型的數學義務，另需實作端核對失敗與重試。

- NSForge infer 摘要 `1557b89c91272260eec99f4de63a10a3c607b5922e2159b0c49353e994fd6bfe`。合成被動溶質以 mmol 計，主庫血漿 100 mL、第一腔室 50 mL、第二腔室 100 mL，兩路各雙向交換 25 mL，固定體積。主庫初量 4，兩室共 6，第一室初量 M∈[2,5]。第一路由主庫抽 1，第一室先混合再回送 (M+1)/3。第二路按更新主庫的 1/4 抽出，第二室依開步庫量的 1/4 回送。只看主庫末量 4 與合計，詢問第一路淨流回是否 >1/2，應為未定。
- 取 t=(M−2)/3。查中間量 4+t、兩路淨額 +t 和 −t、各供體界、補測及等號。錯用原主庫計算第二次抽出，可得到 4+t/4 且總量仍相符。查重版 `763784e2832a0f4f87f5117b44704e76e615bf3b` 的 lean/FluidKinetics.lean 中 CarrierShare.withdrawal 及 MixingOrder.contrast。對照單位換算、先混合與先抽出、整窗拒絕、重試與成功後只受理一次。勿由局部守恆推定臨床交換速率、全身平衡或軟體交易已被證明。

### 第一百零五批處置與重播

**總量守恆不能排除第二路取錯庫，也不能排除第一路已單獨寫入。** [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ff44a1ca2d260a35eb9ce9092f67fb98e3a96aaa/examples/infer/plasma-window.json)與預檢摘要一致，詢問第一路淨流回是否大於 1/2 mmol 得 `underdetermined`。兩個見證分別取 M=5、7/2 mmol，後者在等號上。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/ff44a1ca2d260a35eb9ce9092f67fb98e3a96aaa/tests/test_plasma_window_inference.py)核對區間、補測、兩種順序及拒絕重試。

- **體積與次序。** 沿用第七十二批的同質抽取條件。第一例將 [CarrierShare.withdrawal](https://github.com/u9401066/nsforge-lean4-bridge/blob/763784e2832a0f4f87f5117b44704e76e615bf3b/lean/FluidKinetics.lean#L2075-L2098) 與 [MixingOrder.contrast](https://github.com/u9401066/nsforge-lean4-bridge/blob/763784e2832a0f4f87f5117b44704e76e615bf3b/lean/FluidKinetics.lean#L2116-L2141) 串接。母庫及抽出批次共用血漿分率 1/2，全血容積 1/5、1/10、1/5 L，單向交換 d=1/20 L，各乘 500 即得血漿 mL。第一腔初量 M、容積 V、進量 W，取 0<d≤V，先混再抽與先抽的差由每 L 全血濃度 W/d、M/V 決定。
- **兩路收支。** 第二、三例以 mmol 計。第一路主庫抽 W=1，第一腔混後送回 R=1+t，中間主庫 X=4+t。第二路從 X 抽 V=1+t/4，第二腔按期初量 Y=4−3t 先送回 U=1−3t/4，再收 V。此處 V 是溶質量，與第一例容積局部分名。四個方向均不超過各自供體。兩腔的混後抽減先抽各為 −t/2、t/5，僅為順序對照。第一路與第二路淨回流分別為 t、−t，四筆量合計 4+t/2。主庫末量為 4，兩腔末量各為 2+2t、4−2t。
- **辨識。** 初量 M=2+3t，整段 0≤t≤1 皆可行。只補兩腔末量合計 6 仍無法辨別。任一腔末量、中間主庫量或任一腔期初量即可還原 t。第四例核對 8≤2X≤10 且 2X>9 才支持嚴格命題，2X=7、11 則與前提衝突。這項歧義來自未分腔量測。
- **錯帳。** 第五、六例核對逐路與整窗抵消。第二路若仍從 4 抽取，主庫末量變為 4+t/4，第二腔少 t/4。若第二路遭拒卻保留第一路，主庫偏移 t、第一腔偏移 −t，即使 t=0 仍多記 2 mmol 雙向總額。兩種錯誤總量都維持 10。第九例另核對兩側實測變化各偏離預計額 e、−e，e≠0 時合計仍為零。
- **受理規則。** 第七、八例以抽象 State 包含三庫與累計量，另有已使用的識別集合。兩個核對條件皆通過且兩筆識別互異、皆未使用時，才同時採用候選狀態並擴充集合。任一路拒絕保留原值。同一原值下修正後重試與直接成功結果相同，成功後重送不再寫入。此處以不可變的單次選擇為前提，未驗證實際程式執行序、外部副作用或重試期間的狀態變動。

查對臨床索引、完整清冊、外部候選以及 Mathlib 的集合插入引理。既有單路命題未涵蓋兩路共用中間庫及識別狀態。以下九例存成 `/tmp/plasma-window.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;719,773p;2065,2141p;2162p' lean/FluidKinetics.lean; cat /tmp/plasma-window.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。摘錄的既有 `CarrierShare.NSForgeExport.value` 會提醒載體分率參數 x1 未使用，約去它的前提由 `withdrawal` 檢查。

```lean
open CarrierShare.NSForgeExport

example {V d M W : ℝ} (hd : 0 < d) (hv : d ≤ V) (hm : 0 ≤ M) (hw : 0 ≤ W) :
    let old := value d (1/2) M V
    let mixed := value d (1/2) (M+W) (V+d)
    old ∈ Set.Icc 0 M ∧ mixed ∈ Set.Icc 0 (M+W) ∧
    M*((1/2)*d)/((1/2)*V) = old ∧
    mixed-old = MixingOrder.NSForgeExport.value d (W/d) d (M/V) V := by
  intro old mixed
  have hV := hd.trans_le hv
  have hc : admissible d (1/2) M V :=
    ⟨hm,by norm_num,by norm_num,hV,hd.le,hv,hV.ne'⟩
  have hcm : admissible d (1/2) (M+W) (V+d) :=
    ⟨by positivity,by norm_num,by norm_num,by positivity,hd.le,by linarith,by positivity⟩
  have h : MixingOrder.NSForgeExport.admissible d (W/d) d (M/V) V :=
    ⟨hV,hd.le,hd.le,by linarith,by positivity,by positivity,by positivity⟩
  refine ⟨(CarrierShare.withdrawal hc).2.2.1, (CarrierShare.withdrawal hcm).2.2.1,
    (CarrierShare.withdrawal hc).2.1, ?_⟩
  rw [← (MixingOrder.contrast h).2.2.2]
  unfold mixed old value MixedLevel.NSForgeExport.value
  rw [mul_div_cancel₀ M hV.ne', mul_div_cancel₀ W hd.ne']
  ring

example {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    let M := 2+3*t
    let Y := 4-3*t
    let take := fun s v : ℝ => value (1/20) (1/2) s v
    let W := take 4 (1/5)
    let R := take (M+W) (1/10+1/20)
    let X := 4-W+R
    let V := take X (1/5)
    let U := take Y (1/5)
    W = 1 ∧ R = 1+t ∧ X = 4+t ∧ V = 1+t/4 ∧ U = 1-3*t/4 ∧
    W ∈ Set.Icc 0 4 ∧ R ∈ Set.Icc 0 (M+W) ∧
    V ∈ Set.Icc 0 X ∧ U ∈ Set.Icc 0 Y ∧
    R-take M (1/10) = -t/2 ∧ take (Y+V) (1/5+1/20)-U = t/5 ∧
    X-V+U = 4 ∧ M+W-R = 2+2*t ∧ Y+V-U = 4-2*t ∧ W+R+V+U = 4+t/2 := by
  obtain ⟨hl,hu⟩ := h
  simp only [value,Set.mem_Icc]
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> linarith

example {M Y W R X V U : ℝ} (hc : M ∈ Set.Icc (2:ℝ) 5) (hs : M+Y = 6)
    (hw : W = 1) (hr : 3*R = M+W) (hx : X+W-R = 4) (hv : 4*V = X) (hu : 4*U = Y) :
    let t := R-W
    t ∈ Set.Icc (0:ℝ) 1 ∧ M = 2+3*t ∧ Y = 4-3*t ∧ X = 4+t ∧ U-V = -t ∧
    X-V+U = 4 ∧ (M+W-R)+(Y+V-U) = 6 ∧
    t = X-4 ∧ t = ((M+W-R)-2)/2 ∧ t = (4-(Y+V-U))/2 ∧
    (t > 1/2 ↔ 2*X > 9) ∧ (t = 1/2 ↔ M+W-R = 3) := by
  obtain ⟨hl,hh⟩ := hc
  intro t
  unfold t
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intros <;> linarith

example (X : ℝ) :
    ((∃ t ∈ Set.Icc (0:ℝ) 1, X = 4+t) ↔ 8 ≤ 2*X ∧ 2*X ≤ 10) ∧
    (2*X = 9 → X-4 = 1/2 ∧ ¬X-4 > 1/2) ∧ (2*X = 10 → X-4 > 1/2) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨t,⟨hl,hh⟩,ht⟩
    constructor <;> linarith
  · rintro ⟨hl,hh⟩
    exact ⟨X-4,⟨by linarith,by linarith⟩,by ring⟩
  · intro h
    constructor <;> linarith
  · intro h
    linarith

example (x m y w r v u : ℝ) :
    let mid := x-w+r
    let closing := mid-v+u
    let m' := m+w-r
    let y' := y+v-u
    (mid-x)+(m'-m) = 0 ∧ (closing-mid)+(y'-y) = 0 ∧
    closing+m'+y' = x+m+y ∧ closing-x = (r-w)+(u-v) := by
  dsimp
  refine ⟨by ring,by ring,by ring,by ring⟩

example {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    let M := 2+3*t
    let Y := 4-3*t
    let R := 1+t
    let U := 1-3*t/4
    let X := 4-1+R
    let m := M+1-R
    let staleX := X-1+U
    let staleY := Y+1-U
    staleX = 4+t/4 ∧ staleY = 4-2*t-t/4 ∧ 0 ≤ staleY ∧
    staleX+m+staleY = 10 ∧ (staleX = 4 ↔ t = 0) ∧
    X+m+Y = 10 ∧ X-4 = t ∧ m-M = -t ∧ 1+R ≥ 2 := by
  obtain ⟨hl,hh⟩ := h
  dsimp
  refine ⟨?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> intros <;> linarith

open scoped Classical

example {State Receipt : Type} (opening candidate : State) (used : Set Receipt)
    (a b : Receipt) (d : a ≠ b) (ha : a ∉ used) (hb : b ∉ used) :
    let accept := fun (s : State × Set Receipt) (ok₁ ok₂ : Prop) =>
      if ok₁ ∧ ok₂ ∧ a ∉ s.2 ∧ b ∉ insert a s.2
        then (candidate,insert b (insert a s.2)) else s
    let s := (opening, used)
    let good := (candidate, insert b (insert a used))
    let retry := accept (accept s True False) True True
    accept s False True = s ∧ accept s True False = s ∧
    retry = accept s True True ∧ retry = good ∧
    accept retry True True = retry ∧ used ⊆ retry.2 ∧ a ∈ retry.2 ∧ b ∈ retry.2 := by
  have keep := (Set.subset_insert a used).trans (Set.subset_insert b (insert a used))
  simp [ha, hb, Ne.symm d, keep]

example {State Receipt : Type} (opening candidate : State) (used : Set Receipt)
    (a b : Receipt) (bad : a ∈ used ∨ b ∈ used ∨ a = b) (ok₁ ok₂ : Prop) :
    (if ok₁ ∧ ok₂ ∧ a ∉ used ∧ b ∉ insert a used
      then (candidate,insert b (insert a used)) else (opening,used)) = (opening,used) := by
  apply ite_eq_right
  rintro ⟨_,_,ha,hb⟩
  rw [Set.mem_insert_iff] at hb
  tauto

example {e : ℝ} (he : e ≠ 0) (x m w r : ℝ) :
    let rx := (x-w+r+e)-x+w-r
    let rm := (m+w-r-e)-m-w+r
    rx+rm = 0 ∧ rx ≠ 0 ∧ rm ≠ 0 := by
  intro rx rm
  rw [show rx = e by unfold rx; ring, show rm = -e by unfold rm; ring]
  exact ⟨by ring,he,neg_ne_zero.mpr he⟩
```

**適用邊界**　只驗證固定容積、同一被動溶質的兩路交換及抽象受理條件。不同物種須分帳。未推及非均勻分布、浮點誤差、全身代謝、器材行為或臨床速率。

## 第一百零六批預作清單

給定游離濃度 X 和正的有效解離常數 K，單一位點有空位分率 f、占有分率 p，要求 f+p=1、Kp−Xf=0。受體或運輸體各有自己的製備與分母。中樞、血管 α₂ 使用給定的游離 dexmedetomidine，NET 使用給定的游離 atomoxetine。只核條件平衡，不由此臆測解離率、藥量消耗或神經傳遞效果。K 採特定條件下的有效常數，不能把 Ki 和實測 Kd 無條件等同。

- NSForge infer 預檢摘要 `25afd31b5c19dbd89d9126a14624059c7ec7571ef70c9d7e6c5dd5f116dca6ac`。三組合成 (X,K) 依次為 (12,4)、(4,4)、(4,12) nM。每列分率和皆為 1，三列占有率相加為 3/2，三個交叉乘積殘差相加為 0。詢問中樞占有率為 3/4，仍未定。令 t=p中樞−3/4，核全域、首末互換、可分辨與不可分辨的額外讀值。加總僅作稽核反例，無跨組織總占有率的意義。
- 重用 NSForge examples/formal/net-availability.json（nmol/L）與 `4b01dac696078140fca43a98a07901965d781916` 的 lean/FluidKinetics.lean 中 UnboundFraction.as_level、site_dependence。核 X=0、K>0 與逆向條件，查重後只補需要的聯合結論。

### 第一百零六批處置與重播

**三列分率各自歸一且合計殘差為零，仍不足以核對每個位點。** [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/af1f570420c3bda37610cd79cb0b84ceba067df0/examples/infer/held-sites.json)與預檢摘要一致。中樞占有率是否為 3/4 得 `underdetermined`，兩個見證的中樞占有率為 3/4 與 7/8。只有前者的三個個別殘差都為零。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/af1f570420c3bda37610cd79cb0b84ceba067df0/tests/test_held_sites_inference.py)另核兩端、互換、補測及無解讀值。

- **單一製備。** 以 [net-availability](https://github.com/u9401066/nsforge-mcp/blob/af1f570420c3bda37610cd79cb0b84ceba067df0/examples/formal/net-availability.json) 的 free=X、kd=K 代入 [UnboundFraction.as_level、site_dependence](https://github.com/u9401066/nsforge-lean4-bridge/blob/4b01dac696078140fca43a98a07901965d781916/lean/FluidKinetics.lean#L789-L818)。兩個輸入皆為 nM，即 nmol/L。第 1、2 例核 X≥0、K>0 下，空位 f=K/(X+K) 屬 (0,1]，占有率 p=1−f 屬 [0,1)，固定 K 增加 X 會嚴格提高 p。已歸一的一對分率滿足 Kp−Xf=0 當且僅當 f 等於上式。X、K 同乘正數後兩分率不變，交叉式殘差則按同一倍數縮放，單位仍是 nM。
- **逆向條件。** 第 3、4 例在正 X、正 K、0<p<1 核 K=X(1−p)/p 和 X=Kp/(1−p)。只知道 p 無法定絕對尺度。p=0 時 X 必為零，任意正 K 皆相容。有限 X、正 K 下 p=1 不可達。
- **合計約束的缺口。** 第 5、6 例令 C、V、N 分別為中樞、血管、NET 占有率，F、G、H 為各自空位。只施加每列歸一、非負、占有率合計 3/2 和殘差合計零，恰得 (C,V,N)=(3/4+t,1/2,1/4−t)，−3/4≤t≤1/4。三列 Kp−Xf 依序為 (16t,0,−16t) nM。交換首末兩列分率可得 (−8,0,8) nM。兩個端點也只是合計檢查能接受的讀值，逐列平衡只容許 t=0。
- **可辨識的補測。** 第 7 例對線性讀值 aC+bV+cN，若 a≠c，減去 t=0 的參照讀值再除以 a−c 即得 t。故首末任一列的占有率、空位、交叉式或 C−N 都能辨別。重測 V 或 C+N 無法辨別。第 8 例的 4C=n 恰在 0≤n≤4 時與合計條件相容，僅 n=3 支持原命題。

查過臨床索引、完整清冊、外部候選與 Mathlib。採用已核的分率定理與正分母換算。`ReceptorBinding` 的相關項目仍待核，`BindingVacancy` 的多配體共用位點前提也不適用於三份獨立製備。以下八例存成 `/tmp/held-sites.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;719,736p;773p;777,818p' lean/FluidKinetics.lean; cat /tmp/held-sites.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
open UnboundFraction.NSForgeExport

example {X K : ℝ} (hx : 0 ≤ X) (hk : 0 < K) :
    let f := value X K
    let p := 1-f
    f ∈ Set.Ioc 0 1 ∧ p ∈ Set.Ico 0 1 ∧ f+p = 1 ∧ K*p-X*f = 0 ∧
      (p = 0 ↔ X = 0) ∧ (∀ Y : ℝ, X < Y → p < 1-value Y K) := by
  intro f p
  have h : admissible X K := ⟨hk,hx,by positivity⟩
  obtain ⟨_,_,hsite,⟨lo,hi⟩,hz⟩ := UnboundFraction.as_level h
  change f*(K+X) = K at hsite
  have e : K*p-X*f = 0 := by unfold p; linarith
  refine ⟨⟨lo,hi⟩,⟨sub_nonneg.mpr hi,sub_lt_self _ lo⟩,by unfold p; ring,e,⟨?_,?_⟩,?_⟩
  · intro h0
    have hn : f ≠ 0 := lo.ne'
    exact (mul_eq_zero.mp (show X*f = 0 by rw [h0] at e; linarith)).resolve_right hn
  · intro h0
    exact sub_eq_zero.mpr (hz h0).symm
  · intro Y hy
    exact sub_lt_sub_left (UnboundFraction.site_dependence h hy).2 1

example {X K f p s : ℝ} (hx : 0 ≤ X) (hk : 0 < K) (hs : 0 < s) (h : f+p = 1) :
    (K*p-X*f = 0 ↔ f = value X K) ∧
    value (s*X) (s*K) = value X K ∧ (s*K)*p-(s*X)*f = s*(K*p-X*f) := by
  have hd : 0 < X+K := by positivity
  refine ⟨?_,?_,by ring⟩
  · unfold value
    rw [eq_div_iff hd.ne']
    constructor <;> intro e <;> nlinarith [congrArg (fun t => K*t) h]
  · unfold value
    rw [← mul_add,mul_div_mul_left _ _ hs.ne']

example {X K p : ℝ} (hx : 0 < X) (hk : 0 < K) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    0 < X*(1-p)/p ∧ 0 < K*p/(1-p) ∧
    (K*p-X*(1-p) = 0 ↔ K = X*(1-p)/p) ∧
    (K*p-X*(1-p) = 0 ↔ X = K*p/(1-p)) := by
  have hf := sub_pos.mpr hp.2
  have hl := hp.1
  rw [eq_div_iff hl.ne',eq_div_iff hf.ne']
  exact ⟨by positivity,by positivity,sub_eq_zero,by rw [sub_eq_zero,eq_comm]⟩

example {K X : ℝ} (hk : 0 < K) :
    value 0 K = 1 ∧ K*0-0*(1-0) = 0 ∧ K*1-X*(1-1) ≠ 0 := by
  have h : admissible 0 K := ⟨hk,le_rfl,by positivity⟩
  exact ⟨(UnboundFraction.as_level h).2.2.2.2 rfl,by ring,by simp [hk.ne']⟩

example {C V N F G H : ℝ} (hc : F+C = 1) (hv : G+V = 1) (hn : H+N = 1) :
    let t := C-3/4
    (0 ≤ C ∧ 0 ≤ V ∧ 0 ≤ N ∧ 0 ≤ F ∧ 0 ≤ G ∧ 0 ≤ H ∧
     2*(C+V+N) = 3 ∧ (4*C-12*F)+(4*V-4*G)+(12*N-4*H) = 0) ↔
    (t ∈ Set.Icc (-3/4:ℝ) (1/4) ∧ C = 3/4+t ∧ V = 1/2 ∧ N = 1/4-t) := by
  intro t
  unfold t
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,ht,hr⟩
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith
  · rintro ⟨⟨hl,hu⟩,_,e₁,e₂⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

example (t : ℝ) :
    let C := 3/4+t
    let V : ℝ := 1/2
    let N := 1/4-t
    let rc := 4*C-12*(1-C)
    let rv := 4*V-4*(1-V)
    let rn := 12*N-4*(1-N)
    rc = 16*t ∧ rv = 0 ∧ rn = -16*t ∧ rc+rv+rn = 0 ∧ C+N = 1 ∧
      (rc = 0 ↔ t = 0) ∧ (rn = 0 ↔ t = 0) ∧ (2*(C-N) = 1 ↔ t = 0) ∧
      (C = 1/4 → N = 3/4 ∧ rc = -8 ∧ rn = 8) := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · ring
  · ring
  · ring
  · ring
  · ring
  all_goals intro h; repeat' apply And.intro
  all_goals linarith

example (a b c t u : ℝ) :
    let readout := fun x : ℝ => a*(3/4+x)+b*(1/2)+c*(1/4-x)
    (readout t = readout u ↔ a = c ∨ t = u) ∧
    (a ≠ c → t = (readout t-readout 0)/(a-c)) := by
  intro readout
  have h (s : ℝ) : readout t-readout s = (a-c)*(t-s) := by unfold readout; ring
  constructor
  · rw [← sub_eq_zero, h u, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · intro hne
    rw [h 0, sub_zero, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

example (n : ℝ) :
    ((∃ t ∈ Set.Icc (-3/4:ℝ) (1/4), 4*(3/4+t) = n) ↔ 0 ≤ n ∧ n ≤ 4) ∧
    (∀ t : ℝ, 4*(3/4+t) = n → (3/4+t = 3/4 ↔ n = 3)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨t,⟨lo,hi⟩,e⟩
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨(n-3)/4,⟨by linarith,by linarith⟩,by ring⟩
  · intro t e
    constructor <;> intro h <;> linarith
```

**適用邊界**　各列各用自己的游離濃度與有效常數。跨列加總僅作合成稽核反例，沒有跨組織守恆的意義。未核實 Ki 可替代 Kd 的實驗條件，未推及結合或解離速度、藥物消耗、神經傳遞和臨床作用。

## 第一百零七批預作清單

μ 受體三態 A、D、I 依序代表功能性、表面去耦及內化分率。假定每拍速度固定，以末態分率和步長乘速率，四條移轉為 U=uA′、R=rD′、J=jD′、Q=qI′。A′=A−U+R+Q、D′=D+U−R−J、I′=I+J−Q。同拍收到的受體可再轉出。需核對正分母、守恆、非負和唯一性，並問只觀察末態可否反推四條移轉。

- NSForge infer 預檢摘要 `3bfb4b043d3c66e0e1065e54905626122f36b7eec9d714410476943d472b4f34`。由 (1,0,0) 變成 (100,10,1)/111。將四個移轉放大 111 倍，已知 111U=12，設 t=111Q∈[0,1/4]，詢問 11t>1 得未定。再查首拍哪些補測能識別 t，第二拍撤除後僅量 A 能否分辨。非線性部分以精確有理數及 Lean 另核。
- 查重 NSForge 的 junction-state、vesicle-retention 與 Bridge `a6d14260e6fd645c8770419ad17a877265d322d8` 的 MixedLevel.balance、competing_exits、JunctionState.implicit_step。單庫代數可重用，三庫循環與撤除後的讀值另核。僅檢查合成分率，不推論人體耐受或鎮痛。

### 第一百零七批處置與重播

**固定速率時三個末態只有一組解。反過來，即使量得三個末態和去耦量，也未必能拆開其餘三條轉移。** [固定版 NSForge 輸入](https://github.com/u9401066/nsforge-mcp/blob/9d7e56700e037521a0d70a5aac418765be17f519/examples/infer/mor-cycle.json)與預檢摘要相符。線性查詢 `11t > 1` 回傳 `underdetermined`，t=1/4 支持，t=1/11 恰為等號。[同版合成測例](https://github.com/u9401066/nsforge-mcp/blob/9d7e56700e037521a0d70a5aac418765be17f519/tests/test_mor_cycle_inference.py)另核矩陣秩、分腔補測、固定條件下誤配流量，以及撤除配體後的兩組反例。

- **聯立更新。** 起始 A、D、I 非負，步長乘有效速率 u、r、j、q 皆非負且無因次。第 1 例設 Z=1+q、P=(1+r+j)Z+u(Z+j)、N=ZD+u(A+D+q(A+D+I))。三條餘差分別乘 uZ、(1+u)Z、uq 相加等於 PD′−N，所以 D′=N/P，再依序回代 I′、A′。三個分母都正，三個解皆非負，總和保留。初態總和為 1 時各末態自然都不超過 1。
- **受體可在同拍再次轉移。** 第 2 例用 [MixedLevel.stock_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/a6d14260e6fd645c8770419ad17a877265d322d8/lean/FluidKinetics.lean#L761-L771) 及 [competing_exits](https://github.com/u9401066/nsforge-lean4-bridge/blob/a6d14260e6fd645c8770419ad17a877265d322d8/lean/FluidKinetics.lean#L1185-L1198) 分別核 U≤A+R+Q、Q≤I+J、R+J≤D+U。兩條表面出口共用 D′。[vesicle-retention](https://github.com/u9401066/nsforge-mcp/blob/9d7e56700e037521a0d70a5aac418765be17f519/examples/formal/vesicle-retention.json) 可取 base=1，再將正的輸出量與輸入量相除取得留存比例。此處只借無因次比例，計算時不必除以供體，空庫也適用。
- **首拍可行族。** 第 3 例中四個大寫字母暫指放大 111 倍的流量，恰為 (12,1−t,1+t,t)，0≤t≤1/4。補測 R、J 或 Q 任一即可辨識，重測 U 無效。第 4 例回到原分率。以 1/4 秒、外給占有率 1/2 與每秒速率 (24/25,2(1−t)/5,4(1+t)/5,4t) 實現全段。僅 u、j 乘占有率。雖然 D=I=0，R 和 J 都正，t>0 時 Q 亦正。第 5 例若保留 t 的設定卻改用 t+δ 的流量，三個末態仍相同，後三項動力餘差分別為 −δ/111、δ/111、δ/111。
- **撤除後的補測。** 第 6、7 例下一拍明給零暴露，故 u=j=0，保留相同 r、q。以 [JunctionState.implicit_step、recovery_only](https://github.com/u9401066/nsforge-lean4-bridge/blob/a6d14260e6fd645c8770419ad17a877265d322d8/lean/Nociception.lean#L244-L287) 核 D₂=100/[111(11−t)] 嚴格遞增，I₂=1/[111(1+t)] 嚴格遞減，分別能回推 t=11−100/(111D₂) 和 t=1/(111I₂)−1。第 8、9 例核 A₂=1−D₂−I₂ 只在 t=1/11 取最大值 1211/1332。t=0 與 7/37 同得 10/11。即使限制正速率，t=1/21 和 11/81 也在嚴格門檻兩側給相同 A₂。單量 A₂ 因此無法普遍分辨。
- **兩態特例。** 第 10 例另取初態 (1,0,0) 且 j=0。I′=0，以 [junction-state](https://github.com/u9401066/nsforge-mcp/blob/9d7e56700e037521a0d70a5aac418765be17f519/examples/formal/junction-state.json) 的 prior=0、單位步及已乘步長的 u、r 得 D′。這個化簡不適用於具有正內化量的完整三態循環。

查對臨床索引、清冊、外部候選與 Mathlib 後，沿用單庫與雙出口定理，未見同時涵蓋三態和撤除觀察的同式。以下十例存成 `/tmp/mor-cycle.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;719,773p;1180,1200p' lean/FluidKinetics.lean; sed -n '146,173p;232,288p;297p' lean/Nociception.lean; cat /tmp/mor-cycle.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {A D I u r j q : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hj : 0 ≤ j) (hq : 0 ≤ q) :
    let Z := 1+q
    let N := Z*D+u*(A+D+q*(A+D+I))
    let P := (1+r+j)*Z+u*(Z+j)
    let d := N/P
    let i := (I+j*d)/Z
    let a := (A+r*d+q*i)/(1+u)
    0 < P ∧ 0 < Z ∧ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ i ∧ a+d+i = A+D+I ∧
    ∀ x y z : ℝ, (x = A-u*x+r*y+q*z ∧ y = D+u*x-r*y-j*y ∧ z = I+j*y-q*z)
      ↔ x = a ∧ y = d ∧ z = i := by
  intro Z N P d i a
  have hz : 0 < Z := by unfold Z; positivity
  have hp : 0 < P := by unfold P; positivity
  have hk : 0 < 1+u := by positivity
  have hd : 0 ≤ d := by unfold d N; positivity
  have hi : 0 ≤ i := by unfold i; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have iden (x y z : ℝ) :
      u*Z*(x-(A-u*x+r*y+q*z))+(1+u)*Z*(y-(D+u*x-r*y-j*y))+
        u*q*(z-(I+j*y-q*z)) = P*y-N := by unfold P N Z; ring
  have elim (x y z : ℝ) (ex : x = A-u*x+r*y+q*z) (ez : z = I+j*y-q*z) :
      y = D+u*x-r*y-j*y ↔ y = d := by
    have e := iden x y z
    rw [sub_eq_zero.mpr ex,sub_eq_zero.mpr ez,mul_zero,mul_zero,zero_add,add_zero] at e
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left (mul_pos hk hz).ne', e, sub_eq_zero,
        mul_comm P, show d = N/P from rfl, eq_div_iff hp.ne']
  have ea : a = A-u*a+r*d+q*i := by
    have t : a*(1+u) = A+r*d+q*i := div_mul_cancel₀ _ hk.ne'
    linarith only [t]
  have ei : i = I+j*d-q*i := by
    have t : i*(1+q) = I+j*d := div_mul_cancel₀ _ hz.ne'
    linarith only [t]
  have ed := (elim a d i ea ei).mpr rfl
  refine ⟨hp,hz,ha,hd,hi,by linarith only [ea,ed,ei],?_⟩
  intro x y z
  constructor
  · rintro ⟨ex,ey,ez⟩
    have hy := (elim x y z ex ez).mp ey
    subst y
    have hz' : z = i := by
      apply mul_right_cancel₀ hz.ne'
      unfold Z
      linarith only [ez,ei]
    subst z
    refine ⟨?_,rfl,rfl⟩
    apply mul_right_cancel₀ hk.ne'
    linarith only [ex,ea]
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨ea,ed,ei⟩

example {A D I a d i u r j q : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hj : 0 ≤ j) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hi : 0 ≤ i)
    (ea : a = A-u*a+r*d+q*i) (ed : d = D+u*a-r*d-j*d) (ei : i = I+j*d-q*i) :
    u*a ∈ Set.Icc 0 (A+r*d+q*i) ∧ r*d ∈ Set.Icc 0 (D+u*a) ∧
    j*d ∈ Set.Icc 0 (D+u*a) ∧ r*d+j*d ≤ D+u*a ∧ q*i ∈ Set.Icc 0 (I+j*d) := by
  have one {b k x : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (e : x*(1+k) = b) :
      k*x ∈ Set.Icc 0 b := by
    have h : MixedLevel.NSForgeExport.admissible b 1 k := ⟨hb,zero_lt_one,hk,by positivity⟩
    have hx : x = MixedLevel.NSForgeExport.value b 1 k :=
      (eq_div_iff (by positivity : (1:ℝ)+k ≠ 0)).mpr e
    rw [hx]
    exact (MixedLevel.stock_bounds h).1
  have e : d = MixedLevel.NSForgeExport.value (D+u*a) 1 (r+j) := by
    unfold MixedLevel.NSForgeExport.value
    rw [eq_div_iff (by positivity : (1:ℝ)+(r+j) ≠ 0)]
    linarith only [ed]
  obtain ⟨_,_,h₁,h₂,_,h₃⟩ :=
    MixedLevel.competing_exits (show 0 ≤ D+u*a by positivity) hr hj
  rw [← e] at h₁ h₂ h₃
  exact ⟨one (by positivity) hu (by linarith only [ea]),h₁,h₂,h₃,
    one (by positivity) hq (by linarith only [ei])⟩

example {U R J Q : ℝ} :
    (U-R-Q = 11 ∧ U-R-J = 10 ∧ J-Q = 1 ∧ U = 12 ∧ 4*Q ≤ 1 ∧
      0 ≤ U ∧ 0 ≤ R ∧ 0 ≤ J ∧ 0 ≤ Q) ↔
    (Q ∈ Set.Icc (0:ℝ) (1/4) ∧ U = 12 ∧ R = 1-Q ∧ J = 1+Q) := by
  constructor
  · rintro ⟨a,b,c,d,e,_,_,_,l⟩
    refine ⟨⟨l,?_⟩,d,?_,?_⟩ <;> linarith
  · rintro ⟨⟨lo,hi⟩,a,b,c⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

example {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1/4)) :
    let u : ℝ := 1/4*(1/2)*(24/25)
    let r := 1/4*(2*(1-t)/5)
    let j := 1/4*(1/2)*(4*(1+t)/5)
    let q := 1/4*(4*t)
    let a : ℝ := 100/111
    let d : ℝ := 10/111
    let i : ℝ := 1/111
    let U := u*a
    let R := r*d
    let J := j*d
    let Q := q*i
    2*(1-t)/5 ∈ Set.Icc 0 1 ∧ 4*(1+t)/5 ∈ Set.Icc 0 1 ∧ 4*t ∈ Set.Icc 0 1 ∧
    111*U = 12 ∧ 111*R = 1-t ∧ 111*J = 1+t ∧ 111*Q = t ∧
    a = 1-U+R+Q ∧ d = U-R-J ∧ i = J-Q ∧ 0 < R ∧ 0 < J ∧ (0 < Q ↔ 0 < t) := by
  obtain ⟨hl,hu⟩ := h
  dsimp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩ <;>
    intros <;> linarith

example (t δ : ℝ) :
    let R := (1-(t+δ))/111
    let J := (1+(t+δ))/111
    let Q := (t+δ)/111
    1-12/111+R+Q = 100/111 ∧ 12/111-R-J = 10/111 ∧ J-Q = 1/111 ∧
    R-(1-t)/111 = -δ/111 ∧ J-(1+t)/111 = δ/111 ∧ Q-t/111 = δ/111 := by
  dsimp
  refine ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

example {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1/4)) :
    let r := 2*(1-t)/5
    let q := 4*t
    let d := JunctionState.NSForgeExport.value (1/4) 0 (10/111) r
    let i := JunctionState.NSForgeExport.value (1/4) 0 (1/111) q
    let a := 1-d-i
    d = 100/(111*(11-t)) ∧ i = 1/(111*(1+t)) ∧
    d ∈ Set.Icc (0:ℝ) (10/111) ∧ i ∈ Set.Icc (0:ℝ) (1/111) ∧
    a = 100/111 + (r/4)*d + (q/4)*i ∧
    t = 11-100/(111*d) ∧ t = 1/(111*i)-1 := by
  intro r q d i a
  obtain ⟨hl,hu⟩ := h
  have hr : 0 ≤ r := by unfold r; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have one {x k : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ k) :
      let y := JunctionState.NSForgeExport.value (1/4) 0 x k
      y = x/(1/4*k+1) ∧ y ∈ Set.Icc 0 x ∧ y = x-(k/4)*y := by
    have h' : JunctionState.NSForgeExport.admissible (1/4) 0 x k :=
      ⟨hx.1,hx.2,by norm_num,le_rfl,hk,by positivity⟩
    obtain ⟨eq,hb,_⟩ := JunctionState.implicit_step h'
    obtain ⟨e,le,_⟩ := JunctionState.recovery_only h'
    unfold JunctionState.NSForgeExport.satisfies at eq
    intro y
    refine ⟨e,⟨hb.1,le⟩,?_⟩
    unfold y
    linarith only [eq]
  obtain ⟨ed,bd,rd⟩ := one (show (10/111:ℝ) ∈ Set.Icc 0 1 by norm_num) hr
  obtain ⟨ei,bi,ri⟩ := one (show (1/111:ℝ) ∈ Set.Icc 0 1 by norm_num) hq
  have h1 : 0 < 11-t := by linarith
  have h2 : 0 < 1+t := by positivity
  have dd : d = 100/(111*(11-t)) := by
    refine ed.trans ?_
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold r
    ring
  have ii : i = 1/(111*(1+t)) := by
    refine ei.trans ?_
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold q
    ring
  refine ⟨dd,ii,bd,bi,?_,?_,?_⟩
  · unfold a d i
    linarith only [rd,ri]
  · rw [dd]
    field_simp
    ring
  · rw [ii]
    field_simp
    ring

example {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1/4) (h : x < y) :
    100/(111*(11-x)) < 100/(111*(11-y)) ∧
    1/(111*(1+y)) < 1/(111*(1+x)) := by
  exact ⟨div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith),
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)⟩

example {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1/4)) :
    let a := 1-100/(111*(11-t))-1/(111*(1+t))
    a ≤ 1211/1332 ∧ (a = 1211/1332 ↔ 11*t = 1) := by
  intro a
  obtain ⟨hl,hu⟩ := h
  have hp : 0 < 11-t := by linarith
  have hq : 0 < 1+t := by positivity
  have hz : 0 < 1332*(11-t)*(1+t) := by positivity
  have e : 1211/1332-a = (1-11*t)^2/(1332*(11-t)*(1+t)) := by
    unfold a
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (e.symm ▸ div_nonneg (sq_nonneg _) hz.le)
  · rw [eq_comm,← sub_eq_zero,e,div_eq_zero_iff]
    simp only [hz.ne',or_false,pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0),sub_eq_zero]
    exact eq_comm

example :
    let a := fun t : ℝ => 1-100/(111*(11-t))-1/(111*(1+t))
    a 0 = 10/11 ∧ a 0 = a (7/37) ∧ 1 < (11:ℝ)*(7/37) ∧
    a (1/21) = a (11/81) ∧ (11:ℝ)*(1/21) < 1 ∧
    1 < (11:ℝ)*(11/81) ∧ (7/37:ℝ) ≤ 1/4 ∧ (11/81:ℝ) ≤ 1/4 := by
  norm_num

example {u r q : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    let d := JunctionState.NSForgeExport.value 1 u 0 r
    let a := 1-d
    let i : ℝ := 0
    d ∈ Set.Icc 0 1 ∧ a = 1-u*a+r*d+q*i ∧ d = u*a-r*d ∧ i = 0-q*i := by
  have h : JunctionState.NSForgeExport.admissible 1 u 0 r :=
    ⟨le_rfl,zero_le_one,zero_le_one,hu,hr,by positivity⟩
  obtain ⟨e,b,_⟩ := JunctionState.implicit_step h
  unfold JunctionState.NSForgeExport.satisfies at e
  dsimp
  exact ⟨b,by linarith only [e],by linarith only [e],by ring⟩
```

**適用邊界**　以上為給定條件的隱式單步及特定兩拍製備。流量是受體分率，沒有扣減外給配體。未核定實驗速率、浮點誤差、量測雜訊、病人耐受、鎮痛或其他臨床效應。

## 第一百零八批預作清單

以肌肉的 ATP、ADP、無機磷酸三庫 A、D、P（mmol）核對實付水解 H、氧化合成 O 和糖解合成 G，令 n=O+G−H。檢查 H≤A、O+G≤min(A₀−A+H,D+H,P+H) 下三庫非負、腺苷酸與磷酸基團收支，區分計畫量、實付量和淨儲存量。另查鎂與兩個游離配體競爭時的兩筆個別殘差。

- NSForge infer 預檢摘要 `8b350404576efff980b6cd81886d51797321f5507eba7828d26222aaedbba22c`。合成單步 H=1/4、n=0、1/16≤O≤3/16，指定每 mmol 氧化合成對應的呼吸熱恰等於每 mmol ATP 儲能 E，實測局部熱 Q 滿足 Q/E=O+G−n=1/4 mmol。O≤1/8 仍未定。另核熱係數不同且 H 已知或未知的情況，限定局部氧量與 O 的產率已知且未截斷。
- 查重 NSForge 的 atp-recovery、divalent-sites、muscle-share 和 Bridge `54094db5acfb1c66a032f4376cb7d8b18ed7ae58` 的 AtpRecovery.storage、DivalentSites.sites。總鎂作共用池，ATP 與 ADP 以游離濃度代入。僅重用代數，不據此判定配位迭代、熱量測量精度或臨床病程。

### 第一百零八批處置與重播

**三庫與鎂配位皆不變時，氧化與糖解仍可同時供應 ATP。熱能否辨別來源，要看水解量是否已知及每 mmol 的熱係數。** [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/17945aed74a09eaf0e2aacba5473e28a36cf65bc/examples/infer/muscle-turnover.json)與預檢摘要一致。查詢 O≤1/8 mmol 回傳 `underdetermined`。兩組見證 (O,G)=(1/16,3/16)、(3/16,1/16) 的水解量 H 皆為 1/4 mmol，淨儲存量 n 皆為零。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/17945aed74a09eaf0e2aacba5473e28a36cf65bc/tests/test_muscle_turnover_inference.py)核對此合成觀測模型。

- **實付與回補。** 第 1 例先以庫量 A 限制水解請求，得到 H。再取 C=min(A₀−A+H,D+H,P+H)，先給氧化，糖解僅用剩餘額度。第 2 例代入 [AtpRecovery.storage](https://github.com/u9401066/nsforge-lean4-bridge/blob/54094db5acfb1c66a032f4376cb7d8b18ed7ae58/lean/FluidKinetics.lean#L1982-L1999) 的 (glycolytic,hydrolysis,oxidative,prior)=(G,H,O,A₀−A)。A≤A₀ 且兩路合成不超過 C，則 A+n 位於 [0,A₀]，D−n、P−n 非負。n 的正部不超過原有缺額。它只描述同一筆儲量變化。
- **基團收支。** 第 2、3 例同時保留 A+D、A+P、3A+2D+P，後者等於前兩者的兩倍與一倍之和。若 ATP、ADP、無機磷酸逐庫偏差為 (e,−e,−e)，則腺苷酸和磷酸基團總額都能通過。因此仍需逐庫核實同一步實付額。
- **熱與兩條來源。** 第 4、5 例以 E>0 及 L 表示每 mmol ATP 的儲能與指定條件下的氧化熱，單位 J/mmol。若 Q=LO+E(G−n)，則 Q=EH+(L−E)O。L=E 時 Q/E 只量到 H，整段 1/16≤O≤3/16 皆符合合成觀察。已知 H 且 L≠E 時才可用 (Q−EH)/(L−E)；另有 G 和 n 時可用 H+n−G。第 7 例改取 L=2E，沒有量 H，兩組 (O,G,H)=(1/16,1/8,3/16)、(1/8,0,1/8) 皆滿足 n=0、Q/E=1/4，氧化合成量不同。第 12 例核對此時仍必有 O≤1/8，恰在 G=0 時取等號，改問 O≤1/16 才能用這一對分辨。
- **限量與氧量。** 第 6、11 例令 v 為同區間肌肉實耗氧 mL STPD、y>0 為每 mmol 氧對應的 ATP 毫莫耳數。未截斷時 O=yv/22.414。若供應超過 C，O 只剩上限，不能依 O 反推出 v。另取 y=8、同窗二氧化碳量恰等於 v，指定 E=22.414×4.184×(3.941+1.106)/8，則 Q/E=H，O≤1/8 等價於 v≤22.414/64。這項熱式要求呼吸熱和已受理 O 對應，不能外推至截斷後的氧量或用全身氣量替代局部觀察。
- **兩個鎂複合物。** 第 8 至 10 例重用 [DivalentSites.sites](https://github.com/u9401066/nsforge-lean4-bridge/blob/54094db5acfb1c66a032f4376cb7d8b18ed7ae58/lean/FluidKinetics.lean#L3245-L3307)。以同一水相中的總鎂為位點總量，游離 ATP、ADP 濃度 a、d 代入兩種配體。記 m 為游離鎂，x、y 為兩個複合物，全部以 mmol/L 計。m+x+y 等於總鎂，Kₐx−ma、Kᴅy−md 各為零，殘差單位為 (mmol/L)²。以零容量第二池套用 [unique_solution](https://github.com/u9401066/nsforge-lean4-bridge/blob/54094db5acfb1c66a032f4376cb7d8b18ed7ae58/lean/FluidKinetics.lean#L3396-L3409)，給定 ATP、ADP 總濃度及正解離常數後，非負精確解若存在則唯一，且游離濃度誤差之和受兩個總濃度絕對殘差之和限制。這裡的兩個總濃度各為游離加結合。取總鎂 7/2、ATP 4、ADP 1、兩常數皆 1，精確 (m,x,y)=(1,2,1/2)。錯置為 (1,7/4,3/4) 仍保留總鎂，即使用錯置後的游離配體重算游離鎂也同得 1。若把 ATP 和 ADP 的總量濃度當成游離濃度，則錯得 7/12。錯置後兩條質量作用殘差卻為 −1/2、1/2，合計剛好抵銷。

查過臨床索引、清冊、外部候選及 Mathlib。對應 [atp-recovery](https://github.com/u9401066/nsforge-mcp/blob/17945aed74a09eaf0e2aacba5473e28a36cf65bc/examples/formal/atp-recovery.json) 與 [divalent-sites](https://github.com/u9401066/nsforge-mcp/blob/17945aed74a09eaf0e2aacba5473e28a36cf65bc/examples/formal/divalent-sites.json) 的量綱與前提。[muscle-share](https://github.com/u9401066/nsforge-mcp/blob/17945aed74a09eaf0e2aacba5473e28a36cf65bc/examples/formal/muscle-share.json) 只分配需求，沒有給出實耗氧。以下十二例存成 `/tmp/muscle-turnover.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;390,407p;434p;571,597p;614p;719,736p;773p;777,806p;818p;1476,1499p;1521p;1972,2001p;3218,3411p' lean/FluidKinetics.lean; cat /tmp/muscle-turnover.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。摘錄的既有 `DivalentSites.sites` 有一處 `<;>` 可簡化的提示。

```lean
example {A D P A₀ request ox gly : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hp : 0 ≤ P)
    (hu : A ≤ A₀) (hr : 0 ≤ request) (ho : 0 ≤ ox) (hg : 0 ≤ gly) :
    let H := min request A
    let C := min (A₀-A+H) (min (D+H) (P+H))
    let O := min C ox
    let G := min (C-O) gly
    H ∈ Set.Icc 0 A ∧ H ≤ request ∧ 0 ≤ O ∧ 0 ≤ G ∧ O+G ≤ C ∧
    (C ≤ ox → O = C ∧ G = 0) ∧ (A < request → H < request) := by
  intro H C O G
  have hh : 0 ≤ H := le_min hr ha
  have hc : 0 ≤ C := by unfold C; exact le_min (by linarith) (by positivity)
  have oc : O ≤ C := min_le_left _ _
  refine ⟨⟨hh,min_le_right _ _⟩,min_le_left _ _,le_min hc ho,
    le_min (sub_nonneg.mpr oc) hg,?_,?_,?_⟩
  · exact (le_sub_iff_add_le'.mp (show G ≤ C-O from min_le_left _ _))
  · intro h
    have e : O = C := min_eq_left h
    exact ⟨e,by simp [G,e,min_eq_left hg]⟩
  · exact fun h => (min_le_right request A).trans_lt h

example {A D P A₀ H O G : ℝ} (hh : H ∈ Set.Icc 0 A) (ho : 0 ≤ O) (hg : 0 ≤ G)
    (hu : A ≤ A₀) (hc : O+G ≤ min (A₀-A+H) (min (D+H) (P+H))) :
    let n := AtpRecovery.NSForgeExport.value G H O
    let a := A+n
    let d := D-n
    let p := P-n
    n = O+G-H ∧ max n 0 ∈ Set.Icc 0 (A₀-A) ∧
    a ∈ Set.Icc 0 A₀ ∧ 0 ≤ d ∧ 0 ≤ p ∧ a+d = A+D ∧ a+p = A+P ∧
    3*a+2*d+p = 3*A+2*D+P := by
  intro n a d p
  obtain ⟨hc₁,hc₂,hc₃⟩ := show O+G ≤ A₀-A+H ∧ O+G ≤ D+H ∧ O+G ≤ P+H by
    simpa only [le_min_iff] using hc
  obtain ⟨_,e,b,_⟩ := AtpRecovery.storage
    (show AtpRecovery.NSForgeExport.admissible G H O from ⟨ho,hg,hh.1⟩)
    (sub_nonneg.mpr hu) (by linarith only [hc₁])
  change n = O+G-H at e
  refine ⟨e,b,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> simp only [a,d,p] <;> linarith [hh.2]

example (δA δD δP H O G : ℝ) :
    let n := O+G-H
    let rA := δA-n
    let rD := δD+n
    let rP := δP+n
    δA+δD = rA+rD ∧ 3*δA+2*δD+δP = 3*rA+2*rD+rP ∧
    (δA+δD = 0 ∧ 3*δA+2*δD+δP = 0 ↔ rD = -rA ∧ rP = -rA) := by
  dsimp
  refine ⟨by ring,by ring,?_⟩
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

example {O G H n : ℝ} :
    (4*H = 1 ∧ O+G-H = n ∧ n = 0 ∧ 4*(O+G-n) = 1 ∧
      1 ≤ 16*O ∧ 16*O ≤ 3 ∧ 0 ≤ G) ↔
    O ∈ Set.Icc (1/16:ℝ) (3/16) ∧ G = 1/4-O ∧ H = 1/4 ∧ n = 0 := by
  constructor
  · rintro ⟨hh,hs,hn,_,hl,hu,_⟩
    refine ⟨⟨?_,?_⟩,?_,?_,hn⟩ <;> linarith
  · rintro ⟨⟨hl,hu⟩,hg,hh,hn⟩
    refine ⟨?_,?_,hn,?_,?_,?_,?_⟩ <;> linarith

example {E L H O G n Q : ℝ} (he : 0 < E) (hs : n = O+G-H)
    (hq : Q = L*O+E*(G-n)) :
    Q = E*H+(L-E)*O ∧ (L = E → Q/E = H) ∧
    (L ≠ E → O = (Q-E*H)/(L-E)) ∧ O = H+n-G := by
  have e : Q = E*H+(L-E)*O := by rw [hq,hs]; ring
  refine ⟨e,?_,?_,by linarith⟩
  · intro h
    rw [e,h,sub_self,zero_mul,add_zero,mul_div_cancel_left₀ _ he.ne']
  · intro h
    rw [eq_div_iff (sub_ne_zero.mpr h),e]
    ring

example {v y C : ℝ} (hv : 0 ≤ v) (hy : 0 < y) (hc : 0 ≤ C) :
    let ox := y*v/(22.414:ℝ)
    let O := min C ox
    (O < C → v = 22.414*O/y) ∧ (C ≤ ox → O = C) ∧
      0 ≤ O ∧ (O = ox → (O ≤ 1/8 ↔ 8*y*v ≤ 22.414)) := by
  intro ox O
  refine ⟨?_,min_eq_left,le_min hc (by unfold ox; positivity),?_⟩
  · intro h
    have e : O = ox := min_eq_right (by
      by_contra! h'
      exact h.ne (min_eq_left h'.le))
    rw [e]
    unfold ox
    field_simp
  · intro h
    rw [h]
    unfold ox
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 22.414)]
    constructor <;> intro e <;> linarith

example :
    let row := fun O G H : ℝ => O+G-H = 0 ∧ 2*O+G = 1/4
    row (1/16) (1/8) (3/16) ∧ row (1/8) 0 (1/8) ∧
    (1/16:ℝ) ≤ 1/8 ∧ ¬(3/16:ℝ) ≤ 1/8 ∧
    min (1/8:ℝ) (1/4) = min (1/8:ℝ) (3/8) := by
  norm_num [min_def]

open DivalentSites

example (S : Pool) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    let m := vacant S a d
    let x := ca S a d
    let y := mg S a d
    m+x+y = S.total ∧ S.kc*x-m*a = 0 ∧ S.km*y-m*d = 0 ∧
    (S.total = 0 → m = 0 ∧ x = 0 ∧ y = 0) ∧
    (a = 0 → x = 0) ∧ (d = 0 → y = 0) := by
  intro m x y
  obtain ⟨_,_,_,_,_,_,_,_,ht,hx,hy,hz,ha₀,hd₀,_⟩ := sites S ha hd
  exact ⟨ht,sub_eq_zero.mpr ((mul_comm S.kc x).trans hx),
    sub_eq_zero.mpr ((mul_comm S.km y).trans hy),hz,ha₀,hd₀⟩

example (S : Pool) {a d u v A D : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : u+ca S u v = A) (hD : v+mg S u v = D) :
    |a-u|+|d-v| ≤ |a+ca S a d-A|+|d+mg S a d-D| ∧
    (a+ca S a d = A → d+mg S a d = D → a = u ∧ d = v) := by
  let Q : Pool := ⟨0,1,1,le_rfl,zero_lt_one,zero_lt_one⟩
  have zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ca Q x y = 0 ∧ mg Q x y = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hz,_⟩ := sites Q hx hy
    exact (hz rfl).2
  have ca₀ := (zero ha hd).1
  have mg₀ := (zero ha hd).2
  have hc : residualCa S Q A u v = 0 := by simp [residualCa,(zero hu hv).1,hA]
  have hm : residualMg S Q D u v = 0 := by simp [residualMg,(zero hu hv).2,hD]
  simpa only [residualCa,residualMg,ca₀,mg₀,add_zero,sub_eq_zero] using
    unique_solution S Q A D ha hd hu hv hc hm

example :
    let S : Pool := ⟨7/2,1,1,by norm_num,zero_lt_one,zero_lt_one⟩
    let x : ℝ := 7/4
    let y : ℝ := 3/4
    vacant S 2 (1/2) = 1 ∧ ca S 2 (1/2) = 2 ∧ mg S 2 (1/2) = 1/2 ∧
    vacant S (4-x) (1-y) = 1 ∧ vacant S 4 1 = 7/12 ∧
    1+x+y = S.total ∧ x-(4-x) = -1/2 ∧ y-(1-y) = 1/2 ∧
    (x-(4-x))+(y-(1-y)) = 0 := by
  norm_num [ca,mg,vacant,NSForgeExport.value]

example {O G n H : ℝ} (h : n = O+G-H) :
    let E : ℝ := 22.414*4.184*(3.941+1.106)/8
    let v := 22.414*O/8
    let Q := 4.184*(3.941*v+1.106*v)+E*(G-n)
    0 < E ∧ Q/E = H ∧ (O ≤ 1/8 ↔ v ≤ 22.414/64) := by
  intro E v Q
  have he : 0 < E := by unfold E; norm_num
  refine ⟨he,?_,?_⟩
  · rw [div_eq_iff he.ne']
    unfold Q E v
    rw [h]
    ring
  · unfold v
    norm_num
    constructor <;> intro h' <;> linarith

example {O G : ℝ} (hg : 0 ≤ G) (h : 2*O+G = 1/4) :
    O ≤ 1/8 ∧ (O = 1/8 ↔ G = 0) := by
  refine ⟨?_,⟨?_,?_⟩⟩ <;> intros <;> linarith
```

**適用邊界**　僅限單步基團與局部合成熱量代數、同時點條件配位。未核完整底物、碳、電荷或反應焓收支，也未驗證迭代收斂、浮點容差、量測準確度或患者病程。

## 第一百零九批預作清單

兩個閉合相的藥量 A、B（µmol）以有號淨移轉 J 更新為 A−J、B+J。水相體積 V 與油相體積 W 皆為正，單位 L。令 d=Qh/60（Q 為 L/min、h 為秒）、a=df/V、b=d/(KW)，其中 f 是游離中性分率，K 為正分配係數。隱式更新 J=(aA−bB)/(1+a+b)。這是物理分配，不能把 J 拆成實測分子反應數。

- NSForge infer 預檢摘要 `5a43e472aa6f6e3097d203155a48408d57aa14699912be88f6d71e39d0f444bd`。固定 V=1/2、W=1/4、f=1/2、h=1，首拍由 (4,0) 到 (3,1)。令 α=a/(1+a+b)、β=b/(1+a+b)。在 1≤12β≤5 下，J₂=3α−β 是否大於 1/2 仍未定。核兩拍補測、共同尺度、游離分率未知的歧義與首拍平衡退化情形。
- 重用 NSForge examples/formal/phase-transfer.json 與 Bridge `4ff5575c1a7942ba046017f7ddf27dc8ac3f65c9` 的 PhaseTransfer.donor_bounds、scaled。另核平衡距離與辨識界。沒有油相或沒有交換時須分支處理，不以零作分母。不外推乳劑療效。

### 第一百零九批處置與重播

**只量首拍，無法斷定第二拍的淨移轉量是否大於 1/2 µmol。** [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/d67d51cd1040523f95a2beb4be371d49cf7f6ee7/examples/infer/phase-window.json)與預檢摘要一致，回傳 `underdetermined`。兩個見證 (β,J₂)=(1/12,2/3)、(1/4,1/2) 都讓第一拍從 (4,0) 到 (3,1) µmol。第二個見證恰在門檻，嚴格大於為假。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/d67d51cd1040523f95a2beb4be371d49cf7f6ee7/tests/test_phase_window_inference.py)另查兩端、域外和不同初量。

- **正體積下的單步。** [已匯出的交換式](https://github.com/u9401066/nsforge-mcp/blob/d67d51cd1040523f95a2beb4be371d49cf7f6ee7/examples/formal/phase-transfer.json)依序代入 (A,a,B,b)。油相體積仍記為 W，另記 Y=KW。第 1 例以 drive=d、volume=Y 套用 [PhaseTransfer.scaled 與 donor_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/4ff5575c1a7942ba046017f7ddf27dc8ac3f65c9/lean/FluidKinetics.lean#L1117-L1178)。V,Y>0、A,B,d≥0、0≤f≤1，且 d=Qh/60 以 L 計。兩庫只各過帳一次，−B≤J≤A，末量非負且總和不變。隱式式子清分母後是 VYJ=d[fY(A−J)−V(B+J)]，兩邊為 µmol·L²。兩項相減只給有號淨額。
- **不越過平衡。** 第 2、3、9 例令 D=a+b+1，r=1/D。每拍 G=fYA−VB 和偏差 B−B* 都乘 r，其中 B*=(A+B)fY/(V+fY)。僅在閉池且條件固定時，下一拍仍用相同的 a、b，故 J₂=rJ₁，Bₙ=B*+rⁿ(B₀−B*)。d>0 時 0<r<1，初始恰平衡則兩拍皆零，不能取比值。d=0 時即使偏離平衡也不動；f=0 仍可逆向。
- **可行區間與反推。** 第 4 至 7 例把 J₂ 以 µmol 表示的數值記為 j。這組 J₁=1 µmol，所以 j 的數值恰等於無因次比值 r。已知 4α=1 且限定 1≤12β≤5，則 1/3≤j≤2/3，β=3/4−j。每一點均可達，且唯一給出 a=(1/4)/j、b=(3/4−j)/j。在預作指定的 V、W、f、h 下，Q=60a、K=4a/b。起量另取 (0,4) 的逆向拍預測為 −4β µmol。只再測兩庫總和得不到 j。

| j | Q (L/min) | K | B* (µmol) | 逆向首拍 (µmol) |
| --- | --- | --- | --- | --- |
| 1/3 | 45 | 12/5 | 3/2 | −5/3 |
| 1/2 | 30 | 4 | 2 | −1 |
| 2/3 | 45/2 | 12 | 3 | −1/3 |

- **共同尺度與混淆。** 第 8 例取 s>0。同時放大 A、B、V、W、Q 為 s 倍，J 同倍而濃度不變。若 V 獨立固定，(K,W) 改成 (sK,W/s) 則 Y 不變。即使量得兩個體積，只要 f/s≤1，(Q,K,f) 改成 (sQ,sK,f/s) 仍給出原來的 a、b。例如 (30,4,1/2) 與 (15,2,1) 的整條閉池軌跡相同。另把 d、Y 同除以正數只是計算 b 的換算。
- **退化與步長。** 第 10、11 例核 W=0 時清分母殘差只餘 dV(B+J)，即使 B>0，填 J=−B 仍能消去；若同時 d=0，任意 J 都能通過。缺油相須獨立確認 B=J=0。正體積下，(A,B)=(2,2) 且 a=b 時任意等量曝光都不動，改為 a=0、b=1/2 卻得 J=−2/3 µmol。a=b=1/2 的一大步收縮比為 1/2，同條件分四小步時每步為 4/5，合成結果不同。

查過臨床索引、清冊、外部候選與 Mathlib。以下十一個匿名例存成 `/tmp/phase-window.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;185,193p;205,213p;295p;1019,1041p;1061p;1117,1178p' lean/FluidKinetics.lean; cat /tmp/phase-window.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
open PhaseTransfer.NSForgeExport

example {A B V Y f d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 < V)
    (hY : 0 < Y) (hf : 0 ≤ f) (hd : 0 ≤ d) :
    let a := d*f/V
    let b := d/Y
    let J := value A a B b
    J ∈ Set.Icc (-B) A ∧ 0 ≤ A-J ∧ 0 ≤ B+J ∧ A-J+(B+J) = A+B ∧
    V*Y*J = d*(f*Y*(A-J)-V*(B+J)) ∧
    J = (A*a*Y-B*d)/((1+a)*Y+d) := by
  have ha : 0 ≤ d*f/V := by positivity
  obtain ⟨had, _, hscale⟩ := PhaseTransfer.scaled hA hB ha hd hY
  obtain ⟨eq, lo, left, right, hsum⟩ := PhaseTransfer.donor_bounds had
  refine ⟨lo, left, right, hsum, ?_, hscale⟩
  unfold satisfies at eq
  generalize value A (d*f/V) B (d/Y) = J at eq ⊢
  field_simp at eq
  linarith only [eq]

example {A B V Y f d J : ℝ} (hV : 0 < V) (hY : 0 < Y)
    (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hj : V*Y*J = d*(f*Y*(A-J)-V*(B+J))) :
    let r := 1/(d*f/V + d/Y + 1)
    let star := (A+B)*f*Y/(V+f*Y)
    0 < r ∧ r ≤ 1 ∧ (0 < d → r < 1) ∧
    f*Y*(A-J)-V*(B+J) = r*(f*Y*A-V*B) ∧
    B+J-star = r*(B-star) := by
  have ha : 0 ≤ d*f/V := by positivity
  have hb : 0 ≤ d/Y := by positivity
  have h : 0 < d*f/V+d/Y+1 := by positivity
  have hp : 0 < V+f*Y := by positivity
  refine ⟨by positivity, (div_le_iff₀ h).2 (by linarith), ?_, ?_, ?_⟩
  · intro hd'
    have hb' := div_pos hd' hY
    exact (div_lt_iff₀ h).2 (by linarith)
  · field_simp
    linear_combination -(V+f*Y) * hj
  · field_simp
    linear_combination (V+f*Y) * hj

example {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let J := value A a B b
    let D := a+b+1
    J = a/D*A-b/D*B ∧ value (A-J) a (B+J) b = J/D ∧
    (J = 0 ↔ A*a = B*b) := by
  have h : 0 < a+b+1 := by positivity
  refine ⟨by unfold value; ring, ?_, ?_⟩
  · unfold value
    field_simp
    ring
  · simp [value, div_eq_zero_iff, h.ne', sub_eq_zero]

example {α β j : ℝ} (h : 4*α = 1) (hl : 1 ≤ 12*β) (hu : 12*β ≤ 5) :
    3*α-β = j ↔ j ∈ Set.Icc (1/3 : ℝ) (2/3) ∧
      α = 1/4 ∧ β = 3/4-j ∧ 1-α-β = j := by
  constructor
  · intro hj
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨_, _, hb, _⟩
    linarith

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : value 4 a 0 b = 1) :
    let j := value 3 a 1 b
    0 < j ∧ a = (1/4)/j ∧ b = (3/4-j)/j := by
  have hp : 0 < a+b+1 := by positivity
  unfold value at h
  rw [div_eq_iff hp.ne'] at h
  have eq : value 3 a 1 b = 1/(a+b+1) := by
    unfold value
    congr 1
    linarith
  simp only [eq]
  exact ⟨by positivity, by field_simp; linarith, by field_simp; linarith⟩

example {j : ℝ} (hj : j ∈ Set.Icc (1/3 : ℝ) (2/3)) :
    let a := (1/4)/j
    let b := (3/4-j)/j
    let Q := 60*a
    let K := 4*a/b
    0 < Q ∧ 0 < K ∧ Q/60*(1/2)/(1/2) = a ∧ Q/60/(K*(1/4)) = b ∧
    1 ≤ 12*(b/(a+b+1)) ∧ 12*(b/(a+b+1)) ≤ 5 ∧
    value 4 a 0 b = 1 ∧ value 3 a 1 b = j := by
  obtain ⟨hl,hu⟩ := hj
  have hj' : 0 < j := by linarith
  have hc : 0 < 3/4-j := by linarith
  have eq : (1/4)/j + (3/4-j)/j + 1 = 1/j := by field_simp; ring
  have hb : (3/4-j)/j/(1/j) = 3/4-j := by field_simp
  dsimp only [value]
  rw [eq, hb]
  exact ⟨by positivity, by positivity, by ring, by field_simp, by linarith,
    by linarith, by field_simp; ring, by field_simp; ring⟩

example {Q K : ℝ} (hQ : 0 < Q) (hK : 0 < K) :
    let a := Q/60*(1/2)/(1/2)
    let b := Q/60/(K*(1/4))
    60*a = Q ∧ 4*a/b = K ∧ value 0 a 4 b = -4*(b/(a+b+1)) := by
  dsimp only [value]
  exact ⟨by ring, by field_simp, by ring⟩

example {A B d f V W K s : ℝ} (hV : 0 < V) (hW : 0 < W) (hK : 0 < K)
    (hs : 0 < s) :
    let J := value A (d*f/V) B (d/(K*W))
    value (s*A) (s*d*f/(s*V)) (s*B) (s*d/(K*(s*W))) = s*J ∧
    value A (d*f/V) B (d/(s*K*(W/s))) = J ∧
    value A (s*d*(f/s)/V) B (s*d/(s*K*W)) = J ∧
    value A (d*f/V) B ((d/s)/(K*W/s)) = J := by
  have h₁ : s*d*f/(s*V) = d*f/V := by field_simp
  have h₂ : s*d/(K*(s*W)) = d/(K*W) := by field_simp
  have h₃ : s*K*(W/s) = K*W := by field_simp
  have h₄ : s*d*(f/s) = d*f := by field_simp
  have h₅ : s*d/(s*K*W) = d/(K*W) := by field_simp
  have h₆ : (d/s)/(K*W/s) = d/(K*W) := by field_simp
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, and_true]
  unfold value
  ring

example (oil : ℕ → ℝ) {star r : ℝ}
    (step : ∀ n, oil (n+1) - star = r*(oil n-star)) (n : ℕ) :
    oil n = star + r^n*(oil 0-star) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := step n
    rw [ih] at hs
    rw [pow_succ]
    linarith only [hs]

example (A B V f d J : ℝ) :
    value A 0 B 0 = 0 ∧
    (V*0*J-d*(f*0*(A-J)-V*(B+J))) = d*V*(B+J) ∧
    (V*0*J-0*(f*0*(A-J)-V*(B+J))) = 0 ∧
    (V*0*(-B)-d*(f*0*(A-(-B))-V*(B+(-B)))) = 0 := by
  simp [value]
  ring

example (c : ℝ) :
    value 2 c 2 c = 0 ∧ value 2 0 2 (1/2) = -2/3 ∧
    value 4 (1/2) 0 (1/2) = 1 ∧ value 3 (1/2) 1 (1/2) = 1/2 ∧
    2*(1-(4/5 : ℝ)^4) ≠ 1 := by
  norm_num [value]
```

**適用邊界**　只有固定條件下兩相同一物質的實數分配和精確補測。兩拍間有流入、流出、清除或游離分率改變時，不能直接用這個比值反推參數。未驗證浮點實作、實測誤差、分子事件或臨床療效。

## 第一百一十批預作清單

以兩個同率半步及其間的有限供體結合檢查乙醯膽鹼酯酶。E 是可用酵素，N 是游離 neostigmine，C 是完整複合物，M 是氨甲醯化的酵素，P 是累計轉化的母藥，皆以 µmol 計。每個半步分別解離 d、轉化 c、再活化 h，中間捕獲 B。再活化恢復酵素，不釋回完整母藥。核 E+C+M、N+C+P 與七筆移轉的順序及可行界。

- NSForge infer 預檢摘要 `2fd4dc1f74782190a30e1aea39033c1c52b0e3c4bfa95a141082a4d826705fe3`。由 (1,1,1,0,0) 到 (113/128,7/8,1,15/128,1/8)。兩段 d+c 各限於 [1/5,1/4]、[1/4,1/3]，僅用線性收支及供體條件，2B>1 仍未定。再核同一拍兩個半步共享速率時，是否仍有可達反例，以及哪些中間觀察可識別。
- 查重 NSForge examples/formal/heme-competition.json 及 Bridge `0ca81af558cd7a9010e54e9c5e921cf477f0049f` 的 HemeCompetition.unique_solution、HemeSensitivity.residual_bound 與 NitrogenBalance.washout_bounds。中間 B=g(N₁−B)(E₁−B)，g=kₒₙ Δt/(60V)，以兩個半步間的游離量代入。只借用代數，不等同兩種物質或將合成速率外推到人體。

### 第一百一十批處置與重播

**即使每組製備在兩個半步都使用同一組速率，五個末量仍不能判定捕獲量 B 是否大於 1/2 µmol。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/a6cfea78b2d6c2ac6f909994b445f97183e240af/examples/infer/esterase-cycle.json)與預檢摘要一致，線性查詢回傳 `underdetermined`，兩個見證的 B 為 31/60 與 1/2 µmol。這些見證只滿足線性條件。以下另構造能用共同半步速率達到的解，對照[同版測例](https://github.com/u9401066/nsforge-mcp/blob/a6cfea78b2d6c2ac6f909994b445f97183e240af/tests/test_esterase_cycle_inference.py)。

- **供體與七筆移轉。** 第 1、4 例以 u、v、w 表示每分鐘解離、轉化、再活化速率。一步 Δt 秒，每半步 t=Δt/120 分鐘，q=exp(−t(u+v))、γ=1−exp(−tw)。以 [NitrogenBalance.washout_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/0ca81af558cd7a9010e54e9c5e921cf477f0049f/lean/FluidKinetics.lean#L5417-L5432) 的 D=1 核半步消失分率。α、β 按 u、v 的比例分掉 1−q。u+v=0 時兩者明定為零，Lean 的零分母總化約定在此給同值。對各半步起始庫算 (d,c,h)=(αC,βC,γM)，同步更新 (E+d+h,N+d,C−d−c,M−h+c,P+c)。兩半步間只付一次 B，從游離 E、N 各扣 B 並向 C 加 B。末半步的三筆量在第 4 例記為 (D,L,H)。每次恢復只可用該半步開始時的 M。兩帳 E+C+M 和 N+C+P 逐段守恆，P 已計轉化的母藥，再活化不退回完整母藥。
- **中間的有限供體。** 第 2、3 例把首半步後的 N₁、E₁ 代入 [HemeCompetition.unique_solution 與 inverse](https://github.com/u9401066/nsforge-lean4-bridge/blob/0ca81af558cd7a9010e54e9c5e921cf477f0049f/lean/FluidKinetics.lean#L3892-L3947)。以 µmol 計時 g=kₒₙΔt/(60V)，V 為正的 L 數，kₒₙ 單位為 L/(µmol·min)。B=g(N₁−B)(E₁−B) 在 [0,min(N₁,E₁)] 唯一。B=0 當且僅當 g 或任一供體為零，兩供體都正才可由 B 反解 g。用[原濃度匯出](https://github.com/u9401066/nsforge-mcp/blob/a6cfea78b2d6c2ac6f909994b445f97183e240af/examples/formal/heme-competition.json)時，兩供體均除以 1000V 換為 mmol/L，係數改用 1000kₒₙΔt/60 L/mmol，輸出再乘 1000V。此處只重用方程及其判別式。
- **可識別的組合。** 第 5 例的端點約束給 B=d+D+1/8，9/20≤B≤7/12。量到總解離即可改問 8(d+D)>3，等號時原問題為否。只測首半步總出口 s₁=1/5，線性條件下仍可有不同的末半步總出口 s₂。若再要求共同速率，因捕獲後 C*=1+s₂，必須有 (1−s₁)(1+s₂)=1，且 dL=Dc。第 11 例核前式使 s₂=1/4，故 B=9/20。
- **同率可達性。** 第 6 至 10 例取指定初量、V=1 L、Δt=1/4 秒，q∈[3/4,4/5]。由 q(q+B)=1、β(1+1/q)=1/8、γβ=1/128 得 B=1/q−q、β=q/[8(1+q)]、α=1−q−β、γ=1/(128β)。B 隨 q 嚴格遞減。在這一族，另測 C₁=q、C*=1/q 或 c=β 即可識別，q=8β/(1−8β)。令 ℓ=−480 log q，則 (u,v)=ℓ(α,β)/(1−q)，w=−480 log(1−γ)，kₒₙ=240B/(1+α−B)²。每組 u、v、w 都在 (0,120)，kₒₙ 在 (0,1000)。不同列可以有不同速率。

| q | α | β | γ | B (µmol) | 2B>1 |
| --- | --- | --- | --- | --- | --- |
| 3/4 | 11/56 | 3/56 | 7/48 | 7/12 | 成立 |
| 4/5 | 13/90 | 1/18 | 9/64 | 9/20 | 不成立 |

- **錯置與補測。** 第 12、14 例取 q=7/9，B=32/63，將末半步的 1/144 µmol 解離移到首半步。兩帳和末量不變，供體上限仍通過，但 (1−s₁)(1+s₂)≠1 且 dL−Dc=1/(144×8)。對新中間供體保持 g 不變，舊 B 對應的殘差 R=B−g(N₁−B)(E₁−B) 為負。[HemeSensitivity.residual_bound](https://github.com/u9401066/nsforge-lean4-bridge/blob/0ca81af558cd7a9010e54e9c5e921cf477f0049f/lean/FluidKinetics.lean#L4939-L4952) 給正確捕獲量 x 滿足 0<x−B≤|R|。
- **七筆全正的另一製備。** 第 13 例另取期初 M=P=40/2807 µmol，保留表中的 q、α、β，γ 分別改成 1/6、13/80。首半步有 h=γM，須依新的 E₁=1+α+h 計 kₒₙ。兩例總恢復 h+H 相等，總轉化同為 1/8，末 C 同為 1，配合兩帳得到相同末量。此例不符合原輸入的首半步恢復為零條件。

查過臨床索引、清冊、外部候選及 Mathlib。`MixedLevel.competing_exits` 以末庫做有理隱式更新，不能直接替代本題半步的指數消失。以下十四個匿名例存成 `/tmp/esterase-cycle.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;5p;2273,2385p;2415p;3820,3947p;3999p;4882p;4896p;4939,4952p;5071p;5407p;5417,5432p;5533p' lean/FluidKinetics.lean; cat /tmp/esterase-cycle.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過，既有 `inverse` 的 `or_assoc` 有一處未使用提示。

```lean
example {u v w t C M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    let q := Real.exp (-(t*(u+v)))
    let α := (1-q)*u/(u+v)
    let β := (1-q)*v/(u+v)
    let γ := 1-Real.exp (-(t*w))
    0 < q ∧ α ≥ 0 ∧ β ≥ 0 ∧ α+β = 1-q ∧
    α*C+β*C ≤ C ∧ γ*M ∈ Set.Icc 0 M ∧ γ < 1 := by
  intro q α β γ
  have wash (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1-Real.exp (-x) ∧ 1-Real.exp (-x) < 1 := by
    obtain ⟨⟨lo, _⟩, hi, _⟩ := NitrogenBalance.washout_bounds zero_lt_one hx
    simpa using And.intro lo hi
  have hq : 0 < q := Real.exp_pos _
  obtain ⟨hl, hh⟩ := wash (t*w) (by positivity)
  have hs : 0 ≤ 1-q := (wash (t*(u+v)) (by positivity)).1
  have he : α+β = 1-q := by
    by_cases h : u+v = 0
    · simp [α, β, q, h]
    · unfold α β
      field_simp
  refine ⟨hq, by unfold α; positivity, by unfold β; positivity, he, ?_,
    ⟨mul_nonneg hl hm, mul_le_of_le_one_left hm hh.le⟩, hh⟩
  rw [← add_mul, he]
  exact mul_le_of_le_one_left hc (by linarith)

open HemeCompetition

example {N E g : ℝ} (hn : 0 ≤ N) (he : 0 ≤ E) (hg : 0 ≤ g) :
    let B := NSForgeExport.value (root N E g) g E N
    physical N E g B ∧ (∀ y, physical N E g y → y = B) ∧
    (B = 0 ↔ g = 0 ∨ N = 0 ∨ E = 0) ∧
    (0 < N → 0 < E → g = B/((N-B)*(E-B))) ∧
    ∀ y ∈ Set.Icc 0 (min N E), |y-B| ≤ |y-g*(N-y)*(E-y)| := by
  obtain ⟨_, _, _, _, ok, uniq⟩ := unique_solution hn he hg
  obtain ⟨zero, inv⟩ := inverse hn he hg
  exact ⟨ok, uniq, zero, fun hp hq => (inv hp hq).2.2,
    fun _ hy => (HemeSensitivity.residual_bound hg ok hy).2⟩

example {N E B V k t : ℝ} (hv : 0 < V) :
    B/(1000*V) = (1000*k*t/60)*(N/(1000*V)-B/(1000*V))*(E/(1000*V)-B/(1000*V)) ↔
    B = (k*t/(60*V))*(N-B)*(E-B) := by
  field_simp

example {E N C M P d c h B D L H : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hh : 0 ≤ h) (hb : 0 ≤ B)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hH : 0 ≤ H) (hp : 0 ≤ P)
    (s : d+c ≤ C) (r : h ≤ M) (z : B ≤ min (E+d+h) (N+d))
    (s' : D+L ≤ C-d-c+B) (r' : H ≤ M-h+c) :
    let e := E+d+h-B+D+H
    let n := N+d-B+D
    let x := C-d-c+B-D-L
    let m := M-h+c-H+L
    let p := P+c+L
    0 ≤ C-d-c ∧ 0 ≤ M-h ∧ 0 ≤ E+d+h-B ∧ 0 ≤ N+d-B ∧
    0 ≤ e ∧ 0 ≤ n ∧ 0 ≤ x ∧ 0 ≤ m ∧ 0 ≤ p ∧ e+x+m = E+C+M ∧ n+x+p = N+C+P ∧
    0 ≤ C-d-c+B ∧ E ≤ E+d+h ∧ M ≤ M+c ∧
    (E+d+h)+(C-d-c)+(M-h+c) = E+C+M ∧ (N+d)+(C-d-c)+(P+c) = N+C+P ∧
    (E+d+h-B)+(C-d-c+B)+(M-h+c) = E+C+M ∧
    (N+d-B)+(C-d-c+B)+(P+c) = N+C+P := by
  obtain ⟨hE,hN⟩ := le_min_iff.mp z
  dsimp
  (repeat' apply And.intro) <;> linarith

example {d c D L B : ℝ} (h : d+c+D+L = B) (k : c+L = 1/8)
    (h₁ : d+c ∈ Set.Icc (1/5 : ℝ) (1/4)) (h₂ : D+L ∈ Set.Icc (1/4 : ℝ) (1/3)) :
    B ∈ Set.Icc (9/20 : ℝ) (7/12) ∧ B = d+D+1/8 ∧
    (2*B > 1 ↔ 8*(d+D) > 3) ∧ 8*(d+D-B) = -1 ∧
    128*(d+D+1/128-B) = -15 := by
  obtain ⟨a,b⟩ := h₁
  obtain ⟨e,f⟩ := h₂
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by constructor <;> intro <;> linarith,
    by linarith, by linarith⟩

example {q β B γ : ℝ} (hq : 0 < q) (hp : 0 < β)
    (cx : q*(q+B) = 1) (cp : β+β*(q+B) = 1/8) (hr : γ*β = 1/128) :
    q+B = 1/q ∧ B = 1/q-q ∧ β = q/(8*(1+q)) ∧
    γ = 1/(128*β) ∧ 1-8*β > 0 ∧ q = 8*β/(1-8*β) := by
  have ha : q+B = 1/q := (eq_div_iff hq.ne').mpr (by linarith)
  rw [ha] at cp
  field_simp at cp
  have h : 0 < 1-8*β := pos_of_mul_pos_left
    (show 0 < (1-8*β)*q by linarith) hq.le
  exact ⟨ha, by linarith, by field_simp; linarith, by field_simp; linarith, h,
    by field_simp; linarith⟩

example {q t : ℝ} (hq : 0 < q) (ht : q < t) : 1/t-t < 1/q-q := by
  linarith [one_div_lt_one_div_of_lt hq ht]

example {q : ℝ} (h : q ∈ Set.Icc (3/4 : ℝ) (4/5)) :
    let β := q/(8*(1+q))
    let α := 1-q-β
    let γ := 1/(128*β)
    let B := 1/q-q
    let k := 240*B/(1+α-B)^2
    0 < α ∧ 0 < β ∧ 0 < γ ∧ γ ≤ 7/48 ∧
    0 < k ∧ k < 1000 ∧ physical (1+α) (1+α) (k/240) B ∧
    α+β ∈ Set.Icc (1/5 : ℝ) (1/4) ∧
    α/q+β/q ∈ Set.Icc (1/4 : ℝ) (1/3) ∧
    q*(q+B) = 1 ∧ β+β/q = 1/8 ∧ γ*β = 1/128 ∧
    α*(β/q) = α/q*β ∧ 0 < 1+α-B ∧
    6*α ≤ 5*(1-q) ∧ 6*β ≤ 5*(1-q) := by
  intro β α γ B k
  obtain ⟨hl,hu⟩ := h
  have hq : 0 < q := by linarith
  have hp : 0 < 8*(1+q) := by positivity
  have bl : 3/56 ≤ β := (le_div_iff₀ hp).mpr (by linarith)
  have bu : β ≤ 1/18 := (div_le_iff₀ hp).mpr (by linarith)
  have hb : 0 < β := by linarith
  have ha : 0 < α := by unfold α; linarith
  have hg : 0 < γ := by unfold γ; positivity
  have hγ : γ ≤ 7/48 := (div_le_iff₀ (by positivity : 0 < 128*β)).mpr (by linarith)
  have rl : 5/4 ≤ 1/q := (le_div_iff₀ hq).mpr (by linarith)
  have ru : 1/q ≤ 4/3 := (div_le_iff₀ hq).mpr (by linarith)
  have hB : 0 < B := by unfold B; linarith
  have bmax : B ≤ 7/12 := by unfold B; linarith
  have z : 1/2 < 1+α-B := by unfold α; linarith
  have hz : 0 < 1+α-B := by linarith
  have hsq : 1/4 ≤ (1+α-B)^2 := by nlinarith only [z]
  have hk : 0 < k := by unfold k; positivity
  refine ⟨ha,hb,hg,hγ,hk,?_,⟨⟨hB.le, le_min (by linarith) (by linarith)⟩, ?_⟩,
    ?_,?_,?_,?_,?_,by ring,hz,?_,?_⟩
  · exact (div_lt_iff₀ (by positivity : 0 < (1+α-B)^2)).mpr (by linarith)
  · unfold k
    field_simp
  · unfold α
    constructor <;> linarith
  · rw [← add_div]
    unfold α
    exact ⟨(le_div_iff₀ hq).mpr (by linarith), (div_le_iff₀ hq).mpr (by linarith)⟩
  · unfold B
    field_simp
    ring
  · unfold β
    field_simp
    ring
  · unfold γ
    field_simp
  · unfold α
    linarith
  · linarith

example {q x γ : ℝ} (h : q ∈ Set.Icc (3/4 : ℝ) (4/5)) (hx : 0 < x)
    (hs : 6*x ≤ 5*(1-q)) (hg : 0 < γ) (hh : γ ≤ 1/6) :
    let l := -480*Real.log q
    let k := -480*Real.log (1-γ)
    Real.exp (-(l/480)) = q ∧ 1-Real.exp (-(k/480)) = γ ∧
    0 < l*x/(1-q) ∧ l*x/(1-q) < 120 ∧ 0 < k ∧ k < 120 := by
  intro l k
  obtain ⟨lo,hi⟩ := h
  have hp : 0 < q := by linarith
  have hu : 0 < 1-q := by linarith
  have hv : 0 < 1-γ := by linarith
  have hl : Real.log q < 0 := Real.log_neg hp (by linarith)
  have hk : Real.log (1-γ) < 0 := Real.log_neg hv (by linarith)
  have hlog : Real.log q > -(3/10) := by
    have h1 := Real.add_one_le_exp (3/40)
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/40+1) h1 4
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    have e : 1/q < Real.exp (3/10) := by
      rw [show (3:ℝ)/10 = 4*(3/40) by norm_num]
      exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr (show 1 ≤ 4/3*q by linarith)) (by linarith)
    rw [← Real.exp_log hp, one_div, ← Real.exp_neg, Real.exp_lt_exp] at e
    linarith
  have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv, ← one_div] at hrec
  have hr : 1/(1-γ) ≤ 6/5 := (div_le_iff₀ hv).mpr (by linarith)
  unfold l k
  refine ⟨?_, ?_, div_pos (mul_pos (by linarith) hx) hu,
    (div_lt_iff₀ hu).mpr ?_, by linarith, by linarith⟩
  · rw [show -(-480*Real.log q /480) = Real.log q by ring, Real.exp_log hp]
  · rw [show -(-480*Real.log (1-γ)/480) = Real.log (1-γ) by ring, Real.exp_log hv]
    ring
  · linarith [mul_lt_mul_of_pos_right hlog hx]

example {q l α β : ℝ} (h : α+β = 1-q) (hp : 0 < l) (hq : q < 1) :
    let u := l*α/(1-q)
    let v := l*β/(1-q)
    u+v = l ∧ (1-q)*u/(u+v) = α ∧ (1-q)*v/(u+v) = β := by
  intro u v
  have hz : 0 < 1-q := by linarith
  have he : u+v = l := by
    unfold u v
    rw [← add_div, ← mul_add, h]
    field_simp
  rw [he]
  unfold u v
  exact ⟨rfl, by field_simp, by field_simp⟩

example {u v : ℝ} (hu : u = 1/5) (h : (1-u)*(1+v) = 1) :
    v = 1/4 ∧ u+v = 9/20 := by
  rw [hu] at h
  constructor <;> linarith

example :
    let q : ℝ := 7/9
    let c := 7/128
    let d := 1-q-c
    let B := 32/63
    let L := c/q
    let δ := 1/144
    let g := B/(1+d-B)^2
    let u := d+δ
    let v := d/q-δ
    0 < u ∧ 0 < v ∧ u+c ∈ Set.Icc (1/5 : ℝ) (1/4) ∧
    v+L ∈ Set.Icc (1/4 : ℝ) (1/3) ∧ u+c+v+L = B ∧ c+L = 1/8 ∧
    B < 1+u ∧ 1/128 ≤ c ∧ v+L ≤ 1-u-c+B ∧
    (1-u-c)*(1+v+L) ≠ 1 ∧ u*L-v*c = δ/8 ∧
    B = g*(1+d-B)^2 ∧ B < g*(1+u-B)^2 := by
  norm_num [Set.mem_Icc]

example :
    let z : ℝ := 40/2807
    let ok := fun q γ : ℝ =>
      let c := q/(8*(1+q))
      let d := 1-q-c
      let B := 1/q-q
      let h := γ*z
      let H := γ*(z-h+c)
      let k := 240*B/((1+d+h-B)*(1+d-B))
      0 < d ∧ 0 < c ∧ 0 < h ∧ h ≤ z ∧ 0 < B ∧ B ≤ 1+d ∧
      0 < d/q ∧ 0 < c/q ∧ 0 < H ∧ H ≤ z-h+c ∧
      0 < k ∧ k < 1000 ∧ B = k/240*(1+d-B)*(1+d+h-B) ∧
      q*(q+B) = 1 ∧ c+c/q = 1/8 ∧ h+H = (1/6)*(2-1/6)*z+(1/6)*(3/56)
    ok (3/4) (1/6) ∧ ok (4/5) (13/80) ∧
    2*(1/(3/4 : ℝ)-3/4) > 1 ∧ 2*(1/(4/5 : ℝ)-4/5) < 1 := by
  norm_num

example {N E g y : ℝ} (hn : 0 ≤ N) (he : 0 ≤ E) (hg : 0 ≤ g)
    (hy : y ∈ Set.Icc 0 (min N E)) (h : y < g*(N-y)*(E-y)) :
    let x := NSForgeExport.value (root N E g) g E N
    0 < x-y ∧ x-y ≤ |y-g*(N-y)*(E-y)| := by
  intro x
  obtain ⟨_, _, _, _, ok, _⟩ := unique_solution hn he hg
  obtain ⟨eq,hb⟩ := HemeSensitivity.residual_bound hg ok hy
  have hf : 0 ≤ 1+g*((N-y)+(E-x)) := by
    have h₁ := sub_nonneg.mpr (le_min_iff.mp hy.2).1
    have h₂ : 0 ≤ E-x := sub_nonneg.mpr (le_min_iff.mp ok.1.2).2
    positivity
  refine ⟨?_, le_trans (le_abs_self (x-y)) ((abs_sub_comm x y).le.trans hb)⟩
  by_contra! hz
  have hx : 0 ≤ y-x := by linarith
  exact (sub_neg.mpr h).not_ge (eq.symm ▸ mul_nonneg hx hf)
```

**適用邊界**　僅核對合成、固定接觸體積和閉合單步的酵素位點及母藥當量，未驗完整產物化學計量、血液運送、浮點近似、人體參數或臨床反應。

## 第一百一十一批預作清單

理想單一球形氣液界面以半球力平衡作為假設。半徑 r 用 µm，張力 γ 用 mN/m，界面壓差 P 用 Pa，則 Pr=2000γ。若有 N 個等半徑球體，令 M=Nr³，總幾何體積為 4πM/3。核對壓差及總量對半徑、張力和球數的辨識能力。此處不估計病人的肺泡數、開放閾值或活性劑動態。

- NSForge infer 預檢摘要 `bcf566378500ee8514b69fc0a5921f3e83b3c2a7576502005dff6e5cf606f24e`。首次 P₁=200，50≤r₁≤200。第二次以同張力材料在已知 r₂=100 的獨立界面量 P₂。是否 P₂>200 未定。另取 M=8000000 µm³，核整數 N 的上下界與等號見證、線性可行但球數非整的例子，以及張力改變時的失效條件。
- 重用 Mathlib 的 mul_div_mul_left、div_eq_div_iff 及非負立方單射。EuclideanSpace.volume_ball_fin_three 已有三維球體積，勿重證測度；只補理想幾何比例與辨識的代數檢核。將動態開放閾值的時間對齊問題留作獨立審查，禁止直接相加兩個壓差。

### 第一百一十一批處置與重播

**加入幾何總量和整球數限制，會排除線性求解器給出的 201 Pa 見證。壓差能否超過 200 Pa 仍未定，因為 400 Pa 與 200 Pa 各有合法整數解。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/4b17c9456e89f3e4282fa17ef21261ba58dbe240/examples/infer/interface-pressure.json)與預檢摘要一致，線性查詢回傳 `underdetermined`，見證為 201 與 200 Pa。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/4b17c9456e89f3e4282fa17ef21261ba58dbe240/tests/test_interface_pressure.py)另核幾何比例、補測與材料改變。以下先保留完整線性解域，再檢查正整數條件。

- **單一界面與單位。** 第 1、2 例假設一層均勻球面在靜態平衡下，氣側減液側壓差乘切面積等於張力乘圓周長。r>0 以 µm 計，γ≥0 以 mN/m 計。換成 SI 後消去 π 與半徑，得 P=2000γ/r Pa。200 Pa 按 1 cmH₂O=98.0665 Pa 換為 400000/196133 cmH₂O。若 N 個球等大且不重疊，總幾何體積 V=4πNr³/(3×10¹²) mL，M=Nr³ 以 µm³ 計。獨立測量可分別檢查 Pr−2000γ 與 3V×10¹²−4πNr³，有號殘差單位是 Pa·µm 和 µm³。壓差不乘 N。
- **共同比例。** 第 3 至 5 例使用 Mathlib 的 [mul_div_mul_left、div_eq_div_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L465-L473) 和 [pow_left_inj₀](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L707)。同時把 r、γ 乘 s>0，P 不變；若另有正整數 K 使 Ks³=N，改用 K 個球也保留 V。給定正 N 和 V，正半徑唯一，再由 P 決定 γ。固定正 γ、固定 N，半徑倍增使壓差減半、面積四倍、體積八倍。γ=0 時單獨的零壓差無法識別半徑。
- **只取線性約束。** 第 6、7 例在 P₁=200 Pa、50≤r₁≤200，且兩次張力相同、r₂=100 µm 下，P₂ 的可行域恰為 [100,400] Pa。r₁=P₂/2，γ=P₂/20，將同張力的第三界面設為 200 µm，預測 P₃=P₂/2。P₂>200 等價於 r₁>100。第二界面無須有與第一界面相同的總量。
- **另加首次的 M=8000000 µm³。** 第 8 至 10 例在上述區間內以 NP₂³=64000000 篩出可行的正整數 N。此時 1≤N≤64，P₂>200 等價於 N<8，等號恰在 N=8。不得先將 N 四捨五入。

| P₂ (Pa) | r₁ (µm) | γ (mN/m) | 所需 N | 整數可行 |
| --- | --- | --- | --- | --- |
| 100 | 50 | 5 | 64 | 是 |
| 400/3 | 200/3 | 20/3 | 27 | 是 |
| 200 | 100 | 10 | 8 | 是 |
| 201 | 201/2 | 201/20 | 介於 7、8 | 否 |
| 300 | 150 | 15 | 64/27 | 否 |
| 400 | 200 | 20 | 1 | 是 |

- **材料變化與局部斜率。** 第 3、11 例核 P₂>P₁ 等價於 γ₂r₁>γ₁r₂。把第一次固定為 r₁=100、γ₁=10，第二次仍用 r₂=100，僅令 γ₂ 在 [5,20] 變動即可覆蓋 [100,400] Pa，故不能再用 P₂/2 還原 r₁。第 12 例在 r=100、γ=10 得壓差對半徑的偏導 −2 Pa/µm、對張力的偏導 20 Pa/(mN/m)，固定球數時體積對正半徑的導數為 3V/r。

查過清冊、外部候選與 Mathlib。既有 Laplace 變換和招募滯後式都不給半球力平衡。[EuclideanSpace.volume_ball_fin_three](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L405-L412) 已有三維球體積的擴充非負實數測度等式。本次只取實數球體積公式作幾何前提，未另核測度轉換。將以下十二例存成 `/tmp/interface-pressure.lean` 後，在 [固定版 Bridge](https://github.com/u9401066/nsforge-lean4-bridge/tree/5d9dde31b2f735016328f0b5b14cd691be4e3b1f) 執行 `lake env lean -DautoImplicit=false /tmp/interface-pressure.lean`。本次以 Lean 4.36.0 局部核對通過。

```lean
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

example {r γ P : ℝ} (hr : 0 < r) :
    P * Real.pi * (r/10^6)^2 = γ/1000 * (2*Real.pi*(r/10^6)) ↔
    P = 2000*γ/r := by
  have hp := Real.pi_pos
  field_simp
  constructor <;> intro h <;> linarith

example {r γ P V : ℝ} (N : ℕ) (hr : 0 < r) :
    (P*r-2000*γ = 0 ↔ P = 2000*γ/r) ∧
    (3*V*10^12-4*Real.pi*N*r^3 = 0 ↔ V = N*(4*Real.pi/3)*r^3/10^12) ∧
    (3*V*10^12-4*Real.pi*N*r^3 = 0 ↔ 3*V*10^12/(4*Real.pi) = N*r^3) ∧
    (200:ℝ)/98.0665 = 400000/196133 := by
  have hp := Real.pi_pos
  refine ⟨by rw [sub_eq_zero, eq_div_iff hr.ne'], ?_, ?_, by norm_num⟩
  · constructor <;> intro h <;> linarith
  · rw [div_eq_iff (by positivity : 4*Real.pi ≠ 0)]
    constructor <;> intro h <;> linarith

example {r t γ δ : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (2000*γ/r = 2000*δ/t ↔ γ*t = δ*r) ∧
    (2000*γ/r < 2000*δ/t ↔ γ*t < δ*r) ∧
    (0 < γ → r < t → 2000*γ/t < 2000*γ/r) ∧
    (2000*γ/r = 0 ↔ γ = 0) := by
  refine ⟨?_, ?_, fun hg h => div_lt_div_of_pos_left (by positivity) hr h, ?_⟩
  · rw [div_eq_div_iff hr.ne' ht.ne']
    constructor <;> intro h <;> linarith
  · rw [div_lt_div_iff₀ hr ht]
    constructor <;> intro h <;> linarith
  · simp [div_eq_zero_iff, hr.ne']

example {r γ s : ℝ} {N K : ℕ} (hs : 0 < s) (hc : (K : ℝ)*s^3 = N) :
    2000*(s*γ)/(s*r) = 2000*γ/r ∧ (K : ℝ)*(s*r)^3 = N*r^3 ∧
    2000*γ/(2*r) = (2000*γ/r)/2 ∧
    4*Real.pi*(2*r)^2 = 4*(4*Real.pi*r^2) ∧
    (N : ℝ)*(2*r)^3 = 8*(N*r^3) := by
  refine ⟨?_,?_,?_,by ring,by ring⟩
  · rw [show 2000*(s*γ) = s*(2000*γ) by ring, mul_div_mul_left _ _ hs.ne']
  · rw [mul_pow, ← mul_assoc, hc]
  · simp only [div_eq_mul_inv, mul_inv]; ring

example {N : ℕ} {r t γ δ : ℝ} (hn : 0 < N) (hr : 0 < r) (ht : 0 < t)
    (hvol : (N : ℝ)*r^3 = N*t^3) (hp : 2000*γ/r = 2000*δ/t) :
    r = t ∧ γ = δ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have h := (pow_left_inj₀ hr.le ht.le (by norm_num : 3 ≠ 0)).mp
    (mul_left_cancel₀ hN.ne' hvol)
  rw [h, div_eq_div_iff ht.ne' ht.ne'] at hp
  exact ⟨h, by linarith [mul_right_cancel₀ ht.ne' hp]⟩

example {r γ P : ℝ} (h : r ∈ Set.Icc (50:ℝ) 200)
    (ha : 200*r = 2000*γ) (hb : 100*P = 2000*γ) :
    P ∈ Set.Icc (100:ℝ) 400 ∧ r = P/2 ∧ γ = P/20 ∧
    (200 < P ↔ 100 < r) ∧ 2000*γ/200 = P/2 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith,
    by constructor <;> intro <;> linarith, by linarith⟩

example {P : ℝ} :
    P ∈ Set.Icc (100:ℝ) 400 ↔
    ∃ r γ : ℝ, r ∈ Set.Icc (50:ℝ) 200 ∧ 200*r = 2000*γ ∧ 100*P = 2000*γ := by
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨P/2,P/20,⟨by linarith,by linarith⟩,by ring,by ring⟩
  · rintro ⟨r,γ,⟨lo,hi⟩,ha,hb⟩
    exact ⟨by linarith,by linarith⟩

example {N : ℕ} {r P : ℝ} (hn : 0 < N) (h : r ∈ Set.Icc (50:ℝ) 200)
    (hp : r = P/2) (hm : (N : ℝ)*r^3 = 8000000) :
    1 ≤ N ∧ N ≤ 64 ∧ (N : ℝ)*P^3 = 64000000 ∧
    (200 < P ↔ N < 8) ∧ (P = 200 ↔ N = 8) := by
  obtain ⟨lo,hi⟩ := h
  have hr : 0 < r := by linarith
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hmin := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 50) lo 3) hn'.le
  have lt : (200 < P ↔ (N : ℝ) < 8) := by
    have hpow : (100:ℝ) < r ↔ (100:ℝ)^3 < r^3 :=
      (pow_lt_pow_iff_left₀ (by norm_num) hr.le (by norm_num)).symm
    rw [show (200 < P ↔ (100:ℝ) < r) by constructor <;> intro <;> linarith,
      hpow, ← mul_lt_mul_iff_right₀ hn', hm]
    constructor <;> intro <;> linarith
  have eq : (P = 200 ↔ (N : ℝ) = 8) := by
    have hpow : (r = 100 ↔ r^3 = (100:ℝ)^3) :=
      (pow_left_inj₀ hr.le (by norm_num) (by norm_num)).symm
    rw [show (P = 200 ↔ r = 100) by constructor <;> intro <;> linarith, hpow]
    constructor
    · intro h0
      rw [h0] at hm
      linarith
    · intro h0
      rw [h0] at hm
      linarith
  refine ⟨hn, ?_, ?_, by exact_mod_cast lt, by exact_mod_cast eq⟩
  · exact_mod_cast (show (N:ℝ) ≤ 64 by linarith)
  · rw [hp] at hm
    linarith

example {N : ℕ} {P : ℝ} (h : P ∈ Set.Icc (100:ℝ) 400)
    (hc : (N:ℝ)*P^3 = 64000000) :
    0 < N ∧ (P/2 ∈ Set.Icc (50:ℝ) 200) ∧ 200*(P/2) = 2000*(P/20) ∧
    100*P = 2000*(P/20) ∧ (N:ℝ)*(P/2)^3 = 8000000 := by
  obtain ⟨lo,hi⟩ := h
  refine ⟨Nat.pos_of_ne_zero ?_, ⟨by linarith, by linarith⟩, by ring, by ring, by linarith⟩
  intro hn
  simp [hn] at hc

example (N : ℕ) :
    (N:ℝ)*300^3 ≠ 64000000 ∧ (N:ℝ)*201^3 ≠ 64000000 ∧
    (64/27:ℝ)*300^3 = 64000000 ∧
    (64:ℝ)*100^3 = 64000000 ∧ (27:ℝ)*(400/3)^3 = 64000000 ∧
    (8:ℝ)*200^3 = 64000000 ∧ (1:ℝ)*400^3 = 64000000 := by
  refine ⟨?_,?_,by norm_num⟩
  · intro h
    have lo : 2 < N := by exact_mod_cast (show (2:ℝ) < N by linarith)
    have hi : N < 3 := by exact_mod_cast (show (N:ℝ) < 3 by linarith)
    omega
  · intro h
    have lo : 7 < N := by exact_mod_cast (show (7:ℝ) < N by linarith)
    have hi : N < 8 := by exact_mod_cast (show (N:ℝ) < 8 by linarith)
    omega

example (P : ℝ) :
    (P ∈ Set.Icc (100:ℝ) 400 ↔
      ∃ δ ∈ Set.Icc (5:ℝ) 20, P*100 = 2000*δ) ∧
    2000*(10:ℝ)/100 = 200 ∧ 2000*(10:ℝ)/50 = 400 ∧
    2000*(5:ℝ)/50 = 200 ∧ 2000*(5/2:ℝ)/50 = 100 := by
  refine ⟨?_,by norm_num⟩
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨P/20,⟨by linarith, by linarith⟩,by ring⟩
  · rintro ⟨δ, ⟨lo,hi⟩,eq⟩
    exact ⟨by linarith, by linarith⟩

example {r : ℝ} (_hr : 0 < r) (N : ℕ) :
    HasDerivAt (fun x : ℝ => 2000*10/x) (-2) 100 ∧
    HasDerivAt (fun x : ℝ => 2000*x/100) 20 10 ∧
    HasDerivAt (fun x : ℝ => (N:ℝ)*(4*Real.pi/3)*x^3/10^12)
      (3*((N:ℝ)*(4*Real.pi/3)*r^3/10^12)/r) r := by
  refine ⟨?_,?_,?_⟩
  · have h := (hasDerivAt_const (100:ℝ) (2000*10:ℝ)).div
      (hasDerivAt_id' (100:ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := ((hasDerivAt_id' (10:ℝ)).const_mul 2000).div_const 100
    norm_num at h
    exact h
  · have h := (((hasDerivAt_id' r).pow 3).const_mul ((N:ℝ)*(4*Real.pi/3))).div_const (10^12)
    convert h using 1
    field_simp
    ring
```

**適用邊界**　不涵蓋雙膜、非球形與共享隔壁，也未驗證觀察誤差、活性劑動態、組織回縮或開放與關閉的時序。若原壓力已包含界面力，再加入此壓差可能重複計算。

## 第一百一十二批預作清單

固定一個有來源的區域供體，支付同一時間窗的蒸發與液態汗損失。水、鈉、鉀和氯各自檢查可用庫量。假定先保留最低水量與同期再吸收、淋巴回流所需的原庫存，不能用同窗新濾入量事後補足資格。比較全體收支與局部供應能力。

- NSForge infer 預檢摘要 `d9e2c4aa26d8b7d23cbb56acfd18d8276d63d30bbb9aa5b7105fa57e24378aac`。四區中前兩區在此例沒有可付的鉀。另兩區水量 x、y（µL），鉀量 k、l（nmol），皆非負。x+y=12，2k=5x，2l=5y，k+l=30。x>6 未定。這個比值只適用於給定組成的合成窗。另核指名供體須獨自支付全窗的兩個分案、每區最多 20 nmol 時的線性假陽性，以及量測在細胞換水前後的差異。
- 查重 NSForge bed-grant、evaporation-volume、sweat-loss，Bridge BedGrant.bank_balance、TissueWater.water_conserved、TissueKCl.balances。以一次指名扣款和地方保留量代入舊式。只核局部供體、水鹽與合計，未推定皮膚或其他區的實測汗量，也不從總熱反推供體。

### 第一百一十二批處置與重播

**兩區可付鉀量各 20 nmol，全窗須支付 30 nmol。若允許分攤，兩區各付 15 nmol 即可。若指定一區獨自支付，兩種指派都失敗。** [NSForge 固定輸入](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/examples/infer/regional-evaporation.json)與預檢摘要一致。線性查詢 x>6 回傳 `underdetermined`，兩個水量見證 (x,y) 為 (7,5)、(6,6) µL。這兩例都需要分攤。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/tests/test_regional_evaporation.py)另核單一供體與量測時點。

- **總量與組成。** 第 11 例對照[純蒸發](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/examples/infer/evaporation-volume.json)及[汗液損失](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/examples/infer/sweat-loss.json)。同窗氣道 4 mg、基礎 2 mg、汗液 6 mg，其中汗液蒸發 4 mg、流走 2 mg。取 2.42 J/mg、1000 mg/mL，得到 24.2 J、蒸發 10 µL、總失水 12 µL。Na、K、Cl 按整份汗液計，分別為 300、30、330 nmol。5/2 nmol/µL 是鉀相對於此窗全部失水的比例，汗液本身為 5 nmol/µL。
- **先留原庫，再扣一次。** 第 1、8、13 例重用[區域濾出上限](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/examples/formal/bed-grant.json)及 [BedGrant.bank_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/e6c9e5bf58decb8e5d246ba4cf0b18ce0317b14b/lean/FluidKinetics.lean#L475-L528)。每個水或鹽帳獨立使用同量綱的數量。d 為指定區，只有 e_d=E，其他 eᵢ=0。Sᵢ 是原庫，mᵢ 是保留底額，Rᵢ、Lᵢ 是再吸收與淋巴回流。令 stock=Sᵢ−mᵢ−eᵢ、returned=Rᵢ+Lᵢ。須有 Rᵢ+Lᵢ+eᵢ≤Sᵢ−mᵢ。若濾入 Fᵢ 滿足既有分額上限，則扣款後區域量 S′ᵢ≥mᵢ+Fᵢ，血漿及區域總帳滿足 P′+ΣS′ᵢ+E=P+ΣSᵢ。水帳以 mL 計，取底額 10、回流 0.003、失水 0.012。原量 10.014 即使另濾入 0.025 仍不合資格，10.015 則恰可支付。
- **兩種可行域。** 第 2、6、7、9 例讓前兩區可付鉀量為零，另兩區可付量 U、V 非負。在其餘條件已足夠時，分攤可行等價於 U+V≥30；存在單一合格區等價於 U≥30 或 V≥30。區內扣量向量相同且 E>0 才能識別同一供體。E=0 時向量無法辨別指派。水、鈉、鉀和氯必須全由同一指定區支付，不能把一區的水和另一區的鉀拼成合格的供體。

| U、V (nmol) | 線性分攤 | 指定 x 區獨付 12 µL | 指定 y 區獨付 12 µL |
| --- | --- | --- | --- |
| 30、30 | 可行 | 可行，x>6 | 可行，x=0 |
| 30、20 | 可行 | 可行，x>6 | 不可行 |
| 20、30 | 可行 | 不可行 | 可行，x=0 |
| 20、20 | 可行 | 不可行 | 不可行 |
| 14、14 | 不可行 | 不可行 | 不可行 |

- **內部交換與電荷。** 第 3 至 5 例重用 [TissueWater.water_conserved、positive_volumes](https://github.com/u9401066/nsforge-lean4-bridge/blob/e6c9e5bf58decb8e5d246ba4cf0b18ce0317b14b/lean/FluidKinetics.lean#L234-L254)、[TissueKCl.balances](https://github.com/u9401066/nsforge-lean4-bridge/blob/e6c9e5bf58decb8e5d246ba4cf0b18ce0317b14b/lean/FluidKinetics.lean#L3041-L3086) 與 [UrinaryPotassium.charge_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/e6c9e5bf58decb8e5d246ba4cf0b18ce0317b14b/lean/FluidKinetics.lean#L2867-L2885)。各自滿足正體積與非負供體等適用條件時，把細胞也納入總量，跨細胞轉移會互相抵銷。單價鹽例令其他電荷項為零，只借用 Na+K=Cl 關係。等量 K、Cl 跨膜不改此局部電荷差。保留底額是換水前的限制，不能當作細胞換水後的保證。
- **相同末量。** 第 4、10、12 例中，I 為毛細交換結束後的間質水量，J 為其後移入細胞的有號水量，Y 為末量。真正扣款是 I−Y−J。以[既有換水式](https://github.com/u9401066/nsforge-mcp/blob/08fdbdc97d1c5075d349dd802ff14d3c95ca98e6/examples/graph/tissue-water.jsonl)取 I=10.048 mL、細胞水量 10 mL、胞內 3 mOsm、步長與時間常數皆為 1/4 秒。扣 12 µL 後胞外若有 3.0108 mOsm，則 J=0。扣 0 µL 且胞外有 3 mOsm，則 J=12 µL。兩者 Y 都是 10.036 mL。只量末量而缺少內移量或換水前觀察時無法分辨。

查過臨床索引、清冊、外部候選與 Mathlib，指名扣款以有限和上的條件式化簡。將以下十三例存成 `/tmp/regional-evaporation.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;185,201p;215,217p;226,254p;295p;390,407p;434p;475,528p;571,597p;614p;1019,1041p;1061p;1117,1158p;1178p;1476,1521p;1525,1569p;2855,2885p;2966p;2971,2989p;3009,3086p;3127p' lean/FluidKinetics.lean; cat /tmp/regional-evaporation.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。既有 `TissueKCl.exchange` 有 `if_pos` 與 `if_neg` 的棄用提示。

```lean
example {n : ℕ} (d : Fin n) {P A E : ℝ} (S m F R L w : Fin n → ℝ)
    (ha : 0 ≤ A) (hp : A ≤ P) (he : 0 ≤ E)
    (hs : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1)
    (hf : ∀ i, F i ∈ Set.Icc 0 (BedGrant.NSForgeExport.value A (w i)))
    (hr : ∀ i, 0 ≤ R i) (hl : ∀ i, 0 ≤ L i)
    (h : ∀ i, R i + L i + (if i = d then E else 0) ≤ S i - m i) :
    let e := fun i => if i = d then E else 0
    let bank := P - (∑ i, F i) + ∑ i, (R i + L i)
    let cap := fun i => S i + F i - R i - L i
    (∑ i, e i) = E ∧ 0 ≤ bank ∧
    (∀ i, m i + F i ≤ cap i - e i ∧ cap i - e i ≤ cap i) ∧
    bank + (∑ i, (cap i - e i)) + E = P + ∑ i, S i := by
  intro e bank cap
  let u := fun i => S i - m i - e i
  let r := fun i => R i + L i
  have hu (i) : r i ∈ Set.Icc 0 (u i) :=
    ⟨add_nonneg (hr i) (hl i), le_sub_iff_add_le.mpr (h i)⟩
  obtain ⟨hb, _, eq⟩ := BedGrant.bank_balance ha hp hs ht hf hu
  have paid : (∑ i, e i) = E := by simp [e]
  refine ⟨paid, hb, ?_, ?_⟩
  · intro i
    have hi : r i ≤ u i := (hu i).2
    have ei : 0 ≤ e i := by unfold e; split <;> first | assumption | exact le_rfl
    unfold r u at hi
    unfold cap
    exact ⟨by linarith only [hi], sub_le_self _ ei⟩
  · change bank + (∑ i, (u i - r i + F i)) = P + ∑ i, u i at eq
    have addBack (i) : cap i - e i = u i - r i + F i + m i := by
      unfold cap u r
      ring
    simp_rw [addBack]
    rw [Finset.sum_add_distrib]
    have split : (∑ i, u i) = (∑ i, S i) - (∑ i, m i) - E := by
      unfold u
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, paid]
    linarith only [eq,split]

example {n : ℕ} (d t : Fin n) (E : ℝ) :
    (∀ i, (if i = d then E else 0) = (if i = t then E else 0)) ↔ d = t ∨ E = 0 := by
  constructor
  · intro h
    by_cases e : d = t
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using h d)
  · rintro (rfl|rfl) i <;> simp

example {n : ℕ} (P Q E : ℝ) (before after cell inside outside : Fin n → ℝ)
    (h : Q + (∑ i, after i) + E = P + ∑ i, before i)
    (hshift : ∀ i, outside i + inside i = after i + cell i) :
    Q + (∑ i, outside i) + (∑ i, inside i) + E = P + (∑ i, before i) + ∑ i, cell i := by
  rw [add_assoc Q, ← Finset.sum_add_distrib]
  simp_rw [hshift]
  rw [Finset.sum_add_distrib]
  linarith only [h]

example {I E α u v C : ℝ} (ok : TissueWater.Shift.NSForgeExport.admissible α u v (I-E) C) :
    let J := TissueWater.Shift.NSForgeExport.value α u v (I-E) C
    let Y := I-E-J
    0 < C+J ∧ 0 < Y ∧ C+J+Y+E = C+I ∧
    I-Y-J = E ∧ (I-Y = E ↔ J = 0) := by
  intro J Y
  obtain ⟨hi, he⟩ := TissueWater.positive_volumes ok
  have hs : C+J+Y = C+(I-E) := TissueWater.water_conserved α u v (I-E) C
  refine ⟨hi,he,by linarith only [hs], ?_, ?_⟩
  · unfold Y
    ring
  · unfold Y
    constructor <;> intro h <;> linarith

example {k l Cl K a b α r : ℝ} (hk : K ∈ Set.Icc 0 Cl)
    (ok : TissueKCl.NSForgeExport.admissible α b a (l-Cl) (k-K) r) :
    let Na := UrinaryPotassium.NSForgeExport.value 0 Cl 0 0 K
    let J := TissueKCl.NSForgeExport.value α b a (l-Cl) (k-K) r
    Na + K = Cl ∧ (a-J)+(k-K+J)+K = a+k ∧ (b-J)+(l-Cl+J)+Cl = b+l ∧
    ∀ N : ℝ, (N-Na)+(k-K+J)-(l-Cl+J) = N+k-l := by
  intro Na J
  obtain ⟨he, _⟩ := UrinaryPotassium.charge_balance
    (show UrinaryPotassium.NSForgeExport.admissible 0 Cl 0 0 K from
      ⟨hk.1.trans hk.2, hk.1, hk.2, le_rfl, le_rfl, le_rfl⟩)
  have neutral : Na+K = Cl := by simpa [UrinaryPotassium.NSForgeExport.satisfies] using he
  obtain ⟨_, _, _, _, _, _, h1, h2, _⟩ := TissueKCl.balances ok
  change (a-J)+(k-K+J) = a+(k-K) at h1
  change (b-J)+(l-Cl+J) = b+(l-Cl) at h2
  exact ⟨neutral, by linarith only [h1], by linarith only [h2],
    fun N => by linarith only [neutral]⟩

example (x y k l : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x+y = 12) (hk : 2*k = 5*x) (hl : 2*l = 5*y) :
    k+l = 30 ∧ (x > 6 ↔ k > 15) ∧
    (x = 0 ↔ k = 0) ∧ (x = 12 ↔ k = 30) ∧
    ((x = 12 ∨ y = 12) ↔
      (x = 12 ∧ y = 0 ∧ k = 30 ∧ l = 0) ∨ (x = 0 ∧ y = 12 ∧ k = 0 ∧ l = 30)) ∧
    x ∈ Set.Icc (0:ℝ) 12 ∧ y ∈ Set.Icc (0:ℝ) 12 := by
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ⟨hx,by linarith⟩, ⟨hy,by linarith⟩⟩
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · constructor
    · rintro (h|h)
      · exact Or.inl ⟨h,by linarith,by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,h,by linarith,by linarith⟩
    · rintro (⟨h,_⟩|⟨_,h,_⟩)
      · exact Or.inl h
      · exact Or.inr h

example {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ((∃ k ∈ Set.Icc 0 U, 30-k ∈ Set.Icc 0 V) ↔ 30 ≤ U+V) ∧
    ((∃ k ∈ Set.Icc 0 U, 30-k ∈ Set.Icc 0 V ∧ (k = 0 ∨ k = 30)) ↔
      30 ≤ U ∨ 30 ≤ V) ∧
    (U = 20 → V = 20 → (15:ℝ) ≤ U ∧ 30-15 ≤ V ∧ ¬(30 ≤ U ∨ 30 ≤ V)) ∧
    (U ≤ 14 → V ≤ 14 → U+V < 30) := by
  refine ⟨?_,?_,?_,by intros; linarith⟩
  · constructor
    · rintro ⟨k,⟨_,a⟩,_,b⟩
      linarith
    · intro h
      refine ⟨min 30 U, ⟨le_min (by norm_num) hu, min_le_right _ _⟩,
        sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_total 30 U with b|b
      · rw [min_eq_left b]
        linarith
      · rw [min_eq_right b]
        linarith
  · constructor
    · rintro ⟨k,⟨_,a⟩,⟨_,b⟩,h|h⟩
      · right
        linarith
      · left
        linarith
    · rintro (h|h)
      · exact ⟨30,⟨by norm_num,h⟩,⟨by norm_num,by linarith⟩,Or.inr rfl⟩
      · exact ⟨0,⟨le_rfl,hu⟩,⟨by norm_num,by linarith⟩,Or.inl rfl⟩
  · rintro rfl rfl
    norm_num

example {n : ℕ} (d : Fin n) {E : ℝ} (he : 0 ≤ E)
    (S m R L : Fin n → ℝ) (old : ∀ i, R i+L i ≤ S i-m i) :
    (∀ i, R i+L i+(if i = d then E else 0) ≤ S i-m i) ↔
    E ≤ S d-m d-R d-L d ∧ 0 ≤ E := by
  constructor
  · intro h
    have hd := h d
    simp only [ite_true] at hd
    exact ⟨by linarith only [hd],he⟩
  · rintro ⟨hd,_⟩ i
    by_cases e : i = d
    · subst i
      simp
      linarith only [hd]
    · simpa [e] using old i

example :
    let opening : ℝ := 10
    let fresh : ℝ := 12/1000
    let loss : ℝ := 12/1000
    opening + fresh - loss ≥ 10 ∧ ¬(loss ≤ opening-10) ∧
    (10+loss)+0-loss ≥ 10 ∧ loss ≤ (10+loss)-10 ∧
    (12:ℝ) ≤ 12+0 ∧ (30:ℝ) ≤ 0+30 ∧
    ¬(((12:ℝ) ≤ 12 ∧ (30:ℝ) ≤ 0) ∨ ((12:ℝ) ≤ 0 ∧ (30:ℝ) ≤ 30)) := by
  norm_num

example (I Y e shift : ℝ) (h : Y = I-e-shift) :
    (e > 6 ↔ I-Y-shift > 6) ∧
    ((I-Y = 12 ∧ shift = 12) → e = 0) ∧
    ((I-Y = 0 ∧ shift = -12) → e = 12) := by
  refine ⟨by constructor <;> intro <;> linarith,?_,?_⟩ <;> rintro ⟨a,b⟩ <;> linarith

example :
    (4+2+4 : ℝ)*2.42 = 24.2 ∧ (4+2+6 : ℝ)/1000 = 12/1000 ∧
    (6:ℝ)*50 = 300 ∧ (6:ℝ)*5 = 30 ∧ (6:ℝ)*55 = 330 ∧
    (300:ℝ)+30 = 330 ∧ 2*30 = (5:ℝ)*12 := by
  norm_num

example :
    let α := TissueWater.Alpha.NSForgeExport.value (1/4) (1/4)
    let I : ℝ := 10.048
    let paid := I-12/1000
    let J := TissueWater.Shift.NSForgeExport.value α 3.0108 3 paid 10
    let J' := TissueWater.Shift.NSForgeExport.value α 3 3 I 10
    α = 1/2 ∧ J = 0 ∧ J' = 12/1000 ∧
    paid-J = 10.036 ∧ I-J' = 10.036 ∧
    1000*(I-(paid-J)-J) = 12 ∧ 1000*(I-(I-J')-J') = 0 := by
  norm_num [TissueWater.Alpha.NSForgeExport.value,TissueWater.Shift.NSForgeExport.value]

example :
    let F := BedGrant.NSForgeExport.value (1/10) (1/4)
    let R : ℝ := 3/1000
    let E : ℝ := 12/1000
    10.014-R-E < 10 ∧ 10 ≤ 10.014-R-E+F ∧
    10.015-R-E = 10 ∧ 10.015-R-E+F = 10+F := by
  norm_num [BedGrant.NSForgeExport.value]
```

**適用邊界**　只核對一個已給定組成、時窗及候選供體的合成收支。未驗證實際區域汗量、汗腺分布、分區熱傳、量測精度或軟體提交順序。

## 第一百一十三批預作清單

每段以完整受理的等長時間窗核對顯汗分泌的最大步平均速率與最早達峰窗，另保留蒸發、流走、汗鹽總量。資料如只含首末和累計，檢查能否識別峰值與時段。

- NSForge infer 預檢 `a8b46903531b9392730a2aa0cf678f7db8d8924f73d9e6dc5dcdcd9179354071`。四個 0.25 秒窗，首尾各 2 mg，合計 16 mg，皆非負。第二窗超過 8 mg 未定。另查任一窗超過與最早達峰的差異，重複最大值、皆零、單窗及矛盾輸入。
- 重用既有 sweat-loss 分流、等窗收支與 mathlib Finset 的求和和最大值。以質量除以窗長得到窗平均速率，分開汗液本身與全部皮膚及呼吸道失水。同峰取最早窗。沒有窗內瞬時峰值、病人生理參數推論或由稀疏樣本內插。

### 第一百一十三批處置與重播

**首末窗各 2 mg，四窗合計 16 mg，最大窗平均速率仍可取 24 至 48 mg/s 的任一實數。峰值相同時，最早達峰的時刻也可能不同。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ef7304d6d4c68c3479282cd487ef76b8fa67b187/examples/infer/sweat-peak.json)與預檢摘要相符。第二窗是否超過 8 mg 的線性查詢回傳 `underdetermined`，兩個見證的中間兩窗為 (12,0) 與 (8,4) mg。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/ef7304d6d4c68c3479282cd487ef76b8fa67b187/tests/test_sweat_peak.py)另核跨窗越界、最早達峰及總量守恆。

- **完整等長窗。** 第 1 至 5 例對任意非空有限序列，取相同正窗長 t 秒、各窗分泌量 mᵢ mg。以 Mathlib [Finset.exists_max_image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean#L386-L391) 取得最大率，再在同值索引集合用 `min'` 找唯一最早窗。按時間順序比較時，只在新值嚴格較大才換窗。單窗及全零序列都取第 1 窗。若 mᵢ≥0、窗數 k、總量 S，則 S/(kt)≤峰值≤S/t。峰值大於 z 等價於存在一窗 mᵢ>zt。不同窗長不可用質量排序，例如 3 mg/1 s 的速率低於 2 mg/0.25 s。
- **任一窗與指定窗。** 第 6 至 8 例取 t=1/4 秒，中間兩窗 a+b=12。必有 max(a,b)≥6，且兩端都只有 2。峰值超過 32 mg/s 等價於 a>8 或 b>8。第二窗最早達峰則等價於 a≥6。對任意指定峰值 p∈[24,48]，令 a=p/4、b=12−a 就能達到；p>24 時互換兩窗會改變峰窗。若總量改為 S，非負可行恰需 S≥4；兩個內窗都不超過 8 的可行條件為 4≤S≤20。故 S=3 無解，S=21 必有一窗越界，但 (9,8) 與 (8,9) 仍給不同的越界時刻。

以下第 12 例按段首為零列出峰窗起點。兩個內窗相同時採較早者。

| 四窗分泌量 (mg) | 峰值 (mg/s) | 峰窗起點 (s) | 第二窗 >8 mg | 任一窗 >8 mg |
| --- | --- | --- | --- | --- |
| 2、6、6、2 | 24 | 0.25 | 否 | 否 |
| 2、8、4、2 | 32 | 0.25 | 否 | 否 |
| 2、4、8、2 | 32 | 0.50 | 否 | 否 |
| 2、10、2、2 | 40 | 0.25 | 是 | 是 |
| 2、2、10、2 | 40 | 0.50 | 否 | 是 |
| 2、12、0、2 | 48 | 0.25 | 是 | 是 |
| 2、0、12、2 | 48 | 0.50 | 否 | 是 |

- **總鹽、熱與水仍相同。** 第 9 至 11 例重用 [RenalBalance.step](https://github.com/u9401066/nsforge-lean4-bridge/blob/de846b9760a589ce71fe9457d7fef43b8da85ec3/lean/FluidKinetics.lean#L311-L326) 的非負份額分流與 [UrinaryPotassium.charge_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/de846b9760a589ce71fe9457d7fef43b8da85ec3/lean/FluidKinetics.lean#L2867-L2885) 的單價鹽特例。分流時 fraction 取當窗蒸發比，剩餘部分為流走量。各窗 Na+K=Cl 則累積量也閉合。對照[汗液分流](https://github.com/u9401066/nsforge-mcp/blob/ef7304d6d4c68c3479282cd487ef76b8fa67b187/examples/infer/sweat-loss.json)時，將整秒汗量上限明示改為 16 mg。假設水密度 1000 mg/mL、每窗四分之一蒸發，整秒顯汗蒸發 4 mg、流走 12 mg。另有基礎皮膚及呼吸道蒸發 6 mg，故失水共 22 µL，潛熱 24.2 J。鹽按完整 16 mg 分泌量計，50、5、55 mmol/L 對應 Na、K、Cl 各 4/5、2/25、22/25 µmol。此時顯汗蒸發峰率為分泌峰率的四分之一。蒸發比若逐窗改變，仍有分流守恆，但不能沿用固定倍率。

查過清冊、臨床索引、外部候選與 Mathlib。事件間距給出的計數界不直接適用於質量序列。將以下十二例存成 `/tmp/sweat-peak.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;299,330p;339p;390,407p;434p;571,597p;614p;1476,1521p;1525,1569p;2855,2885p;2966p' lean/FluidKinetics.lean; cat /tmp/sweat-peak.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {n : ℕ} (mass : Fin (n+1) → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃! i, (∀ j, mass j / t ≤ mass i / t) ∧
      ∀ j, mass j / t = mass i / t → i ≤ j := by
  let f := fun j => mass j / t
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let ties := Finset.univ.filter (fun j => mass j = mass k)
  have nonempty : ties.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let i := ties.min' nonempty
  have hi : mass i = mass k := (Finset.mem_filter.mp (ties.min'_mem nonempty)).2
  have first (j) (hj : f j = f i) : i ≤ j := by
    have eq : mass j = mass i := (div_left_inj₀ ht.ne').mp hj
    exact ties.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.trans hi⟩)
  have top (j) : f j ≤ f i := by
    change mass j / t ≤ mass i / t
    rw [hi]
    exact hmax j (Finset.mem_univ _)
  refine ⟨i, ⟨top,first⟩, ?_⟩
  rintro j ⟨hj,earliest⟩
  have eq : f j = f i := le_antisymm (top j) (hj i)
  exact le_antisymm (earliest i eq.symm) (first j eq)

example {n : ℕ} (mass : Fin (n+1) → ℝ) {t : ℝ} (ht : 0 < t)
    (hn : ∀ j, 0 ≤ mass j) (i : Fin (n+1))
    (top : ∀ j, mass j / t ≤ mass i / t) (z : ℝ) :
    let total := ∑ j, mass j
    total / (((n:ℝ)+1)*t) ≤ mass i / t ∧ mass i / t ≤ total / t ∧
    (mass i / t > z ↔ ∃ j, mass j > z*t) ∧
    (total = 0 ↔ ∀ j, mass j = 0) := by
  intro total
  have h j : mass j ≤ mass i := (div_le_div_iff_of_pos_right ht).mp (top j)
  have bound : total ≤ ((n:ℝ)+1)*mass i := by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ mass (mass i) (fun j _ => h j)
  have single (j) : mass j ≤ total :=
    Finset.single_le_sum (f := mass) (fun k _ => hn k) (Finset.mem_univ j)
  refine ⟨?_, (div_le_div_iff_of_pos_right ht).mpr (single i), ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) ht]
    linarith only [mul_le_mul_of_nonneg_right bound ht.le]
  · exact ⟨fun hz => ⟨i,(lt_div_iff₀ ht).mp hz⟩, fun ⟨j,hj⟩ =>
      lt_of_lt_of_le ((lt_div_iff₀ ht).mpr hj) (top j)⟩
  · exact ⟨fun hz j => le_antisymm ((single j).trans hz.le) (hn j),
      fun hz => by simp [total,hz]⟩

example {n : ℕ} (mass : Fin (n+1) → ℝ) (i : Fin (n+1)) {t : ℝ}
    (earliest : ∀ j, mass j / t = mass i / t → i ≤ j)
    (flat : ∀ j, mass j = mass 0) : i = 0 := by
  exact le_antisymm (earliest 0 (by rw [flat i])) (Fin.zero_le _)

example (x : Fin 1 → ℝ) (t : ℝ) :
    (∑ i, x i) = x 0 ∧ (∀ i, x i / t = x 0 / t) := by
  exact ⟨by simp, fun i => by rw [Subsingleton.elim i 0]⟩

example {x y t : ℝ} (ht : 0 < t) :
    let chosen := if x/t < y/t then y else x
    chosen / t = max (x/t) (y/t) ∧
    (x/t < y/t ↔ x < y) ∧ (x = y → chosen = x) ∧
    (max x y)/t = max (x/t) (y/t) := by
  intro chosen
  have ord := div_lt_div_iff_of_pos_right (a := x) (b := y) ht
  refine ⟨?_,ord,fun he => by simp [chosen,he],?_⟩
  · unfold chosen
    split
    · exact (max_eq_right (by linarith)).symm
    · exact (max_eq_left (by linarith)).symm
  · rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right ht).mpr h)]
    · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right ht).mpr h)]

example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 2+a+b+2 = 16) :
    let peak := max (max 2 a) (max b 2)
    peak = max a b ∧ peak ∈ Set.Icc (6:ℝ) 12 ∧
    (peak > 8 ↔ a > 8 ∨ b > 8) ∧
    (peak = 6 ↔ a = 6 ∧ b = 6) ∧
    (a ≥ b ↔ 6 ≤ a) ∧ (peak / (1/4) ∈ Set.Icc (24:ℝ) 48) := by
  intro peak
  have low : 6 ≤ max a b := by linarith [le_max_left a b,le_max_right a b]
  have high : max a b ≤ 12 := max_le (by linarith) (by linarith)
  have eq : peak = max a b := by
    refine le_antisymm (max_le (max_le (by linarith) (le_max_left _ _))
      (max_le (le_max_right _ _) (by linarith))) ?_
    exact max_le ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  rw [eq]
  refine ⟨rfl,⟨low,high⟩,lt_max_iff,?_,?_,⟨by linarith,by linarith⟩⟩
  · constructor
    · intro e
      constructor <;> linarith [le_max_left a b,le_max_right a b]
    · rintro ⟨rfl,rfl⟩
      simp
  · constructor <;> intro <;> linarith

example (S : ℝ) :
    ((∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 2+a+b+2 = S) ↔ 4 ≤ S) ∧
    ((∃ a b : ℝ, a ∈ Set.Icc (0:ℝ) 8 ∧ b ∈ Set.Icc (0:ℝ) 8 ∧ 2+a+b+2 = S) ↔
      S ∈ Set.Icc (4:ℝ) 20) := by
  constructor
  · constructor
    · rintro ⟨a,b,ha,hb,h⟩
      linarith
    · intro h
      exact ⟨S-4,0,by linarith,le_rfl,by ring⟩
  · constructor
    · rintro ⟨a,b,⟨ha,ua⟩,⟨hb,ub⟩,h⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hl,hu⟩
      exact ⟨(S-4)/2,(S-4)/2,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring⟩

example {rate : ℝ} (h : rate ∈ Set.Icc (24:ℝ) 48) :
    let a := rate/4
    let b := 12-a
    0 ≤ a ∧ 0 ≤ b ∧ 2+a+b+2 = 16 ∧
    max a b/(1/4) = rate ∧ max b a/(1/4) = rate ∧
    (b < a ↔ 24 < rate) := by
  obtain ⟨hl,hu⟩ := h
  intro a b
  have hba : b ≤ a := by unfold b a; linarith
  rw [max_eq_left hba,max_eq_right hba]
  unfold b a
  exact ⟨by linarith,by linarith,by ring,by ring,by ring,
    by constructor <;> intro <;> linarith⟩

example {n : ℕ} (mass η : Fin n → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hf : ∀ i, η i ∈ Set.Icc (0:ℝ) 1) (c : ℝ) :
    let runoff := fun i => RenalBalance.NSForgeExport.value (mass i) (η i)
    (∀ i, runoff i ∈ Set.Icc 0 (mass i)) ∧
    (∑ i, runoff i) + (∑ i, η i * mass i) = ∑ i, mass i ∧
    (∑ i, c * mass i / 1000) = c * (∑ i, mass i) / 1000 := by
  intro runoff
  have split i := RenalBalance.step (filtered := mass i) (fraction := η i)
    ⟨hm i,hf i⟩ le_rfl
  refine ⟨fun i => (split i).2.1,?_,?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (split i).1
  · rw [Finset.mul_sum,Finset.sum_div]

example {n : ℕ} (na k cl : Fin n → ℝ) (hk : ∀ i, k i ∈ Set.Icc 0 (cl i))
    (hn : ∀ i, na i = UrinaryPotassium.NSForgeExport.value 0 (cl i) 0 0 (k i)) :
    (∑ i, na i) + (∑ i, k i) = ∑ i, cl i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (UrinaryPotassium.charge_balance
    (show UrinaryPotassium.NSForgeExport.admissible 0 (cl i) 0 0 (k i) from
      ⟨(hk i).1.trans (hk i).2, (hk i).1, (hk i).2, le_rfl, le_rfl, le_rfl⟩)).1
  rw [hn i]
  simpa [UrinaryPotassium.NSForgeExport.satisfies] using h

example (mass : Fin 4 → ℝ) (hs : (∑ i, mass i) = 16)
    (i : Fin 4) (hp : ∀ j, mass j ≤ mass i) :
    (∑ j, mass j / 4) = 4 ∧
    (∑ j, (mass j - mass j / 4)) = 12 ∧
    2.42*(6 + ∑ j, mass j / 4) = 24.2 ∧
    (6 + (∑ j, mass j))/1000 = 22/1000 ∧
    (∑ j, mass j * 50/1000) = 4/5 ∧
    (∑ j, mass j * 5/1000) = 2/25 ∧
    (∑ j, mass j * 55/1000) = 22/25 ∧
    (∀ j, (mass j/4)/(1/4) ≤ (mass i/4)/(1/4)) ∧
    4*((mass i/4)/(1/4)) = mass i/(1/4) := by
  have hw : (∑ j, mass j / 4) = 4 := by rw [← Finset.sum_div,hs]; norm_num
  refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,by ring⟩
  · rw [Finset.sum_sub_distrib,hs,hw]
    norm_num
  · rw [hw]; norm_num
  · rw [hs]; norm_num
  · rw [← Finset.sum_div,← Finset.sum_mul,hs]; norm_num
  · rw [← Finset.sum_div,← Finset.sum_mul,hs]; norm_num
  · rw [← Finset.sum_div,← Finset.sum_mul,hs]; norm_num
  · intro j
    linarith only [hp j]

example :
    let t : ℝ := 1/4
    let peak := fun a b : ℝ => max (max 2 a) (max b 2)/t
    let start := fun a b : ℝ => if a < b then 2*t else t
    peak 6 6 = 24 ∧ start 6 6 = t ∧
    peak 10 2 = 40 ∧ peak 2 10 = 40 ∧ start 10 2 = t ∧ start 2 10 = 2*t ∧
    peak 12 0 = 48 ∧ peak 0 12 = 48 ∧ peak 8 4 = 32 ∧ peak 4 8 = 32 ∧
    peak (7/2) (17/2) = 34 ∧ start (7/2) (17/2) = 2*t ∧
    peak 9 8 > 32 ∧ peak 8 9 > 32 ∧ 2+9+8+2 = (21:ℝ) ∧
    (5/2:ℝ)/t = 10 ∧ ((3:ℝ) > 2 ∧ (3:ℝ)/1 < 2/t) := by
  norm_num [max_def]
```

**適用邊界**　僅限已完整觀察的非空等長窗與精確比較。缺窗時無法用零量代替，也未核對窗內瞬時峰值、稀疏觀察內插、浮點近似相等或人體參數。

## 第一百一十四批預作清單

平行器官和閉腔在同一時段使用一份動脈流出量。指定一個未給組織交換使用的供血床，按當期實流核對閉腔要求。不同氣體沿同一血流分別計 mL STPD。無穿膜的氣體保留原量，沒有淨交換不代表沒有使用血流。

- NSForge infer 預檢 `a012f51654a7e423983aeab6ab1433aabbeb58ae4378d0ea2ddd48118f58baf8`。總量 100 mL、器官使用 80 mL、閉腔要求 20 mL。只知剩餘總額無法證明指名床可給 20。另核要求 30、零流、不同氣體的重複配額、反向釋出和同窗供體限制。
- 重用 parallel-beds、bidirectional-gas、BedGrant.total_budget 與 bank_balance。把指名床切成閉腔和原量回流，另檢每一物種的當拍組織攝取與釋出，不用釋出補其他床的起始額度。血流與物質帳分開。僅合成配置，未推斷實際腔室來源或通透性。
### 第一百一十四批處置與重播

**總共剩 20 mL，指定的床仍可能只剩 19.5 mL。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/928828975f0110da9cca759b1e3d09a32d0ae7d0/examples/infer/cavity-perfusion.json)與預檢逐字一致，查詢 `reserved ≥ request` 回傳 `underdetermined`。同窗總血量 100 mL 中，組織使用 80 mL，指定床和其他床若各有 (20,0) mL 可供應閉腔 20 mL，改成 (39/2,1/2) mL 即不足。要求 30 mL 則必定不足。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/928828975f0110da9cca759b1e3d09a32d0ae7d0/tests/test_cavity_perfusion.py)也區分「指定床測得 21 mL」的輸入不一致，以及「測得 0 mL、要求 20 mL」的可行輸入但供應不足。

- **只分一次血量。** 第 1、2、9、11 例。血量 O 為所有組織使用床的聯集，共用同一床只計一次。指定床 B 在聯集之外，U 為其他血量，三者非負且相加等於當窗血量。閉腔要求 C≥0，恰能全額供應的條件是 C≤B。未交換血量為 B−C+U。用總流量 Q 和指定床流量 q（同單位）分配實際血量 D 時，Q,D>0 下，C=Df 與 B=Dq/Q 給出 fQ≤q。沿用[平行床](https://github.com/u9401066/nsforge-mcp/blob/928828975f0110da9cca759b1e3d09a32d0ae7d0/examples/infer/parallel-beds.json)，總流量 6 L/min 一秒有 100 mL，指定床佔 1/8 或 2/8 即可翻轉 20 mL 的決策。若 Q=D=0，所有非負局部額度及可接受要求皆為零，無須取比。兩者只有一個為零時，不採用上述比例映射。
- **逐物種先核供體再合帳。** 第 3 至 5 例以同一份血量分配各氣體。假設動脈氣體含量均勻，每 mL 血含 c mL STPD。總氣量 A、各床非負份額 sᵢ 且 Σsᵢ≤1。取當窗交換 Jᵢ，正號表示從血進入組織或腔。若各自滿足 −原存量ᵢ≤Jᵢ≤Asᵢ，將正部作提款、負部絕對值作回款，重用 [BedGrant.total_budget 與 bank_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/f9916b4c50c238de11b861fa0863c277ad9838af/lean/FluidKinetics.lean#L497-L528)，得到 Σmax(Jᵢ,0)≤A、回流量 A−ΣJᵢ 非負，各庫非負且合計守恆。當窗回款不增加授權額。這些界限仍須另加零灌流就零交換的條件，否則在零流量時負向轉移仍可能落在區間內。
- **壓差與灌流分開。** 第 6、7、10 例重用 [PerfusedExchange.donor_bounds 與 no_flow](https://github.com/u9401066/nsforge-lean4-bridge/blob/f9916b4c50c238de11b861fa0863c277ad9838af/lean/FluidKinetics.lean#L948-L1015)。第 7 例代入過床血量 q 和所含氣量 cq。第 10 例改用同單位正容量 Kb,Kc（氣量除以壓力）和血、腔氣量 A,B。先取接觸係數 1 的平衡轉移，再按膜導通乘時長 G≥0 對應的進度因子縮放。轉移仍在 [−B,A]，為零恰在 G=0 或 A/Kb=B/Kc。零灌流時血中支路量和容量皆為零，依零流分支處理，不除以零容量。無通透或壓差為零都不能取消原先對血量的要求。

第 8、11 例和上游對照。給 O=80、B=15、U=5、C=10 mL，尚有 10 mL 原樣回流。以下各列共用一次分配，氣量單位 mL STPD。組織、腔原量各 2、1。末列取[雙向氣量](https://github.com/u9401066/nsforge-mcp/blob/928828975f0110da9cca759b1e3d09a32d0ae7d0/examples/infer/bidirectional-gas.json)的量值 2 作合成對照。

| c | 組織轉移 | 腔轉移 | 血中回量 | 組織、腔末量 |
| --- | --- | --- | --- | --- |
| 1/5 | 16 | −1 | 5 | 18、0 |
| 1/10 | −2 | 1 | 11 | 0、2 |
| 1/8 | 0 | 0 | 25/2 | 2、1 |
| 1/5 | −2 | 2 | 20 | 0、3 |

首列若改為 (+17,−1)，總量足夠但組織入口只有 16。第二列若改為 (−2,+2)，淨額為零但腔入口只有 1。改為 (+1,−2) 也會透支腔原量。逐筆檢查才能排除這些配置。

查過清冊、臨床索引、外部候選及 Mathlib 的有限和。將以下十一例存成 `/tmp/cavity-perfusion.lean` 後，在上述固定版 Bridge 執行 `{ sed -n '1p;185,201p;215,217p;226,254p;295p;475,528p;936,1015p' lean/FluidKinetics.lean; cat /tmp/cavity-perfusion.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {Q O B U C : ℝ} (h : O + B + U = Q) (hu : 0 ≤ U) (hc : 0 ≤ C) :
    (C ≤ B ↔ ∃ bypass : ℝ, 0 ≤ bypass ∧
      C + bypass = B ∧ O + C + bypass + U = Q) ∧
    (C ≤ B → O + C ≤ Q) ∧ (B = 0 → C ≤ B → C = 0) := by
  refine ⟨⟨fun hcb => ⟨B - C, sub_nonneg.mpr hcb, by ring, by linarith⟩, ?_⟩,
    by intros; linarith, by intros; linarith⟩
  rintro ⟨v, hv, hsum, _⟩
  linarith

example : (80 : ℝ) + 20 + 0 = 100 ∧ 20 ≤ (20 : ℝ) ∧
    (80 : ℝ) + 39/2 + 1/2 = 100 ∧ (39 : ℝ)/2 < 20 ∧
    (∀ B U : ℝ, 80 + B + U = 100 → 0 ≤ U → B < 30) ∧
    (80 : ℝ) + 20 = 100 ∧ (80 : ℝ) + 20 + 20 > 100 := by
  norm_num
  intros
  linarith

example {n : ℕ} {Q c : ℝ} (q : Fin n → ℝ) (hQ : 0 < Q)
    (hc : 0 ≤ c) (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i ≤ Q) :
    (∀ i, 0 ≤ q i / Q) ∧ (∑ i, q i / Q) ≤ 1 ∧
    (∀ i, c * Q * (q i / Q) = c * q i) ∧ (∑ i, c * q i) ≤ c * Q := by
  refine ⟨fun i => div_nonneg (hq i) hQ.le, ?_, fun i => ?_, ?_⟩
  · rw [← Finset.sum_div, div_le_one hQ]
    exact ht
  · field_simp
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht hc

example {n : ℕ} {A : ℝ} {share stock J : Fin n → ℝ} (ha : 0 ≤ A)
    (hs : ∀ i, 0 ≤ share i) (ht : ∑ i, share i ≤ 1)
    (hx : ∀ i, 0 ≤ stock i) (hj : ∀ i, J i ∈ Set.Icc (-stock i) (A * share i)) :
    (∑ i, max (J i) 0) ≤ A ∧ 0 ≤ A - ∑ i, J i ∧
    (∀ i, 0 ≤ stock i + J i) ∧
    (A - ∑ i, J i) + (∑ i, (stock i + J i)) = A + ∑ i, stock i := by
  have hp : ∀ i, max (J i) 0 ∈ Set.Icc 0 (BedGrant.NSForgeExport.value A (share i)) :=
    fun i => ⟨le_max_right _ _, max_le (hj i).2 (mul_nonneg ha (hs i))⟩
  have hr : ∀ i, max (-J i) 0 ∈ Set.Icc 0 (stock i) :=
    fun i => ⟨le_max_right _ _, max_le (neg_le.mp (hj i).1) (hx i)⟩
  have h := BedGrant.bank_balance ha le_rfl hs ht hp hr
  have he : ∀ i, J i = max (J i) 0 - max (-J i) 0 := by
    intro i
    rcases le_total (J i) 0 with hi|hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring
  have ht' : (∑ i, J i) = (∑ i, max (J i) 0) - ∑ i, max (-J i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  have he' : (fun i => stock i + J i) =
      (fun i => stock i - max (-J i) 0 + max (J i) 0) := by
    funext i
    linarith only [he i]
  have hb : A - ∑ i, J i = A - (∑ i, max (J i) 0) + ∑ i, max (-J i) 0 := by
    rw [ht']; ring
  refine ⟨(BedGrant.total_budget ha hs ht hp).1.2, hb.symm ▸ h.1, ?_, ?_⟩
  · intro i
    linarith only [h.2.1 i, he i]
  · rw [hb, he']
    exact h.2.2

example {Q O B U C c J K : ℝ} (h : O + B + U = Q)
    (hu : 0 ≤ U) (hb : C ≤ B) (hc : 0 ≤ c) (hj : J ≤ c * O) (hk : K ≤ c * C) :
    let unused := B - C + U
    let out := (c * O - J) + (c * C - K) + c * unused
    0 ≤ unused ∧ 0 ≤ out ∧ out + J + K = c * Q := by
  have hn := add_nonneg (sub_nonneg.mpr hb) hu
  exact ⟨hn, add_nonneg (add_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk))
    (mul_nonneg hc hn), by rw [← h]; ring⟩

example {Q : ℝ} {q : ℕ → ℝ} (hQ : Q = 0)
    (h : ∀ i, q i ∈ Set.Icc 0 Q) : ∀ i, q i = 0 := by
  intro i
  exact le_antisymm ((h i).2.trans_eq hQ) (h i).1

open PerfusedExchange.NSForgeExport in
example {q c v k t : ℝ} (h : admissible (c * q) v k q t) :
    value (c * q) v k q t ∈ Set.Icc (-t) (c * q) ∧
    (q = 0 → value (c * q) v k q t = 0) ∧
    (k = 0 → value (c * q) v k q t = 0) ∧
    (0 < q → 0 < k → (value (c * q) v k q t = 0 ↔ c * v = t)) := by
  have hz := PerfusedExchange.no_flow h
  refine ⟨(PerfusedExchange.donor_bounds h).2.1,
    fun hq => hz.2 hq (by rw [hq, mul_zero]), fun hk => hz.1.mpr (.inl hk), ?_⟩
  intro hq hk
  rw [hz.1, or_iff_right hk.ne', mul_comm c q, mul_assoc, mul_right_inj' hq.ne']

example : (80 : ℝ) + 15 + 5 = 100 ∧ (15 : ℝ) - 10 + 5 = 10 ∧
    (80/5 - 16 : ℝ) + (10/5 - (-1)) + 10/5 = 5 ∧
    (80/10 - (-2) : ℝ) + (10/10 - 1) + 10/10 = 11 ∧
    (17 : ℝ) - 1 ≤ 100/5 ∧ (17 : ℝ) > 80/5 ∧
    (2 : ℝ) - 2 = 0 ∧ (2 : ℝ) > 10/10 := by norm_num

example {Q q D f : ℝ} (hq : 0 < Q) (hd : 0 < D) :
    (D * f ≤ D * (q / Q) ↔ f * Q ≤ q) ∧
    (D * f = 0 ↔ f = 0) := by
  rw [mul_le_mul_iff_right₀ hd, le_div_iff₀ hq, mul_eq_zero, or_iff_right hd.ne']
  exact ⟨Iff.rfl, Iff.rfl⟩

open PerfusedExchange.NSForgeExport in
example {A B Kb Kc G : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : 0 < Kb) (ht : 0 < Kc) (hg : 0 ≤ G) :
    let δ := (A * Kc - B * Kb) / (Kb + Kc) * (G / (G + Kb * Kc / (Kb + Kc)))
    δ ∈ Set.Icc (-B) A ∧ (δ = 0 ↔ G = 0 ∨ A / Kb = B / Kc) := by
  have h : admissible A Kc 1 Kb B :=
    ⟨ha, hb, hp.le, ht, zero_le_one, le_rfl, by positivity⟩
  have hδ := (PerfusedExchange.donor_bounds h).2.1
  simp only [value, one_mul, mul_comm Kb B, add_comm Kc Kb, Set.mem_Icc] at hδ
  have hd : 0 < G + Kb * Kc / (Kb + Kc) := by positivity
  have hr : G / (G + Kb * Kc / (Kb + Kc)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hg hd.le, (div_le_one hd).mpr (le_add_of_nonneg_right (by positivity))⟩
  constructor
  · exact ⟨le_trans (by simpa only [mul_one] using
        mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr hb))
        (mul_le_mul_of_nonneg_right hδ.1 hr.1),
      (mul_le_mul_of_nonneg_right hδ.2 hr.1).trans (mul_le_of_le_one_right ha hr.2)⟩
  · simp only [mul_eq_zero, div_eq_zero_iff, hd.ne', (add_pos hp ht).ne',
      or_false, sub_eq_zero, div_eq_div_iff hp.ne' ht.ne']
    exact or_comm

example : (100 : ℝ) * (1/8) < 20 ∧ (20 : ℝ) ≤ 100 * (2/8) ∧
    (80 : ℝ) + 2 * 10 + 10 > 100 ∧ (80 : ℝ)/8 + 10/8 + 10/8 = 25/2 ∧
    (80/5 - (-2) : ℝ) + (10/5 - 2) + 10/5 = 20 ∧
    (3 : ℝ) + 1 - 2 ≥ 0 ∧ (1 : ℝ) - 2 < 0 := by norm_num
```

**適用邊界**　以分區互斥、同窗血量、同物種標準乾氣量及非負初值為前提。指定床身分及各物種使用床的聯集由外部提供。此處未驗解剖來源、實際膜參數、壓力與腔形演化、浮點捨入或跨步實作。

## 第一百一十五批預作清單

同一肺泡庫的兩種氣體以相同有效容積換算分壓。區分乾氣分率乘環境壓的指標與實際含水肺泡分壓。成人族群濃度錨點不因濕度修正而自動成為濕氣參考。沒有足夠換算條件就分開報告。

- NSForge infer 預檢 `77dfdcef9d43cb54b254dadb6e074b0ab7207553b400d1d3eab5a85046205755`。環境壓 760 mmHg、水蒸氣 47 mmHg、乾氣分率 0.02 和 0.4，k 為實際乾氣量除以含容積下限的有效量，0<k≤1。50s=713k、5n=1426k。只知乾氣組成無法判定 s>14 mmHg，但同一拍兩分壓之比固定。另核低容積、無氣體、不同壓力、未指定參考與不一致例。
- 重用 VolatileAnesthetic 的 PressureIndex.common_units、FluidKinetics 的 partial_pressures、既有油相與氣體分配對照。壓力單位相消不能消去不同的濕度、分母或族群假設。此處核量綱及資訊邊界，不驗證兩劑臨床效果可加性。
### 第一百一十五批處置與重播

**同一拍的兩個分壓比固定為 20，但第一種氣體的分壓可能剛好 14 mmHg，也可能高於 14 mmHg。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/ab2fe61b792b8e710f61707e3ca0d17b49ea2dc1/examples/infer/carrier-pressure.json)與預檢逐字一致。查詢 s>14 得 `underdetermined`。兩個見證 (k,s,n) 分別為 (1413/1426,1413/100,1413/5) 與 (700/713,14,280)。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/ab2fe61b792b8e710f61707e3ca0d17b49ea2dc1/tests/test_carrier_pressure.py)另核空樣本、錯窗及不同參考壓。

- **共同分母。** 第 1 至 3、10 例。以相同標準乾氣量單位記實際總量 D≥0、正下限 H 及 E=max(D,H)，令 k=D/E。非空時 k∈(0,1] 且每個值都能由 D=kH 達到。對同一庫全部乾氣成分 xᵢ≥0、Σxᵢ=D，環境壓 P>水蒸氣壓 W≥0，標準壓和絕對溫度均正。重用 [WetVolume.partial_pressures](https://github.com/u9401066/nsforge-lean4-bridge/blob/d7d330c3ab13d8fa607ca488a47fecb2ca90340a/lean/FluidKinetics.lean#L822-L876) 核實際體積，再將分母換為由 E 算出的含水體積。第 2 例對任意 E≥D>0 得 pᵢ=(xᵢ/D)k(P−W)，且 P−W−Σpᵢ=(1−k)(P−W)，故加回水氣後恰等於 P 當且僅當 E=D。下限造成的差額不代表額外氣體。空樣本的各 xᵢ 都是零，有正下限時各氣體對應的量換算為零；乾氣分率與分壓比無定義。
- **同一步與不同步。** 第 4、5、9、12 例。分率為 1/50、2/5，餘下 29/50 屬其他成分，P=760、W=47 mmHg 時 n=20s，s 正好遍及 (0,713/50]。因此 s>14 等價於 k>700/713，也等價於 n>280。線性樣本要求 0<k≤1，指定 k=0 或 1.01 會產生矛盾。若 n 取 k=1/2 的樣本而 s 取 k=1 的樣本，所得比為 10。
- **單位和參考分開核對。** 第 6 至 9、11、12 例。重用 [PressureIndex.common_units](https://github.com/u9401066/nsforge-lean4-bridge/blob/d7d330c3ab13d8fa607ca488a47fecb2ca90340a/lean/VolatileAnesthetic.lean#L147-L159)，以正參考分率 m,n 和各自正參考壓 r,t 組成兩個分母。分子與分母的壓力同乘正數，兩項比值和不變。如果只將分子的 P 改為 k(P−W)，比值和則乘 k(P−W)/P。正分率 f 下，f·k(P−W)/(m·r)=f/m 恰需 r=k(P−W)。例如 14.26 mmHg 配 2% 和 713 mmHg 得 1，配 2% 和 760 mmHg 得 713/760。沿用[油相測量設計](https://github.com/u9401066/nsforge-mcp/blob/ab2fe61b792b8e710f61707e3ca0d17b49ea2dc1/examples/design/oil.json)對缺失壓比的限制。只給成人濃度錨點時，另列乾氣分率、環境壓指標與分壓，不擅自補入參考壓、含水條件或族群關係。

| P (mmHg) | W (mmHg) | k | 乾氣分率各乘 P (mmHg) | 採共同有效量的 s,n (mmHg) |
| --- | --- | --- | --- | --- |
| 760 | 47 | 1 | 15.2、304 | 14.26、285.2 |
| 760 | 47 | 1/2 | 15.2、304 | 7.13、142.6 |
| 760 | 47 | 700/713 | 15.2、304 | 14、280 |
| 700 | 47 | 1 | 14、280 | 13.06、261.2 |

固定 W=47、k=1 時，兩種環境壓下 s 的比是 653/713，小於 700/760。一般而言，對 P,Q>W>0，(P−W)/(Q−W)=P/Q 恰需 P=Q。

查過清冊、臨床索引、外部候選及 Mathlib 的正分母比較式。將以下十二例存成 `/tmp/carrier-pressure.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;822,876p' lean/FluidKinetics.lean; sed -n '44p;90,93p;147,159p' lean/VolatileAnesthetic.lean; cat /tmp/carrier-pressure.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {D H : ℝ} (hd : 0 ≤ D) (hh : 0 < H) :
    let k := D / max D H
    k ∈ Set.Icc 0 1 ∧ (k = 1 ↔ H ≤ D) ∧ (k = 0 ↔ D = 0) ∧
    (0 < k ↔ 0 < D) := by
  have he := hh.trans_le (le_max_right D H)
  exact ⟨⟨div_nonneg hd he.le, (div_le_one he).mpr (le_max_left D H)⟩,
    by rw [div_eq_one_iff_eq he.ne', eq_comm, max_eq_left_iff],
    by simp [div_eq_zero_iff, he.ne'], div_pos_iff_of_pos_right he⟩

open WetVolume.NSForgeExport in
example {n : ℕ} (x : Fin n → ℝ) {D E P r s t W : ℝ}
    (h : admissible D P r s t W) (hd : 0 < D) (he : D ≤ E)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = D) :
    let p := fun i => x i * s * t / (value E P r s t W * r)
    (∀ i, p i = x i / D * (D / E) * (P - W)) ∧
    P - (W + ∑ i, p i) = (1 - D / E) * (P - W) ∧
    (W + ∑ i, p i = P ↔ D = E) := by
  intro p
  have ht := (WetVolume.partial_pressures x h hd hx hsum).2
  have hE := hd.trans_le he
  have hw := sub_pos.mpr h.2.1
  obtain ⟨_, _, _, ht', hs, hr, _⟩ := h
  have eq : ∀ i, p i = D / E * (x i * s * t / (value D P r s t W * r)) := by
    intro i
    unfold p value
    field_simp
  have heq : (∑ i, p i) = D / E * (P - W) := by
    rw [← eq_sub_iff_add_eq.mpr ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => eq i)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold p value
    field_simp
  · rw [heq]; ring
  · rw [heq, add_comm W, ← eq_sub_iff_add_eq, mul_eq_right₀ hw.ne',
        div_eq_one_iff_eq hE.ne']

example {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 0) :
    ∀ i, x i = 0 := by
  intro i
  exact le_antisymm ((Finset.single_le_sum (f := x) (fun j _ => hx j)
    (Finset.mem_univ i)).trans_eq hs) (hx i)

example {k s n : ℝ} (hk : 0 < k) (hu : k ≤ 1)
    (hs : 50 * s = 713 * k) (hn : 5 * n = 1426 * k) :
    s ∈ Set.Ioc (0 : ℝ) (713/50) ∧ n / s = 20 ∧
    (s > 14 ↔ k > 700/713) ∧ (s > 14 ↔ n > 280) := by
  have hp : 0 < s := by linarith
  exact ⟨⟨hp, by linarith⟩, (div_eq_iff hp.ne').mpr (by linarith),
    by constructor <;> intro <;> linarith, by constructor <;> intro <;> linarith⟩

example {s : ℝ} :
    (∃ k n : ℝ, 0 < k ∧ k ≤ 1 ∧ 50*s = 713*k ∧ 5*n = 1426*k) ↔
    s ∈ Set.Ioc (0 : ℝ) (713/50) := by
  constructor
  · rintro ⟨k, n, hk, hu, he, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp, hu⟩
    exact ⟨50*s/713, 20*s, by linarith, by linarith, by ring, by ring⟩

example {P W k a b m n r t u : ℝ} (hu : 0 < u) (hp : 0 < P) :
    let p := k * (P - W)
    let index := fun x => macFraction (a * x) (m * r) + macFraction (b * x) (n * t)
    (macFraction (a * (u*p)) (m * (u*r)) +
      macFraction (b * (u*p)) (n * (u*t)) = index p) ∧
    index p = p / P * index P := by
  intro p index
  refine ⟨PressureIndex.common_units a b p m n r t hu, ?_⟩
  unfold index
  rw [mac_additive, mac_additive, mul_add, ← mul_div_assoc, ← mul_div_assoc,
    mul_left_comm (p / P) a P, mul_left_comm (p / P) b P, div_mul_cancel₀ _ hp.ne']

example {P Q W : ℝ} (hq : W < Q) (hw : 0 < W) :
    ((P-W)/(Q-W) = P/Q ↔ P = Q) ∧
    ((P-W)/(Q-W) < P/Q ↔ P < Q) := by
  have hv := sub_pos.mpr hq
  have ht := hw.trans hq
  rw [div_eq_div_iff hv.ne' ht.ne', div_lt_div_iff₀ hv ht,
      ← mul_left_inj' hw.ne' (a := P) (b := Q),
      ← mul_lt_mul_iff_right₀ hw (b := P) (c := Q)]
  constructor <;> constructor <;> intro <;> linarith

example {a m p r t : ℝ} (ha : 0 < a) (hm : 0 < m) (hp : 0 < p)
    (hr : 0 < r) (ht : 0 < t) :
    macFraction (a*p) (m*r) = macFraction (a*p) (m*t) ↔ r = t := by
  unfold macFraction
  rw [div_eq_div_iff (mul_pos hm hr).ne' (mul_pos hm ht).ne',
    mul_right_inj' (mul_pos ha hp).ne', mul_right_inj' hm.ne', eq_comm]

example :
    (1413 : ℝ)/100 > 14 ∧ 50 * (1413/100 : ℝ) = 713 * (1413/1426) ∧
    5 * (1413/5 : ℝ) = 1426 * (1413/1426) ∧
    (50 : ℝ)*14 = 713*(700/713) ∧ (5 : ℝ)*280 = 1426*(700/713) ∧
    (713 : ℝ)/50 > 14 ∧ (713 : ℝ)/100 < 14 ∧
    (700-47 : ℝ)/50 < 14 ∧ (653 : ℝ)/713 < 700/760 ∧
    (760 : ℝ)/50 > 713/50 ∧ (760 : ℝ)*2/5 > 713*2/5 := by norm_num

example {H k : ℝ} (hh : 0 < H) (hk : k ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ D / max D H = k := by
  refine ⟨k*H, mul_pos hk.1 hh, ?_⟩
  rw [max_eq_right (mul_le_of_le_one_left hh.le hk.2), mul_div_cancel_right₀ _ hh.ne']

example {P W k r m f : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hf : 0 < f) :
    (f * (k * (P-W))) / (m * r) = f / m ↔ k * (P-W) = r := by
  rw [div_eq_div_iff (mul_pos hm hr).ne' hm.ne', mul_assoc,
    mul_right_inj' hf.ne', mul_comm m, mul_left_inj' hm.ne']

example :
    ((2/5 : ℝ)*713/2) / ((1/50 : ℝ)*713) = 10 ∧
    ((1/50 : ℝ)*713) / ((1/50 : ℝ)*713) = 1 ∧
    ((1/50 : ℝ)*713) / ((1/50 : ℝ)*760) = 713/760 ∧ (713 : ℝ)/760 < 1 := by
  norm_num
```

**適用邊界**　只核共同樣本的換算、嚴格閾值及指標的代數關係。低容積的量換算依賴所設下限，未驗證肺泡實測值、跨時間配對、儀器誤差、藥效加成或臨床閾值。

## 第一百一十六批預作清單

固定同份檢體，在同一種 Hb 質量當量下，逐型給定全部及具有功能的量。假設其餘只分為 CO 結合與 Met 兩個互斥的阻斷標記。求每型能分配的上下界及可達條件。

- NSForge infer 預檢 `3bf5c2d93e8cd0ae066e41099d4bd2f001308782350c3304648e082ec2080f72`。三型總量各 1 g Hb 當量，功能量各為 0.5、0.5、1。兩種阻斷標記合計分別為 0.5。第一型的 CO 標記是否大於 0.25 未定。另核額外獨立標記、總量不符、零阻斷和邊界可達性。
- 重用 DiagnosticTests.lean 中 Table2.p11_le_min、max_le_p11。正總量可正規化成二乘二表，零量獨立處理。既有 Adair 配分和氧容量分型採功能量，固定功能量時不可從氧張力曲線辨識阻斷標記的分型。這是條件式可行性核對，沒有引入新的疾病分型、氧化反應或位點親和力。
### 第一百一十六批處置與重播

**已知同一份檢體每型的功能量和總量，仍可能無法判斷該型有多少 CO 標記。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/304560eae5674dfec31c26babe342a939e81ffd5/examples/infer/variant-blockade.json)與預檢逐字一致，第一型 CO 標記量是否嚴格大於 1/4 g Hb 當量回傳 `underdetermined`。三列 CO 量 (1/2,0,0) 支持，(1/4,1/4,0) 則在邊界而不支持。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/304560eae5674dfec31c26babe342a939e81ffd5/tests/test_variant_blockade.py)另核兩個端點與不同補測設計。

**可行域。** 同一時點、同一質量基準，每型總量 Hᵢ、功能量 Fᵢ 滿足 0≤Fᵢ≤Hᵢ。其餘 Bᵢ=Hᵢ−Fᵢ 假設恰分成互斥的 CO 與 Met，兩欄總量 C,M 皆非負，C+M=B=ΣBᵢ。將任一指定型排在首列，記三列阻斷量為 a,b,c，CO 量為 x,y,z。第 1 至 3 例給出

```text
max(0,C+a−B) ≤ x ≤ min(C,a)
y = min(b,C−x)
z = C−x−y
```

- B>0 時，將「CO」與「指定型」交叉，按 (x,C−x,a−x,B−C−a+x)/B 排成 2×2 表。直接使用 [Table2.p11_le_min 與 max_le_p11](https://github.com/u9401066/nsforge-lean4-bridge/blob/0fda4440936cb8e36840821e2c929d178b71af9c/lean/DiagnosticTests.lean#L77-L128) 取得必要界。沿用 [Takashi Ogawa 的 Apache-2.0 原始材料](https://github.com/takashi-ogawa-md/diagnostic-tests-lean/tree/5a2b7c44af8c7f6a8a225870b996863957b6ce2a)，此處只用非負表格的代數，不假設兩個標記獨立。
- 反向取界內任意 x，以上 y,z 即為一種可行填法，Met 逐列取餘量。任一指定列皆可達到兩端。區間縮為一點恰在 a=0、a=B、C=0 或 C=B。B=0 時各列及兩欄全為零，直接結算，不作正規化。

**補測與同時可行性。** 第 4 至 6 例及上游逐列測例的單位均為 g Hb 當量。

| 阻斷量 (a,b,c) | C、M | 第一型 CO 可達區間 | 獨立補測的資訊 |
| --- | --- | --- | --- |
| (1/2,1/2,0) | 1/2、1/2 | [0,1/2] | 第二型 Met 正好等於 x，給定後 y=1/2−x，z=0。讀值 3/4 無解。 |
| (3/4,1/2,1/4) | 1、1/2 | [1/4,3/4] | 給定 x=1/2，z 仍可取 [0,1/4]，再給 y=3/8 才得 z=1/8。 |

第二例的 x=3/4、y=1/2 各自可達，但合計已超過 C=1，不可同時指定。總量不符、任一阻斷量為負或任一欄總量為負都沒有可行表。這與「有多張可行表」須分開處理。

**增加氧張力觀察仍有的限制。** 第 7 例直接套用 [VariantOxygen.capacity](https://github.com/u9401066/nsforge-lean4-bridge/blob/0fda4440936cb8e36840821e2c929d178b71af9c/lean/FluidKinetics.lean#L5587-L5604)。兩組標記分別為 x,y 和 u,v，各列和相同。以同一轉換係數 wᵢ 將剩餘功能質量轉成氧容量，兩組的容量向量相同。給定相同逐型飽和曲線、檢體體積及氧溶解係數，在每個可接受的氧張力下，[總氧量公式](https://github.com/u9401066/nsforge-mcp/blob/304560eae5674dfec31c26babe342a939e81ffd5/examples/formal/variant-oxygen.json)皆相同。這個不可辨識性不需要額外假設飽和曲線形狀。

查過清冊、上游候選及 Mathlib。將以下七例存為 `/tmp/variant-blockade.lean`，在上述固定版 Bridge 執行 `{ sed -n '1,13p;75,128p;225,226p' lean/DiagnosticTests.lean; sed -n '5538,5546p;5587,5604p;5704p' lean/FluidKinetics.lean; cat /tmp/variant-blockade.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
open ClinicalReuse.DiagTest in
example {a b c B C x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = B) :
    (∃ y z : ℝ, x ∈ Set.Icc 0 a ∧ y ∈ Set.Icc 0 b ∧ z ∈ Set.Icc 0 c ∧
        x + y + z = C ∧ (a-x) + (b-y) + (c-z) = B-C) ↔
    x ∈ Set.Icc (max 0 (C+a-B)) (min C a) := by
  constructor
  · rintro ⟨y, z, ⟨hx, hxa⟩, ⟨hy, hyb⟩, ⟨hz, hzc⟩, hsum, _⟩
    by_cases hp : 0 < B
    · let t : Table2 := ⟨x/B, (C-x)/B, (a-x)/B, (B-C-a+x)/B,
        div_nonneg hx hp.le, div_nonneg (by linarith) hp.le,
        div_nonneg (by linarith) hp.le, div_nonneg (by linarith) hp.le,
        by field_simp; linarith⟩
      have hA : t.pA = C/B := by
        change x/B + (C-x)/B = _
        rw [← add_div]; ring
      have hB : t.pB = a/B := by
        change x/B + (a-x)/B = _
        rw [← add_div]; ring
      have hl := t.max_le_p11
      have hu := t.p11_le_min
      rw [hA, hB, max_le_iff] at hl
      rw [hA, hB, le_min_iff] at hu
      have he : (C+a-B)/B = C/B + a/B - 1 := by field_simp
      exact ⟨max_le hx ((div_le_div_iff_of_pos_right hp).mp (he ▸ hl.2)),
        le_min ((div_le_div_iff_of_pos_right hp).mp hu.1)
          ((div_le_div_iff_of_pos_right hp).mp hu.2)⟩
    · have hzB : B = 0 := by linarith
      have hx0 : x = 0 := by linarith
      have hC0 : C = 0 := by linarith
      have ha0 : a = 0 := by linarith
      simp [hzB, hx0, hC0, ha0]
  · rintro ⟨hL, hU⟩
    obtain ⟨hx, hl⟩ := max_le_iff.mp hL
    obtain ⟨hxc, hxa⟩ := le_min_iff.mp hU
    refine ⟨min b (C-x), C-x-min b (C-x), ⟨hx,hxa⟩,
      ⟨le_min hb (sub_nonneg.mpr hxc), min_le_left _ _⟩,
      ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩, by ring, by linarith⟩
    rcases min_choice b (C-x) with h|h <;> rw [h] <;> linarith

example {a B C : ℝ} (ha : a ∈ Set.Icc 0 B) (hc : C ∈ Set.Icc 0 B) :
    max 0 (C+a-B) ≤ min C a ∧
    (max 0 (C+a-B) = min C a ↔ a = 0 ∨ a = B ∨ C = 0 ∨ C = B) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hc
  refine ⟨max_le (le_min h3 h1) (le_min (by linarith) (by linarith)), ?_⟩
  constructor
  · intro he
    rcases max_choice 0 (C+a-B) with hl|hl <;> rcases min_choice C a with hu|hu
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inr (by linarith)))
  · rintro (h|h|h|h)
    · rw [h, add_zero, max_eq_left (sub_nonpos.mpr h4), min_eq_right h3]
    · rw [h, add_sub_cancel_right, max_eq_right h3, min_eq_left h4]
    · rw [h, zero_add, max_eq_left (sub_nonpos.mpr h2), min_eq_left h1]
    · rw [h, add_sub_cancel_left, max_eq_right h1, min_eq_right h2]

example {a b c C M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hs : C + M = a + b + c)
    (h0 : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ C = 0 ∧ M = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

example {x y z : ℝ} :
    (x ∈ Set.Icc (0:ℝ) (1/2) ∧ y ∈ Set.Icc (0:ℝ) (1/2) ∧
      z ∈ Set.Icc (0:ℝ) 0 ∧ x + y + z = 1/2) ↔
    (x ∈ Set.Icc (0:ℝ) (1/2) ∧ y = 1/2-x ∧ z = 0) := by
  constructor
  · rintro ⟨hx, _, ⟨h1,h2⟩, he⟩
    exact ⟨hx, by linarith, le_antisymm h2 h1⟩
  · rintro ⟨⟨hl,hu⟩, rfl, rfl⟩
    exact ⟨⟨hl,hu⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl,le_rfl⟩, by ring⟩

example :
    max 0 ((1:ℝ) + 3/4 - 3/2) = 1/4 ∧ min (1:ℝ) (3/4) = 3/4 ∧
    (∀ z : ℝ, z ∈ Set.Icc 0 (1/4) →
      1/2-z ∈ Set.Icc (0:ℝ) (1/2) ∧ 1/2 + (1/2-z) + z = 1) ∧
    (∀ z : ℝ, 1/2 + 3/8 + z = 1 → z = 1/8) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rintro z ⟨hl, hu⟩
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  · intro z h
    linarith

example {a b c x y z C M : ℝ} (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 b)
    (hz : z ∈ Set.Icc 0 c) (h : x + y + z = C)
    (hm : (a-x) + (b-y) + (c-z) = M) :
    0 ≤ C ∧ 0 ≤ M ∧ C + M = a+b+c ∧
    (x = 3/4 → y = 1/2 → C ≠ 1) ∧
    (b = 1/2 → c = 0 → C = 1/2 → b-y = x) := by
  obtain ⟨hx,ha⟩ := hx
  obtain ⟨hy,hb⟩ := hy
  obtain ⟨hz,hc⟩ := hz
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intros <;> linarith

open VariantOxygen.NSForgeExport in
example (H w x y u v : Fin 3 → ℝ) (s : Fin 3 → ℝ → ℝ) (α V : ℝ)
    (he : ∀ i, x i + y i = u i + v i) :
    let F := fun i => (H i - x i - y i) * w i
    let G := fun i => (H i - u i - v i) * w i
    ∀ P : ℝ, admissible (F 0) (F 1) P (s 0 P) (s 1 P) (s 2 P) α (F 2) V →
      value (F 0) (F 1) P (s 0 P) (s 1 P) (s 2 P) α (F 2) V =
      value (G 0) (G 1) P (s 0 P) (s 1 P) (s 2 P) α (G 2) V ∧
      value (G 0) (G 1) P (s 0 P) (s 1 P) (s 2 P) α (G 2) V ∈
        Set.Icc (α*V*P) (α*V*P + (G 0+G 1+G 2)) := by
  intro F G P hp
  have eq : F = G := by
    funext i
    unfold F G
    rw [sub_sub, he, sub_sub]
  rw [← eq]
  exact ⟨rfl, (VariantOxygen.capacity hp).2.1⟩
```

**適用邊界**　限三種合成製備與兩個互斥、合計涵蓋所有阻斷量的標記。第三型只代表可溶製備。未檢驗真實分型、標記影響親和力、聚合狀態、反應速率、量測誤差或臨床結果。各式不把 g Hb 當量直接當作 heme 毫莫耳或氧氣體積。

## 第一百一十七批預作清單

在單一合成時間窗中，把內臟床已生成的乳酸部分指定給門脈首渡，保留肝動脈基線。總量不增加。核對首渡、混合後萃取、失血、殘量與同一步乳酸回收。

- NSForge infer 預檢 `f06b814a4e2456c7e63143a57143fd63dfba04f0ac4100ea218792816fb8fe69`。門脈 3 mL，肝動脈 1 mL，基線 1 mmol/L，可指定的新增 D 為 0 到 2 µmol，總移除 3 µmol。令肝靜脈與門脈濃度 v、p 以 mmol/L 計，4v=1+D、3p=3+D。v>1/2 未定。另核萃取率 3/(4+D)、獨立採樣、無流量、零及完全萃取、跨床不可預支。
- 重用 HepaticInlet、BedGlycolysis 及 LactateRecycling。令生成 G、輸入 I、期初 M，e 為萃取率、Q 為肝通過血漿量、V 為期末血漿量、L 為失血血漿量。以同一單位核 C=(M+I+G−eD)/(V+L+eQ) 及 R=eD+eQC。避免二次計入首渡。兩入口和出口都是有條件的合成量，不由葡萄糖增量推乳酸來源。
### 第一百一十七批處置與重播

**同樣的基線濃度和乳酸總移除量，可對應不同的首渡量與肝靜脈濃度。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/0fab15b65d07ffab89b3e0e138ce1d98837d3da3/examples/infer/portal-lactate.json)與預檢逐字一致。肝靜脈濃度 v>1/2 mmol/L 回傳 `underdetermined`。兩個見證為下表的 D=2 和 D=1。萃取率 e 另由非線性等式核對。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/0fab15b65d07ffab89b3e0e138ce1d98837d3da3/tests/test_portal_lactate.py)也檢查失血、回收及零流量。

| 指定的 D (µmol) | 萃取率 e | 門脈濃度 p (mmol/L) | 肝靜脈濃度 v (mmol/L) | v>1/2 |
| --- | --- | --- | --- | --- |
| 0 | 3/4 | 1 | 1/4 | 否 |
| 1 | 3/5 | 4/3 | 1/2 | 否 |
| 2 | 1/2 | 5/3 | 3/4 | 是 |

合成例取全血流率 1.6 L/min、血漿分率 3/5、時間 1/4 秒，得到當窗通過血漿 Q=4 mL，門脈 P=3 和肝動脈 A=1 mL。量用 µmol，體積用 mL，濃度 µmol/mL 與 mmol/L 數值相同。取期初 M=1000、生成 G=3、可指定的內臟生成 S=2、期末血漿 V=1000，無額外輸入或失血。令基線 C=1、總移除 R=3，則 D∈[0,2]、e=3/(4+D)，有 4v=1+D、3p=3+D。同一窗獨立量到 p 時，D=3p−3，v>1/2 恰在 p>4/3。只量混合濃度而未知兩路體積的問題仍受 [HepaticInlet.split_ambiguity](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L698-L714) 限制。

**核對順序與條件**

1. 第 1、9、10 例。內臟床當窗已生成 S 且 0≤S≤G，指定比例 f∈[0,1]，D=fS。用 [BedGlycolysis.local_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L1881-L1893) 限制可萃取的葡萄糖。若另給完全糖解的量 g 並明示 S=2g，g=1 時即使 G=3，也不能由該床指定 3。其他床的生成和稍後回收的葡萄糖都未列入來源。
2. 第 1、2、7 例。用 [RenalBalance.step](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L311-L326) 分出首渡移除 eD 和餘量 (1−e)D。對非負 M、輸入 I、失血血漿 L、通過量 Q、V>0 及 e∈[0,1]，以 [MixedLevel.balance 與 stock_bounds](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L719-L773) 核算。唯一非負解 C=(M+I+G−eD)/(V+L+eQ)，總移除 R=eD+eQC，滿足 VC+LC+R=M+I+G。固定 e>0 及其他項時，D 增加使 C 嚴格減少。表中 e 隨 D 改變，故 C 可相同。
3. 第 3、5、6 例。P>0、A≥0、Q=A+P 時，重用 [HepaticInlet.mixing](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L673-L696) 的代數。兩入口的基線均取 C，門脈另加 D/P，混合濃度 Z=C+D/Q。此時 R=eQZ、v=(1−e)Z。e=0 無移除，e=1 時 v=0。P=0 須另限 D=0，不計門脈濃度。若 Q 亦為零，R=0，沒有可以採樣的流出液，不給 v 填零。
4. 第 4、8、10 例。只將 R 交給 [LactateRecycling.carbon_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/364b2b407ec4a0576dfaa9e625d1fb8f33b78366/lean/FluidKinetics.lean#L628-L659) 一次。回收比例 ρ∈[0,1]，回收葡萄糖 ρR/2。表中末列另加 I=2 µmol、L=2 mL 時 C 仍為 1、R 仍為 3。取 ρ=2/3，回收 1 µmol 葡萄糖。如果在 R 之外再扣 eD，或回收時再加 eD，將多計 1 µmol 乳酸。第 2 例也核對重扣後的總帳只有在 eD=0 才會碰巧閉合。

查過清冊、臨床索引及外部候選。將以下十例存為 `/tmp/portal-lactate.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;135,145p;179p;299,326p;339p;475,495p;528p;618,697p;714p;719,737p;759,773p;1871,1894p;1925p' lean/FluidKinetics.lean; cat /tmp/portal-lactate.lean; } | lake env lean -DautoImplicit=false --stdin`。本次以 Lean 4.36.0 局部核對通過。

```lean
example {S G f e : ℝ} (hs : S ∈ Set.Icc 0 G)
    (hf : f ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    let D := S*f
    D ∈ Set.Icc 0 S ∧ e*D ∈ Set.Icc 0 G ∧
    (G-e*D = (G-D) + D*(1-e)) ∧ (S = 0 → D = 0) := by
  intro D
  have hd : D ∈ Set.Icc 0 S := (BedGrant.regional_cap
    (share := fun _ : Fin 1 => f) hs.1 (fun _ => hf.1) (by simpa using hf.2) 0).2.2
  have hr := RenalBalance.step
    (show RenalBalance.NSForgeExport.admissible D e from ⟨hd.1,he⟩) (hd.2.trans hs.2)
  have hl : D*(1-e) + e*D = D := hr.1
  exact ⟨hd, ⟨mul_nonneg he.1 hd.1, (mul_le_of_le_one_left hd.1 he.2).trans
    (hd.2.trans hs.2)⟩, by linarith, by intro h; linarith [hd.1, hd.2]⟩

example {M I G D e V L Q : ℝ} (hm : 0 ≤ M) (hi : 0 ≤ I)
    (hd : D ∈ Set.Icc 0 G) (he : e ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 < V) (hl : 0 ≤ L) (hq : 0 ≤ Q) :
    let C := (M+I+G-e*D)/(V+L+e*Q)
    let R := e*D + e*Q*C
    0 ≤ C ∧ R ∈ Set.Icc 0 (M+I+G) ∧
    V*C + L*C + R = M+I+G ∧
    (∀ c : ℝ, V*c + L*c + (e*D + e*Q*c) = M+I+G ↔ c = C) ∧
    (V*C + L*C + R = M+I+G-e*D ↔ e*D = 0) := by
  intro C R
  have ha := (mul_le_of_le_one_left hd.1 he.2).trans hd.2
  have hex := add_nonneg hl (mul_nonneg he.1 hq)
  have hp := add_pos_of_pos_of_nonneg hv hex
  have h : MixedLevel.NSForgeExport.admissible (M+I+G-e*D) V (L+e*Q) :=
    ⟨by linarith, hv, hex, hp.ne'⟩
  have eq : C = MixedLevel.NSForgeExport.value (M+I+G-e*D) V (L+e*Q) := by
    unfold C MixedLevel.NSForgeExport.value
    rw [add_assoc V]
  have hc : 0 ≤ C := eq.symm ▸ (MixedLevel.balance h).2.1.1
  have hvx := (MixedLevel.stock_bounds h).2.2
  rw [← eq] at hvx
  have hsum : V*C + L*C + R = M+I+G := by unfold R; linarith only [hvx]
  refine ⟨hc, ⟨add_nonneg (mul_nonneg he.1 hd.1) (mul_nonneg (mul_nonneg he.1 hq) hc),
    by linarith [mul_nonneg hv.le hc, mul_nonneg hl hc]⟩, hsum, ?_, ?_⟩
  · intro c
    rw [eq, MixedLevel.NSForgeExport.value, eq_div_iff hp.ne']
    constructor <;> intro <;> linarith
  · rw [hsum]; constructor <;> intro <;> linarith

open HepaticInlet.NSForgeExport in
example {D A C P e : ℝ} (h : admissible D A C P) (he : e ∈ Set.Icc (0:ℝ) 1) :
    let Q := A+P
    let Z := value D A C P
    let R := e*D + e*Q*C
    let v := (1-e)*Z
    Z ∈ Set.Icc C (C+D/P) ∧ R ∈ Set.Icc 0 (Q*Z) ∧
    Q*v + R = C*A + (C+D/P)*P ∧ Q*v + R = Q*C + D ∧
    (e = 1 → v = 0) ∧ (e = 0 → R = 0 ∧ v = Z) := by
  intro Q Z R v
  obtain ⟨hs, _, hm, hb⟩ := HepaticInlet.mixing h
  have hx : Z*Q = C*A+C*P+D := hs
  have hz := h.2.2.1.trans hb.1
  have hr := BedGlycolysis.local_bounds
    (show BedGlycolysis.NSForgeExport.admissible Z e Q from
      ⟨hz, add_nonneg h.1 h.2.1.le, he⟩)
  have hR : R = Z*e*Q := by
    unfold R Q
    unfold Q at hx
    linarith only [congrArg (fun w => e*w) hx]
  refine ⟨hb, hR.symm ▸ hr.2.1, ?_, ?_, ?_, ?_⟩
  · change Z*Q = _ at hm
    unfold v; rw [hR]; linarith only [hm]
  · unfold v; rw [hR]; unfold Q at *; linarith only [hx]
  · intro he'; simp [v,he']
  · intro he'; simp [R,v,he']

open LactateRecycling.NSForgeExport in
example {R V C L M I G ρ : ℝ} (hr : 0 ≤ R) (hf : ρ ∈ Set.Icc (0:ℝ) 1)
    (hs : V*C + L*C + R = M+I+G) :
    let glucose := value ρ R
    glucose ∈ Set.Icc 0 (R/2) ∧
    3*(V*C + L*C) + 6*glucose + 3*(R*(1-ρ)) = 3*(M+I+G) ∧
    (ρ = 0 → glucose = 0) ∧ (ρ = 1 → glucose = R/2) := by
  intro glucose
  have h : admissible ρ R := ⟨hr, hf.1, hf.2, by norm_num⟩
  obtain ⟨_, hb, hz, ho⟩ := LactateRecycling.allocation h
  exact ⟨hb, by unfold glucose; linarith only [hs,
    (LactateRecycling.carbon_balance h).2.2], hz, ho⟩

example {Q P D A C e : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (hq : A+P = Q) (hz : Q = 0) (carrier : P = 0 → D = 0) :
    P = 0 ∧ A = 0 ∧ D = 0 ∧ e*D + e*Q*C = 0 := by
  have hd := carrier (by linarith)
  exact ⟨by linarith, by linarith, hd, by simp [hd,hz]⟩

example {D p v : ℝ} (hd : D ∈ Set.Icc (0:ℝ) 2)
    (hv : 4*v = 1+D) (hp : 3*p = 3+D) :
    let e := 3/(4+D)
    e ∈ Set.Icc (1/2:ℝ) (3/4) ∧ e*D + e*4*1 = 3 ∧
    (1000+3-e*D)/(1000+e*4) = 1 ∧
    v = (1-e)*(1+D/4) ∧
    (v > 1/2 ↔ D > 1) ∧ (v > 1/2 ↔ p > 4/3) ∧ D = 3*p-3 ∧ D = 4*v-1 := by
  intro e
  obtain ⟨hl, hu⟩ := hd
  have hpos : 0 < 4+D := by linarith
  have he : e*(4+D) = 3 := div_mul_cancel₀ _ hpos.ne'
  have he' : 0 < e := div_pos (by norm_num) hpos
  refine ⟨⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩,
    by linarith, (div_eq_one_iff_eq (by positivity)).mpr (by linarith),
    by linarith, ?_, ?_, by linarith, by linarith⟩ <;> constructor <;> intro <;> linarith

example {M I G D d e Q V L : ℝ} (he : 0 < e) (hq : 0 ≤ Q)
    (hv : 0 < V) (hl : 0 ≤ L) :
    (M+I+G-e*D)/(V+L+e*Q) < (M+I+G-e*d)/(V+L+e*Q) ↔ d < D := by
  rw [div_lt_div_iff_of_pos_right (by positivity), sub_lt_sub_iff_left,
    mul_lt_mul_iff_right₀ he]

example :
    (1000+2+3-1/2*2 : ℝ)/(1000+2+1/2*4) = 1 ∧
    (1/2*2 + 1/2*4*1 : ℝ) = 3 ∧ (1000+2+3 : ℝ) = 1000*1 + 2*1 + 3 ∧
    LactateRecycling.NSForgeExport.value (2/3) 3 = 1 ∧
    (4:ℝ)*(3/4) = 1+2 ∧ (3:ℝ)*(5/3) = 3+2 ∧
    (4:ℝ)*(1/2) = 1+1 ∧ (3:ℝ)*(4/3) = 3+1 ∧
    (4:ℝ)*(1/4) = 1+0 ∧ (3:ℝ)*1 = 3+0 ∧
    (2:ℝ) < 5/2 ∧ (5/2:ℝ) ≤ 3 := by
  norm_num [LactateRecycling.NSForgeExport.value]

open BedGlycolysis.NSForgeExport in
example {c f Q g D : ℝ} (h : admissible c f Q)
    (hg : g ∈ Set.Icc 0 (value c f Q)) (hd : D ∈ Set.Icc 0 (2*g)) :
    D ≤ 2*(Q*c) ∧ (Q = 0 → D = 0) := by
  obtain ⟨_, hb, hz⟩ := BedGlycolysis.local_bounds h
  exact ⟨by linarith [hd.2,hg.2,hb.2], fun hq => by linarith [hd.1,hd.2,hg.2,hz hq]⟩

example :
    (1.6:ℝ)*1000*(3/5)*(1/4)/60 = 4 ∧
    BedGlycolysis.NSForgeExport.value 1 (1/4) 4 = 1 ∧
    (3:ℝ) > 2*1 ∧ (1000+2+3:ℝ) < 1000*1 + 2*1 + 3 + 1/2*2 ∧
    LactateRecycling.NSForgeExport.value (2/3) (3+1/2*2) > 1 ∧
    ((1003:ℝ)-0*2)/(1000+0*4) = 1003/1000 ∧
    ((1003:ℝ)-1*2)/(1000+1*4) = 1001/1004 := by
  norm_num [BedGlycolysis.NSForgeExport.value, LactateRecycling.NSForgeExport.value]
```

**適用邊界**　以上為指定同一時窗、同基質、無滯留、相同萃取率的合成模型。未驗證入口實測流率、時延、組織產量、能量成本、量測誤差或臨床效應。糖吸收量本身無法決定門脈乳酸增量。

## 第一百一十八批預作清單

已分流的液態汗可以帶出多少顯焓？在明示周邊熱庫與合成出口的情境下，核對失去熱量和有效熱容的共同變化。其他既有熱流保留，液態流走不另計汽化潛熱。

- NSForge infer 預檢 `c8196231c91fb43e34fac2dc7d1a20632b32a1282f10d47061d9d6e7433bbdf6`。流走 2 mg、比熱 4000 J/(kg K)，帶出容量 L=8 mJ/K。以 30°C 為基準，出口溫度 x 在 32 至 34°C，H=8(x−30) mJ。H>24 mJ 未定。另核基準平移、無外流、同溫流出、後步保留容量、容量不足。
- 重用 CoreCapacity.energy_balance、BypassEnthalpy.reference_shift、sweat-loss。以 T 表示期初周邊溫度，原熱增量 Q，期初容量 C。取 gain=0、loss=L、other=Q+L(T−x)，則升溫量為 (Q+L(T−x))/(C−L)，要求 C>L。原公式的入口條件須另查。這只處理明示液態汗出口，不增加人體實測係數或推論所有出口焓。
### 第一百一十八批處置與重播

**已知有 2 mg 液態汗流走，在給定比熱下可以算出帶走的熱容量。要判定相對於 30°C 的顯焓是否大於 24 mJ，還需知道出口溫度是否超過 33°C。** [固定輸入](https://github.com/u9401066/nsforge-mcp/blob/1e8146f301fc63ebe1f2eb348471014d0a7e3783/examples/infer/runoff-enthalpy.json)與預檢逐字一致。查詢回傳 `underdetermined`，兩個見證為 265/8°C 帶走 25 mJ，及 33°C 帶走 24 mJ。第 7、8 例核對 32 至 34°C 對應的 16 至 32 mJ 全區間可達。

- **分流與單位。** 第 1 例將 [RenalBalance.step](https://github.com/u9401066/nsforge-lean4-bridge/blob/68f3f007a2d73dba70ddd75070974f08b703656b/lean/FluidKinetics.lean#L311-L326) 用於[汗液分流](https://github.com/u9401066/nsforge-mcp/blob/1e8146f301fc63ebe1f2eb348471014d0a7e3783/examples/infer/sweat-loss.json)。分泌 m mg、蒸發比例 f，液態流走 m(1−f) mg。比熱 c>0 J/(kg K)，帶出熱容量 L=m(1−f)·10⁻⁶·c J/K。無汗或全蒸發時 L=0。[同版測例](https://github.com/u9401066/nsforge-mcp/blob/1e8146f301fc63ebe1f2eb348471014d0a7e3783/tests/test_runoff_enthalpy.py)指定 12 mg 中 10 mg 蒸發、2 mg 流走，c=4000，故 L=0.008 J/K。液態部分不再扣一次蒸發潛熱。
- **入口條件。** 第 2、3、12 例。期初熱容 C、周邊溫度 T，原熱增量 Q 已含當窗其他熱流，x 為液體離開熱庫的溫度，D 為基準。正式代入用 K、J、J/K，攝氏溫度先加 273.15。T、x、D 及平移後基準須為正絕對溫度，0≤L<C。沿用 [CoreCapacity.energy_balance](https://github.com/u9401066/nsforge-lean4-bridge/blob/68f3f007a2d73dba70ddd75070974f08b703656b/lean/FluidKinetics.lean#L2219-L2238)，置 core=T、gain=0、loss=L、inlet=T、other=Q+L(T−x)。無流入仍保留正入口溫度。直接算離開的有號焓時，則取 [BypassEnthalpy.reference_shift](https://github.com/u9401066/nsforge-lean4-bridge/blob/68f3f007a2d73dba70ddd75070974f08b703656b/lean/FluidKinetics.lean#L2178-L2189) 的 core=x、gain=0、inlet=T、loss=L，對熱庫的貢獻恰為 −L(x−D)。兩種寫法只選一種結算。

```text
C′ = C − L
C′(T′ − D) = C(T − D) + Q − L(x − D)
T′ − T = [Q + L(T − x)] / C′
```

- **溫度與基準。** 第 4、9、10 例。Q=0 時，無流走或同溫流走才保持原溫。L>0 且 Q 已知，量得溫升 r 可反推 x=T+[Q−(C−L)r]/L。基準提高 s，出口有號顯焓減 Ls，期初與期末儲熱分別減 Cs 和 (C−L)s。以 mJ 和 mJ/K 驗算，C=40、T=34°C、x=32°C、L=8、Q=16，改用 D=30、20 或 35°C，帶出顯焓依序為 16、96 或 −24 mJ，末溫均為 35°C。顯焓相對基準取負不代表液體逆流。
- **容量延續。** 第 5、6、11 例。對固定基準用 Mathlib `Finset.sum_range_sub` 分別累加各步容量與相對儲熱。只有非負流出且無增補時，累計容量流失小於初值恰使末容量為正，也保證每個先前步驟都有足夠容量。上例末容量 32 mJ/K，下一步 L=0、Q=16 mJ，溫度再升 1/2 K 至 35.5°C。若把容量還原為 40，會少算 0.1 K。容量耗盡或透支時不求溫度。

查過清冊、臨床索引及外部候選。將以下十二例存為 `/tmp/runoff-enthalpy.lean`，在上述固定版 Bridge 執行 `{ sed -n '1p;299,326p;339p;2166,2190p;2203p;2207,2239p;2267p' lean/FluidKinetics.lean; cat /tmp/runoff-enthalpy.lean; } | lake env lean -DautoImplicit=false --stdin`。Lean 4.36.0 局部核對通過。既有 H8 匯出的可行條件未使用熱增量參數 `x5`，重播有一則未使用參數提示。

```lean
open RenalBalance.NSForgeExport in
example {m f c : ℝ} (h : admissible m f) (hc : 0 < c) :
    let runoff := value m f
    let L := runoff / 1000000 * c
    0 ≤ L ∧ runoff + f*m = m ∧ (L = 0 ↔ m = 0 ∨ f = 1) := by
  intro runoff L
  have hr := RenalBalance.step h le_rfl
  refine ⟨mul_nonneg (div_nonneg hr.2.1.1 (by norm_num)) hc.le, hr.1, ?_⟩
  simp [L, runoff, value, mul_eq_zero, hc.ne', sub_eq_zero, eq_comm (a := (1 : ℝ))]

open CoreCapacity.NSForgeExport in
example {C T L Q x : ℝ} (ht : 0 < T) (hl : 0 ≤ L) (hc : L < C) :
    let rise := value C T 0 T L (Q + L*(T-x))
    0 < C-L ∧ rise = (Q + L*(T-x))/(C-L) ∧
    ∀ D : ℝ, (C-L)*(T+rise-D) = C*(T-D) + Q - L*(x-D) := by
  have h : admissible C T 0 T L (Q + L*(T-x)) :=
    ⟨hl.trans_lt hc, le_rfl, hl, hc, ht, ht, by rw [add_zero]; exact (sub_pos.mpr hc).ne'⟩
  obtain ⟨hp, _, hr, he⟩ := CoreCapacity.energy_balance h
  simp only [add_zero, zero_mul, BypassEnthalpy.NSForgeExport.value] at hp hr he
  refine ⟨hp, hr, fun D => ?_⟩
  rw [he]; ring

open BypassEnthalpy.NSForgeExport in
example {T L D s x C Q : ℝ} (ht : 0 < T) (hl : 0 ≤ L) (hd : 0 < D)
    (hs : 0 < D+s) (hc : L < C) :
    let E := fun d => C*(T-d) + Q - L*(x-d)
    (value T (D+s) 0 T L + (Q+L*(T-x))) -
      (value T D 0 T L + (Q+L*(T-x))) = L*s ∧
    E (D+s) = E D - (C-L)*s ∧
    D+s+E (D+s)/(C-L) = D+E D/(C-L) := by
  intro E
  have h : admissible T D 0 T L := ⟨le_rfl, hl, ht, ht, hd⟩
  have hnet := (BypassEnthalpy.reference_shift h hs).2.2.1
  have he : E (D+s) = E D - (C-L)*s := by unfold E; ring
  refine ⟨by linarith only [hnet], he, ?_⟩
  rw [he, sub_div, mul_div_cancel_left₀ _ (sub_pos.mpr hc).ne']
  ring

example {C L T x Q : ℝ} (hc : L < C) :
    let rise := (Q + L*(T-x))/(C-L)
    (L = 0 → rise = Q/C) ∧ (x = T → rise = Q/(C-L)) ∧
    (Q = 0 → (rise = 0 ↔ L = 0 ∨ T = x)) ∧
    (0 < L → Q = 0 → (0 < rise ↔ x < T)) := by
  intro rise
  have hp := sub_pos.mpr hc
  refine ⟨fun h => by simp [rise,h], fun h => by simp [rise,h], ?_, ?_⟩
  · intro h
    simp [rise, h, div_eq_zero_iff, hp.ne', mul_eq_zero, sub_eq_zero]
  · intro h hq
    unfold rise
    rw [hq, zero_add, div_pos_iff_of_pos_right hp,
      mul_pos_iff_of_pos_left h, sub_pos]

example {n : ℕ} (C T L x Q : ℕ → ℝ) (D : ℝ)
    (hc : ∀ i < n, C (i+1) = C i - L i)
    (he : ∀ i < n, C (i+1) * (T (i+1)-D) = C i * (T i-D) + Q i - L i*(x i-D)) :
    C n = C 0 - ∑ i ∈ Finset.range n, L i ∧
    (0 < C n ↔ (∑ i ∈ Finset.range n, L i) < C 0) ∧
    C n*(T n-D) = C 0*(T 0-D) +
      ∑ i ∈ Finset.range n, (Q i - L i*(x i-D)) := by
  have hcap : (∑ i ∈ Finset.range n, L i) = C 0 - C n := by
    rw [← neg_sub (C n), ← Finset.sum_range_sub C n, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.mem_range.mp hi)]; ring
  refine ⟨by linarith, by constructor <;> intro <;> linarith, ?_⟩
  let E := fun i => C i * (T i-D)
  have hsum : (∑ i ∈ Finset.range n, (Q i - L i*(x i-D))) = E n - E 0 := by
    rw [← Finset.sum_range_sub E n]
    exact Finset.sum_congr rfl fun i hi => by unfold E; rw [he i (Finset.mem_range.mp hi)]; ring
  rw [hsum]; unfold E; ring

open CoreCapacity.NSForgeExport in
example {C L T Q : ℝ} (h : C ≤ L) : ¬ admissible C T 0 T L Q := by
  intro hp
  exact (not_lt.mpr h) hp.2.2.2.1

example {x H : ℝ} (hx : x ∈ Set.Icc (32:ℝ) 34) (he : H = 8*(x-30)) :
    H ∈ Set.Icc (16:ℝ) 32 ∧ (H > 24 ↔ x > 33) ∧ x = 30+H/8 := by
  obtain ⟨hl, hu⟩ := hx
  exact ⟨⟨by linarith, by linarith⟩, by constructor <;> intro <;> linarith, by linarith⟩

example {H : ℝ} (hh : H ∈ Set.Icc (16:ℝ) 32) :
    ∃ x ∈ Set.Icc (32:ℝ) 34, H = 8*(x-30) := by
  obtain ⟨hl, hu⟩ := hh
  exact ⟨30+H/8, ⟨by linarith, by linarith⟩, by ring⟩

example :
    (2:ℝ)/1000000 * 4000 * 1000 = 8 ∧
    (8:ℝ)*(265/8-30) = 25 ∧ (8:ℝ)*(33-30) = 24 ∧
    (8:ℝ)*(32-30) = 16 ∧ (8:ℝ)*(32-20) = 96 ∧
    (30:ℝ) + (40*(34-30) + 16 - 16)/(40-8) = 35 ∧
    (20:ℝ) + (40*(34-20) + 16 - 96)/(40-8) = 35 ∧
    (35:ℝ) + 16/(40-8) = 71/2 ∧ (35:ℝ) + 16/40 < 71/2 := by norm_num

example {L C T x Q r : ℝ} (hl : 0 < L) (hc : L < C)
    (hr : r = (Q + L*(T-x))/(C-L)) : x = T + (Q - (C-L)*r)/L := by
  have h := (eq_div_iff (sub_pos.mpr hc).ne').mp hr
  rw [add_comm T, ← sub_eq_iff_eq_add, eq_div_iff hl.ne']
  linarith

example {n : ℕ} (C L : ℕ → ℝ) (hl : ∀ i < n, 0 ≤ L i)
    (hc : ∀ i < n, C (i+1) = C i - L i) (hp : 0 < C n) :
    ∀ i < n, L i < C i := by
  intro i hi
  have hm : ∀ j, i+1 ≤ j → j ≤ n → C j ≤ C (i+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hu
      have hjn : j < n := hu
      rw [hc j hjn]
      exact (sub_le_self _ (hl j hjn)).trans (ih hjn.le)
  have hpos := hp.trans_le (hm n hi le_rfl)
  exact sub_pos.mp ((hc i hi) ▸ hpos)

open BypassEnthalpy.NSForgeExport in
example {L T x D Q s : ℝ} (hl : 0 ≤ L) (ht : 0 < T) (hx : 0 < x)
    (hd : 0 < D) (hs : 0 < D+s) :
    value x D 0 T L = -L*(x-D) ∧
    value x D 0 T L + Q = value T D 0 T L + (Q+L*(T-x)) ∧
    value x (D+s) 0 T L - value x D 0 T L = L*s := by
  have h : admissible x D 0 T L := ⟨le_rfl,hl,ht,hx,hd⟩
  have eq := (BypassEnthalpy.reference_shift h hs).2.2.1
  rw [sub_zero] at eq
  exact ⟨by unfold value; ring, by unfold value; ring, eq⟩
```

**適用邊界**　只核指定周邊熱庫與單一合成液態出口。未涵蓋其他進出水的顯焓、重疊傳熱、材料量測、浮點累積、完整體溫動態或臨床結果。
