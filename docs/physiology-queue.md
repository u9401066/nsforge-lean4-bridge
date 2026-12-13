# 生理模型預作清單

先釐清物理邊界，再查[既有結果](clinical.md)、[模組清冊](proofs.tsv)、Mathlib 和[外部來源](external-reuse.md)。若命題相同，只補引用和變數映射。待重播的命題先核對陳述，不能當成已驗結果。每批只把具備固定輸入與可觀察量的項目交給下游。清單表示工作順序，逐條驗證狀態以清冊與同版 Lean 報告為準。

| 順序 | 數學問題 | 先查與可沿用項 | 驗收或暫緩條件 |
|---|---|---|---|
| W1 | 固定有效溶質的雙水池鬆弛 | FluidKinetics 的外部通量、FluidElectrolyte 的等張與方向命題、Mathlib 有序域 | [實數子步](../lean/FluidKinetics.lean#L181)已驗，待核對下游步序、有限精度與校準 |
| R1 | 腎小球過濾、重吸收與排出 | 先查清除率、流量與物質收支命題 | 待界定。先分開水量與溶質量，列每步可用量和來源。排出非負、有界且質量閉合，不從灌流量直接推得尿量 |
| T1 | 有限窗熱稀釋 | 沿用感測端點修正，見[缺口](proof-gaps.md) | 待界定。給定殘餘面積上界與正分母下界，界定流量倒數誤差。需額外給定漂移模型 |
| O1 | 供氧與需求差額的累積 | 先檢索 Fick 與非負累積量 | 待界定。固定量綱與償還規則，驗收零需求與完全償還。器官損傷閾值需要實證 |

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

[查重審查](../reviews/FluidKinetics.json)納入兩個清冊和兩個 Mathlib 單檔。FluidElectrolyte 的 waterShift 用外減內，正值向外，其等張及高張陳述未提供兩側更新後的體積。上游 mass_balance_twoComp 是兩室藥物模型候選，未當成水量證明。沿用 Mathlib 的 div_lt_one 和 div_eq_div_iff，在本地核對兩個匯出節點。搜尋結果不能保證涵蓋其他專案。

- `relaxation_fraction` 核對時間節點與零步長。由 `step_admissible` 把輸出傳至水交換節點，再以 `solves_transfer` 核對原式。
- `water_conserved` 與 `positive_volumes` 約束交換後的兩個體積。`transfer_direction` 要求正比例。`zero_fraction` 另涵蓋零比例。
- `residual` 約束交叉差。水量變化時濃度差另有變動的分母，不能把相同縮減倍數套在濃度差。`full_equilibrium` 只對理想全鬆弛成立，有限正時間常數下單步比例小於一。

## 候選問題的條件分析

用 [NSForge 0.6.0](https://github.com/u9401066/nsforge-mcp/tree/9c272dc5b34b7e99a3d10751c6d3bca8e2875f72) 分析合成條件。以下三題都還沒有新增 checked 結論。

- R1。若排出量等於濾過量減去重吸收量，非負性可直接引用 Mathlib 的 `sub_nonneg`。線性求解器在同一濾過量 1/2 下，找到重吸收 0 與 1/2 兩個見證。只有濾過量不能決定是否有正排出。先等重吸收或排出邊界明確，再考慮多庫命題。
- T1。設 A > 0 為截窗面積，E ≥ 0 為未收集面積。固定相同正分子，截窗反算值相對完整反算值的偏差為 E / A，已經符號等價與零尾端檢查。優先沿用 `MixingReservoir.window_area` 及有序域除法界限。仍需區分端點修正與窗外尾積分，基線漂移另議。
- O1。先缺 1 單位再多供 1 單位，若償還介於零與多供量間，償還 1 或 3/4 都可行。只知道供應量不能推得欠量清零。只累計正缺額的情況沿用非負和式，暫緩建立償還定理。

## 第二批交付契約

第一批的條件分析決定下列邊界。先查重並固定推導輸入，再檢查有條件的結論。各題分開記錄實數結論與尚缺的實證。

- R1。提供非負濾過量 filtered 與重吸收比例 fraction ∈ [0,1]，輸出 excreted = filtered × (1 − fraction)。以 mL 水和 mmol 溶質分別實例化。給定 filtered ≤ available，證明排出有界、原庫扣帳後非負、收支閉合及兩個端點。正濾過量仍可對應不同的排出。不得從腎血流單獨推出濾過率或重吸收率。
- T1。正截窗面積 area 及未收集面積 tail ≥ 0（K·s）。驗收 bias = tail / area 的相對反算式、尾面積上界與面積下界的比值界。沿用 MixingReservoir.window_area 處理窗內端點。不得由單一感測值推定窗外面積或實際心輸出量。
- O1。用 mL 氧記帳。提供原欠量 prior、本步正缺額 deficit、可抵銷量 credit，均非負，且 credit ≤ prior。驗收 remaining = prior + deficit − credit，非負、閉合及一次不能超額償還。選用 credit = min(prior, efficiency × surplus)，surplus ≥ 0，efficiency ∈ [0,1]。不預設生理償還效率，不推斷器官受損。
