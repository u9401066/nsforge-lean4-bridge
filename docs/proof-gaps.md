# 哪些結論尚未成立？

[已核對命題](clinical.md) · [模組狀態](proof-catalog.md) · [外部重用](external-reuse.md)

| 方向 | 已知 | 下一個驗收條件 |
|---|---|---|
| 診斷相依性 | 分層獨立足以相乘，聯合 LR 有修正項 | 以資料來源和設計支持各層的假設。來源重疊時拒絕直接相乘 |
| 效應室 | 固定輸入的一步反例已核對 | 比較上游 ODE 定理的時間域、初值和輸入界，再推導分段輸入的數值誤差 |
| PK | 單室恆速輸注唯一性需所有實數時間 | 找出只在非負時間有解時可用的唯一性結果，優先查 Mathlib |
| 生理界限 | 脈壓變異有界，Windkessel 存在尺度族 | 驗證實際求值順序、浮點誤差及額外觀測所能消除的歧義 |
| 熱稀釋 | 有限窗積分需感測端點修正 | 正面積下界、基線漂移、截尾及倒數近似的誤差界 |

pending 表示缺少和當前原始碼及環境相符的檢查報告，不能視為證明失敗或未有人處理。先重播已有證明，再考慮新增定理。GitHub Issues 或 Projects 可追蹤負責人、優先級與驗收進度。驗證狀態由 Lean 報告及版本化清冊記錄。

## PPV 的代入與重用

[固定推導輸入](https://github.com/u9401066/nsforge-mcp/blob/c72e9e7ba1dbe53fb424e78dca0955723b3ff3ab/examples/formal/ppv.json) 的摘要是 `217d5849751ef39bc308e1971ab39b8d5c21dce553f465f177ea0c30d0a44548`。以該版本的 `nsforge derive` 讀取 JSON。審查模型摘要後，在 [PulseVariation](../lean/PulseVariation.lean) 的 PulseExport 命名空間保留輸出的定義，沿用檔案開頭的 import。查重命中既有界限定理。新增的連結檢查原式代入和與既有定義的相等性。數值誤差、量測可靠性及參數可識別性另驗。來源搜尋未涵蓋所有 Lean 語法，無法宣稱首證。

[共同縮放檢查](https://github.com/u9401066/nsforge-mcp/blob/14ac40237151da132112a1ce4f728e9a67ae2fb4/src/nsforge/domain/formal_export.py) 對同一輸入回報零次齊次。查重找到 ClearanceIdentifiability.scale_invariance 使用的 Mathlib 定理 mul_div_mul_left。PulseExport.scale_ambiguity 直接引用同一上游結果，補上 PPV 特有的分子分母變換、定義域、原方程和不同輸入的見證。僅觀察 PPV 無法唯一識別絕對尺度。若另有一個絕對壓力量測，需要重新審查可識別性和噪音。
