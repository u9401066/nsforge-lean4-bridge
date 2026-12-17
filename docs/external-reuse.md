# 醫學 Lean 證明重用

先用[臨床問題](clinical.md)查詢，再按[完整上游位置](external-candidates.tsv)和[原始碼鎖檔](upstream.lock.json)核對型別、量詞、單位和範圍。鎖檔含上游 commit、檔案 SHA-256、摘錄行號、授權和本庫改編檔 SHA-256。行號為原始檔的一起算閉區間。

## 架構與流程

**外部來源如何進入索引**

```mermaid
flowchart LR
    N1["來源版本"] --> N2["授權與路徑"] --> N3["候選宣告"]
    N3 --> N4["可用範圍"]
    N3 --> N5["未採用理由"]
```

**採用之前**

```mermaid
flowchart LR
    N1["確認來源可追溯"] --> N2["核對命題與公理"] --> N3["選定版本重播"] --> N4["保留引用與限制"]
```

## 已直接採用

| 上游 | 本地模組 | 原始候選命中 | 限制 |
|---|---|---:|---|
| [diagnostic-tests-lean](https://github.com/takashi-ogawa-md/diagnostic-tests-lean) | [DiagnosticTests](../lean/DiagnosticTests.lean) | 5 | 兩次陽性、條件相依、Fréchet 界與後驗勝算。機率條件不自動成立 |
| [repeated-dosing-lean](https://github.com/takashi-ogawa-md/repeated-dosing-lean) | [DosingKinetics](../lean/DosingKinetics.lean) | 3 | 恆速輸注唯一性、極限與重複輸入的不動點。時間域與正值條件需分別核對 |
| [lq-model-lean](https://github.com/takashi-ogawa-md/lq-model-lean) | [Fractionation](../lean/Fractionation.lean) | 2 | 線性二次模型內的等式。臨床校準和風險判斷另行審查 |

10 個目標加上必要的輔助結果共 29 條具名 theorem 或 lemma，已在此庫依 Lean 4.36 核對。上游作者為 Takashi Ogawa，保留原作的 [Apache-2.0 及 MIT 條款](../licenses/)。只取指定片段，調整匯入、區段、屬性及命名空間，採 ClinicalReuse 前綴。整個上游庫及其他版本未在此驗證。

## 仍待評估

[來源表](external-sources.tsv)的 12 個 GitHub 專案為 2026-12-12 抽樣。靜態解析 648 個 Lean 檔得 7,374 項宣告與 45 個未解析標頭。數目含其他科學領域與輔助定理。medlib 引用同一版本的四個庫，沒有重算。該數目不能當成全世界的醫學證明數量。

[逐條表](external-candidates.tsv)中 adapted 已改編。compare 的 14 個項目尚待比對，另 3 項因授權或用途暫緩。已就 stoodfast-lean 的兩室模型做[首次比對](reuse-review.md)，尚待形式映射與積分前提核對。上游 AUC 積分等式、瞬時導數平衡及離散數值解各有不同義務。

搜尋過 GitHub language:Lean 搭配 medical、medicine、clinical、physiology、pharmacokinetics、cardiovascular、epidemiology、bayesian、healthcare、pharmacology。名稱和文字查重會漏掉別名及等價改寫。審查上游來源、授權、型別和前提後才決定引用、摘錄或新證。Mathlib 的一般算術和單調性引理直接匯入即可。
