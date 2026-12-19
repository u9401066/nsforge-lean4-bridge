# 新增證明前的查重與審查

先問需要哪條推論，再找可重用的定理。既有證明足夠時直接引用並記錄前提，停止新增宣告。若模型只差參數化，優先證明映射。搜尋沒命中只能說明查詢範圍，不能據此宣稱首證。

## 架構與流程

**查重需要的三組證據**

```mermaid
flowchart LR
    N1["本庫清冊"] --> N2["候選集合"]
    N3["Mathlib"] --> N2
    N4["外部索引"] --> N2
```

**審查結論**

```mermaid
flowchart LR
    N1["核對名稱及型別"] --> N2["比較假設"]
    N2 --> N3["直接引用"]
    N2 --> N4["補充變數映射"]
    N2 --> N5["記錄新增義務"]
    N5 --> N6["檢查公理及共同匯入"]
```

### 操作畫面

查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告。

![查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告](screenshots/proofs.png)

## Codex 試用案例

在隔離的 Codex CLI 設定安裝 [NSForge 0.3.0 外掛](https://github.com/u9401066/nsforge-mcp/tree/1ae8f964532ed5e46599afdb5056f5eec2976e2d/plugins/nsforge)，直接用隨附的搜尋程式。針對 [Stoodfast 的固定版本](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean)，原本的字面名稱 two compartment 沒命中。新 terms 查詢能同時找到 biexp 和 twoComp 兩組共六項。這次把五條漏列的宣告補進上游候選，原先已有三條。上游程式碼只做文字與前提審查，未載入 Lean 執行。

[首次審查紀錄](../reviews/TwoCompAnalytical.json) 整合舊清冊 16 筆、上游索引 8 筆及 Mathlib 2 筆。26 筆都是搜尋命中，含原本的本地宣告。ExpDeriv 的兩個標頭未解析，不能推論搜尋完整。第 87 行為複數，第 267 行為實數版本。查詢有列出既有的 BiexpExport，是對歷史工作做的回顧。

| 問題 | 已有內容 | 審查決定 |
|---|---|---|
| 特徵根和、積 | 上游 alpha_add_beta 和 alpha_mul_beta 從特徵根定義推出等式 | 移除本地 trace_identity 和 det_identity。Lean 檢查發現兩條的目標都與前提定義相等。保留實際使用的 traceSum 與 detProduct 定義 |
| 給定微觀速率和初值，是否有唯一軌跡？ | 上游 twoComp_solves 和 twoComp_unique 以兩室總量和初值為前提 | 列為重用候選。尚未形式驗證跨庫映射，不新增第二份唯一性證明 |
| 兩份濃度曲線如何對接？ | 上游 conc_biexp 固定兩振幅，Bridge 的 exchange_ode 允許自由振幅 | 比對時需 V₁ > 0、α > β，對應 C = x₁/V₁、P = x₂/V₁。P 是周邊總量除以中央容積。另檢查 A、B 與初始斜率 |
| 能否從有限觀測反推出參數？ | 正向軌跡唯一仍允許不同參數產生相同觀測 | 保留 contrast、samples、recurrence 的限定結果。帶雜訊的反解與真實資料適用性分開驗證 |

## 從已提交的版本重播

從 Bridge 根目錄執行，須有完整 Git 歷史、鎖定的 Mathlib Git 物件及 Python 3.12+。SKILL_DIR 指向已審閱外掛中含 SKILL.md 的目錄。只執行指定的本機搜尋程式，不執行任何外部候選。

```sh
export NSFORGE_SEARCH="$SKILL_DIR/scripts/nsforge_discovery/search.py"
git hook run pre-commit -- --replay TwoCompAnalytical
git hook run pre-commit -- --reuse TwoCompAnalytical
```

第一行 hook 從最近一次審查的 Git 版本還原原始清冊、上游索引與 Mathlib 檔案，在臨時目錄重跑查詢並逐一比對候選及覆蓋摘要。第二行只對指定的本地暫存模組做 Lean 型別審查。更新外掛後優先重播固定案例。若候選改變，記下原因、漏查或誤判、對決策的影響，再建立新案例。保留歷史紀錄。

## 共同匯入兩個模組

[十二導程](physiology/119.md) 與[逐搏輸出](physiology/120.md) 可在同一個 Lean 檔中使用。依 `lake-manifest.json` 還原套件，若缺少快取，先取得 `Mathlib.Tactic` 和 `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`。在庫根目錄使用 `git hook run pre-commit -- --proof-pair PulseVariation CardiacOutput`，僅重建指定兩個模組的本機公理報告並測試共同匯入。此指令讀取目前工作檔。候選重播仍應分別使用 `--replay`，暫存型別查重仍應使用 `--reuse`。提交時照常執行暫存變更的選測。

## 新定理的本機流程

1. 編輯之前，先用 [臨床問題索引](clinical.md) 搜尋，記下目標、型別、單位與適用族群。用舊版 docs/proofs.tsv、[上游候選](external-proofs.tsv) 和相關 Mathlib 單檔做離線查詢。可加更多相關 Mathlib 檔案。以下為兩室模型範例，其他問題要改用對應的詞和檔案。

```sh
work=$(mktemp -d)
printf '%s\n' '{"terms":["兩室","alpha_add_beta","alpha_mul_beta","hasDerivAt_exp","prony"],"limit":50}' |
  python3 -I "$NSFORGE_SEARCH" --source docs/proofs.tsv --source docs/external-proofs.tsv \
  --source .lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean > "$work/search.json"
```

2. 逐條核對候選。若截斷就先縮小範圍。可用本機 Mathlib 的 #find、exact? 在可信環境檢查實際型別。上游待審資料視為不可信文字。查不到就換術語或擴大候選清單。更新上游清單後執行 `python3 scripts/external_index.py > docs/external-proofs.tsv`，以 `UPSTREAM_TREES` 指定已下載的 owner/repo 目錄可在提交時核對原始行號。
3. 確有缺口才寫新宣告，完整暫存受影響的 lean/$module.lean。由預存查詢產生草稿。先閱讀草稿再存入 reviews/$module.json。

```sh
python3 scripts/review_proofs.py --prepare "$module" < "$work/search.json" > "$work/draft.json"
```

4. 在 limitations 說明搜尋侷限與缺漏。decisions 的鍵為新的完整宣告名，action 選 adapt、map 或 extend。retain 僅供回顧既有工作。candidate 用「查詢檔案#行號 宣告名」引用一個實際命中，comparison 記下前提差異，gap 寫明剩餘義務。暫存審查紀錄，按[開發規則](responsibilities.md)更新清冊並重跑提交前選測。

## 限制

本地 hook 比對前一版清冊和暫存模組的 Lean 名稱。新名字要附審查紀錄，與前提或同模組定理型別定義相等時會被擋下。遇到舊名字只報告型別警訊，原名下修改命題仍需人工審查。開發者需啟用 .githooks。搜尋輸入是版本化的文字索引，完整外掛重播需明確設定 NSFORGE_SEARCH。預設檢查來源摘要、命中位置及決策結構，無法認證人工判斷正確，也不涵蓋所有跨模組等價、矛盾前提或全世界的 Lean 套件。
