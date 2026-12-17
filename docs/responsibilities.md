# NSForge Lean Bridge 維護規則

## 架構與流程

**證明庫交付的證據**

```mermaid
flowchart LR
    N1["原始碼"] --> N2["模組報告"] --> N3["具名宣告"]
    N3 --> N4["型別與前提"]
    N3 --> N5["公理與版本"]
```

**新增前的審查**

```mermaid
flowchart LR
    N1["查本庫"] --> N2["查 Mathlib 與外部來源"] --> N3["比對假設"] --> N4["記錄重用或缺口"] --> N5["選定模組重驗"]
```

維護可重用的數學命題、可追溯來源和有明確前提的反例。只接受公開可散布的數學內容。禁止提交內網設定、病例、識別碼、憑證、私有資料集、私有程式庫連結及未清授權的來源。

- 查重時依序查 [臨床索引](clinical.md)、[完整清冊](proofs.tsv)、Mathlib 及[上游來源](external-reuse.md)。同名不保證同義。先核對時間域、分母、單位、觀測方向與狀態限制。
- 需要生理推導或反例時，先查[分批索引](physiology/index.tsv)，按路徑讀取該批的前提、固定版本與重播方式。只有要補通用命題、可重用的變數映射或反例時才新增批次。單一實驗的量測、試算與校準留在產生它們的專案。
- 新增紀錄時以 `docs/physiology/119.md` 為批號格式示例，首行寫 `# 119 · 主題`，二級以後標題須可唯一定位。執行 `python3 scripts/physiology_index.py --write` 同步產生[目錄](physiology-queue.md)與 TSV。雜湊指向整份原文，匿名 `example` 只記範例數。腳本僅檢查索引和連結，不會重驗 Lean。
- 由宿主決定問題和適用前提。回傳 [agent-contract.json](../agent-contract.json) 規定的模組、定理、版本、公理、假設、狀態和限制。僅 checked 可支持限定的形式推論。
- 新模組加入 lakefile.lean 和 [分類](proof-topics.json)。新增上游片段須保留授權、來源雜湊與原始行號。已驗項目可在 [clinical-topics.tsv](clinical-topics.tsv) 依領域添加問題和缺口。不要編輯產生的索引。
- 只跑本機 pre-commit 需要的模組。初次設定執行 `git config core.hooksPath .githooks`。依匯入範圍下載快取，例如 `lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.SpecialFunctions.Log.Basic`。未安裝相依時先還原 Lake manifest。
- 暫存後執行 `git hook run pre-commit`。工具鏈變更時選測 [臨床模組](clinical-modules.txt)，新來源另做共同匯入。來源或檢查器變更會使雜湊失效。檢查器只接受 propext、Classical.choice、Quot.sound 及其子集，禁用 sorry、admit 和新公理。
- 若清冊過期，待檢查報告齊備後執行 `python3 scripts/proof_catalog.py --require $(cat docs/clinical-modules.txt)` 與 `python3 scripts/clinical_index.py --write`，暫存結果。乾淨 checkout 沒有本機檢查快取，需先選測索引引用的模組。不要將舊版報告帶入新環境。
- TSV 是逐條狀態，Markdown 供 GitHub 導覽，JSONL 供檢索。以 Git commit 和模組名稱定位，行號只做導覽。多個模組分開通過不保證能共同匯入。測試與推論應註明實際範圍。
