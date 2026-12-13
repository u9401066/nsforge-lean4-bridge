# NSForge Lean Bridge

## 開發與提交規則

- 早期開發直接改寫，移除被取代的 API、別名及舊版分支。同步更新呼叫端、測例、契約與文件。保留可稽核的歷史結果、來源與資料版本，禁止默默改寫凍結紀錄。
- 只執行本機 pre-commit。依暫存變更選必要的檔案或具名測例，限制輸出。不得執行全量測試、全庫檢查、基準、pre-push 測試或 GitHub Actions（含排程及手動觸發）。若其他文件、範例或工具預設值有衝突，以此規則為準。
- 初次設定執行 `git config core.hooksPath .githooks`。提交前先暫存，使用 `git hook run pre-commit` 或由 git commit 自動執行。報告選測範圍，不將局部通過宣稱為全庫驗證。
- 升級時比對穩定版與共用套件鎖檔，依專案獨立安裝。禁止跳過相依解析或強制覆寫不相容的版本。

## 專案分工與開發準則

先讀[分工與相依原則](docs/responsibilities.md)。

- 在 Mathlib 與 [清冊](docs/proof-catalog.md) 搜尋等價命題。先核對假設和型別，再決定引用、補映射、一般化或新證。新定理使用 namespace。
- 每項缺口寫出前提、結論、適用模型、無法保證的部分與驗收方式。維護 docs/proof-topics.json 和 docs/proof-gaps.md，清冊與 TSV 一律由腳本產生。
- 禁止用 sorry、admit 或新增公理填補缺口。修改後逐模組重驗並檢查公理，涉及工具鏈時以具代表性的模組選測，將舊版清冊標為歷史紀錄。跨模組使用需另測共同 import。
- 資料庫、病人資料、模擬與參數擬合皆非證明依賴。預設只驗證 Lean 和合成範例，資料管線需另有授權。
