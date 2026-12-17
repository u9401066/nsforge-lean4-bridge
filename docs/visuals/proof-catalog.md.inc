## 架構與流程

**報告如何進入清冊**

```mermaid
flowchart LR
    N1["Lean 模組"] --> N2["版本與雜湊比對"]
    N2 --> N3["當前報告"]
    N2 --> N4["待重驗清單"]
```

**分辨同名與等價**

```mermaid
flowchart LR
    N1["找出同名宣告"] --> N2["核對模組與完整名稱"] --> N3["比對型別和量詞"] --> N4["決定能否重用"]
```

### 操作畫面

查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告。

![查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告](screenshots/proofs.png)
