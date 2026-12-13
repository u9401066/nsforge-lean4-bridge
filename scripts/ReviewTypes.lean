-- Appended only to a trusted Bridge module. Never append to external search hits.
open Lean Elab Command Meta in
run_cmd do
  let mut rows : Array (Name × Expr × Nat) := #[]
  for (name, ci) in (← getEnv).constants.map₂.toList do
    if let .thmInfo _ := ci then
      if (← isProjectionFn name) then continue
      if let some ranges ← findDeclarationRanges? name then
        rows := rows.push (name, ci.type, ranges.selectionRange.pos.line)
  let sorted := rows.qsort (fun a b => a.2.2 < b.2.2)
  for (name, ty, line) in sorted do
    let flags ← liftTermElabM do
      let mut findings : Array String := #[]
      let repeated ← forallTelescope ty fun xs goal => do
        for x in xs do
          let t ← inferType x
          if (← isProp t) && (← isDefEq t goal) then return true
        return false
      if repeated then findings := findings.push "premise"
      for (other, otherTy, _) in sorted do
        if other != name && (← isDefEq otherTy ty) then
          findings := findings.push s!"duplicate:{other}"
      return findings
    let info := Json.mkObj [("name", toJson name.toString), ("line", toJson line),
      ("flags", toJson flags)]
    logInfo m!"REUSE|{info.compress}"
