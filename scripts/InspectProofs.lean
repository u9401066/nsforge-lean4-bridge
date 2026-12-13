open Lean Elab Command in
run_cmd do
  for (name, ci) in (← getEnv).constants.map₂.toList do
    if let .thmInfo _ := ci then
      if let some ranges ← findDeclarationRanges? name then
        let axs ← collectAxioms name
        let line := ranges.selectionRange.pos.line
        logInfo m!"NSFORGE|{name}|{line}|{axs}"
