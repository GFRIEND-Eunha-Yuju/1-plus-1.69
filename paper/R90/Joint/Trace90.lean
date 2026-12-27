import Audit90

open Lean Elab Command

/-- Follow types and available bodies, including opaque bodies. This is a
diagnostic for the imported declarations. -/
private def traceRoot (env : Environment) (root : Name) : IO Unit := do
  let mut todo : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut blocked : Array Name := #[]
  let mut axs : Array Name := #[]
  let mut unknown : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString.toLower
    if s.contains "exact_article73" || s.contains "sorryax" ||
        s.contains "grh" || s.contains "one_plus_1p699998_g_final" then
      blocked := blocked.push n
    match env.find? n with
    | none => unknown := unknown.push n
    | some ci =>
      if let .axiomInfo _ := ci then axs := axs.push n
      for dep in ci.type.getUsedConstants do
        if !seen.contains dep then todo := todo.push dep
      if let some e := ci.value? (allowOpaque := true) then
        for dep in e.getUsedConstants do
          if !seen.contains dep then todo := todo.push dep
  if !blocked.isEmpty || !unknown.isEmpty then throw (IO.userError "Unexpected dependency")
  IO.println s!"root={root} visited={seen.size} axioms={axs} flagged={blocked.take 8} unresolved={unknown.take 8}"

run_cmd do
  let env ← getEnv
  for root in [``Article169.A90N07.spill_zero,
      ``Article169.A90N15.loss_bound,
      ``Article169.A90N02.linear_lower,
      ``Article169.A90N09.Coupled.pair_estimate,
      ``Article169.Anchor90.combined,
      ``Article169.Anchor90.chen,
      ``Article169.Fine90.explicit_count,
      ``Article169.Fine90.one_plus_1p90915102997538,
      ``Article169.Ledger90.balance,
      ``Article169.Ledger90.signed,
      ``Article169.Ledger90.receipt_bound,
      ``Article169.Close90.rows,
      ``Article169.Close90.obstruction,
      ``Article169.Close90.printed,
      ``Article169.Close90.public_point] do
    liftIO <| traceRoot env root
