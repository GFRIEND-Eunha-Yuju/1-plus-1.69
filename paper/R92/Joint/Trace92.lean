import Audit92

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
  for root in [``Article169.Reverse92.band,
      ``Article169.Correlation92.matched,
      ``Article169.Union92.combined,
      ``Article169.A92N11.rows,
      ``Article169.Best92.explicit_count,
      ``Article169.Best92.one_plus_1p9086363698108957,
      ``Article169.Close92.rows,
      ``Article169.Close92.missed_bounds,
      ``Article169.Close92.forced,
      ``Article169.Close92.printed,
      ``Article169.Close92.public_point,
      ``Article169.Frontier92.pinpoint,
      ``Article169.Frontier92.sufficient,
      ``Article169.Frontier92.one_plus_1p90863597918161658,
      ``Article169.Model92.still_possible,
      ``Article169.Margin92.joint,
      ``Article169.Margin92.wave,
      ``Article169.Margin92.point,
      ``Article169.Margin92.exact_count,
      ``Article169.Margin92.representation] do
    liftIO <| traceRoot env root
