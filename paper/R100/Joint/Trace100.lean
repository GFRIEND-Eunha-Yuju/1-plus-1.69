import Audit100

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
  for root in [``Article169.A100N02.actual_bound,
      ``Article169.A100N03.fixed_rows,
      ``Article169.A100N04.rank4_refund,
      ``Article169.A100N07.no_upgrade,
      ``Article169.A100N08.power_lower,
      ``Article169.A100N17.matching,
      ``Article169.A100N20.chen,
      ``Article169.Count100.explicit_count,
      ``Article169.Count100.integer_count,
      ``Article169.Count100.one_plus_1p908593496192476527,
      ``Article169.Variation100.total,
      ``Article169.Box100.two_sided,
      ``Article169.Joint100.precision,
      ``Article169.Joint100.cost_bound,
      ``Article169.Rank100.low_triples,
      ``Article169.Gap100.forced,
      ``Article169.Gap100.article,
      ``Article169.Gap100.article_of_price] do
    liftIO <| traceRoot env root
