import Audit101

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
  for root in [``Article169.A101N01.actual_bound,
      ``Article169.A101N02.rank3,
      ``Article169.A101N03.fixed_rows,
      ``Article169.A101N04.rank4_refund,
      ``Article169.A101N07.rank5_sieve,
      ``Article169.A101N09.bound,
      ``Article169.A101N11.price_by_progressions,
      ``Article169.A101N15.two_wings,
      ``Article169.A101N16.full_expanded,
      ``Article169.A101N17.cap,
      ``Article169.A101N20.chen,
      ``Article169.Count101.explicit_count,
      ``Article169.Count101.integer_count,
      ``Article169.Count101.one_plus_1p908593231042681894,
      ``Article169.Density101.weighted,
      ``Article169.Dual101.switched,
      ``Article169.Projected101.estimate,
      ``Article169.Rank101.margin,
      ``Article169.Gap101.region_eq,
      ``Article169.Gap101.forced,
      ``Article169.Gap101.article,
      ``Article169.Gap101.article_of_low] do
    liftIO <| traceRoot env root
