import Audit102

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
  for root in [``Article169.A102N01.actual_bound_sharp,
      ``Article169.A102N02.sharp_rank3,
      ``Article169.A102N03.fixed_rows,
      ``Article169.A102N03.charged190,
      ``Article169.A102N03.per_row,
      ``Article169.A102N04.Switch.rank4_refund,
      ``Article169.A102N09.bound,
      ``Article169.A102N13.joint,
      ``Article169.A102N17.estimates,
      ``Article169.A102N18.final_bound,
      ``Article169.A102N20.chen,
      ``Article169.Count102.explicit_count,
      ``Article169.Count102.integer_count,
      ``Article169.Count102.one_plus_1p908592755139187022,
      ``Article169.FifthFees.check,
      ``Article169.FifthClosed.bound,
      ``Article169.Pool102.balance,
      ``Article169.Unified102.clipped_bound,
      ``Article169.Unified102.margin,
      ``Article169.Rank102.improved,
      ``Article169.Rank102.margin,
      ``Article169.Gap102.combined,
      ``Article169.Gap102.priced,
      ``Article169.Gap102.forced,
      ``Article169.Gap102.article,
      ``Article169.Gap102.article_of_low] do
    liftIO <| traceRoot env root
