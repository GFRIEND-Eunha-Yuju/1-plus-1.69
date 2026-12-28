import Audit94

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
  for root in [``Article169.Best94.signed,
      ``Article169.Best94.chen,
      ``Article169.Count94.explicit_count,
      ``Article169.Count94.integer_count,
      ``Article169.Count94.one_plus_1p908627579340466383,
      ``Article169.Count94.one_plus_1p908627188714966441,
      ``Article169.Rows94.signed_full,
      ``Article169.Rows94.fixed_rows,
      ``Article169.Rows94.rows,
      ``Article169.Focus94.margin,
      ``Article169.Focus94.ranked,
      ``Article169.Focus94.four,
      ``Article169.Focus94.euler,
      ``Article169.Best94.wave,
      ``Article169.Extent94.volume,
      ``Article169.Cover94.combined,
      ``Article169.Cover94.bound,
      ``Article169.Deviation94.main_floor,
      ``Article169.Deviation94.deviation_bound,
      ``Article169.Deviation94.failure,
      ``Article169.Pressure94.pressure,
      ``Article169.Pressure94.by_test,
      ``Article169.Close94.simultaneous,
      ``Article169.Close94.printed,
      ``Article169.Close94.public_point] do
    liftIO <| traceRoot env root
