import Audit93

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
  for root in [``Article169.Interior93.reduced,
      ``Article169.Quartic93.fourth,
      ``Article169.Best93.signed,
      ``Article169.Best93.chen,
      ``Article169.Count93.explicit_count,
      ``Article169.Count93.integer_count,
      ``Article169.Count93.one_plus_1p908628773378806812,
      ``Article169.Count93.one_plus_1p908628382752793544,
      ``Article169.Rows93.signed,
      ``Article169.Rows93.rows,
      ``Article169.Rows93.strict,
      ``Article169.Rows93.margin,
      ``Article169.Rows93.ranked,
      ``Article169.Shell93.interval,
      ``Article169.Shell93.sufficient,
      ``Article169.A93N10.bad_exact,
      ``Article169.Close93.wave,
      ``Article169.Close93.simultaneous,
      ``Article169.Close93.printed,
      ``Article169.Close93.public_point] do
    liftIO <| traceRoot env root
