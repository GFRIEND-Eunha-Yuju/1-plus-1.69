import Audit91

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
  for root in [``Article169.B90N20.countermodel,
      ``Article169.B90N11.rows_signed,
      ``Article169.Precision91.cap,
      ``Article169.B90N06.net,
      ``Article169.B90N08.weighted,
      ``Article169.B90N11.positive,
      ``Article169.B90N15.loss_bound,
      ``Article169.Best91.chen,
      ``Article169.Best91.explicit_count,
      ``Article169.Best91.one_plus_1p90888565663998,
      ``Article169.Close91.rows,
      ``Article169.Close91.forced,
      ``Article169.Close91.from_six,
      ``Article169.Close91.printed,
      ``Article169.Close91.public_point] do
    liftIO <| traceRoot env root
