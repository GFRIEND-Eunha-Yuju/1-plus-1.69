import Close80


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
  for root in [``Article169.Witness80.explicit_typeII,
      ``Article169.Large80.estimate,
      ``Article169.Grid80.positive_node,
      ``Article169.A80N05.signed,
      ``Article169.A80N05.active_real,
      ``Article169.A80N05.pooled_real,
      ``Article169.Small80.exceptional,
      ``Article169.Weight80.mean,
      ``Article169.Invert80.inverted,
      ``Article169.Residue80.transfer,
      ``Article169.Single80.sample,
      ``Article169.Single80.pooled,
      ``Article169.Single80.locate,
      ``Article169.Scale80.eventual,
      ``Article169.Scale80.exact_start,
      ``Article169.A80N17.eventual,
      ``Article169.A80N17.pooled_of_error,
      ``Article169.A80N06.Early.cut89,
      ``Article169.Window80.effective,
      ``Article169.Select80.excluded,
      ``Article169.Select80.tilted,
      ``Article169.Select80.count,
      ``Article169.Close80.obstruction,
      ``Article169.Close80.printed,
      ``Article169.Close80.public_point] do
    liftIO <| traceRoot env root
