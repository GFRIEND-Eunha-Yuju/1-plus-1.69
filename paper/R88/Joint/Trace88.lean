import Audit88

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
  for root in [``Article169.Switch88.erase_exact,
      ``Article169.Switch88.single_cost,
      ``Article169.Switch88.unit_loss,
      ``Article169.Switch88.weighted,
      ``Article169.Band88.low,
      ``Article169.Prefix88.below350,
      ``Article169.A88N04.quartic,
      ``Article169.A88N10.central,
      ``Article169.A88N11.absolute,
      ``Article169.Reduce88.shape,
      ``Article169.Bill88.absolute,
      ``Article169.Bill88.panel,
      ``Article169.Bill88.triples,
      ``Article169.Bill88.residual,
      ``Article169.Close88.rows,
      ``Article169.Close88.density,
      ``Article169.Close88.obstruction,
      ``Article169.Close88.printed,
      ``Article169.Close88.public_point] do
    liftIO <| traceRoot env root
