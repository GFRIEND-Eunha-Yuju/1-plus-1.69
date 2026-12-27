import Close81
import A81N06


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
  for root in [``Article169.Gap81.squares,
      ``Article169.Gap81.finite_lower,
      ``Article169.Gap81.tail_one,
      ``Article169.Gap81.lower,
      ``Article169.Gap81.gap,
      ``Article169.Gap81.small,
      ``Article169.Page81.effective,
      ``Article169.Page81.large,
      ``Article169.A81N05.low_unique,
      ``Article169.A81N05.log_deriv,
      ``Article169.Region81.strip,
      ``Article169.Region81.isolate,
      ``Article169.Region81.small_free,
      ``Article169.A81N11.psi_fourteen,
      ``Article169.A81N11.principal_node,
      ``Article169.A81N12.real_character,
      ``Article169.A81N12.ordinary,
      ``Article169.Choice81.canonical,
      ``Article169.Choice81.pooled,
      ``Article169.Choice81.locate,
      ``Article169.A81N17.eventual,
      ``Article169.A81N17.pooled_of_error,
      ``Article169.A81N17.pooled_of_nodes,
      ``Article169.A81N06.all_levels,
      ``Article169.A81N10.count,
      ``Article169.Select81.effective,
      ``Article169.Select81.simplified,
      ``Article169.Close81.short_gain,
      ``Article169.Close81.pair,
      ``Article169.Close81.obstruction,
      ``Article169.Close81.printed,
      ``Article169.Close81.public_point] do
    liftIO <| traceRoot env root
