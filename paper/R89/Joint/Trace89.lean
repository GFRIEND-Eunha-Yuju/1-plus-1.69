import Audit89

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
  for root in [``Article169.Shift89.switch_count,
      ``Article169.Shift89.embedded,
      ``Article169.C89N02.M_bound,
      ``Article169.C89N03.chen,
      ``Article169.D89N01.joint,
      ``Article169.D89N04.region_count_grid,
      ``Article169.D89N06.bridge_finer,
      ``Article169.Fine89.chen,
      ``Article169.Fine89.excluded,
      ``Article169.Fine89.count,
      ``Article169.Fine89.explicit_count,
      ``Article169.Fine89.one_plus_1p91461917011694,
      ``Article169.B89N05.off_with_refund,
      ``Article169.B89N12.profile_bound,
      ``Article169.B89N14.combined,
      ``Article169.B89N15.joint,
      ``Article169.Tight89.net,
      ``Article169.Tight89.survivor,
      ``Article169.Tight89.density,
      ``Article169.Close89.rows,
      ``Article169.Close89.obstruction,
      ``Article169.Close89.printed,
      ``Article169.Close89.public_point] do
    liftIO <| traceRoot env root
