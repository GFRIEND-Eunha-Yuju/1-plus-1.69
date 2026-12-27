import Close79
import Decay79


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
  for root in [``Article169.Moment79.budget,
      ``Article169.Tilt79.large,
      ``Article169.Smooth79.response_le,
      ``Article169.Bias79.estimate,
      ``Article169.Marks79.sum,
      ``Article169.Mixed79.joint_error,
      ``Article169.Pooled79.floor_bound,
      ``Article169.Boost79.pooled,
      ``Article169.Modal79.split,
      ``Article169.Nodal79.locate,
      ``Article169.Conductor79.floor_bound,
      ``Article169.Power79.locate,
      ``Article169.Power79.pooled,
      ``Article169.Decay79.comparison,
      ``Article169.Decay79.pooled,
      ``Article169.A79N17.eventual,
      ``Article169.A79N17.pooled_of_error,
      ``Article169.A79N06.marked_local,
      ``Article169.Layers79.joint,
      ``Article169.Window79.effective,
      ``Article169.Window79.eventual,
      ``Article169.Close79.obstruction,
      ``Article169.Close79.printed,
      ``Article169.Close79.public_point] do
    liftIO <| traceRoot env root
