import Audit82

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
  for root in [``Article169.B81N05.derivative_strip,
      ``Article169.Line82.left,
      ``Article169.Line82.horizontal,
      ``Article169.B81N07.rectangle,
      ``Article169.B81N11.scaled,
      ``Article169.Prime82.ordinary,
      ``Article169.Prime82.shifted,
      ``Article169.Prime82.near,
      ``Article169.Prime82.secondary,
      ``Article169.Prime82.project,
      ``Article169.Prime82.test,
      ``Article169.Prime82.explicit,
      ``Article169.Prime82.pooled,
      ``Article169.B81N15.ap_node,
      ``Article169.B81N15.pooled,
      ``Article169.Weight82.nodal,
      ``Article169.Grid82.bias,
      ``Article169.Floor82.plain_error,
      ``Article169.Floor82.corrected,
      ``Article169.Floor82.positive,
      ``Article169.Floor82.improved,
      ``Article169.B81N06.residual_budget,
      ``Article169.B81N14.improved,
      ``Article169.B81N19.count,
      ``Article169.B81N20.balance,
      ``Article169.Select82.effective,
      ``Article169.Select82.simplified,
      ``Article169.Close82.rows,
      ``Article169.Close82.plain,
      ``Article169.Close82.obstruction,
      ``Article169.Close82.alternative,
      ``Article169.Close82.printed,
      ``Article169.Close82.public_point] do
    liftIO <| traceRoot env root
