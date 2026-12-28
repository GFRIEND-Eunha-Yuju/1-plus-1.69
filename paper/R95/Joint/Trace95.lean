import Audit95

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
  for root in [``Article169.Best95.signed_extra,
      ``Article169.Best95.chen,
      ``Article169.B95N09.chen,
      ``Article169.Count95.explicit_count,
      ``Article169.Count95.integer_count,
      ``Article169.Count95.one_plus_1p908625522305004151,
      ``Article169.Count95.one_plus_1p908625131680388543,
      ``Article169.Rows95.signed_full,
      ``Article169.Rows95.fixed_rows,
      ``Article169.Pair95.high,
      ``Article169.Pair95.margin,
      ``Article169.Pair95.quadMargin,
      ``Article169.Pair95.article,
      ``Article169.Pair95.explicit,
      ``Article169.Angle95.bound,
      ``Article169.Refined95.forced,
      ``Article169.Refined95.explicit,
      ``Article169.Refined95.sufficient] do
    liftIO <| traceRoot env root
