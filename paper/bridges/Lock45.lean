import DirectArticle45
open Lean Lean.Elab.Command GoldbachBelowTwo.Hydra051
open GoldbachBelowTwo.Hydra051.Independent.R44
set_option maxHeartbeats 0

run_cmd liftTermElabM do
  for (a,b) in [(``Check45.target, ``JournalR44.target), (``Check45.exact_target,``JournalR44.exact_target)] do
    unless ← Lean.Meta.isDefEq (← getConstInfo a).type (← getConstInfo b).type do
      throwError "type mismatch {a} vs {b}"
    IO.println s!"same type as {b}"

run_cmd liftCoreM do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut todo := [``Check45.target,``Check45.exact_target]
  while let n :: rest := todo do
    todo := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some info := env.find? n | throwError "missing {n}"
    if info.isUnsafe || info.isPartial then throwError "unsafe or partial {n}"
    if let .axiomInfo _ := info then
      unless [``propext,``Classical.choice,``Quot.sound].contains n do
        throwError "extra axiom {n}"
    for child in info.type.getUsedConstants do
      unless visited.contains child do todo := child :: todo
    if let .inductInfo data := info then
      for child in data.ctors ++ data.all do
        unless visited.contains child do todo := child :: todo
    if let some v := info.value? (allowOpaque := true) then
      if v.hasSorry then throwError "placeholder at {n}"
      for child in v.getUsedConstants do
        unless visited.contains child do todo := child :: todo
  for n in [``Cut59.exact_article73, ``Cut59.exact_mixed23, ``Cut59.mixed23_b170,
      ``JournalR44.target, ``JournalR44.exact_target, ``FinalR44.target, ``FinalR44.exact_target] do
    if visited.contains n then throwError "unexpected dependency {n}"
  for n in [``Cut59.exact_direct62,``Cut59.local39_of_scalar73,``Cut59.Route45.expanded,``Cut59.Route45.expanded_min] do
    unless visited.contains n do throwError "missing {n}"
  IO.println s!"PASS expanded dependencies {visited.size}"
