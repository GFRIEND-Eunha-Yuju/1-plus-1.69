import Article73
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 150000

open Lean Lean.Elab.Command

namespace GoldbachBelowTwo.Hydra051.R73Audit

private def allowedAxioms : List Name :=
  [Name.mkSimple "propext", Name.mkSimple "Classical.choice",
   Name.mkSimple "Quot.sound"]

run_cmd liftCoreM do
  let env ← getEnv
  let root := Name.mkSimple "GoldbachBelowTwo.Hydra051.Cut59.exact_article73"
  let mut visited : NameSet := {}
  let mut todo : List Name := [root]
  while let n :: rest := todo do
    todo := rest
    if visited.contains n then
      continue
    visited := visited.insert n
    let some info := env.find? n | throwError s!"missing declaration {n}"
    if info.isUnsafe || info.isPartial then
      throwError s!"unsafe or partial declaration {n}"
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains n do
        throwError s!"non-standard axiom {n}"
    for child in info.type.getUsedConstants do
      unless visited.contains child do
        todo := child :: todo
    if let .inductInfo data := info then
      for child in data.ctors ++ data.all do
        unless visited.contains child do
          todo := child :: todo
    if let some value := info.value? (allowOpaque := true) then
      if value.hasSorry then
        throwError s!"placeholder in declaration {n}"
      for child in value.getUsedConstants do
        unless visited.contains child do
          todo := child :: todo
  IO.println s!"PASS R73 recursive declaration walk nodes={visited.size}"
  IO.println "PASS R73 no unsafe, partial, sorry, or non-standard axiom"
  IO.println "ROOT GoldbachBelowTwo.Hydra051.Cut59.exact_article73"

#print axioms GoldbachBelowTwo.Hydra051.Cut59.exact_article73

end GoldbachBelowTwo.Hydra051.R73Audit
