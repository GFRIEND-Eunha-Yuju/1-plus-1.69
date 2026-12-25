import Article169

open Lean Lean.Elab.Command
set_option maxHeartbeats 0

#check Article169.explicit_count
#check Article169.explicit_exponent
#check Article169.all_even_exponent
#print Article169.HighEstimates
#print Article169.Tables.RowEstimates
#print Article169.Tables.Angular
#print Article169.PublishedFinite
#print Article169.CellEstimates
#print Article169.BridgeEstimates
#print Article169.TailEstimates

run_cmd liftCoreM do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut todo := [``Article169.explicit_count, ``Article169.explicit_exponent,
    ``Article169.all_even_exponent,``Article169.at_threshold, ``Article169.P13.product_converges,
    ``Article169.Tables.sharp,``Article169.Sector.wall,``Article169.quantitative_printed]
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
  for n in [``Article169.Tables.cap, ``Article169.Tables.row_bound, ``Article169.Tables.total,
    ``Article169.Finite.valid, ``Article169.P13.product_converges, ``Article169.Sector.reduction,
    ``Article169.P07.triangular, ``Article169.P16.middle, ``Article169.P16.large] do
    unless visited.contains n do throwError "missing {n}"
  IO.println s!"PASS Article169 dependency traversal {visited.size}"

