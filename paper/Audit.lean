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

#check Article169.FiniteSieve.finite_lower
#check Article169.Exceptions.every_row
#check Article169.Bonferroni.per_row
#check Article169.explicit46
#check Article169.exponent46
#print Article169.Analytic46
#print Article169.FiniteSieve.RowsAt
#print Article169.Pricing.AngularBounds
#print Article169.Pricing.Upper

#check Article169.Joint.finite_joint
#check Article169.Joint.joint_error
#check Article169.Joint.pooled_iff
#check Article169.toJoint46
#check Article169.joint_count
#check Article169.joint_exponent
#print Article169.Joint46
#print Article169.Joint.Pooled
#print Article169.Joint.Groups

run_cmd liftCoreM do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut todo := [``Article169.Joint.pooled_iff, ``Article169.joint_exponent,
    ``Article169.toJoint46, ``Article169.explicit46, ``Article169.exponent46,
    ``Article169.FiniteSieve.finite_lower, ``Article169.Exceptions.every_row,
    ``Article169.Bonferroni.saturation, ``Article169.Sift.euler, ``Article169.Sift.positive_density,
    ``Article169.Budget.sizes, ``Article169.Pricing.grid, ``Article169.Pricing.rounding,
    ``Article169.Angle.dimensions, ``Article169.Angle.raw_sum,
    ``Article169.Q04.term_singleton_neg,``Article169.Q14.rowSum_sift_even,
    ``Article169.Q13.full,``Article169.Q15.high_iff,``Article169.Q03.interpolate,
    ``Article169.explicit_count, ``Article169.explicit_exponent,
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
  for n in [``Article169.Joint.joint_error, ``Article169.Joint.finite_joint,
    ``Article169.Joint.zero_charge, ``Article169.Joint.group_loss, ``Article169.Budget.paid, ``Article169.Budget.free99, ``Article169.Budget.row_result,
    ``Article169.Sift.row_error,``Article169.Q01.switch_count,``Article169.Q06.bound,
    ``Article169.Q16.offDiag_card,``Article169.Q20.card_large_square_le,``Article169.Q11.density_eq_sum,
    ``Article169.Q17.small,``Article169.Q19.prime_sq_bounds,``Article169.Angle.a_sum,
    ``Article169.Angle.p_sum,``Article169.Bonferroni.sign,``Article169.Pricing.live_rank,
    ``Article169.Q05.marks_length, ``Article169.Tables.cap, ``Article169.Tables.row_bound, ``Article169.Tables.total,
    ``Article169.Finite.valid, ``Article169.P13.product_converges, ``Article169.Sector.reduction,
    ``Article169.P07.triangular, ``Article169.P16.middle, ``Article169.P16.large] do
    unless visited.contains n do throwError "missing {n}"
  IO.println s!"PASS Article169 dependency traversal {visited.size}"

