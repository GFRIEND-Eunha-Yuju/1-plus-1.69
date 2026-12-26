import Article169

/-! Specialize the unconditional principal-term estimate to the first even input.
Keep the tower symbolic during elaboration. -/
set_option autoImplicit false
namespace Article169

attribute [local irreducible] threshold E

theorem principal_at_threshold :
    (11523:ℝ)/100 * H threshold < Moment.principal threshold :=
  Moment.main_bound (N := threshold) le_rfl tower_facts.1

#print axioms principal_at_threshold
#print principal_at_threshold
theorem principal_at_threshold48 :
    (1884019:ℝ)/10000 * H threshold < Moment.principal threshold :=
  Dilate.main_bound (N := threshold) le_rfl tower_facts.1

#print axioms principal_at_threshold48
#print principal_at_threshold48
theorem principal_at_threshold49 :
    (19188047:ℝ)/100000 * H threshold < Moment.principal threshold :=
  Net.main_bound (N := threshold) le_rfl tower_facts.1

theorem rough_at_threshold49 :
    Early.total threshold ≤ 64001 * H threshold :=
  Early.total_upper (N := threshold) le_rfl tower_facts.1

#print axioms principal_at_threshold49
#print principal_at_threshold49
#print axioms rough_at_threshold49
#print rough_at_threshold49
theorem strict_at_threshold50 :
    (OffDiagonal.count threshold:ℝ) ≤ (93+3/10^100)*H threshold :=
  Counts.strict_pairs (N := threshold) le_rfl tower_facts.1

theorem price_at_threshold50 :
    2.385 * H threshold ≤ Selberg.price threshold (Level.cap threshold) :=
  Obstruction.price_floor (N := threshold) le_rfl tower_facts.1 (Level.pos le_rfl) le_rfl

#print axioms strict_at_threshold50
#print strict_at_threshold50
#print axioms price_at_threshold50
#print price_at_threshold50
end Article169
