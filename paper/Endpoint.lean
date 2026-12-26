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
end Article169
