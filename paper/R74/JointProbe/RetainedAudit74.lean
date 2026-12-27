import Retained74

set_option autoImplicit false
set_option pp.fullNames true
open Article169

namespace Article169.Retained74

theorem test_iff {N : ℕ} (hn : threshold ≤ N) (he : Even N) (x : ℝ) :
    x ≤ best N ↔ x ≤ direct N ∨ x ≤ row N := by
  rw [two_routes hn he,le_max_iff]

theorem printed_of_two
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      (3439258 : ℝ) / 10^12 * H N ≤ direct N ∨ (3439258 : ℝ) / 10^12 * H N ≤ row N) :
    Statement312 :=
  printed fun N he hn => (test_iff hn he _).mpr (h N he hn)

end Article169.Retained74

#print Retained74.panelCredit
#print Retained74.tripleCredit
#print Retained74.direct
#print Retained74.row
#print Retained74.best
#check @Retained74.panel_nonneg
#print axioms Retained74.panel_nonneg
#check @Retained74.price
#print axioms Retained74.price
#check @Retained74.triple_nonneg
#print axioms Retained74.triple_nonneg
#check @Retained74.lower
#print axioms Retained74.lower
#check @Retained74.joint
#print axioms Retained74.joint
#check @Retained74.best_lower
#print axioms Retained74.best_lower
#check @Retained74.two_routes
#print axioms Retained74.two_routes
#check @Retained74.of_remaining
#print axioms Retained74.of_remaining
#check @Retained74.printed
#print axioms Retained74.printed
#check @Retained74.test_iff
#print axioms Retained74.test_iff
#check @Retained74.printed_of_two
#print axioms Retained74.printed_of_two
