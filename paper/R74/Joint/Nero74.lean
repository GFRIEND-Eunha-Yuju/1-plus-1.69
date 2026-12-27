import Sieve74
import Identity45

/-! The public core predicates and tower. The normalized lower bounds keep
their losses. No input about the number of representations is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Nero74
open Filter

theorem pin : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl

theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.618583939465747 * GoldbachBelowTwo.H N - Reduction74.cost N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    65.04547749699249001137 * GoldbachBelowTwo.H N - Sharp54.bill N <
      18 * (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) := by
  filter_upwards [Sieve74.eventual_floor] with N h he
  rw [← Nero.d,← Nero.h]
  exact h he

theorem explicit_of_needed (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (hb : Sieve74.Needed N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := Sieve74.point hn he hb
  exact ⟨hd, (Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

theorem eventual_of_cost (h : ∀ᶠ N : ℕ in atTop, Even N →
    Reduction74.cost N ≤ 0.618580500207747 * H N ∨
    Sharp54.bill N ≤ 65.04541559034849001137 * H N) :
    ∃ threshold : ℕ, ∀ N : ℕ, Even N → threshold ≤ N →
      GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Sieve74.eventual_count h)
  refine ⟨max k 2, fun N he hn ↦ (Nero.positive b170 N).mp ?_⟩
  exact positive_count ((le_max_right _ _).trans hn) (by norm_num : (0:ℝ) < 3439258/10^12)
    (hk N ((le_max_left _ _).trans hn) he)

end Article169.Nero74
