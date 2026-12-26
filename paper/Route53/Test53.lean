import Route53.Kernel53
import Route53.S07
import Route53.S08
import Route53.S10

/-! Both one-sided tests and the two-step lower test with explicit AP errors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Test53
open Finset Sift Core53 Mertens52 Kernel53 GoldbachBelowTwo GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps

variable {N : ℕ} {c : ℝ}

theorem tests (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (d : ℕ) (D : ℝ) :
    test false N d c D (realAP N) ≤ V04.restricted N c (fun _ => 1) d ∧
    V04.restricted N c (fun _ => 1) d ≤ test true N d c D (realAP N) := by
  obtain ⟨hz,hp,hpz⟩ := S10.facts hn he hc
  have hD : z N c ≤ Kernel53.level N c D := le_max_left _ _
  have h0 := zero_lt_one.trans_le (hz.le.trans hD)
  have h₁ := PreGen52.lower (I := pieces N d) hz h0 hp hpz
  have h₂ := PreGen52.upper (I := pieces N d) hz hD hp hpz
  rw [mainPreLowerGen,S08.pieces_mass,S08.pieces_rem] at h₁
  rw [mainPreUpperGen,S08.pieces_mass,S08.pieces_rem] at h₂
  rw [S07.pieces_count]
  exact ⟨h₁,h₂⟩

theorem opened_lower (hn : threshold ≤ N) (he : Even N)
    (d : ℕ) (s : Schedule) (hv : Valid N s) :
    opened N d s (realAP N) ≤ V04.restricted N ordinary (fun _ => 1) d := by
  rw [exact_decomposition N d s hv,opened]
  refine add_le_add (sub_le_sub (tests hn he hv.1 d s.base).1
    (sum_le_sum fun q hq => (tests hn he (hv.2.2 q hq).1 _ _).2))
    (sum_le_sum fun q hq => sum_le_sum fun l hl => ?_)
  have hp := lt_of_lt_of_le (hv.2.2 q hq).1 (V04.mem_band.mp hl).2.2.1
  exact (tests hn he hp _ _).1

theorem root (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    test false N 1 c D (realAP N) ≤ Book52.sift N c := by
  refine (tests hn he hc 1 D).1.trans_eq ?_
  rw [← V04.sift_mark]
  exact congrArg (sumAP N (small N c))
    (show V04.mark N 1 (fun _ => 1) = (fun _ => 1) by funext p; simp [V04.mark])

end Article169.Test53
