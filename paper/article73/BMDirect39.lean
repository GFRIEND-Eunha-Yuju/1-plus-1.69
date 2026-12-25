import EndJournal38
/-! Direct consequences of the single-frequency BM hypotheses. No common
choice of cusp numbering or coefficient array across frequencies is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open MeasureTheory GoldbachBelowTwo.V7Port.Spectral Review208
open GoldbachBelowTwo.Audit209.Budget (infinity_of_bm bm_whittaker whittaker)
open Scalar208 (positiveBM root)

namespace GoldbachBelowTwo.Hydra051.Bridge39

variable (h : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    ∀ n : ℕ, 0 < n → Review200.PrintedRaw.BMAt C e q n)
include h

/-- Use the requested exponent itself, with the original uniform price. -/
theorem diag_of_bm : GoldbachBelowTwo.Audit209.Budget.SmallDiagonals := by
  intro a ha
  obtain ⟨C, hC, hb⟩ := h a ha
  exact ⟨a, C, ha, le_rfl, hC.le, fun q n hq hn =>
    infinity_of_bm hq hn (hb q hq n hn)⟩

/-- Transport the BM column directly to the identity numbering of the seeds.
The same positive constant works for all levels, numberings and positive n. -/
theorem pos_diag_of_bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ [Fintype (Review205.Seeds q)], ∀ n : ℕ, 0 < n →
      positiveBM C e q (root q) n (fun i t => whittaker n
        (fun S : Review205.Seeds q => observe critical S 1 (n : ℤ)) i t) := by
  intro e he
  obtain ⟨C, hC, hb⟩ := h e he
  refine ⟨C, hC, ?_⟩
  intro q hq inst n hn
  exact bm_whittaker (Equiv.refl (Review205.Seeds q)) hq hn (hb q hq n hn)

/-- The same inequality in the canonical Whittaker coordinates, with the
almost-everywhere quantifier inside the choice of level and frequency. -/
theorem canonical_bound_of_bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ [Fintype (Review205.Seeds q)], ∀ n : ℕ, 0 < n →
      ∀ᵐ t : ℝ, (∑ S : Review205.Seeds q, (n : ℝ) / Real.cosh (Real.pi * t) *
        ‖Bridge38.canonical S (n : ℤ) t‖ ^ 2) ≤
        C * ((q : ℝ) * (n : ℝ)^2 * (1 + |t|))^e * Nat.gcd n (root q) / root q := by
  intro e he
  obtain ⟨C, hC, hp⟩ := pos_diag_of_bm h e he
  refine ⟨C, hC, ?_⟩
  intro q hq inst n hn
  simpa only [Bridge38.canonical, Int.natAbs_natCast, positiveBM] using hp q hq n hn

#print axioms diag_of_bm
#print axioms pos_diag_of_bm
#print axioms canonical_bound_of_bm
end GoldbachBelowTwo.Hydra051.Bridge39
