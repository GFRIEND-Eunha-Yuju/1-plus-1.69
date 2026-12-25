import MaaAux57

/-! The uncapped spectral gap from actual weight-zero cusp forms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Scalar216 (CuspValues P26)
open Z216.Fold.Print.T17 (firstValue firstValue_least)

namespace GoldbachBelowTwo.Hydra051.KSReal58

/-- Only positive real eigenvalues below the continuous threshold need a bound.
No choice of sign for the parameter, eigenbasis or Hecke hypothesis is involved. -/
def RealGap : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ (κ : ℂ) (f : ℍ → ℂ), IsMaassCuspForm q κ f → f ≠ 0 →
    ∀ a : ℝ, 0 < a → a < 1/4 → (a : ℂ) = 1/4 + κ^2 → 975/4096 ≤ a

/-- `sInf ∅ = 0` would violate the gap. One positive level-one value is both
necessary and sufficient for nonemptiness at every level, by level lifting.
The supremum and its boundedness are handled by `Review207.Paper.p26_nn`. -/
theorem p26_iff_real : P26 firstValue ↔ (CuspValues 1).Nonempty ∧ RealGap := by
  have gap : P26 firstValue ↔ ∀ q : ℕ, 1 ≤ q → 975/4096 ≤ firstValue q := by
    apply Review207.Paper.p26_nn
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun _ ha => ha.1.le)
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · by_contra he
      have h := gap.mp hs 1 le_rfl
      rw [firstValue, Set.not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at h
      norm_num at h
    · intro q hq κ f hf hn a ha _ he
      exact Axis53.ks_atoms53 hs q hq a ⟨ha, κ, f, hf, hn, he⟩
  · rintro ⟨⟨x, hx, κ, f, hf, hn, he⟩, ks⟩
    apply gap.mpr
    intro q hq
    have ne : (CuspValues q).Nonempty :=
      ⟨x, hx, κ, f, Review207.cusp_of_level (M := 1) le_rfl (one_dvd q) hf, hn, he⟩
    refine le_csInf ne ?_
    rintro a ⟨ha, t, u, hu, hnu, ht⟩
    rcases lt_or_ge a (1/4) with lt | ge
    · exact ks q hq t u hu hnu a ha lt ht
    · exact le_trans (by norm_num) ge

/-- The existing fixed input supplies the only existence witness needed above. -/
theorem of_real (fixed : MaaAux57.Fixed) (ks : RealGap) : P26 firstValue := by
  obtain ⟨_, _, hb⟩ := MaaAux57.frames fixed 1 le_rfl
  exact p26_iff_real.mpr ⟨⟨firstValue 1, (firstValue_least hb).1⟩, ks⟩

/-- Direct application to the pointwise bound on every nonzero actual form.
`lapValue κ` is the real part of the eigenvalue `1/4 + κ^2`. -/
theorem of_forms (fixed : MaaAux57.Fixed)
    (ks : ∀ q : ℕ, 1 ≤ q → ∀ (κ : ℂ) (f : ℍ → ℂ), IsMaassCuspForm q κ f →
      f ≠ 0 → 975/4096 ≤ Review207.lapValue κ) : P26 firstValue := by
  apply of_real fixed
  intro q hq κ f hf hn a _ _ he
  have h := ks q hq κ f hf hn
  rw [Review207.lapValue, ← he, Complex.ofReal_re] at h
  exact h

#print axioms p26_iff_real
#print axioms of_real
#print axioms of_forms

end GoldbachBelowTwo.Hydra051.KSReal58
