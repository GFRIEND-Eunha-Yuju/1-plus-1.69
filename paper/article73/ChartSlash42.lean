import EndForum41

/-! The holomorphic field of `Joint41.Chart` from a pointwise change of chart.
The shift acts on the argument of the form, not on a postulated coefficient list. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal.Book (Weights holoScale)
open Z216.Fold.Print.T17 (charts)
open Audit236
namespace GoldbachBelowTwo.Hydra051.ChartSlash42
open Forum40 (untwist)

variable {q k n : ℕ} {σ : SL2R} {f g : ℍ → ℂ} {t : ℝ}

/-- Evaluate the original `HasSum` at the translated point and split its exponential.
The sign is positive, and the summation starts at the positive mode `j + 1`. -/
theorem hsums_shift {r : ℤ → ℂ} (h : hsums k r f) (t : ℝ) :
    hsums k (fun m => eAdd ((m : ℝ) * t) * r m)
      (fun w => f (Review205.shift t • w)) := by
  intro w
  refine (h (Review205.shift t • w)).congr_fun ?_
  intro j
  have phase : eAdd ((((j+1 : ℕ) : ℤ) : ℝ) * t) =
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ)+1) * (t : ℂ)) := by
    rw [eAdd, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Nat.cast_add, Nat.cast_one, mul_assoc _ ((j : ℂ)+1) (t : ℂ)]
  dsimp only
  rw [Review205.shift_action, mul_add _ (w : ℂ) (t : ℂ), Complex.exp_add, phase]
  ring

/-- A width-one cusp form whose slash is a translate of `f` has the corresponding
phase on its actual power series. No nonvanishing of either coefficient is needed. -/
theorem coeff_slash_shift (hq : 0 < q) (hσ : IsScalingMatrix q σ)
    (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g)
    (hmove : ∀ w : ℍ, slashH σ k g w = f (Review205.shift t • w)) (hn : 0 < n) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k g)) =
      eAdd ((n : ℝ) * t) * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k f)) := by
  have hs := q_series hf (charts hq).1
  have hid : slashH 1 k f = f := by
    funext w
    simp [slashH, ent]
  rw [hid] at hs
  have ht := hsums_shift hs t
  rw [← funext hmove] at ht
  have he := q_unique hg hσ ht hn
  have hnz : holoScale k n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  simp only [Int.cast_natCast, psiQ, Int.toNat_natCast] at he
  simpa only [mul_assoc, div_mul_cancel₀ _ hnz] using
    congrArg (fun x : ℂ => x * holoScale k n) he.symm

/-- The right matrix is not the identity even at level one. The factor in
`Forum40.untwist` cancels the phase of the translated positive mode. -/
theorem untwist_coeff (hq : 0 < q) (hf : IsHoloCuspForm q k f) (hg : IsHoloCuspForm q k g)
    (hmove : ∀ w : ℍ, slashH (sigmaCusp q 1) k g w = f (Review205.shift (1/(q:ℝ)) • w))
    (hn : 0 < n) :
    untwist q (sigmaCusp q 1) n * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (slashH (sigmaCusp q 1) k g)) =
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k f)) := by
  have hne : sigmaCusp q 1 ≠ 1 := by
    intro he
    have hp : 0 < ent (sigmaCusp q 1) 1 0 := by
      simp [ent, sigmaCusp, hq]
    rw [he] at hp
    simp [ent] at hp
  rw [coeff_slash_shift hq (charts hq).2.1 hf hg hmove hn, untwist, ite_eq_right hne,
    ← mul_div_assoc, mul_one, ← mul_assoc, ← Kl.eAdd_add, neg_add_cancel]
  simp [eAdd]

/-- Literally the holomorphic conjunct of `Joint41.Chart`, with its dependent row cast.
Both cusp proofs are read from the two actual Petersson frames. -/
theorem chart_hol {K L : HolData} (hq : 0 < q)
    (pk : Petersson (areaAt q) q K) (pl : Petersson (areaAt q) q L) (hd : K.dim = L.dim)
    (hmove : ∀ (k : Weights false) (j : Fin (K.dim k.val)) (w : ℍ),
      slashH (sigmaCusp q 1) k.val (L.form k.val (Fin.cast (congrFun hd k.val) j)) w =
        K.form k.val j (Review205.shift (1/(q:ℝ)) • w)) :
    ∀ (k : Weights false) (j : Fin (K.dim k.val)) (n : ℕ), 0 < n →
      untwist q (sigmaCusp q 1) n * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
        (slashH (sigmaCusp q 1) k.val (L.form k.val (Fin.cast (congrFun hd k.val) j)))) =
      PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (K.form k.val j))) := by
  intro k j n hn
  exact untwist_coeff hq ((pk k).cusp j) ((pl k).cusp (Fin.cast (congrFun hd k.val) j))
    (hmove k j) hn

#print axioms hsums_shift
#print axioms coeff_slash_shift
#print axioms untwist_coeff
#print axioms chart_hol
end GoldbachBelowTwo.Hydra051.ChartSlash42
