import Kernel236

/-! Fixed-left holomorphic transfer. The two finite row families can be unrelated.
Only positive columns at infinity are compared; the second chart is *read*, not matched. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane ComplexConjugate Classical
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve

namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
variable {z k h n : ℕ} {σ : SL2R} {H K : HolData}

/-- Finite superposition in a single chart, without any linearity assumption on `psiQ`. -/
theorem hol_series_sum {ι : Type} [Fintype ι] {g : ι → ℍ → ℂ} {r : ι → ℤ → ℂ}
    (a : ι → ℂ) (hr : ∀ i, hsums k (r i) (slashH σ k (g i))) :
    hsums k (fun m ↦ ∑ i, a i * r i m) (slashH σ k (∑ i, a i • g i)) := by
  intro w
  have s := hasSum_sum (s := univ) (fun i _ ↦ (hr i w).mul_left (a i))
  simpa only [slashH, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc] using s

/-- At `1`, positive modes determine the functions on ℍ since `hsums` has no constant term.
At the second chart extract a mode of that same function in two ways. -/
theorem hol_read_series {f g : ℍ → ℂ} {u v r s : ℤ → ℂ}
    (fu : hsums k u (slashH 1 k f)) (gv : hsums k v (slashH 1 k g))
    (fr : hsums k r (slashH σ k f)) (gs : hsums k s (slashH σ k g))
    (ii : ∀ l : ℕ, 0 < l → u l = v l) (hn : 0 < n) : r n = s n := by
  have he : f = g := by
    funext w
    have e : slashH 1 k f w = slashH 1 k g w := by
      refine (fu w).unique ((gv w).congr_fun ?_)
      intro j
      rw [ii (j + 1) (Nat.succ_pos j)]
    simpa [slashH, ent] using e
  rw [he] at fr
  let w := hpt 0 1 one_pos
  have eq := (fr.mode_at w hn).symm.trans (gs.mode_at w hn)
  have hne : holoScale k n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  exact mul_right_cancel₀ hne (mul_right_cancel₀ (Complex.exp_ne_zero _) eq)

/-- Arbitrary fixed left coefficients. Each chart expansion is proved from actual cusp
rows by `Audit236.q_series`; neither an inner product nor an index bijection is used. -/
theorem psiQ_sum_read {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → ℍ → ℂ} {p : κ → ℍ → ℂ} (a : ι → ℂ) (b : κ → ℂ)
    (hz : 0 < z) (hσ : IsScalingMatrix z σ)
    (cg : ∀ i, IsHoloCuspForm z k (g i)) (cp : ∀ i, IsHoloCuspForm z k (p i))
    (ii : ∀ l : ℕ, 0 < l → (∑ i, a i * psiQ k (g i) 1 l) = ∑ i, b i * psiQ k (p i) 1 l)
    (hn : 0 < n) : (∑ i, a i * psiQ k (g i) σ n) = ∑ i, b i * psiQ k (p i) σ n :=
  hol_read_series (hol_series_sum a (fun i ↦ q_series (cg i) (charts hz).1))
    (hol_series_sum b (fun i ↦ q_series (cp i) (charts hz).1))
    (hol_series_sum a (fun i ↦ q_series (cg i) hσ))
    (hol_series_sum b (fun i ↦ q_series (cp i) hσ)) ii hn

/-- The raw mixed sum at weight `k`, conjugating only the fixed left column. -/
def holMix (H : HolData) (k h : ℕ) (σ : SL2R) (n : ℕ) : ℂ :=
  ∑ i : Fin (H.dim k), conj (psiQ k (H.form k i) 1 h) * psiQ k (H.form k i) σ n

/-- The transfer is local to one weight, even if one row type is empty. -/
theorem hol_read_weight (hz : 0 < z) (hn : 0 < n)
    (cH : ∀ i, IsHoloCuspForm z k (H.form k i)) (cK : ∀ i, IsHoloCuspForm z k (K.form k i))
    (ii : ∀ l : ℕ, 0 < l → holMix H k h 1 l = holMix K k h 1 l) :
    holMix H k h (sigmaCusp z 1) n = holMix K k h (sigmaCusp z 1) n :=
  psiQ_sum_read (fun i ↦ conj (psiQ k (H.form k i) 1 h))
    (fun i ↦ conj (psiQ k (K.form k i) 1 h)) hz (charts hz).2.1 cH cK ii hn

/-- All same-sign weights, in the argument shape of `hol_cap_of_psiQ`. -/
theorem hol_read (hz : 0 < z) (hn : 0 < n)
    (cH : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i))
    (cK : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (K.form k.val i))
    (ii : ∀ k : Weights false, ∀ l : ℕ, 0 < l → holMix H k.val h 1 l = holMix K k.val h 1 l) :
    ∀ k : Weights false,
      (∑ i : Fin (H.dim k.val), conj (psiQ k.val (H.form k.val i) 1 h) *
        psiQ k.val (H.form k.val i) (sigmaCusp z 1) n) =
      ∑ i : Fin (K.dim k.val), conj (psiQ k.val (K.form k.val i) 1 h) *
        psiQ k.val (K.form k.val i) (sigmaCusp z 1) n :=
  fun k ↦ hol_read_weight hz hn (cH k) (cK k) (ii k)

/-- The `crossH` version for independently chosen Maaß tables. -/
theorem crossH_of_II (U V : Maa) (hz : 0 < z) (hn : 0 < n)
    (cH : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i))
    (cK : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (K.form k.val i))
    (ii : ∀ k : Weights false, ∀ l : ℕ, 0 < l → holMix H k.val h 1 l = holMix K k.val h 1 l) :
    ∀ k : Weights false, crossH (table U H) z h n k.val = crossH (table V K) z h n k.val :=
  hol_read hz hn cH cK ii

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
