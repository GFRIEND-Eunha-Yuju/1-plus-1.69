import EKHolRead051
import SignedLimit64
import Mirror208
/-! Transport the *printed* long bar at I to W. Neither family is required
    to be real or orthogonal, and the two row types may differ. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Audit236 Review208
open Review200.PrintedRaw (fricke)
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 (charts)
namespace GoldbachBelowTwo.Hydra051.LongBar66
open FoldPairs.EKBlock
private theorem hol_scaling {q : ℕ} (hq : 0 < q) : IsScalingMatrix q (fricke q hq) := by
  let u : Review200.PrintedRaw.Lift := ⟨0, -1, 1, 0, by norm_num⟩
  have hw : (0 : ℤ) < q := by exact_mod_cast hq
  have hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ (q : ℤ) ∣ j := by simp [u]
  have he : u.mat * Projective59.diag q hw = fricke q hq := by
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;>
      simp [u, Review200.PrintedRaw.Lift.mat, Projective59.diag, fricke, ent, div_eq_mul_inv]
  rw [← he]
  exact (Projective59.scale_diag u q hw hd (Bridge38.conj_iff q u)).1

variable {q k h n : ℕ} {f : ℍ → ℂ} {r : ℤ → ℂ}

def mirror (f : ℍ → ℂ) (w : ℍ) : ℂ := conj (f (reflZ w))

theorem mirror_series (hf : hsums k r f) : hsums k (fun m => conj (r m)) (mirror f) := by
  intro w
  have hs := (hf (reflZ w)).star
  refine hs.congr_fun ?_
  intro j
  simp only [← starRingEnd_apply, map_mul, map_add, map_one, map_ofNat, map_natCast,
    map_pow, holoScale, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
    reflZ, UpperHalfPlane.coe_J_smul, map_neg, starRingEnd_self_apply]
  ring_nf

theorem mirror_one (f : ℍ → ℂ) : mirror (slashH 1 k f) = slashH 1 k (mirror f) := by
  funext z; simp [mirror,slashH,ent]

theorem mirror_W (hq : 0 < q) (hk : Even k) (f : ℍ → ℂ) :
    mirror (slashH (fricke q hq) k f) = slashH (fricke q hq) k (mirror f) := by
  have hw (z : ℍ) : reflZ (fricke q hq • z) = fricke q hq • reflZ z := by
    apply UpperHalfPlane.ext
    rw [reflZ,reflZ,UpperHalfPlane.coe_J_smul,UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply,UpperHalfPlane.coe_J_smul]
    simp [fricke,map_div₀,div_neg_eq_neg_div]
  funext z
  simp only [mirror, slashH, hw, map_mul, map_zpow₀, map_add, Complex.conj_ofReal]
  simp [reflZ,UpperHalfPlane.coe_J_smul,fricke,ent,zpow_neg,hk.neg_pow]

/-- I,I tensor identification at every positive frequency is sufficient. No equality
    of eigenvectors, no common dimension and no reality hypotheses on either side. -/
theorem transfer {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → ℍ → ℂ} {p : κ → ℍ → ℂ} (hq : 0 < q) (hk : Even k)
    (cg : ∀ i, IsHoloCuspForm q k (g i)) (cp : ∀ i, IsHoloCuspForm q k (p i))
    (ii : ∀ l : ℕ, 0 < l →
      conj (∑ i, psiQ k (g i) 1 h * psiQ k (g i) 1 l) =
        ∑ i, conj (psiQ k (p i) 1 h) * psiQ k (p i) 1 l)
    (hn : 0 < n) :
    conj (∑ i, psiQ k (g i) 1 h * psiQ k (g i) (fricke q hq) n) =
      ∑ i, conj (psiQ k (p i) 1 h) * psiQ k (p i) (fricke q hq) n := by
  let a := fun i => psiQ k (g i) 1 h
  let b := fun i => conj (psiQ k (p i) 1 h)
  have gi := mirror_series (hol_series_sum a (fun i => q_series (cg i) (charts hq).1))
  have gw := mirror_series (hol_series_sum a (fun i => q_series (cg i) (hol_scaling hq)))
  rw [mirror_one] at gi
  rw [mirror_W hq hk] at gw
  exact hol_read_series gi (hol_series_sum b (fun i => q_series (cp i) (charts hq).1))
    gw (hol_series_sum b (fun i => q_series (cp i) (hol_scaling hq))) ii hn

#print axioms transfer
end GoldbachBelowTwo.Hydra051.LongBar66
