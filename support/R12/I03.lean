import Forum11
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I03

variable {p q : ℕ}

/-- The right action permutes the upper representatives modulo the level group. -/
theorem residue_perm (hp : 0 < p) (a b c d : ℤ)
    (hc : (p : ℤ) ∣ c) (hdet : a*d - b*c = 1) :
    ∃ σ : Equiv.Perm (Fin p), ∀ j : Fin p, ∃ n : ℤ,
      b + j.val * d = (a + j.val * c) * (σ j).val + p * n := by
  obtain ⟨r, hr⟩ := hc
  have liftJ (j : Fin p) : ∃ k : Fin p, ∃ n : ℤ,
      b + j.val * d = (a + j.val * c) * k.val + p * n := by
    have he : d * (a + j.val * c) - (-r) * (p * (-(b + j.val * d))) = 1 := by
      rw [hr] at hdet ⊢
      linear_combination hdet
    obtain ⟨k, hk, m, hm⟩ := H13.residue hp (dvd_refl p) _ _ _ _ he
    refine ⟨⟨k, hk⟩, -m, ?_⟩
    dsimp only
    linear_combination -hm
  choose σ n hn using liftJ
  have hi : Function.Injective σ := by
    intro i j hij
    have hi' := hn i
    rw [hij] at hi'
    have he : ((i.val : ℤ) - j.val) * (d - c * (σ j).val) = p * (n i - n j) := by
      linear_combination hi' - hn j
    have hd : (a + j.val * c) * (d - c * (σ j).val) - p * c * n j = 1 := by
      linear_combination hdet + c * hn j
    let m := (a + j.val * c) * (n i - n j) - c * n j * (i.val - j.val : ℤ)
    have hm : (i.val : ℤ) - j.val = p * m := by
      unfold m
      linear_combination (a + j.val * c) * he - ((i.val : ℤ) - j.val) * hd
    apply Fin.ext
    rcases lt_trichotomy m 0 with h | h | h
    · have hl := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega)
        (show 0 ≤ (p : ℤ) by positivity)
      omega
    · rw [h, mul_zero] at hm
      omega
    · have hl := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
        (show 0 ≤ (p : ℤ) by positivity)
      omega
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi), fun j => ⟨n j, hn j⟩⟩

/-- Raising the lower-left entry from c to p*c preserves the level. -/
theorem upper_perm (hp : 0 < p) (hd : p ∣ q) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 q) :
    ∃ σ : Equiv.Perm (Fin p), ∀ j : Fin p, ∃ δ ∈ CongruenceSubgroup.Gamma0 q,
      H13.upper p hp j.val * (γ : SL2R) = (δ : SL2R) * H13.upper p hp (σ j).val := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  have hc : (p : ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hd : (p : ℤ) ∣ q) hγ
  obtain ⟨σ, hσ⟩ := residue_perm hp _ _ _ _ hc hdet
  refine ⟨σ, fun j => ?_⟩
  obtain ⟨n, hn⟩ := hσ j
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 0 0 + j.val * γ 1 0, n; p * γ 1 0, γ 1 1 - γ 1 0 * (σ j).val]
  have hM : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
    linear_combination hdet + γ 1 0 * hn
  let δ : SL(2, ℤ) := ⟨M, hM⟩
  refine ⟨δ, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right hγ (p : ℤ)
  · have hn' : (γ 0 1 : ℝ) + j.val * (γ 1 1 : ℝ) =
        ((γ 0 0 : ℝ) + j.val * (γ 1 0 : ℝ)) * (σ j).val + p * (n : ℝ) := by
      exact_mod_cast hn
    have eδ : (δ : SL2R).val = M.map (Int.castRingHom ℝ) := rfl
    have hs : Real.sqrt p ≠ 0 := by positivity
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, eδ]
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, H13.upper, M] <;>
      field_simp <;> rw [Real.sq_sqrt (by positivity)] <;>
      first | ring1 | linear_combination hn'

theorem upper_branch (hp : 0 < p) (j : ℕ) (z : ℍ) :
    H13.upper p hp j • z = H05.branch p hp j z := by
  rw [H13.upper_smul]
  apply UpperHalfPlane.ext
  rw [H05.branch_coe]
  simp [affineMap, hp]

/-- The bad-level upper sum is invariant, without primality or a positive level. -/
theorem U_invar (hp : 0 < p) (hd : p ∣ q) {f : ℍ → ℂ} (hf : R6.Invar q f) :
    R6.Invar q (H05.U p hp f) := by
  intro γ hγ z
  obtain ⟨σ, hσ⟩ := upper_perm hp hd hγ
  unfold H05.U
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun j => f (H05.branch p hp j.val z)))
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨δ, hδ, he⟩ := hσ j
  change f (H05.branch p hp j.val (γ • z)) = f (H05.branch p hp (σ j).val z)
  rw [← upper_branch, ← StripMatrix57.cast_smul γ, ← mul_smul, he, mul_smul,
    StripMatrix57.cast_smul, hf δ hδ, upper_branch]

/-- At p dividing q the diagonal summand vanishes. -/
theorem branch_invar_bad (hp : 0 < p) (hd : p ∣ q) {f : ℍ → ℂ} (hf : R6.Invar q f) :
    R6.Invar q (R11.Pull.branch q p hp f) := by
  have he : R11.Pull.branch q p hp f = H05.U p hp f := by
    funext z
    simp [R11.Pull.branch, hd]
  rw [he]
  exact U_invar hp hd hf

/-- Identify the invariant branch with the spectral operator at a bad prime. -/
theorem branch_eq_hecke_bad (hp : p.Prime) (hd : p ∣ q) (f : ℍ → ℂ) :
    R11.Pull.branch q p hp.pos f = heckeOp 0 q p f := by
  funext z
  rw [H13.hecke_bad hp hd]
  simp only [R11.Pull.branch, hd, ite_true, add_zero, H05.U, upper_branch]

theorem hecke_invar_bad (hp : p.Prime) (hd : p ∣ q) {f : ℍ → ℂ} (hf : R6.Invar q f) :
    R6.Invar q (heckeOp 0 q p f) := by
  rw [← branch_eq_hecke_bad hp hd]
  exact branch_invar_bad hp.pos hd hf

#print axioms residue_perm
#print axioms upper_perm
#print axioms upper_branch
#print axioms U_invar
#print axioms branch_invar_bad
#print axioms branch_eq_hecke_bad
#print axioms hecke_invar_bad
end I03
end R12
end GoldbachBelowTwo.Hydra051.Independent
