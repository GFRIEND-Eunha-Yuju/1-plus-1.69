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

namespace I10

open H13

/-- At a good prime both divisors survive the level filter. -/
theorem good_divisors {p q : ℕ} (hp : p.Prime) (hd : ¬ p ∣ q) :
    (p.divisors.filter fun a ↦ a.Coprime q) = {1, p} := by
  simp [hp.divisors]
  exact hp.coprime_iff_not_dvd.mpr hd

theorem diag_smul {p : ℕ} (hp : 0 < p) (z : ℍ) :
    (H13.upper p hp 0)⁻¹ • z = affineMap p 0 1 z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt p ≠ 0 by positivity)
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [affineMap, hp, H13.upper]
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  ring

theorem hecke_good {p q : ℕ} (hp : p.Prime) (hd : ¬ p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp 0 q p f z = (Real.sqrt p : ℂ)⁻¹ *
      ((∑ b ∈ Finset.range p, f (H13.upper p hp.pos b • z)) + f ((H13.upper p hp.pos 0)⁻¹ • z)) := by
  simp only [heckeOp, good_divisors hp hd, Finset.sum_insert
    (show 1 ∉ ({p} : Finset ℕ) by simp [Ne.symm hp.ne_one]), Finset.sum_singleton,
    Nat.div_one, Nat.div_self hp.pos, Finset.sum_range_one, upper_smul, diag_smul]
  simp [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (Nat.cast_nonneg p)]

theorem fricke_left {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    fricke q hq * H13.upper p hp b = starBranch q p hp b * fricke q hq := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, star_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fricke, H13.upper, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  simp [Real.sq_sqrt (Nat.cast_nonneg q)]
  ring

theorem star_zero {p : ℕ} (hp : 0 < p) (q : ℕ) :
    starBranch q p hp 0 = (H13.upper p hp 0)⁻¹ := by
  have h : H13.shear q 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H13.shear, intSL]
  rw [starBranch, h, mul_one]

theorem fricke_diag {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    fricke q hq * (H13.upper p hp 0)⁻¹ = H13.upper p hp 0 * fricke q hq := by
  have h := fricke_branch hq hp 0
  rw [star_zero] at h
  rw [← h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- On the nonzero residues the permutation is b ↦ -(qb)⁻¹. -/
def partner (p q b : ℕ) : ℕ := (-((q : ZMod p) * b)⁻¹).val

theorem partner_spec {p q b : ℕ} (hp : p.Prime) (hd : ¬ p ∣ q)
    (hb : b ∈ (Finset.range p).erase 0) :
    partner p q b ∈ (Finset.range p).erase 0 ∧ partner p q (partner p q b) = b ∧
      (p : ℤ) ∣ (1 + (q : ℤ) * b * partner p q b) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb0, hb'⟩ := Finset.mem_erase.mp hb
  have hb1 := Finset.mem_range.mp hb'
  have hq : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp hd
  have hb2 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).mp
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb1)
  have hc : (partner p q b : ZMod p) = -((q : ZMod p) * b)⁻¹ :=
    ZMod.natCast_zmod_val _
  refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt _)⟩, ?_, ?_⟩
  · intro h
    rw [h, Nat.cast_zero] at hc
    exact (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hq hb2))) hc.symm
  · unfold partner at *
    rw [hc, show -((q : ZMod p) * -((q : ZMod p) * b)⁻¹)⁻¹ = b by field_simp,
      ZMod.val_natCast_of_lt hb1]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc, mul_neg, mul_inv_cancel₀ (mul_ne_zero hq hb2), add_neg_cancel]

/-- An integral level matrix identifies the conjugate with its paired upper branch. -/
theorem star_coset {p q b c : ℕ} (hp : 0 < p)
    (h : (p : ℤ) ∣ (1 + (q : ℤ) * b * c)) :
    ∃ γ : SL2R, InGamma0 q γ ∧ starBranch q p hp b = γ * H13.upper p hp c := by
  obtain ⟨m, hm⟩ := h
  have hdet : (p : ℤ) * m - (- (c : ℤ)) * (-(q : ℤ) * b) = 1 := by
    linear_combination -hm
  let γ := intSL _ _ _ _ hdet
  refine ⟨γ, ?_, ?_⟩
  · refine ⟨!![(p : ℤ), -(c : ℤ); -(q : ℤ) * b, m], ?_, by simp⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, intSL, ent]
  · have hm' : 1 + (q : ℝ) * b * c = (p : ℝ) * m := by exact_mod_cast hm
    apply Subtype.ext
    rw [star_val, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, intSL, H13.upper, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
    all_goals first | ring1 | linear_combination (Real.sqrt p)⁻¹ * hm'

/-- Reindex the nonzero residues using the involution on the punctured range. -/
theorem star_sum_nonzero {p q : ℕ} (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) (z : ℍ) :
    ∑ b ∈ (Finset.range p).erase 0, f (starBranch q p hp.pos b • z) =
      ∑ b ∈ (Finset.range p).erase 0, f (H13.upper p hp.pos b • z) := by
  have hm := fun b hb ↦ (partner_spec (b := b) hp hd hb).1
  have hi := fun b hb ↦ (partner_spec (b := b) hp hd hb).2.1
  refine Finset.sum_nbij' (partner p q) (partner p q) hm hm hi hi ?_
  intro b hb
  obtain ⟨γ, hγ, he⟩ := star_coset hp.pos (partner_spec hp hd hb).2.2
  rw [he, mul_smul, R6.C15.invariant_real hf hγ]

/-- The diagonal and the zero branch exchange places. -/
theorem star_sum {p q : ℕ} (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) (z : ℍ) :
    (∑ b ∈ Finset.range p, f (starBranch q p hp.pos b • z)) + f (H13.upper p hp.pos 0 • z) =
      (∑ b ∈ Finset.range p, f (H13.upper p hp.pos b • z)) + f ((H13.upper p hp.pos 0)⁻¹ • z) := by
  have hz : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ (fun b ↦ f (starBranch q p hp.pos b • z)) hz,
    ← Finset.add_sum_erase _ (fun b ↦ f (H13.upper p hp.pos b • z)) hz,
    star_zero, star_sum_nonzero hp hd hf]
  ac_rfl

/-- At a prime away from the level, the weight-zero Hecke operator commutes with Fricke. -/
theorem hecke_fricke_good_apply {p q : ℕ} (hq : 0 < q) (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) (z : ℍ) :
    heckeOp 0 q p (fun w ↦ f (fricke q hq • w)) z =
      heckeOp 0 q p f (fricke q hq • z) := by
  have hu (b : ℕ) : fricke q hq • (H13.upper p hp.pos b • z) =
      starBranch q p hp.pos b • (fricke q hq • z) := by
    rw [← mul_smul, fricke_left, mul_smul]
  have he : fricke q hq • ((H13.upper p hp.pos 0)⁻¹ • z) =
      H13.upper p hp.pos 0 • (fricke q hq • z) := by
    rw [← mul_smul, fricke_diag, mul_smul]
  simp only [hecke_good hp hd, hu, he, star_sum hp hd hf]

/-- Function equality for the determinant-one Fricke action. -/
theorem hecke_fricke_good {p q : ℕ} (hq : 0 < q) (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) :
    heckeOp 0 q p (f ∘ fun z : ℍ ↦ fricke q hq • z) =
      (heckeOp 0 q p f) ∘ fun z : ℍ ↦ fricke q hq • z := by
  funext z
  exact hecke_fricke_good_apply hq hp hd hf z

#print axioms partner_spec
#print axioms star_coset
#print axioms hecke_fricke_good_apply
#print axioms hecke_fricke_good
end I10
end R12
end GoldbachBelowTwo.Hydra051.Independent
