import Forum11
import H13
import H18
import I10
import I21
import ForumPrime40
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

namespace I25

open Matrix.SpecialLinearGroup I21
open scoped ModularForm
variable {p q : ℕ} {k : ℤ} {f : ℍ → ℂ}

theorem upper_slash (hp : 0 < p) (b : ℕ) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] toGL (H13.upper p hp b)) z =
      f (affineMap 1 b p z) * (Real.sqrt p : ℂ) ^ (-k) := by
  have act : toGL (H13.upper p hp b) • z = affineMap 1 b p z := H13.upper_smul hp b z
  have den : UpperHalfPlane.denom (toGL (H13.upper p hp b)) z = (Real.sqrt p : ℂ) := by
    have hs : Real.sqrt p ≠ 0 := by positivity
    have hv : (p : ℝ) / Real.sqrt p = Real.sqrt p := by
      rw [div_eq_iff hs, ← pow_two, Real.sq_sqrt (by positivity)]
    change ((0 : ℝ) : ℂ) * (z : ℂ) + (((p : ℝ) / Real.sqrt p : ℝ) : ℂ) = _
    simp [hv]
  rw [ModularForm.slash_apply, act, den]
  simp [UpperHalfPlane.σ]

theorem diag_slash (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] toGL ((H13.upper p hp 0)⁻¹)) z =
      f (affineMap p 0 1 z) * (Real.sqrt p : ℂ) ^ k := by
  have act : toGL ((H13.upper p hp 0)⁻¹) • z = affineMap p 0 1 z := I10.diag_smul hp z
  have den : UpperHalfPlane.denom (toGL ((H13.upper p hp 0)⁻¹)) z =
      (Real.sqrt p : ℂ)⁻¹ := by
    change ((((H13.upper p hp 0)⁻¹).val 1 0 : ℝ) : ℂ) * (z : ℂ) +
      ((((H13.upper p hp 0)⁻¹).val 1 1 : ℝ) : ℂ) = _
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [H13.upper]
  rw [ModularForm.slash_apply, act, den, inv_zpow, zpow_neg, inv_inv]
  simp [UpperHalfPlane.σ]

/-- In determinant-one coordinates the common factor is independent of the weight. -/
theorem hecke_good_raw (hp : p.Prime) (hd : ¬ p ∣ q) (k : ℤ) (f : ℍ → ℂ) :
    heckeOp k q p f = (((p : ℝ) ^ (-(1 : ℝ)/2) : ℝ) : ℂ) •
      ((f ∣[k] toGL ((H13.upper p hp.pos 0)⁻¹)) +
        ∑ b ∈ Finset.range p, (f ∣[k] toGL (H13.upper p hp.pos b))) := by
  rw [Forum40.normalized hp (hp.coprime_iff_not_dvd.mpr hd)]
  congr 1
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have scale (n : ℤ) : ((p : ℝ) ^ ((n : ℝ) / 2) : ℝ) = (Real.sqrt p) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul h.le]
    congr 1
    ring
  funext z
  rw [Forum40.doubleCoset, Pi.add_apply, Finset.sum_apply, diag_slash, scale k,
    ← Int.cast_neg, scale (-k), Complex.ofReal_zpow, Complex.ofReal_zpow, Finset.mul_sum]
  simp only [upper_slash, mul_comm]

/-- The left level factor in the paired nonzero branch acts trivially on f. -/
theorem star_sum_nonzero (hp : p.Prime) (hd : ¬ p ∣ q) (hf : IsHoloCuspForm q k f) :
    (∑ b ∈ (Finset.range p).erase 0, (f ∣[k] toGL (H13.starBranch q p hp.pos b))) =
      ∑ b ∈ (Finset.range p).erase 0, (f ∣[k] toGL (H13.upper p hp.pos b)) := by
  have hm := fun b hb ↦ (I10.partner_spec (b := b) hp hd hb).1
  have hi := fun b hb ↦ (I10.partner_spec (b := b) hp hd hb).2.1
  refine Finset.sum_nbij' (I10.partner p q) (I10.partner p q) hm hm hi hi ?_
  intro b hb
  obtain ⟨γ, hγ, he⟩ := I10.star_coset hp.pos (I10.partner_spec hp hd hb).2.2
  have inv : (f ∣[k] toGL γ) = f := by
    obtain ⟨F, rfl⟩ := hf
    exact F.slash_action_eq' _ (gamma_mem hγ)
  rw [he, map_mul, SlashAction.slash_mul, inv]

/-- Fricke exchanges the diagonal and zero branches and pairs the rest by I10.partner. -/
theorem star_sum (hp : p.Prime) (hd : ¬ p ∣ q) (hf : IsHoloCuspForm q k f) :
    (f ∣[k] toGL (H13.upper p hp.pos 0)) +
      (∑ b ∈ Finset.range p, (f ∣[k] toGL (H13.starBranch q p hp.pos b))) =
    (f ∣[k] toGL ((H13.upper p hp.pos 0)⁻¹)) +
      (∑ b ∈ Finset.range p, (f ∣[k] toGL (H13.upper p hp.pos b))) := by
  have hz : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ (fun b ↦ f ∣[k] toGL (H13.starBranch q p hp.pos b)) hz,
    ← Finset.add_sum_erase _ (fun b ↦ f ∣[k] toGL (H13.upper p hp.pos b)) hz,
    I10.star_zero, star_sum_nonzero hp hd hf, add_left_comm]

/-- The holomorphic weight-k Hecke operator commutes with Fricke away from the level. -/
theorem hecke_fricke_good [NeZero q] (hp : p.Prime) (hd : ¬ p ∣ q)
    (hf : IsHoloCuspForm q k f) :
    heckeOp k q p (f ∣[k] I21.W q) = ((heckeOp k q p f) ∣[k] I21.W q) := by
  have up (b : ℕ) :
      ((f ∣[k] I21.W q) ∣[k] toGL (H13.upper p hp.pos b)) =
      ((f ∣[k] toGL (H13.starBranch q p hp.pos b)) ∣[k] I21.W q) := by
    unfold I21.W
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← map_mul,
      I10.fricke_left, map_mul]
  have diag :
      ((f ∣[k] I21.W q) ∣[k] toGL ((H13.upper p hp.pos 0)⁻¹)) =
      ((f ∣[k] toGL (H13.upper p hp.pos 0)) ∣[k] I21.W q) := by
    unfold I21.W
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← map_mul,
      I10.fricke_diag, map_mul]
  rw [hecke_good_raw hp hd, hecke_good_raw hp hd, ModularForm.smul_slash,
    UpperHalfPlane.σ_ofReal, diag]
  simp only [up, ← SlashAction.sum_slash, ← SlashAction.add_slash, star_sum hp hd hf]

#print axioms hecke_good_raw
#print axioms star_sum_nonzero
#print axioms star_sum
#print axioms hecke_fricke_good
end I25
end R12
end GoldbachBelowTwo.Hydra051.Independent
