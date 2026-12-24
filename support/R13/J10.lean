import Review12
import I14
import H13
import H18
import J01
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J10

variable {q : ℕ} {σ g : SL2R}

/-- Integral translation in the coordinates of a scaling matrix. -/
def N (n : ℤ) : SL2R := ⟨!![1, (n : ℝ); 0, 1], by simp [Matrix.det_fin_two]⟩

theorem N_upper (n : ℤ) : ent (N n) 1 0 = 0 := rfl

theorem N_pos (n : ℤ) : 0 < ent (N n) 0 0 := zero_lt_one

theorem N_shift (n : ℤ) : J01.shift (N n) = (n : ℝ) := by
  change (n : ℝ) / 1 = _
  exact div_one _

theorem N_dil (n : ℤ) : J01.dil (N n) = 1 := by
  rw [J01.dil_eq_div (N_upper n)]
  exact div_one (1 : ℝ)

theorem conj_N_mem (hσ : IsScalingMatrix q σ) (n : ℤ) :
    InGamma0 q (σ * N n * σ⁻¹) :=
  ((hσ (N n)).mpr ⟨n, N_upper n, rfl, Or.inl ⟨rfl, rfl⟩⟩).2

theorem neg_one_mem (q : ℕ) : InGamma0 q (-1) := by
  refine ⟨-1, fun i j ↦ ?_, by simp⟩
  fin_cases i <;> fin_cases j <;> simp [ent]

/-- The signed stabilizer at a scaling matrix. For negative diagonal the shift
is the negative of the integral upper-right entry. -/
theorem eq_N_or_neg_N (hσ : IsScalingMatrix q σ) (hu : ent g 1 0 = 0)
    (hm : InGamma0 q (σ * g * σ⁻¹)) : ∃ n : ℤ, g = N n ∨ g = -N n := by
  obtain ⟨b, _, hb, ⟨ha, hd⟩ | ⟨ha, hd⟩⟩ := (hσ g).mp ⟨hu, hm⟩
  · refine ⟨b, Or.inl ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hu
    · exact hd
  · refine ⟨-b, Or.inr ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · change ent g 0 1 = -((-b : ℤ) : ℝ)
      rw [Int.cast_neg, neg_neg, hb]
    · change ent g 1 0 = -(0 : ℝ)
      rw [neg_zero, hu]
    · exact hd

theorem eq_N_of_pos (hσ : IsScalingMatrix q σ) (hu : ent g 1 0 = 0)
    (hp : 0 < ent g 0 0) (hm : InGamma0 q (σ * g * σ⁻¹)) : ∃ n : ℤ, g = N n := by
  obtain ⟨n, h | h⟩ := eq_N_or_neg_N hσ hu hm
  · exact ⟨n, h⟩
  · rw [h] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (N_pos n).le) hp).elim

/-- Positive representative with any prescribed integral shift. -/
theorem exists_normalized_shift (hσ : IsScalingMatrix q σ) (n : ℤ) :
    ∃ u : SL2R, ent u 1 0 = 0 ∧ J01.shift u = (n : ℝ) ∧ J01.dil u = 1 ∧
      0 < ent u 0 0 ∧ InGamma0 q (σ * u * σ⁻¹) :=
  ⟨N n, N_upper n, N_shift n, N_dil n, N_pos n, conj_N_mem hσ n⟩

theorem neg_mem (hm : InGamma0 q g) : InGamma0 q (-g) := by
  simpa only [neg_mul, one_mul] using inGamma0_mul (neg_one_mem q) hm

theorem neg_upper (hu : ent g 1 0 = 0) : ent (-g) 1 0 = 0 := by
  change -ent g 1 0 = 0
  rw [hu, neg_zero]

theorem shift_neg (g : SL2R) : J01.shift (-g) = J01.shift g :=
  neg_div_neg_eq (ent g 0 1) (ent g 1 1)

theorem dil_neg (hu : ent g 1 0 = 0) : J01.dil (-g) = J01.dil g := by
  rw [J01.dil_eq_div (neg_upper hu), J01.dil_eq_div hu]
  exact neg_div_neg_eq (ent g 0 0) (ent g 1 1)

theorem signed_shift {n : ℤ} (h : g = N n ∨ g = -N n) :
    J01.shift g = (n : ℝ) ∧ J01.dil g = 1 := by
  rcases h with rfl | rfl
  · exact ⟨N_shift n, N_dil n⟩
  · rw [shift_neg, dil_neg (N_upper n)]
    exact ⟨N_shift n, N_dil n⟩

/-- Both signs determine the same unique integer. -/
theorem existsUnique_signed_shift (hσ : IsScalingMatrix q σ) (hu : ent g 1 0 = 0)
    (hm : InGamma0 q (σ * g * σ⁻¹)) : ∃! n : ℤ, g = N n ∨ g = -N n := by
  obtain ⟨n, hn⟩ := eq_N_or_neg_N hσ hu hm
  refine ⟨n, hn, fun m hm' ↦ ?_⟩
  exact Int.cast_injective (α := ℝ) ((signed_shift hm').1.symm.trans (signed_shift hn).1)

/-- Choose the sign of the translation so the translated branch has positive
top-left entry, even if the original upper triangular branch did not. -/
theorem exists_pos_shifted_branch (hσ : IsScalingMatrix q σ) (hu : ent g 1 0 = 0) (n : ℤ) :
    ∃ u : SL2R, (u = N n ∨ u = -N n) ∧ InGamma0 q (σ * u * σ⁻¹) ∧
      ent (u * g) 1 0 = 0 ∧ 0 < ent (u * g) 0 0 ∧
      J01.shift (u * g) = J01.shift g + (n : ℝ) ∧ J01.dil (u * g) = J01.dil g := by
  have hz := J01.lower_right_ne_zero (J01.upper_inv hu)
  rw [(lsEnt_inv g).2.2.2] at hz
  have h00 : ent (N n * g) 0 0 = ent g 0 0 := by
    rw [lsEnt_mul, hu, mul_zero, add_zero, show ent (N n) 0 0 = 1 from rfl, one_mul]
  have ht := J01.upper_mul (N_upper n) hu
  have hs : J01.shift (N n * g) = J01.shift g + (n : ℝ) := by
    rw [J01.shift_mul (N_upper n) hu, N_shift, N_dil, one_mul]
  have hd : J01.dil (N n * g) = J01.dil g := by
    rw [J01.dil_mul (N_upper n) hu, N_dil, one_mul]
  rcases lt_or_gt_of_ne hz with hn | hp
  · refine ⟨-N n, Or.inr rfl, ?_, ?_⟩
    · rw [mul_neg, neg_mul]
      exact neg_mem (conj_N_mem hσ n)
    · rw [neg_mul, shift_neg, dil_neg ht]
      exact ⟨neg_upper ht, neg_pos.mpr (h00.trans_lt hn), hs, hd⟩
  · exact ⟨N n, Or.inl rfl, conj_N_mem hσ n, ht, hp.trans_eq h00.symm, hs, hd⟩

/-- Realize the normalized shifted branch by changing only its level-group factor. -/
theorem exists_pos_shifted_lift (hσ : IsScalingMatrix q σ) {γ A : SL2R}
    (hγ : InGamma0 q γ) (hu : ent (σ⁻¹ * γ * A) 1 0 = 0) (n : ℤ) :
    ∃ δ : SL2R, InGamma0 q δ ∧ ent (σ⁻¹ * δ * A) 1 0 = 0 ∧
      0 < ent (σ⁻¹ * δ * A) 0 0 ∧
      J01.shift (σ⁻¹ * δ * A) = J01.shift (σ⁻¹ * γ * A) + (n : ℝ) ∧
      J01.dil (σ⁻¹ * δ * A) = J01.dil (σ⁻¹ * γ * A) := by
  obtain ⟨u, _, hm, h⟩ := exists_pos_shifted_branch hσ hu n
  refine ⟨σ * u * σ⁻¹ * γ, inGamma0_mul hm hγ, ?_⟩
  rw [show σ⁻¹ * (σ * u * σ⁻¹ * γ) * A = u * (σ⁻¹ * γ * A) by group]
  exact h

#print axioms N_upper
#print axioms N_pos
#print axioms N_shift
#print axioms N_dil
#print axioms conj_N_mem
#print axioms neg_one_mem
#print axioms eq_N_or_neg_N
#print axioms eq_N_of_pos
#print axioms exists_normalized_shift
#print axioms neg_mem
#print axioms neg_upper
#print axioms shift_neg
#print axioms dil_neg
#print axioms signed_shift
#print axioms existsUnique_signed_shift
#print axioms exists_pos_shifted_branch
#print axioms exists_pos_shifted_lift

end J10
end R13
end GoldbachBelowTwo.Hydra051.Independent
