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

namespace I21
open Matrix ConjAct
open scoped ModularForm Pointwise

variable {q : ℕ} [NeZero q] {k : ℤ} {f : ℍ → ℂ}

/-- The determinant-one Fricke matrix in the real general linear group. -/
abbrev W (q : ℕ) [NeZero q] : GL (Fin 2) ℝ :=
  SpecialLinearGroup.toGL (fricke q (NeZero.pos q))

private theorem fricke_inv (q : ℕ) [NeZero q] :
    (fricke q (NeZero.pos q))⁻¹ = -fricke q (NeZero.pos q) := by
  obtain ⟨a, b, c, d⟩ := lsEnt_inv (fricke q (NeZero.pos q))
  ext i j
  change ent (fricke q (NeZero.pos q))⁻¹ i j = -ent (fricke q (NeZero.pos q)) i j
  fin_cases i <;> fin_cases j
  · exact a.trans (show (0 : ℝ) = -0 by simp)
  · exact b
  · exact c
  · exact d.trans (show (0 : ℝ) = -0 by simp)

private theorem level (q : ℕ) [NeZero q] :
    gammaGL q ≤ toConjAct (W q)⁻¹ • gammaGL q := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  change γ ∈ CongruenceSubgroup.Gamma0 q at hγ
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  have hneg : InGamma0 q (-(γ : SL2R)) := by
    refine ⟨-γ.val, ?_, dvd_neg.mpr hγ⟩
    intro i j
    change -((γ i j : ℤ) : ℝ) = ((-(γ i j) : ℤ) : ℝ)
    rw [Int.cast_neg]
  have hm := gamma_mem (Reverse64.sandwich (NeZero.pos q) hneg)
  change SpecialLinearGroup.toGL (fricke q (NeZero.pos q)) *
    SpecialLinearGroup.toGL (γ : SL2R) *
    (SpecialLinearGroup.toGL (fricke q (NeZero.pos q)))⁻¹ ∈ gammaGL q
  rw [← map_inv, ← map_mul, ← map_mul, fricke_inv, mul_neg]
  rw [mul_neg, neg_mul] at hm
  exact hm

/-- The Fricke slash preserves holomorphic cusp forms at level Γ₀(q) in any weight. -/
theorem fricke_hol (hf : IsHoloCuspForm q k f) :
    IsHoloCuspForm q k (f ∣[k] W q) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨CuspForm.restrict (level q) (CuspForm.translate F (W q)), rfl⟩

/-- The Fricke slash is involutive in even weight, for arbitrary functions. -/
theorem fricke_twice (q : ℕ) [NeZero q] (hk : Even k) (f : ℍ → ℂ) :
    ((f ∣[k] W q) ∣[k] W q) = f := by
  have hi : (W q)⁻¹ = -W q := by
    unfold W
    rw [← map_inv, fricke_inv]
    apply Units.ext
    rfl
  have hs : W q * W q = -1 := by
    have h := mul_inv_cancel (W q)
    rw [hi, mul_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [← SlashAction.slash_mul, hs, ModularForm.slash_neg_one, hk.neg_one_zpow, one_mul]

#print axioms fricke_hol
#print axioms fricke_twice
end I21
end R12
end GoldbachBelowTwo.Hydra051.Independent
