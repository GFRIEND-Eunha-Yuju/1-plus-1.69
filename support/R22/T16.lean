import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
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
namespace R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Piece16

/-- The lower-left entry detects the bottom-right entry before applying Fricke. -/
theorem fricke_lowerLeft {q : ℕ} (hq : 0 < q) (γ : SL(2, ℤ)) :
    ent ((γ : SL2R) * fricke q hq) 1 0 = (γ 1 1 : ℝ) * Real.sqrt q := by
  change ((γ : SL2R).val * (fricke q hq).val) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [fricke]

private theorem cast_action (g : SL(2, ℤ)) (z : ℍ) : (g : SL2R) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (R := ℝ),
    UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp

/-- In the exceptional orbit the level is one and a single integer works at every point. -/
theorem fricke_cZero {q : ℕ} (hq : 0 < q) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 q)
    (hc : ent ((γ : SL2R) * fricke q hq) 1 0 = 0) :
    q = 1 ∧ ∃ k : ℤ, ∀ z : ℍ, ((γ : SL2R) * fricke q hq) • z = (k : ℝ) +ᵥ z := by
  rw [fricke_lowerLeft] at hc
  have hd : γ 1 1 = 0 := by
    exact_mod_cast (mul_eq_zero.mp hc).resolve_right (by positivity)
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hd, mul_zero, zero_sub] at hdet
  have hdiv : (q : ℤ) ∣ 1 := by
    rw [← hdet]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hγ _)
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast hdiv)
  refine ⟨hq1, ?_⟩
  subst q
  have hS : fricke 1 hq = (ModularGroup.S : SL2R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fricke, ModularGroup.S]
  have hzero : (γ * ModularGroup.S) 1 0 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_S, hd]
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hzero
  refine ⟨k, fun z ↦ ?_⟩
  rw [hS, mul_smul, cast_action, cast_action, ← mul_smul, hk,
    UpperHalfPlane.modular_T_zpow_smul]

/-- The two positive phases combine at the nonzero integral frequency n + 1. -/
theorem cZero_integral (C : ℝ) (_hC : 0 < C) (n : ℕ) (hn : 0 < n) (F H : ℝ → ℂ) :
    ∀ y a : ℝ, (∫ X in Ico (0 : ℝ) 1,
      F y * H y * eAdd (X + a) * eAdd ((n : ℝ) * X)) = 0 := by
  intro y a
  have hfreq : (n : ℤ) + 1 ≠ 0 := by omega
  have hphase (X : ℝ) :
      F y * H y * eAdd (X + a) * eAdd ((n : ℝ) * X) =
      (F y * H y * eAdd a) * eAdd ((((n : ℤ) + 1 : ℤ) : ℝ) * X) := by
    rw [mul_assoc (F y * H y), ← Review189.add_phase, mul_assoc (F y * H y),
      ← Review189.add_phase]
    push_cast
    rw [show X + a + (n : ℝ) * X = a + ((n : ℝ) + 1) * X by ring]
  simp_rw [hphase]
  rw [integral_Ico_eq_integral_Ioc, integral_const_mul, Review208.pulse,
    ite_eq_right hfreq, mul_zero]

/-- Apply the translation and Fourier calculation directly on the horizontal orbit. -/
theorem fricke_cZero_integral {q : ℕ} (hq : 0 < q) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 q)
    (hc : ent ((γ : SL2R) * fricke q hq) 1 0 = 0)
    (C : ℝ) (hC : 0 < C) (n : ℕ) (hn : 0 < n) (F H : ℝ → ℂ) :
    (∫ X in Ico (0 : ℝ) 1,
      F (((γ : SL2R) * fricke q hq) • upperLine C hC X).im * H C *
        eAdd (((γ : SL2R) * fricke q hq) • upperLine C hC X).re *
        eAdd ((n : ℝ) * X)) = 0 := by
  obtain ⟨k, hk⟩ := (fricke_cZero hq γ hγ hc).2
  have him (X : ℝ) : (upperLine C hC X).im = C := by simp [upperLine]
  have hre (X : ℝ) : (upperLine C hC X).re = X := by simp [upperLine]
  simp_rw [hk, UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re, him, hre, add_comm (k : ℝ)]
  exact cZero_integral C hC n hn F H C k

#print axioms fricke_lowerLeft
#print axioms fricke_cZero
#print axioms cZero_integral
#print axioms fricke_cZero_integral

end Piece16
end R22
end GoldbachBelowTwo.Hydra051.Independent
