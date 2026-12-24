import Cellular21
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
namespace R21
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
namespace Box21
open Cellular21 R17.N12
open scoped FourierTransform

def UpperLower (B : ℝ → ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ u w, B u w ≠ 0 → a ≤ u*w ∧ u*w ≤ b

theorem witness {B : ℝ → ℝ → ℂ} {k l : ℤ} {u : ℝ}
    (hu : Cellular21.first B k l u ≠ 0) :
    ∃ v : ℝ, v ∈ Icc (Real.exp ((k:ℝ)-1)) (Real.exp ((k:ℝ)+1)) ∧ B u v ≠ 0 := by
  by_contra! hn
  apply hu
  have f : Cellular21.seed B k u = 0 := by
    funext t
    change _ = (0:ℂ)
    by_cases h : 4*t ≤ -1 ∨ 1 ≤ 4*t
    · rw [Cellular21.seed,η_zero h,zero_mul]
    push Not at h
    have m : Real.exp ((k:ℝ)+4*t) ∈ Icc (Real.exp ((k:ℝ)-1)) (Real.exp ((k:ℝ)+1)) :=
      ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
    rw [Cellular21.seed,hn _ m,mul_zero]
  simp [Cellular21.first,f,Real.fourier_real_eq_integral_exp_smul]

theorem support_f {B : ℝ → ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hd : UpperLower B a b)
    (k l : ℤ) : Function.support (Cellular21.first B k l) ⊆
      Icc (a / Real.exp ((k:ℝ)+1)) (b / Real.exp ((k:ℝ)-1)) := by
  intro u hu
  obtain ⟨v,⟨hv,hv'⟩,ne⟩ := witness (k := k) (l := l) (u := u) (B := B) hu
  obtain ⟨d,e⟩ := hd u v ne
  have up := pos_of_mul_pos_left (lt_of_lt_of_le ha d) ((Real.exp_pos _).le.trans hv)
  exact ⟨(div_le_iff₀ (Real.exp_pos _)).mpr (d.trans (mul_le_mul_of_nonneg_left hv' up.le)),
    (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_le_mul_of_nonneg_left hv up.le).trans e)⟩

theorem test_f {B : ℝ → ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hd : UpperLower B a b)
    (k l : ℤ) (hs : ContDiff ℝ (⊤ : ℕ∞) (Cellular21.first B k l)) : FoldPairs.test (Cellular21.first B k l) := by
  have ht := closure_minimal (support_f ha hd k l) isClosed_Icc
  exact ⟨hs, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ht,
    fun _ hx => lt_of_lt_of_le (div_pos ha (Real.exp_pos _)) (ht hx).1⟩

theorem box {B : ℝ → ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hd : UpperLower B a b)
    {k l : ℤ} {u w : ℝ} (hu : Cellular21.first B k l u ≠ 0)
    (hw : w ∈ Icc (Real.exp ((k:ℝ)-2)) (Real.exp ((k:ℝ)+2))) :
    a / Real.exp 3 ≤ u*w ∧ u*w ≤ b * Real.exp 3 := by
  obtain ⟨v,⟨hv,hv'⟩,ne⟩ := witness hu
  obtain ⟨d,e⟩ := hd u v ne
  have up := pos_of_mul_pos_left (lt_of_lt_of_le ha d) ((Real.exp_pos _).le.trans hv)
  have h₁ : v ≤ w * Real.exp 3 := by
    refine hv'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw.1 (Real.exp_pos 3).le))
    rw [← Real.exp_add,Real.exp_le_exp];linarith
  have h₂ : w ≤ v * Real.exp 3 := by
    refine hw.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv (Real.exp_pos 3).le))
    rw [← Real.exp_add,Real.exp_le_exp];linarith
  rw [div_le_iff₀ (Real.exp_pos _),mul_assoc]
  refine ⟨d.trans (mul_le_mul_of_nonneg_left h₁ up.le),?_⟩
  refine (mul_le_mul_of_nonneg_left h₂ up.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right e (Real.exp_pos 3).le
#print axioms test_f
#print axioms box
end Box21
end R21
end GoldbachBelowTwo.Hydra051.Independent
