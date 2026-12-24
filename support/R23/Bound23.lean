import Space23
import Finish22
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
namespace R23
open R22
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
namespace Bound23
open Space23
variable {X Y : ℍ → ℂ}

def Bdd (X : ℍ → ℂ) := ∃ M : ℝ, ∀ z, ‖X z‖ ≤ M

theorem add (hx : Bdd X) (hy : Bdd Y) (c : ℂ) : Bdd (Space23.mix X Y c) := by
  obtain ⟨A,ha⟩ := hx
  obtain ⟨B,hb⟩ := hy
  refine ⟨A+‖conj c‖*B,fun z => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (ha z) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

theorem seed (q : ℕ) [NeZero q] {n : ℕ} (b : Bool) (hn : 0<n)
    {F : ℝ → ℂ} (hf : FoldPairs.test F) : Bdd (Period21.series q n b F) := by
  obtain ⟨a,d,ha,had,ht⟩ := Norm22.band hf
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a*1) (b := d*1)).exists_bound_of_continuousOn
    (f:=F) hf.1.continuous.continuousOn
  let v := 2 * Real.pi * n
  have hv : 0 < v := by unfold v; positivity
  let K := Real.sqrt (d / v) * |M|
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  refine ⟨Multiplicity21.count a d (1/v) * K,fun z => ?_⟩
  obtain ⟨s,hc,hs⟩ := Period21.finite (q:=q) hn b ha had one_pos ht z
  have single (i : Cosets (Period21.valid (q:=q) b)) : ‖Period21.term q n b F i z‖ ≤ K := by
    let y := (Cosets21.point i z).im
    by_cases hz : F (v*y) = 0
    · have h : Period21.term q n b F i z = 0 := by
        dsimp only [v,y] at hz
        simp [Period21.term,Period21.shape,hz]
      simpa only [h,norm_zero] using hK
    have t := ht (Function.mem_support.mpr hz)
    have up : y ≤ d / v := (le_div_iff₀' hv).mpr (by simpa only [mul_one] using t.2)
    have h (r : ℝ) : ‖eAdd r‖ = 1 := by simp [eAdd,Complex.norm_exp]
    have u := mul_le_mul (Real.sqrt_le_sqrt up)
      ((hM (v*y) t).trans (le_abs_self M)) (norm_nonneg _) (Real.sqrt_nonneg _)
    cases b <;> simpa only [Period21.term,Period21.shape, Bool.false_eq_true,↓reduceIte,
      norm_mul,h,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_conj,v,y,K] using u
  unfold Period21.series
  rw [tsum_eq_sum hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => single i).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hK
#print axioms add
#print axioms seed
end Bound23
end R23
end GoldbachBelowTwo.Hydra051.Independent
