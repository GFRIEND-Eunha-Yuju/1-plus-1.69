import Period21
import S25
import Seed21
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
namespace Area21
open Period21
variable {q : ℕ} [NeZero q]

def factor (a d : ℝ) (n : ℕ) :=
  (1 + 2 * Real.sqrt (d/a) * (2 * Real.pi * n) / a) *
  (1 + 2 * Real.sqrt (d/a)) * Real.log (d/a)

theorem factor_nonneg {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (n : ℕ) :
    0 ≤ factor a d n := by
  have hl := Real.log_nonneg ((one_le_div ha).mpr had)
  unfold factor
  positivity

theorem count_bound {n : ℕ} (hn : 0 < n) {a d T : ℝ} (ha : 0 < a)
    (had : a ≤ d) (hT : 0 < T) (M : ℝ) :
    Multiplicity21.count a d (T/(2*Real.pi*n)) * (Real.log (d/a) * M^2) ≤
      factor a d n * (1 + T⁻¹) * M^2 := by
  let K := 2 * Real.sqrt (d/a) * (2 * Real.pi * n) / a
  have hk : 0 ≤ K := by unfold K;positivity
  have hlog := Real.log_nonneg ((one_le_div ha).mpr had)
  have he : 2 * (Real.sqrt (d/a) / (a * (T / (2 * Real.pi * n)))) = K * T⁻¹ := by
    unfold K
    field_simp
  have hl : 1 + K * T⁻¹ ≤ (1+K)*(1+T⁻¹) := by linarith [inv_pos.mpr hT]
  unfold Multiplicity21.count
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)) ?_
  unfold factor
  dsimp only [K]
  exact le_of_eq (by ring)

theorem bound {n : ℕ} (hn : 0 < n) (b : Bool) (hs : Period21.Strip q n b)
    {a d T : ℝ} (ha : 0 < a) (had : a ≤ d) (hT : 0 < T)
    {F : ℝ → ℂ} (hf : FoldPairs.test F) (hF : Function.support F ⊆ Icc (a*T) (d*T))
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ u, ‖F u‖ ≤ M) :
    Period21.sq q n b F ≤ factor a d n * (1 + T⁻¹) * M^2 := by
  have h0 : 0 ≤ Multiplicity21.count a d (T/(2*Real.pi*n)) := by unfold Multiplicity21.count;positivity
  refine (Period21.square hn b hs ha had hT hf hF).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (Cell25.integral_norm_sq_div_le hf hm h ha had hT hF) h0).trans
    (count_bound hn ha had hT M)

theorem supports {a d : ℝ} (k : ℤ) :
    Seed21.leftBand k a d = Icc (a / Real.exp 1 * Real.exp (-(k:ℝ)))
      (d * Real.exp 1 * Real.exp (-(k:ℝ))) ∧
    Seed21.rightBand k = Icc (Real.exp (-2) * Real.exp k) (Real.exp 2 * Real.exp k) := by
  constructor
  · unfold Seed21.leftBand
    rw [Real.exp_add,Real.exp_sub,Real.exp_neg]
    congr 1 <;> field_simp
  · unfold Seed21.rightBand
    rw [← Real.exp_add,← Real.exp_add,show -2 + (k:ℝ) = k - 2 by ring,add_comm (2:ℝ)]
#print axioms count_bound
#print axioms bound
#print axioms supports
end Area21
end R21
end GoldbachBelowTwo.Hydra051.Independent
