import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem primary {q : ℕ} [NeZero q] (r : SeedMeasure60.Res q)
    {μ : ThetaBase60.Rows r → ℝ} (hp : ∀ i, 0 < μ i)
    (hs : Summable fun i => (μ i)⁻¹ ^ 2) {z : ℍ} {Y t : ℝ}
    (hy : 1 ≤ Y) (ht : 1 ≤ t) (hl : ∀ i, μ i ≤ Y * ThetaBase60.lam r z i) :
    |ThetaBase60.modes r z t| ≤ (∑' i, (μ i)⁻¹ ^ 2) * Y ^ 4 * t⁻¹ ^ 2 := by
  have hY : 0 < Y := zero_lt_one.trans_le hy
  have htime : 0 < t / Y := div_pos (zero_lt_one.trans_le ht) hY
  have hb := (ThetaLarge60.theta_exp_bound (L := fun i => Y * ThetaBase60.lam r z i)
    hp hs hl htime).2
  have hscale (i : ThetaBase60.Rows r) :
      -Real.pi * (t / Y) * (Y * ThetaBase60.lam r z i) =
        -Real.pi * t * ThetaBase60.lam r z i := by
    rw [← mul_assoc, mul_assoc (-Real.pi), div_mul_cancel₀ _ hY.ne']
  simp only [hscale] at hb
  let S := ∑' i, (μ i)⁻¹ ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
  have he : Real.exp (-(1 + S)⁻¹ * (t / Y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (add_nonneg zero_le_one hS))) htime.le)
  calc
    |ThetaBase60.modes r z t| ≤ Real.exp (-(1 + S)⁻¹ * (t / Y)) * (t / Y)⁻¹ ^ 2 * S := hb
    _ ≤ (t / Y)⁻¹ ^ 2 * S :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) he) hS
    _ = S * Y ^ 2 * t⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv, mul_pow, mul_comm _ S, ← mul_assoc]
    _ ≤ S * Y ^ 4 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide : 2 ≤ 4)) hS) (sq_nonneg _)

#print axioms primary

end Lemma16
end R35
end GoldbachBelowTwo.Hydra051.Independent
