import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R40
open R39
open R38
open R37
open R36
open R35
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
namespace Lemma10
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Orthogonality to the residual allows subtracting V in the second factor. -/
theorem residual_inner {q : ℕ} [NeZero q] (X Y U V : ℍ → ℂ)
    (hx : MemLp X 2 (areaAt q)) (hy : MemLp Y 2 (areaAt q))
    (hu : MemLp U 2 (areaAt q)) (hv : MemLp V 2 (areaAt q))
    (h : (∫ z, V z * conj (X z - U z) ∂areaAt q) = 0) :
    (∫ z, (X z - U z) * conj (Y z) ∂areaAt q) =
      ∫ z, (X z - U z) * conj (Y z - V z) ∂areaAt q := by
  have hY : Integrable (fun z ↦ (X z - U z) * conj (Y z)) (areaAt q) :=
    (hx.sub hu).integrable_mul hy.star
  have hV : Integrable (fun z ↦ (X z - U z) * conj (V z)) (areaAt q) :=
    (hx.sub hu).integrable_mul hv.star
  have hzero : (∫ z, (X z - U z) * conj (V z) ∂areaAt q) = 0 := by
    calc
      _ = ∫ z, conj (V z * conj (X z - U z)) ∂areaAt q := by
        apply integral_congr_ae
        filter_upwards with z
        rw [map_mul, starRingEnd_self_apply, mul_comm]
      _ = 0 := by rw [integral_conj, h, map_zero]
  simp only [map_sub, mul_sub]
  rw [integral_sub hY hV, hzero, sub_zero]

#print axioms residual_inner

/-- Pairing the residual at an almost everywhere midpoint averages the two pairings. -/
theorem half_inner {q : ℕ} [NeZero q] (X Y Z U V : ℍ → ℂ)
    (hx : MemLp X 2 (areaAt q)) (hy : MemLp Y 2 (areaAt q))
    (hz : MemLp Z 2 (areaAt q)) (hu : MemLp U 2 (areaAt q)) (hv : MemLp V 2 (areaAt q))
    (he : ∀ᵐ z ∂areaAt q, Z z = (U z + V z) / 2) :
    (∫ z, (X z - Z z) * conj (Y z) ∂areaAt q) =
      ((∫ z, (X z - U z) * conj (Y z) ∂areaAt q) +
       (∫ z, (X z - V z) * conj (Y z) ∂areaAt q)) / 2 := by
  have hZ : Integrable (fun z ↦ (X z - Z z) * conj (Y z)) (areaAt q) :=
    (hx.sub hz).integrable_mul hy.star
  have hU : Integrable (fun z ↦ (X z - U z) * conj (Y z)) (areaAt q) :=
    (hx.sub hu).integrable_mul hy.star
  have hV : Integrable (fun z ↦ (X z - V z) * conj (Y z)) (areaAt q) :=
    (hx.sub hv).integrable_mul hy.star
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_two, ← integral_add hZ hZ,
    ← integral_add hU hV]
  apply integral_congr_ae
  filter_upwards [he] with z hzmid
  rw [hzmid]
  ring

#print axioms half_inner

end Lemma10
end R40
end GoldbachBelowTwo.Hydra051.Independent
