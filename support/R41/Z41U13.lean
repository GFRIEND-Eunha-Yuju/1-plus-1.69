import PublishedR40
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
namespace R41
open R40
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
namespace Lemma13
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem slice (σ : SL2R) (G : ℍ → ℂ) (s : ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ((Strip22.point x y).im : ℂ) ^ (s + 1) *
      conj (G (σ • Strip22.point x y))) / (y : ℂ) ^ 2 =
    (y : ℂ) ^ (s - 1) • (∫ x in Ico (0 : ℝ) 1, conj (G (σ • Strip22.point x y))) := by
  have him (x : ℝ) : (Strip22.point x y).im = y := (Atom22.coords hy x).2
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpow : (y : ℂ) ^ (s + 1) / (y : ℂ) ^ 2 = (y : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_two, ← Complex.cpow_sub _ _ hy0, show s + 1 - 2 = s - 1 by ring]
  simp_rw [him]
  rw [integral_const_mul, mul_div_right_comm, hpow, smul_eq_mul]

theorem slice_int (σ : SL2R) (G : ℍ → ℂ)
    (hi : IntegrableOn (fun w : ℍ => (w.im : ℂ) ^ ((1 : ℂ) + 1) * conj (G (σ • w)))
      Measure22.strip) :
    IntegrableOn (fun y : ℝ => ∫ x in Ico (0 : ℝ) 1, conj (G (σ • Strip22.point x y)))
      (Ioi (0 : ℝ)) := by
  refine (R39.Lemma09.slice_int _ hi).congr_fun ?_ measurableSet_Ioi
  intro y hy
  simpa only [sub_self, Complex.cpow_zero, one_smul] using slice σ G 1 y (mem_Ioi.mp hy)

#print axioms slice
#print axioms slice_int

end Lemma13
end R41
end GoldbachBelowTwo.Hydra051.Independent
