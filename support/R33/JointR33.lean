import HeatR33
import Z33U06
import Z33U07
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
namespace R33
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
namespace JointR33
open Packet60 Moments60 Projective59 OrbitRead59 SeedMeasure60 PairGcd60 ScalePair60 Axis53
variable {q : ℕ} [NeZero q]
theorem compact (i : IndexB q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) :
    Continuous (fun p : X × ℂ => Regular60.N i (z p.1) p.2) := by
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  have hp' : (height i.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hv : ∀ (w : ℍ) (s : HalfPlane),
      Packet60.num (height i.1) (coeff i) HeatR33.U w s.1 / Packet60.D q s.1 =
        Review205.heightSeries (seed i).val w s :=
    fun w s => (Packet60.eval (H:=(height i.1:ℂ)) (coeff i) HeatR33.eval w s).trans
      (height_eq_packet i w s)
  rw [← Lemma07.numerator_eq i _ (Packet60.entire_num (coeff i) hp' HeatR33.entire) hv]
  exact Lemma06.num_cont z (coeff i) hp' (fun r => HeatR33.cont r z hz)

theorem curve (i : IndexB q) (z : ℝ → ℍ) (hz : Continuous z) :
    Continuous (fun p : ℝ × ℂ => Regular60.N i (z p.1) p.2) := by
  apply ThetaBase60.local_joint (fun x ↦ Regular60.N i (z x))
  intro K hK
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact compact i (fun x : K ↦ z x.val) (hz.comp continuous_subtype_val)
#print axioms compact
#print axioms curve
end JointR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
