import Z40U09
import Z40U10
import Z40U16
import PerpR40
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
namespace CrossR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open HalfR40 PerpR40

theorem average (hj : A.J = incident q) (hx : Space23.Good q X) (ho : Ortho A) :
    ∀ᵐ z ∂areaAt q, LimitR38.output A.C hx z = (proj hx ho true z + proj hx ho false z) / 2 := by
  have h : LimitR38.Converges q (Packet24.packet A.C A.J X) (LimitR38.output A.C hx) := by
    rw [hj]
    exact LimitR38.converges A.C hx
  exact Lemma09.avg _ _ _ _ _ _ h (HalfR40.conv hx ho true) (HalfR40.conv hx ho false)
    (Lemma16.half_average A hx ho)

def corr (hx : Space23.Good q X) (hy : Space23.Good q Y) (ho : Ortho A) (o : Bool) :=
  ∫ z, HalfR40.rem hx ho o z * conj (HalfR40.rem hy ho o z) ∂areaAt q

theorem reduce (hj : A.J = incident q) (hx : Space23.Good q X) (hk : Small24.CompactMod q X)
    (hy : Space23.Good q Y) (ho : Ortho A) (o : Bool) :
    (∫ z, HalfR40.rem hx ho o z * conj (Y z) ∂areaAt q) = corr hx hy ho o :=
  Lemma10.residual_inner X Y (proj hx ho o) (proj hy ho o)
    hx.two hy.two (Lp.memLp _) (Lp.memLp _) ((PerpR40.member hj hx hk ho o).project ho hy)

theorem residual (hj : A.J = incident q) (hx : Space23.Good q X) (hk : Small24.CompactMod q X)
    (hy : Space23.Good q Y) (ho : Ortho A) :
    (∫ z, (X z - LimitR38.output A.C hx z) * conj (Y z) ∂areaAt q) =
      (corr hx hy ho true + corr hx hy ho false) / 2 := by
  rw [← reduce hj hx hk hy ho true,← reduce hj hx hk hy ho false]
  exact Lemma10.half_inner X Y (LimitR38.output A.C hx) (proj hx ho true) (proj hx ho false)
    hx.two hy.two (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (average hj hx ho)

theorem mixed (hj : A.J = incident q) (hx : Space23.Good q X) (hk : Small24.CompactMod q X)
    (hy : Space23.Good q Y) (hl : Small24.CompactMod q Y) (ho : Ortho A) :
    (∫ z, X z * conj (Y z) ∂areaAt q) - MixedR38.rhs A.C (incident q) X Y =
      (corr hx hy ho true + corr hx hy ho false) / 2 :=
  (MixedR38.residual A.C hx hy hl).trans (residual hj hx hk hy ho)

#print axioms average
#print axioms reduce
#print axioms residual
#print axioms mixed
end CrossR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
