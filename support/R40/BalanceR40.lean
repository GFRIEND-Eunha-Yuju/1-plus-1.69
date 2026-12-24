import BestR40
import CrossR40
import Z40U20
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
namespace BalanceR40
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
theorem avg_mass (hj : A.J = incident q) (hx : Space23.Good q X) (ho : Ortho A) :
    (Parse23.mass q (proj hx ho true) + Parse23.mass q (proj hx ho false)) / 2 =
      BoundR38.specSq A.C X := by
  rw [Lemma13.half_energy A hx ho true _ (HalfR40.conv hx ho true),
    Lemma13.half_energy A hx ho false _ (HalfR40.conv hx ho false),Lemma16.total_avg A hx ho,hj]
  rfl

theorem loss (hj : A.J = incident q) (hx : Space23.Good q X) (ho : Ortho A) :
    BoundR38.specSq A.C X - Parse23.mass q (LimitR38.output A.C hx) =
      (∫ z, ‖proj hx ho true z - proj hx ho false z‖ ^ 2 ∂areaAt q) / 4 := by
  rw [← avg_mass hj hx ho]
  exact Lemma20.mass_average _ _ _ (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (CrossR40.average hj hx ho)

theorem recover (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A)
    (h : ⇑(LimitR38.output A.C hx) =ᵐ[areaAt q] X) (o : Bool) :
    ⇑(proj hx ho o) =ᵐ[areaAt q] X := by
  have e0 := CrossR40.average hj hx ho
  have hmass : Parse23.mass q X = Parse23.mass q (LimitR38.output A.C hx) := by
    apply integral_congr_ae
    filter_upwards [h] with z eq
    simp [eq]
  have heq : ⇑(proj hx ho true) =ᵐ[areaAt q] ⇑(proj hx ho false) := by
    apply (Lemma20.mass_average_eq_iff _ _ _ (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) e0).mp
    rw [avg_mass hj hx ho, (ErrorR38.defect A.C hx hk).2.mpr h, hmass]
  filter_upwards [h,heq,e0] with z hz e1 e2
  rw [← hz,e2,e1]
  cases o <;> try rw [e1]
  all_goals ring

theorem energy (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A) :
    Parse23.mass q X - BoundR38.specSq A.C X =
    (Parse23.mass q (HalfR40.rem hx ho true) + Parse23.mass q (HalfR40.rem hx ho false))/2 := by
  have e0 := Lemma16.total_avg A hx ho
  have e1 : (PairR25.total A X true + PairR25.total A X false) / 2 =
      BoundR38.specSq A.C X := by rw [e0,hj];rfl
  linarith only [e1,BestR40.norm_eq hj hx hk ho true,BestR40.norm_eq hj hx hk ho false]

#print axioms avg_mass
#print axioms loss
#print axioms recover
#print axioms energy
end BalanceR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
