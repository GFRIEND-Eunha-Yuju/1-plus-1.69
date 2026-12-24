import Z40U12
import Z40U13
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
namespace BestR40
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

theorem nearest (hj : A.J = incident q) (hx : Space23.Good q X) (hk : Small24.CompactMod q X)
    (ho : Ortho A) (a : ℕ → ℂ) (N : ℕ) (b : ℝ → A.J.ι → ℂ)
    (hs : segment S) (ht : S ⊆ side o) (hb : Sq S b) :
    (∫ z, ‖SpectrumR25.series A a N b S z - X z‖^2 ∂areaAt q) =
      Parse23.mass q (HalfR40.rem hx ho o) +
        (∫ z, ‖SpectrumR25.series A a N b S z - proj hx ho o z‖^2 ∂areaAt q) := by
  have h := PerpR40.member hj hx hk ho o
  exact Lemma12.min_energy X (proj hx ho o) _ hx.two (Lp.memLp _)
    (GramR25.gram (ho o) a N b hs ht hb).1 (h.sections ho a N b hs ht hb) (h.project ho hx)

theorem norm_eq (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A) (o : Bool) :
    Parse23.mass q X = Parse23.mass q (HalfR40.rem hx ho o) + PairR25.total A X o := by
  rw [← Lemma13.half_energy A hx ho o _ (HalfR40.conv hx ho o)]
  exact Lemma12.exact_mass X _ hx.two (Lp.memLp _) ((PerpR40.member hj hx hk ho o).project ho hx)

theorem restore (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A) (o : Bool)
    (he : (∫ z, X z * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0) :
    ⇑(proj hx ho o) =ᵐ[areaAt q] X := by
  have h := PerpR40.member hj hx hk ho o
  have h0 : (∫ z, HalfR40.rem hx ho o z * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0 := by
    change (∫ z, (X z - proj hx ho o z) * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0
    simp only [sub_mul]
    rw [integral_sub (f := fun z => X z * conj (HalfR40.rem hx ho o z))
      (g := fun z => proj hx ho o z * conj (HalfR40.rem hx ho o z))
      (hx.two.integrable_mul h.two.star) ((Lp.memLp (proj hx ho o)).integrable_mul h.two.star),
      he,h.project ho hx,sub_self]
  rw [← CuspOrtR25.pair_L2 h.two h.two, inner_self_eq_zero] at h0
  filter_upwards [h.two.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0)] with z e0
  exact (sub_eq_zero.mp (show X z - proj hx ho o z = 0 from e0)).symm

#print axioms nearest
#print axioms norm_eq
#print axioms restore
end BestR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
