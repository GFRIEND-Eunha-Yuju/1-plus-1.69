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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem vanish {q : ℕ} [NeZero q] {G : ℍ → ℂ} (hg : RepR39.Auto q G)
    (h : G =ᵐ[areaAt q] (0 : ℍ → ℂ)) (b : Bool) (n : ℕ) (hn : 0 < n) :
    GateR40.vanishes q b n G := by
  have hp (U : ℍ → ℂ) : Reading23.pairing q G U = 0 := by
    unfold Reading23.pairing
    apply integral_eq_zero_of_ae
    filter_upwards [h] with z hz
    simp only [hz, Pi.zero_apply, zero_mul]
  cases b with
  | false => exact (R40.FirstR40.separates hn hg).mp (fun _ _ => hp _)
  | true => exact (R39.DistR39.separates hn hg).mp (fun _ _ => hp _)

#print axioms vanish

theorem null {q : ℕ} [NeZero q] {G : ℍ → ℂ} {o : Bool}
    (h : KernelR40.Silent q o G) (hg : CuspR25.Smooth q G) :
    G =ᵐ[areaAt q] (0 : ℍ → ℂ) := by
  have h0 := h.cusp G hg
  rw [← CuspOrtR25.pair_L2 h.auto.two h.auto.two, inner_self_eq_zero] at h0
  exact h.auto.two.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0)

#print axioms null

end Lemma17
end R41
end GoldbachBelowTwo.Hydra051.Independent
