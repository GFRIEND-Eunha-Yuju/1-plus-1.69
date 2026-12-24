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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem periodic {q : ℕ} [NeZero q] {σ : SL2R} (hs : IsScalingMatrix q σ)
    {G : ℍ → ℂ} (hi : Space23.invariant q G) (s : ℂ) (k : ℤ) (z : ℍ) :
    (fun w : ℍ ↦ (w.im : ℂ) ^ s * conj (G (σ • w))) ((ModularGroup.T ^ k) • z) =
      (z.im : ℂ) ^ s * conj (G (σ • z)) := by
  have e := hi _ (Piece10.normalizes q hs k) (σ • z)
  rw [mul_smul, inv_smul_smul, mul_smul] at e
  change G (σ • ((ModularGroup.T ^ k) • z)) = G (σ • z) at e
  dsimp only
  rw [e, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]

theorem meas (σ : SL2R) {G : ℍ → ℂ} (hm : Measurable G) (s : ℂ) :
    Measurable (fun w : ℍ ↦ (w.im : ℂ) ^ s * conj (G (σ • w))) := by
  have hσ : Continuous (fun w : ℍ ↦ σ • w) := by fun_prop
  have him := Complex.measurable_ofReal.comp UpperHalfPlane.continuous_im.measurable
  exact (him.pow_const s).mul (Complex.continuous_conj.measurable.comp (hm.comp hσ.measurable))

#print axioms periodic
#print axioms meas

end Lemma09
end R41
end GoldbachBelowTwo.Hydra051.Independent
