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
namespace R38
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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem paired {q : ℕ} [NeZero q] (Y : ℕ → ℍ → ℂ)
    (hy : ∀ n, MemLp (Y n) 2 (areaAt q)) (x : Lp ℂ 2 (areaAt q))
    (h : Tendsto (fun n => (hy n).toLp (Y n)) atTop (𝓝 x))
    (F : ℍ → ℂ) (hf : MemLp F 2 (areaAt q)) :
    Tendsto (fun n => ∫ z, Y n z * conj (F z) ∂areaAt q) atTop
      (𝓝 (∫ z, x z * conj (F z) ∂areaAt q)) := by
  have hpair (g : Lp ℂ 2 (areaAt q)) (G : ℍ → ℂ) (hg : ⇑g =ᵐ[areaAt q] G) :
      inner ℂ (hf.toLp F) g = ∫ z, G z * conj (F z) ∂areaAt q := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg] with z hF hG
    rw [hF, hG]
    exact RCLike.inner_apply _ _
  have hi := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hf.toLp F)) h
  rw [hpair x ⇑x Filter.EventuallyEq.rfl] at hi
  exact hi.congr' (Eventually.of_forall fun n => hpair _ (Y n) (hy n).coeFn_toLp)

#print axioms paired

end Lemma12
end R38
end GoldbachBelowTwo.Hydra051.Independent
