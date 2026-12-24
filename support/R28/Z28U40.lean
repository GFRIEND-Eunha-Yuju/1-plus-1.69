import SeriesR28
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
namespace R28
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
namespace Lemma40
open SeriesR28 EKLimit

theorem congr_eigen {a : ℝ} {F G : ℂ → ℂ} (hf : R9.SmoothEigen a F)
    (h : ∀ z : ℂ, 0 < z.im → G z = F z) : R9.SmoothEigen a G := by
  refine ⟨hf.sm.congr h, ?_⟩
  intro z hz
  have he : G =ᶠ[𝓝 z] F := by
    filter_upwards [D18.openU.mem_nhds (show z ∈ D18.U from hz)] with w hw
    exact h w hw
  rw [h z hz, ← hf.eig z hz]
  unfold laplacian
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]

#print axioms congr_eigen

-- Use the local second-derivative argument of R12.I02.add for pointwise addition.
theorem add_eigen {a : ℝ} {F G : ℂ → ℂ} (hf : R9.SmoothEigen a F)
    (hg : R9.SmoothEigen a G) : R9.SmoothEigen a (F + G) := by
  refine ⟨hf.sm.add hg.sm, ?_⟩
  intro z hz
  have hu : D18.U ∈ 𝓝 z := D18.openU.mem_nhds hz
  have hf₂ : ContDiffAt ℝ 2 F z := (hf.sm.contDiffAt hu).of_le (by simp)
  have hg₂ : ContDiffAt ℝ 2 G z := (hg.sm.contDiffAt hu).of_le (by simp)
  rw [Pi.add_apply, mul_add, ← hf.eig z hz, ← hg.eig z hz]
  simp only [laplacian, iteratedFDeriv_add_apply hf₂ hg₂, add_apply]
  ring

#print axioms add_eigen

end Lemma40
end R28
end GoldbachBelowTwo.Hydra051.Independent
