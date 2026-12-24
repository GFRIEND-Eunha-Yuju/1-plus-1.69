import Deriv21
import Tensors21
import S14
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
namespace R21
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
namespace Decay21
open Tensors21
theorem bound {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Idx) (u : ℝ),
      ‖Tensors21.F g i u‖ ≤ C * Phase21.scale i.1 ^ 3 / (1 + (i.2:ℝ)^2) := by
  obtain ⟨a,b,ha,hab,h⟩ := Cell04.exists_mul_bounds_of_packet_ne_zero g hg
  obtain ⟨D,hD,w⟩ := Deriv21.both hg ha hab
  refine ⟨2*D,by positivity,?_⟩
  intro i u
  have hp := Range21.ypos i.1
  by_cases e : Tensors21.F g i u = 0
  · rw [e,norm_zero]; positivity
  obtain ⟨hl,hu⟩ := Box21.support_f (B := Heights19.packet g) (b := b) ha h i.1 i.2 (show u ∈ Function.support (Cellular21.first (Heights19.packet g) i.1 i.2) from e)
  have hz := w i.1 u hl hu
  have h2 := Cell14.compact_fourier_bound_on (Tensors21.section_smooth hg u i.1)
    (Cellular21.seed_zero _ _ _) (mul_nonneg hD.le (pow_nonneg hp.le 3))
    (fun z he => (hz z he).1) (fun z he => (hz z he).2) i.2
  rw [le_div_iff₀ (by positivity),mul_comm, mul_assoc (2:ℝ)]
  exact h2
#print axioms bound
end Decay21
end R21
end GoldbachBelowTwo.Hydra051.Independent
