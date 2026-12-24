import WaveSpaceR31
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
namespace R31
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
namespace TotalR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open R25.CuspR25 MixR26 ScatterR26
open scoped InnerProductSpace
def joint (c : HeightR31.Cut A) := SmoothSpaceR26.space q ⊔ WaveSpaceR31.space c
theorem pairing (g : Lp ℂ 2 (areaAt q)) {X : ℍ → ℂ} (h : MemLp X 2 (areaAt q)) :
    inner ℂ g (h.toLp X) = ∫ z, X z * conj (g z) ∂areaAt q := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  rw [hz]
  exact RCLike.inner_apply _ _
variable (c : HeightR31.Cut A) {X : ℍ → ℂ}

theorem closed_span (h : TotalR26.Unique A) (hx : Space23.Good q X) :
    hx.two.toLp X ∈ (joint c).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro g hg
  have ho := ((joint c).mem_orthogonal' g).mp hg
  obtain ⟨a,ha⟩ : ∃ a : ℂ, ∀ᵐ z ∂areaAt q, g z = a := by
    refine h g (Lp.memLp g) ?_ ?_
    · intro Y hY
      rw [← pairing g hY.mem]
      exact ho _ (Submodule.mem_sup_left ⟨Y,hY,rfl⟩)
    · intro b S hs hb
      rw [← pairing g (WaveSpaceR31.mem c b hs hb)]
      exact ho _ (Submodule.mem_sup_right ⟨b,S,hs,hb,rfl⟩)
  rw [pairing g hx.two]
  have hz : (∫ z, X z * conj a ∂areaAt q) = 0 := by
    rw [integral_mul_const, hx.mean, zero_mul]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [ha] with z he
  rw [he]
#print axioms pairing
#print axioms closed_span
end TotalR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
