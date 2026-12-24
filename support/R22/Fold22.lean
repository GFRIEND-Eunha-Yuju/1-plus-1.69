import T08
import T09
import Measure22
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
namespace R22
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
namespace Fold22
open Review208 Core22 Piece06 Measure22
variable {q : ℕ} [NeZero q] {σ : SL2R}

/-- Absolute convergence on the quotient suffices for unfolding in the
actual representative convention, even when q=1 and the two cusps coincide. -/
theorem unfold_integral (hσ : IsScalingMatrix q σ) {f : ℍ → ℂ}
    (hf : Measurable f)
    (hp : ∀ j : ℤ, ∀ x : ℍ, f ((ModularGroup.T ^ j) • x) = f x)
    (hs : ∀ z, Summable (fun i : Cosets hσ => ‖f (Cosets21.point i z)‖))
    (hi : Integrable (fun z => ∑' i : Cosets hσ, ‖f (Cosets21.point i z)‖) (areaAt q)) :
    IntegrableOn f strip ∧
    (∫ z, ∑' i : Cosets hσ, f (Cosets21.point i z) ∂areaAt q) = ∫ z in strip, f z := by
  let h : Countable (Cosets hσ) := Series21.countable_cosets hσ
  let P (i : Cosets hσ × ℤ) := ⇑(piece hσ i)
  have m (i) : Measurable (P i) := (piece hσ i).measurable
  have t (z : ℍ) := Piece09.prod_trace (τ := T_zpow_equiv) (E := strip)
    (f := f) existsUnique_T_zpow_re_mem_Ico hp (fun i : Cosets hσ => Cosets21.point i z) (hs z)
  have hc (z : ℍ) : (∑' i, (strip.indicator f) (P i z)) =
      ∑' i : Cosets hσ, f (Cosets21.point i z) := (t z).2.2.1
  have hn (z : ℍ) : (∑' i, ‖(strip.indicator f) (P i z)‖) =
      ∑' i : Cosets hσ, ‖f (Cosets21.point i z)‖ := (t z).2.2.2
  have hi' : Integrable (fun z => ∑' i, ‖(strip.indicator f) (P i z)‖) (areaAt q) := by
    simp_rw [hn]
    exact hi
  have hm := hf.indicator measurable_strip
  have ii := Piece08.integrable_of_integrable_tsum_norm_map m (Tess22.tiling hσ) hm hi'
    (fun z => (t z).1)
  have e := (Piece08.integrable_integral_tsum_map m (Tess22.tiling hσ) hm ii).2
  simp_rw [hc] at e
  rw [integral_indicator measurable_strip] at e
  exact ⟨(integrable_indicator_iff measurable_strip).mp ii,e⟩
#print axioms unfold_integral
end Fold22
end R22
end GoldbachBelowTwo.Hydra051.Independent
