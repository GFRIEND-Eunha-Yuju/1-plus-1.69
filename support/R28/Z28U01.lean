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
namespace Lemma01

theorem small_second {H H1 H2 : ℝ → ℝ} {a B : ℝ}
    (h1 : ∀ x ∈ Icc a (a + 1), HasDerivAt H (H1 x) x)
    (h2 : ∀ x ∈ Icc a (a + 1), HasDerivAt H1 (H2 x) x)
    (hH : ∀ x ∈ Icc a (a + 1), 0 ≤ H x ∧ H x ≤ B) :
    ∃ x ∈ Icc a (a + 1), H2 x ≤ 32 * B := by
  have mvt (f g : ℝ → ℝ) (hf : ∀ t ∈ Icc a (a + 1), HasDerivAt f (g t) t)
      {u v : ℝ} (hu : a ≤ u) (huv : u < v) (hv : v ≤ a + 1) :
      ∃ t ∈ Ioo u v, g t = (f v - f u) / (v - u) := by
    apply exists_hasDerivAt_eq_slope f g huv
    · exact fun t ht ↦ (hf t ⟨hu.trans ht.1, ht.2.trans hv⟩).continuousAt.continuousWithinAt
    · exact fun t ht ↦ hf t ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩
  have ha := hH a ⟨le_rfl, by linarith⟩
  have hB : 0 ≤ B := ha.1.trans ha.2
  -- The first and last quarters give slopes at points separated by at least 1/2.
  obtain ⟨x, hx, sx⟩ := mvt H H1 (v := a + 1 / 4) h1 le_rfl (by linarith) (by linarith)
  obtain ⟨y, hy, sy⟩ := mvt H H1 (u := a + 3 / 4) (v := a + 1) h1 (by linarith)
    (by linarith) le_rfl
  rw [show a + 1 / 4 - a = 1 / 4 by ring] at sx
  rw [show a + 1 - (a + 3 / 4) = 1 / 4 by ring] at sy
  have hleft : -4 * B ≤ H1 x := by
    linarith only [sx, ha.2, (hH (a + 1 / 4) ⟨by linarith, by linarith⟩).1]
  have hright : H1 y ≤ 4 * B := by
    linarith only [sy, (hH (a + 1) ⟨by linarith, le_rfl⟩).2,
      (hH (a + 3 / 4) ⟨by linarith, by linarith⟩).1]
  have hgap : 1 / 2 ≤ y - x := by linarith only [hx.2, hy.1]
  have hxy : x < y := by linarith only [hgap]
  obtain ⟨z, hz, sz⟩ := mvt H1 H2 h2 hx.1.le hxy hy.2.le
  refine ⟨z, ⟨hx.1.le.trans hz.1.le, hz.2.le.trans hy.2.le⟩, ?_⟩
  rw [sz, div_le_iff₀ (sub_pos.mpr hxy)]
  linarith only [hleft, hright, hB, mul_le_mul_of_nonneg_left hgap hB]

#print axioms small_second

end Lemma01
end R28
end GoldbachBelowTwo.Hydra051.Independent
