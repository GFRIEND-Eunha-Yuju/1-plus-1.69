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
namespace Lemma16
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Frequent small exceptional sets transfer the norm bound to the L² limit. -/
theorem weak {q : ℕ} [NeZero q] (Y : ℕ → ℍ → ℂ) (hy : ∀ n, MemLp (Y n) 2 (areaAt q))
    (x : Lp ℂ 2 (areaAt q)) (h : Tendsto (fun n => (hy n).toLp (Y n)) atTop (𝓝 x))
    (F : ℍ → ℂ) (hf : MemLp F 2 (areaAt q))
    (d : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, (areaAt q).real {z | ‖Y n z‖ + ε < ‖F z‖} < ε) :
    ∀ᵐ z ∂areaAt q, ‖F z‖ ≤ ‖x z‖ := by
  -- Outer measure bounds do not require measurability of F.
  clear hf
  letI : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
  have hm : TendstoInMeasure (areaAt q) Y atTop (⇑x) :=
    (tendstoInMeasure_of_tendsto_Lp h).congr_left fun n => (hy n).coeFn_toLp
  have hnull (δ : ℝ) (hδ : 0 < δ) :
      areaAt q {z | ‖x z‖ + δ < ‖F z‖} = 0 := by
    let A := {z | ‖x z‖ + δ < ‖F z‖}
    change areaAt q A = 0
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm ?_ measureReal_nonneg
    by_contra! hpos
    let ε := min (δ / 2) ((areaAt q).real A / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hpos)
    have hεδ : ε ≤ δ / 2 := min_le_left _ _
    have hεA : ε ≤ (areaAt q).real A / 2 := min_le_right _ _
    have hc := tendstoInMeasure_iff_measureReal_norm.mp hm (δ / 2) (half_pos hδ)
    obtain ⟨n, hn, hx⟩ := ((d ε hε).and_eventually (hc.eventually (gt_mem_nhds hε))).exists
    change (areaAt q).real {z | δ / 2 ≤ ‖Y n z - x z‖} < ε at hx
    have hsub : A ⊆ {z | ‖Y n z‖ + ε < ‖F z‖} ∪ {z | δ / 2 ≤ ‖Y n z - x z‖} := by
      intro z hz
      change ‖x z‖ + δ < ‖F z‖ at hz
      change ‖Y n z‖ + ε < ‖F z‖ ∨ δ / 2 ≤ ‖Y n z - x z‖
      by_cases he : δ / 2 ≤ ‖Y n z - x z‖
      · exact Or.inr he
      left
      have htri := norm_add_le (Y n z - x z) (x z)
      rw [sub_add_cancel] at htri
      linarith only [htri, hz, lt_of_not_ge he, hεδ]
    have hbound := (measureReal_mono (μ := areaAt q) hsub).trans (measureReal_union_le _ _)
    linarith only [hbound, hn, hx, hεA]
  have hu : areaAt q (⋃ n : ℕ, {z | ‖x z‖ + 1 / ((n : ℝ) + 1) < ‖F z‖}) = 0 :=
    measure_iUnion_null fun n => hnull _ (by positivity)
  apply ae_iff.mpr
  refine measure_mono_null ?_ hu
  intro z hz
  change ¬ ‖F z‖ ≤ ‖x z‖ at hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hz))
  exact mem_iUnion.mpr ⟨n, by
    change ‖x z‖ + 1 / ((n : ℝ) + 1) < ‖F z‖
    linarith only [hn]⟩

#print axioms weak

end Lemma16
end R38
end GoldbachBelowTwo.Hydra051.Independent
