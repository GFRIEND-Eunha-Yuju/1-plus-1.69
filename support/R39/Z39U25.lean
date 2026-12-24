import StripR39
import Z39U09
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
namespace R39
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
namespace Lemma25
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 RepR39
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Frequent arbitrarily small errors to a second candidate suffice for L¹ uniqueness. -/
theorem l1_freq {f : ℕ → ℝ → ℂ} {g h : ℝ → ℂ}
    (hf : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (hh : IntegrableOn h (Ioi (0 : ℝ)))
    (h1 : Tendsto (fun i ↦ ∫ y in Ioi (0 : ℝ), ‖f i y - g y‖) atTop (𝓝 0))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, (∫ y in Ioi (0 : ℝ), ‖f i y - h y‖) < ε) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] h := by
  unfold IntegrableOn at hf hg hh
  let d := ∫ y in Ioi (0 : ℝ), ‖g y - h y‖
  have hgh := (hg.sub' hh).norm
  have hd : d = 0 := by
    by_contra hne
    have hnonneg : 0 ≤ d := integral_nonneg fun y ↦ norm_nonneg (g y - h y)
    have hhalf := half_pos (lt_of_le_of_ne hnonneg (Ne.symm hne))
    obtain ⟨i, hih, hig⟩ :=
      ((h2 _ hhalf).and_eventually (h1.eventually (gt_mem_nhds hhalf))).exists
    have hfg := ((hf i).sub' hg).norm
    have hfh := ((hf i).sub' hh).norm
    have hbound : d ≤ (∫ y in Ioi (0 : ℝ), ‖f i y - g y‖) +
        (∫ y in Ioi (0 : ℝ), ‖f i y - h y‖) := by
      rw [← integral_add hfg hfh]
      refine integral_mono hgh (hfg.add hfh) fun y ↦ ?_
      simpa only [dist_eq_norm] using dist_triangle_left (g y) (h y) (f i y)
    exact (not_lt_of_ge hbound) ((add_lt_add hig hih).trans_eq (add_halves d))
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ norm_nonneg (g y - h y)) hgh).mp hd
  filter_upwards [hae] with y hy
  exact sub_eq_zero.mp (norm_eq_zero.mp hy)

#print axioms l1_freq

/-- Two L¹ limits on the positive half-line agree almost everywhere there. -/
theorem l1_unique {f : ℕ → ℝ → ℂ} {g h : ℝ → ℂ}
    (hf : ∀ i, IntegrableOn (f i) (Ioi (0 : ℝ)))
    (hg : IntegrableOn g (Ioi (0 : ℝ))) (hh : IntegrableOn h (Ioi (0 : ℝ)))
    (h1 : Tendsto (fun i ↦ ∫ y in Ioi (0 : ℝ), ‖f i y - g y‖) atTop (𝓝 0))
    (h2 : Tendsto (fun i ↦ ∫ y in Ioi (0 : ℝ), ‖f i y - h y‖) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] h := by
  exact l1_freq hf hg hh h1 fun ε hε ↦ (h2.eventually (gt_mem_nhds hε)).frequently

#print axioms l1_unique

end Lemma25
end R39
end GoldbachBelowTwo.Hydra051.Independent
