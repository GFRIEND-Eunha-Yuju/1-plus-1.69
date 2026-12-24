import PairedR41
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
namespace R42
open R41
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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

variable {q : ℕ} [NeZero q]

/-- The positive q-coefficient is the intrinsic column times the T17 factor. -/
theorem scale (w : Bool) (k : ℕ) (hk : Even k) (h2 : 2 ≤ k)
    {H : HolData} (a : B2.AreaHol q H) (i : Fin (H.dim k)) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (slashH (TwoCusps.chart q w) k (H.form k i))) =
    psiQ k (H.form k i) (TwoCusps.chart q w) n * holoScale k n := by
  simp only [psiQ, Int.toNat_natCast]
  exact (div_mul_cancel₀ _ (B7.scale_ne k hn)).symm

#print axioms scale

/-- Prescribing a normalized column is equivalent to prescribing its q-coefficient. -/
theorem scale_iff (w : Bool) (k : ℕ) (hk : Even k) (h2 : 2 ≤ k)
    {H : HolData} (a : B2.AreaHol q H) (i : Fin (H.dim k)) (n : ℕ) (hn : 0 < n) (c : ℂ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (slashH (TwoCusps.chart q w) k (H.form k i))) = c * holoScale k n ↔
    psiQ k (H.form k i) (TwoCusps.chart q w) n = c := by
  rw [scale w k hk h2 a i n hn]
  exact ⟨fun h => mul_right_cancel₀ (B7.scale_ne k hn) h, fun h => congrArg (· * holoScale k n) h⟩

#print axioms scale_iff

open Matrix in
private theorem horizontal_of_cusp {σ : SL2R} {k : ℕ} {f : ℍ → ℂ}
    (hf : IsHoloCuspForm q k f) (hs : IsScalingMatrix q σ)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k f)) =
      ∫ u in (0 : ℝ)..1, 1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n *
        slashH σ k f ⟨u + t * Complex.I, by simpa using ht⟩ := by
  obtain ⟨F, rfl⟩ := hf
  let G := CuspForm.translate F (SpecialLinearGroup.toGL σ)
  have he : (G : ℍ → ℂ) = slashH σ k F :=
    (CuspForm.coe_translate _ _).trans (slash_as_translate _ _ _)
  rw [← he]
  simpa only [Complex.ofReal_one, div_one, one_mul] using
    ModularFormClass.qExpansion_coeff_eq_intervalIntegral G one_pos (chart_period hs) n ht

/-- In both charts, integrate at any positive height over one full period. -/
theorem horizontal (w : Bool) (k : ℕ) (hk : Even k) (h2 : 2 ≤ k)
    {H : HolData} (a : B2.AreaHol q H) (i : Fin (H.dim k)) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (slashH (TwoCusps.chart q w) k (H.form k i))) =
      ∫ u in (0 : ℝ)..1, 1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n *
        slashH (TwoCusps.chart q w) k (H.form k i) ⟨u + t * Complex.I, by simpa using ht⟩ := by
  let K : Weights false := ⟨k, hk, h2, rfl⟩
  have hf : IsHoloCuspForm q k (H.form k i) := ((B2.hol_of_area a) K).cusp i
  have hs : IsScalingMatrix q (TwoCusps.chart q w) := by
    cases w
    · exact (charts (NeZero.pos q)).1
    · exact B7.scalingW (NeZero.pos q)
  exact horizontal_of_cusp hf hs n ht

#print axioms horizontal

end Lemma04
end R42
end GoldbachBelowTwo.Hydra051.Independent
