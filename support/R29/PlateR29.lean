import FloorR29
import Z29U21
import Z29U22
import Z29U23
import Z29U24
import Z29U26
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
namespace R29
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
namespace PlateR29
open GeoR29
def domain (Y : ℝ) := {w : ℍ | w ∈ ModularGroup.fd ∧ w.im ≤ Y}
theorem compact (Y : ℝ) : IsCompact (domain Y) :=
  ModularGroup.isCompact_truncatedFundamentalDomain Y
theorem pull (Y : ℝ) :
    {p : ℝ × ℝ | D18.xy p.1 p.2 ∈ (fun w : ℍ => (w:ℂ)) '' domain Y} =
    {p : ℝ × ℝ | p.1 ∈ GeoR29.arc ∧ p.2 ∈ Icc (GeoR29.base p.1) Y} := by
  ext p
  change (D18.xy p.1 p.2 ∈ (fun w : ℍ => (w:ℂ)) '' domain Y) ↔ _
  constructor
  · rintro ⟨w,hw,he⟩
    have hh := (Lemma21.mem_fd_iff_re_im Y w).mp hw
    change ((w:ℂ).re ∈ GeoR29.arc ∧ (w:ℂ).im ∈ Icc (GeoR29.base (w:ℂ).re) Y) at hh
    change (w : ℂ) = _ at he
    rw [he] at hh
    simpa [D18.xy] using hh
  · intro h
    change p.1 ∈ GeoR29.arc ∧ p.2 ∈ Icc (GeoR29.base p.1) Y at h
    have hp := (FloorR29.bpos p.1 h.1).trans_le h.2.1
    have hi : 0 < (D18.xy p.1 p.2).im := by simpa [D18.xy] using hp
    refine ⟨⟨D18.xy p.1 p.2,hi⟩, (Lemma21.mem_fd_iff_re_im Y _).mpr ?_, rfl⟩
    change (D18.xy p.1 p.2).re ∈ GeoR29.arc ∧
      (D18.xy p.1 p.2).im ∈ Icc (GeoR29.base (D18.xy p.1 p.2).re) Y
    simpa only [D18.xy,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_im,Complex.mul_I_re,neg_zero,add_zero,zero_add] using h

theorem integrate {H : ℍ → ℂ} (hH : Continuous H) {Y : ℝ} (hy : 1 ≤ Y) :
    (∫ w in domain Y, H w) = GeoR29.volumeTile (WeakR28.up H) Y := by
  have a := (Lemma22.area_on (D:=domain Y) (H:=H) (compact Y).measurableSet
    (Lemma24.integrable_indicator_truncated hH Y)).2
  have hm : MeasurableSet ((fun w : ℍ => (w:ℂ)) '' domain Y) :=
    (Lemma24.isCompact_truncated_image Y).measurableSet
  rw [a,integral_indicator hm,
    Lemma26.setIntegral_xy, pull]
  exact Lemma23.rectangle_volume (Lemma24.continuousOn_density hH) hy
#print axioms pull
#print axioms integrate
end PlateR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
