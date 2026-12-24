import GeoR29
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
namespace Lemma24

/-- The planar image of the closed fundamental domain cut off at height `Y`. -/
theorem isCompact_truncated_image (Y : ℝ) :
    IsCompact (((↑) : ℍ → ℂ) '' {w : ℍ | w ∈ ModularGroup.fd ∧ w.im ≤ Y}) :=
  (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe

#print axioms isCompact_truncated_image

/-- The hyperbolic area density is continuous throughout the upper half-plane. -/
theorem continuousOn_density {H : ℍ → ℂ} (hH : Continuous H) :
    ContinuousOn (fun z : ℂ ↦ H (UpperHalfPlane.ofComplex z) / (z.im : ℂ) ^ 2) D18.U := by
  have hc : ContinuousOn UpperHalfPlane.ofComplex D18.U := by
    apply UpperHalfPlane.ofComplex.continuousOn.mono
    rw [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  refine (hH.comp_continuousOn' hc).div
    ((Complex.continuous_ofReal.comp Complex.continuous_im).pow 2).continuousOn ?_
  intro z hz
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (show 0 < z.im from hz).ne')

#print axioms continuousOn_density

/-- Continuity in the form used for the family of truncations at heights at least one. -/
theorem continuousOn_density_ge_one {H : ℍ → ℂ} (hH : Continuous H) :
    ∀ Y : ℝ, 1 ≤ Y →
      ContinuousOn (fun z : ℂ ↦ H (UpperHalfPlane.ofComplex z) / (z.im : ℂ) ^ 2) D18.U :=
  fun _ _ ↦ continuousOn_density hH

#print axioms continuousOn_density_ge_one

/-- The density restricted by the planar truncation indicator is integrable for every height. -/
theorem integrable_indicator_truncated {H : ℍ → ℂ} (hH : Continuous H) (Y : ℝ) :
    Integrable ((((↑) : ℍ → ℂ) '' {w : ℍ | w ∈ ModularGroup.fd ∧ w.im ≤ Y}).indicator
      (fun v : ℂ ↦ H (UpperHalfPlane.ofComplex v) / (v.im : ℂ) ^ 2)) := by
  have hK := isCompact_truncated_image Y
  apply (integrable_indicator_iff hK.measurableSet).mpr
  refine ContinuousOn.integrableOn_compact hK ((continuousOn_density hH).mono ?_)
  rintro _ ⟨w, _, rfl⟩
  exact w.im_pos

#print axioms integrable_indicator_truncated

end Lemma24
end R29
end GoldbachBelowTwo.Hydra051.Independent
