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
namespace R20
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

namespace W12

open scoped FourierTransform SchwartzMap

/-- The frequency substitution in `Jacobian19.change_var` preserves integrability both ways. -/
theorem integrableOn_change_var_iff {r : ℝ} (hr : 0 < r) (P : ℝ → ℂ) :
    IntegrableOn (fun w : ℝ ↦ (Jacobian19.jac r w : ℂ) * P (Jacobian19.freq r w)) (Ioi 0) ↔
      Integrable P := by
  have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun w hw ↦ (Jacobian19.diff r w hw).hasDerivWithinAt) (Jacobian19.mono r).injOn P
  rw [Jacobian19.onto hr, integrableOn_univ] at h
  refine Iff.trans (integrableOn_congr_fun ?_ measurableSet_Ioi) h.symm
  intro w hw
  have hw' : 0 < w := hw
  have hj : 0 < Jacobian19.jac r w := by
    unfold Jacobian19.jac Jacobian19.lower
    positivity
  change (Jacobian19.jac r w : ℂ) * P (Jacobian19.freq r w) =
    |Jacobian19.jac r w| • P (Jacobian19.freq r w)
  rw [abs_of_pos hj, Complex.real_smul]

/-- The cutoff in the lift gives a Schwartz function for every real radius. -/
theorem integrable_four (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℝ) :
    Integrable (Orbital19.four g r) := by
  let f : 𝓢(ℝ, ℂ) := (Orbital19.compact g r).toSchwartzMap (Orbital19.smooth g hg r)
  have hf : (f : ℝ → ℂ) = Orbital19.lifted g r := rfl
  have ht : Integrable (⇑(𝓕 f : 𝓢(ℝ, ℂ))) (volume : Measure ℝ) := (𝓕 f : 𝓢(ℝ, ℂ)).integrable
  rw [SchwartzMap.fourier_coe, hf] at ht
  exact ht

/-- Integrability of the orbital transform after the positive-height substitution. -/
theorem integrableOn_four (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun w : ℝ ↦ (Jacobian19.jac r w : ℂ) *
      Orbital19.four g r (Jacobian19.freq r w)) (Ioi 0) :=
  (integrableOn_change_var_iff hr (Orbital19.four g r)).mpr (integrable_four g hg r)

#print axioms integrableOn_change_var_iff
#print axioms integrable_four
#print axioms integrableOn_four

end W12
end R20
end GoldbachBelowTwo.Hydra051.Independent
