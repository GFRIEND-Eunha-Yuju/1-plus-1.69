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
namespace Lemma17

theorem log_der {R : ℂ → ℂ} (hR : ContDiffOn ℝ ∞ R D18.U) (x u : ℝ) {w : ℝ}
    (hw : 0 < w) :
    HasDerivAt (fun v ↦ R (D18.xy x (w * Real.exp v)))
      (((w * Real.exp u : ℝ) : ℂ) * PlaneR28.dir Complex.I R (D18.xy x (w * Real.exp u))) u := by
  have hp : D18.xy x (w * Real.exp u) ∈ D18.U := by
    change 0 < (D18.xy x (w * Real.exp u)).im
    have him (y : ℝ) : (D18.xy x y).im = y := by simp [D18.xy]
    rw [him]
    exact mul_pos hw (Real.exp_pos u)
  have hr : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 (w * Real.exp u) := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' (w * Real.exp u)).ofReal_comp
  have hv : HasDerivAt (D18.xy x) Complex.I (w * Real.exp u) := by
    simpa only [one_mul] using! (hr.mul_const Complex.I).const_add (x : ℂ)
  have hf := ((hR.contDiffAt (D18.openU.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (w * Real.exp u) hv
  simpa only [Function.comp_def, Complex.real_smul] using!
    hf.scomp u ((Real.hasDerivAt_exp u).const_mul w)

#print axioms log_der

theorem one_log {F G : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F D18.U) (hG : ContDiffOn ℝ ∞ G D18.U)
    (x u : ℝ) {w : ℝ} (hw : 0 < w) :
    WeakR28.one F G Complex.I (D18.xy x (w * Real.exp u)) =
      (Real.exp (-u) : ℂ) *
        (F (D18.xy x (w * Real.exp u)) * conj (deriv (fun v ↦ G (D18.xy x (w * Real.exp v))) u) -
          deriv (fun v ↦ F (D18.xy x (w * Real.exp v))) u * conj (G (D18.xy x (w * Real.exp u)))) /
        (w : ℂ) := by
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have he : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  rw [WeakR28.one, (log_der hG x u hw).deriv, (log_der hF x u hw).deriv,
    map_mul, Complex.conj_ofReal, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp

#print axioms one_log

end Lemma17
end R29
end GoldbachBelowTwo.Hydra051.Independent
