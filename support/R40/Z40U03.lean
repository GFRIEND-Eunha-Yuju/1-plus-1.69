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
namespace R40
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
namespace Lemma03
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem polar (x y : ℂ) (a b : ℝ)
    (h : ∀ r : ℂ, a + ‖r‖ ^ 2 * b + 2 * (r * x).re =
      a + ‖r‖ ^ 2 * b + 2 * (r * y).re) : x = y := by
  have hr (r : ℂ) : (r * x).re = (r * y).re :=
    mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (add_left_cancel (h r))
  apply Complex.ext
  · simpa only [one_mul] using hr 1
  · simpa [Complex.mul_re] using hr Complex.I

#print axioms polar

theorem mass_add (q : ℕ) [NeZero q] (U V : ℍ → ℂ)
    (hu : MemLp U 2 (areaAt q)) (hv : MemLp V 2 (areaAt q)) (r : ℂ) :
    Parse23.mass q (fun z => U z + r * V z) =
      Parse23.mass q U + ‖r‖ ^ 2 * Parse23.mass q V +
        2 * (r * (∫ z, V z * conj (U z) ∂areaAt q)).re := by
  have hcross : Integrable (fun z => r * (V z * conj (U z))) (areaAt q) :=
    (hv.integrable_mul hu.star).const_mul r
  have hsum : Integrable (fun z => ‖U z‖ ^ 2 + ‖r‖ ^ 2 * ‖V z‖ ^ 2) (areaAt q) :=
    hu.norm.integrable_sq.add (hv.norm.integrable_sq.const_mul (‖r‖ ^ 2))
  have expand (z : ℍ) : ‖U z + r * V z‖ ^ 2 =
      ‖U z‖ ^ 2 + ‖r‖ ^ 2 * ‖V z‖ ^ 2 + 2 * RCLike.re (r * (V z * conj (U z))) := by
    change _ = _ + 2 * (r * (V z * conj (U z))).re
    rw [← mul_assoc r, ← mul_pow, ← norm_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold Parse23.mass
  simp_rw [expand]
  rw [integral_add hsum (hcross.re.const_mul 2),
    integral_add hu.norm.integrable_sq (hv.norm.integrable_sq.const_mul (‖r‖ ^ 2)),
    integral_const_mul (‖r‖ ^ 2), integral_const_mul (2 : ℝ), integral_re hcross,
    integral_const_mul r]
  rfl

#print axioms mass_add

end Lemma03
end R40
end GoldbachBelowTwo.Hydra051.Independent
