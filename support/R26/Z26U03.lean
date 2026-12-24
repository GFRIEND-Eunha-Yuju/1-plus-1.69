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
namespace R26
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

theorem kernel_integral (N d : ℝ) (hd : d ≠ 0) (hN : 0 ≤ N) :
    (2 * (Real.pi : ℂ)) * (∫ x in Icc (-N) N,
      Complex.exp (((2 * Real.pi * x * d : ℝ) : ℂ) * Complex.I)) =
    (Complex.exp (((2 * Real.pi * N * d : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((2 * Real.pi * (-N) * d : ℝ) : ℂ) * Complex.I)) /
        ((d : ℂ) * Complex.I) := by
  have hle : -N ≤ N := (neg_nonpos.mpr hN).trans hN
  have hp : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc : 2 * (Real.pi : ℂ) * ((d : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hp (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero)
  have phase (x : ℝ) : ((2 * Real.pi * x * d : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * ((d : ℂ) * Complex.I) * (x : ℂ) := by
    push_cast
    ring
  simp_rw [phase]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    integral_exp_mul_complex hc, ← div_div, ← mul_div_assoc,
    mul_comm (2 * (Real.pi : ℂ)) (_ / _), div_mul_cancel₀ _ hp]

#print axioms kernel_integral

end Lemma03
end R26
end GoldbachBelowTwo.Hydra051.Independent
