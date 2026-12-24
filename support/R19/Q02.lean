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
namespace R19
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

namespace Q02

/-- Exact reciprocal phase, with the constant term removed. -/
def u (A x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A / x : ℝ) : ℂ)) - 1

/-- On the positive half-line the phase vanishes exactly at positive reciprocal harmonics. -/
theorem u_eq_zero_iff {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    u A x = 0 ↔ ∃ j : ℕ, 0 < j ∧ x = A / (j : ℝ) := by
  rw [u, sub_eq_zero, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hr : A / x = (n : ℝ) := by
      rw [← Complex.ofReal_inj, Complex.ofReal_intCast]
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (hn.trans (mul_comm _ _))
    have hpos : 0 < (n : ℝ) := hr ▸ div_pos hA hx
    have hnpos : 0 < n := by exact_mod_cast hpos
    refine ⟨n.toNat, by omega, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnpos.le, ← hr, div_div_cancel₀ hA.ne']
  · rintro ⟨j, _, hj⟩
    refine ⟨(j : ℤ), ?_⟩
    rw [hj, div_div_cancel₀ hA.ne', Complex.ofReal_natCast, Int.cast_natCast, mul_comm]

/-- Smoothness on the positive half-line holds for arbitrary real amplitude. -/
theorem contDiffAt_u (A : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (u A) x := by
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => A / t) x :=
    (contDiffAt_const (c := A)).div contDiffAt_id hx.ne'
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) (A / x) :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have hp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((A / t : ℝ) : ℂ)) x :=
    (contDiffAt_const (c := 2 * (Real.pi : ℂ) * Complex.I)).mul (hc.comp x hq)
  exact hp.cexp.sub (contDiffAt_const (c := (1 : ℂ)))

/-- Real derivative of the complex-valued phase. -/
theorem hasDerivAt_u (A : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u A)
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A / x : ℝ) : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * ((-A / x ^ 2 : ℝ) : ℂ))) x := by
  have hq : HasDerivAt (fun t : ℝ => A / t) (-A / x ^ 2) x := by
    simpa only [zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const x A).fun_div (hasDerivAt_id' x) hx.ne'
  exact (hq.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp.sub_const 1

/-- In particular, every positive zero is simple. -/
theorem deriv_u_ne_zero {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    deriv (u A) x ≠ 0 := by
  rw [(hasDerivAt_u A hx).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (neg_ne_zero.mpr hA.ne') (pow_ne_zero 2 hx.ne'))))

#print axioms u
#print axioms u_eq_zero_iff
#print axioms contDiffAt_u
#print axioms hasDerivAt_u
#print axioms deriv_u_ne_zero

end Q02
end R19
end GoldbachBelowTwo.Hydra051.Independent
