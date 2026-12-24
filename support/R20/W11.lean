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

namespace W11

/-- Positive inverse coordinate for the R19 frequency at radius `r > 0`. -/
def w (r ξ : ℝ) : ℝ :=
  Real.sqrt ((Real.pi * ξ) ^ 2 + (r / 2) ^ 2) + Real.pi * ξ

/-- Companion coordinate, equal to `Jacobian19.lower r (w r ξ)` for `r > 0`. -/
def u (r ξ : ℝ) : ℝ :=
  Real.sqrt ((Real.pi * ξ) ^ 2 + (r / 2) ^ 2) - Real.pi * ξ

theorem w_pos {r : ℝ} (hr : 0 < r) (ξ : ℝ) : 0 < w r ξ := by
  have h : (Real.pi * ξ) ^ 2 < (Real.pi * ξ) ^ 2 + (r / 2) ^ 2 :=
    lt_add_of_pos_right _ (by positivity)
  unfold w
  linarith only [Real.neg_sqrt_lt_of_sq_lt h]

theorem u_pos {r : ℝ} (hr : 0 < r) (ξ : ℝ) : 0 < u r ξ := by
  apply sub_pos.mpr
  exact Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))

theorem u_mul_w (r ξ : ℝ) : u r ξ * w r ξ = (r / 2) ^ 2 := by
  rw [u, w, mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
  ring

theorem two_sqrt_u_mul_w {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    2 * Real.sqrt (u r ξ * w r ξ) = r := by
  rw [u_mul_w, Real.sqrt_sq (by positivity)]
  ring

theorem w_sub_u (r ξ : ℝ) : w r ξ - u r ξ = 2 * Real.pi * ξ := by
  unfold w u
  ring

theorem lower_w {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    Jacobian19.lower r (w r ξ) = u r ξ := by
  have hw := w_pos hr ξ
  unfold Jacobian19.lower
  apply (div_eq_iff (by positivity)).mpr
  calc
    r ^ 2 = 4 * (u r ξ * w r ξ) := by rw [u_mul_w]; ring
    _ = u r ξ * (4 * w r ξ) := by ring

theorem freq_w {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    Jacobian19.freq r (w r ξ) = ξ := by
  rw [Jacobian19.freq, lower_w hr, w_sub_u, mul_div_cancel_left₀ _ (by positivity)]

theorem w_freq {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    w r (Jacobian19.freq r x) = x :=
  (Jacobian19.mono r).injOn (w_pos hr _) hx (freq_w hr _)

theorem u_freq {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    u r (Jacobian19.freq r x) = Jacobian19.lower r x := by
  rw [← lower_w hr, w_freq hr hx]

#print axioms w_pos
#print axioms u_pos
#print axioms u_mul_w
#print axioms two_sqrt_u_mul_w
#print axioms w_sub_u
#print axioms lower_w
#print axioms freq_w
#print axioms w_freq
#print axioms u_freq

end W11
end R20
end GoldbachBelowTwo.Hydra051.Independent
