import Orbital19
import Jacobian19
import Functional19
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
namespace Heights19

open Orbital19 Jacobian19
/-- The angular factor √(1+s²) from the hyperbolic measure has already
been moved into the input packet. The frequency variable is (w-u)/(2π). -/
def packet (g : ℝ → ℂ) (u w : ℝ) : ℂ :=
  (((w+u) / (2*Real.pi) : ℝ) : ℂ) *
    four g (2 * Real.sqrt (u*w)) ((w-u)/(2*Real.pi))

def phase (u w s : ℝ) : ℂ := Complex.exp ((((w-u)*s:ℝ):ℂ) * Complex.I)

def slice (B : ℝ → ℝ → ℂ) (r s : ℝ) : ℂ :=
  ∫ w in Ioi (0:ℝ), B (Jacobian19.lower r w) w * phase (Jacobian19.lower r w) w s / (w:ℂ)

def geometric (B : ℝ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s : ℝ, slice B (x / Real.sqrt (1+s^2)) s / (Real.sqrt (1+s^2):ℂ)

theorem root {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    2 * Real.sqrt (Jacobian19.lower r w * w) = r := by
  have h : Jacobian19.lower r w * w = (r/2)^2 := by unfold Jacobian19.lower;field_simp;ring
  rw [h,Real.sqrt_sq (by positivity)]
  ring

theorem slice_eq (g : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    slice (packet g) r s = recover g r s := by
  let P := fun ξ : ℝ =>
    Complex.exp (((2*Real.pi*(ξ*s):ℝ):ℂ)*Complex.I) * four g r ξ
  refine Eq.trans ?_ (Jacobian19.change_var hr P)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  have v : 0 < w := hw
  have h : 2*Real.pi*(Jacobian19.freq r w*s) = (w-Jacobian19.lower r w)*s := by
    unfold Jacobian19.freq; field_simp
  dsimp only [P,packet,phase]
  rw [root hr v,h]
  simp only [jac,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat, Jacobian19.freq]
  ring

theorem inverse (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {x : ℝ} (hx : 0 < x) :
    geometric (packet g) x = g x := by
  refine Eq.trans ?_ (Orbital19.right_inverse g hg x)
  apply integral_congr_ae
  filter_upwards with s
  rw [slice_eq g (show 0 < x / Real.sqrt (1+s^2) by positivity)]

#print axioms slice_eq
#print axioms inverse
open Grid19 Functional19
theorem shift_at {A : ℝ} (hA : 0 < A) {f : Tests} (hf : FoldPairs.test f)
    {j : ℕ} (hj : 0 < j) :
    geometric (packet (twist A f)) (A / (j:ℝ)) = 0 := by
  rw [inverse _ (twist_test _ hf).1 (by positivity),twist_zero hA f j hj]

theorem pulse_at {A : ℝ} (hA : 0 < A) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    geometric (packet (pulse hA j)) (A / (i:ℝ)) = if i = j then 1 else 0 := by
  rw [inverse _ (test_pulse hA hj).1 (by positivity),delta hA hj hi]

#print axioms shift_at
#print axioms pulse_at

end Heights19
end R19
end GoldbachBelowTwo.Hydra051.Independent
