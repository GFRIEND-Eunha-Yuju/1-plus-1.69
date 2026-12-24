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
namespace R32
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

namespace PlaneR32
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open R26.FourierR26
variable (P : ι → ι → ℝ → ℂ) (j l : ι) (t : ℝ)
def value (x : ℝ) := delta j l * FourierR26.osc x t + P j l t * FourierR26.osc (-x) t
def slope (x : ℝ) := ((t:ℂ) * Complex.I) *
  (delta j l * FourierR26.osc x t - P j l t * FourierR26.osc (-x) t)
def wave0 (x : ℝ) := (Real.exp (Real.pi*x) : ℂ) * value P j l t x

theorem d1 (x : ℝ) :
    HasDerivAt (value P j l t) (2*(Real.pi:ℂ) * slope P j l t x) x := by
  have h := ((R27.Lemma19.osc_deriv t x).const_mul (delta j l)).add
    ((R27.Lemma19.osc_deriv_neg t x).const_mul (P j l t))
  convert h using 1
  · rfl
  unfold slope
  ring
theorem d2 (x : ℝ) :
    HasDerivAt (slope P j l t) (-(2*(Real.pi:ℂ)) * (t:ℂ)^2 * value P j l t x) x := by
  have h := (((R27.Lemma19.osc_deriv t x).const_mul (delta j l)).sub
    ((R27.Lemma19.osc_deriv_neg t x).const_mul (P j l t))).const_mul ((t:ℂ)*Complex.I)
  convert h using 1
  · rfl
  unfold value
  ring_nf
  rw [Complex.I_sq]
  ring
private theorem rescale_deriv {f : ℝ → ℂ} {z : ℂ} {u : ℝ}
    (h : HasDerivAt f (2 * (Real.pi : ℂ) * z) (u / (2 * Real.pi))) :
    HasDerivAt (fun v : ℝ ↦ f (v / (2 * Real.pi))) z u := by
  have hπ : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hd := h.scomp (h := fun v : ℝ ↦ v / (2 * Real.pi)) u
    ((hasDerivAt_id' u).div_const (2 * Real.pi))
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, one_div, inv_mul_cancel_left₀ hπ] at hd
  exact hd

theorem value_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ value P j l t (v / (2 * Real.pi)))
      (slope P j l t (u / (2 * Real.pi))) u :=
  rescale_deriv (d1 P j l t (u / (2 * Real.pi)))

theorem slope_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ slope P j l t (v / (2 * Real.pi)))
      (-(↑(t ^ 2) : ℂ) * value P j l t (u / (2 * Real.pi))) u := by
  apply rescale_deriv
  simpa only [Complex.ofReal_pow, neg_mul, mul_neg, mul_assoc] using
    d2 P j l t (u / (2 * Real.pi))

def wave (P : ι → ι → ℝ → ℂ) (j l : ι) (t : ℝ) : FieldFn :=
  fun u _ => value P j l t (u/(2*Real.pi))
def fieldSlope (P : ι → ι → ℝ → ℂ) (j l : ι) (t : ℝ) : FieldFn :=
  fun u _ => slope P j l t (u/(2*Real.pi))

@[local fun_prop] theorem embed : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) :=
  Complex.ofRealCLM.contDiff
theorem smooth : FieldR28.Smooth (wave P j l t) := by
  unfold FieldR28.Smooth Function.uncurry wave value FourierR26.osc
  fun_prop
theorem hor : FieldR28.X (wave P j l t) = (fun _ _ => 0) := by
  funext u x
  exact (dhor (smooth P j l t) u x).unique (hasDerivAt_const x _)
theorem vert : FieldR28.U (wave P j l t) = fieldSlope P j l t := by
  funext u x
  exact (du (smooth P j l t) u x).unique (value_deriv P j l t u)
theorem pde : FieldR28.PDE (wave P j l t) (t^2) := by
  intro u x
  have h1 := du (su (smooth P j l t)) u x
  rw [vert] at h1
  have h2 := dhor (sx (smooth P j l t)) u x
  rw [hor] at h2
  have hz : FieldR28.X (fun _ _ => 0) u x = 0 := h2.unique (hasDerivAt_const x (0:ℂ))
  rw [vert,hor,hz,mul_zero,zero_sub,← neg_mul]
  exact h1.unique (slope_deriv P j l t u)
#print axioms smooth
#print axioms hor
#print axioms vert
#print axioms pde
#print axioms d1
#print axioms d2
#print axioms value_deriv
#print axioms slope_deriv

end PlaneR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
