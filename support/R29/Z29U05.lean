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
namespace Lemma05

/-- The Cartesian point in the upper half-plane chart. -/
def z (x y : ℝ) : ℂ := D18.xy x y

private theorem z_ne_zero (x y : ℝ) (hy : 0 < y) : z x y ≠ 0 := by
  have hp : 0 < (z x y).im := by simpa [z, D18.xy] using hy
  intro hz
  simp [hz] at hp

/-- On the upper unit semicircle, S reflects the real coordinate. -/
theorem reflect (x y : ℝ) (hy : 0 < y) (h : x ^ 2 + y ^ 2 = 1) :
    -(z x y)⁻¹ = z (-x) y := by
  apply mul_left_cancel₀ (z_ne_zero x y hy)
  rw [mul_neg, mul_inv_cancel₀ (z_ne_zero x y hy)]
  apply Complex.ext <;> simp [z, D18.xy] <;> linarith

private theorem ray_vel (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * z x y) (z x y) 0 := by
  have d : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
  simpa only [Complex.ofReal_one, one_mul] using d.ofReal_comp.mul_const (z x y)

/-- S reverses the radial direction at the reflected point. -/
theorem reflect_der (x y : ℝ) (hy : 0 < y) (h : x ^ 2 + y ^ 2 = 1) :
    HasDerivAt (fun t : ℝ ↦ -(((1 + t : ℝ) : ℂ) * z x y)⁻¹) (-(z (-x) y)) 0 := by
  have hn := z_ne_zero x y hy
  have d := ((ray_vel x y).inv (by simpa using hn)).neg
  have he : -(-z x y / z x y ^ 2) = (z x y)⁻¹ := by field_simp
  rw [← reflect x y hy h, neg_neg]
  simpa only [add_zero, Complex.ofReal_one, one_mul, he] using! d

/-- The radial derivative is the real-linear combination of the two coordinate derivatives. -/
theorem ray_der (F : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ F D18.U) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ F (((1 + t : ℝ) : ℂ) * z x y))
      ((x : ℂ) * PlaneR28.dir 1 F (z x y) + (y : ℂ) * PlaneR28.dir Complex.I F (z x y)) 0 := by
  have hz : z x y ∈ D18.U := by simpa [D18.U, z, D18.xy] using hy
  have df := ((hf.contDiffAt (D18.openU.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have lin (L : ℂ →L[ℝ] ℂ) :
      L (z x y) = (x : ℂ) * L 1 + (y : ℂ) * L Complex.I := by
    calc
      L (z x y) = L (x • (1 : ℂ) + y • Complex.I) := by simp [z, D18.xy, Complex.real_smul]
      _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  unfold PlaneR28.dir
  rw [← lin]
  exact df.comp_hasDerivAt_of_eq 0 (ray_vel x y) (by simp)

#print axioms reflect
#print axioms reflect_der
#print axioms ray_der

end Lemma05
end R29
end GoldbachBelowTwo.Hydra051.Independent
