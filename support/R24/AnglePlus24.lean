import V12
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
namespace R24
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
namespace AnglePlus24
open R17.Orbital
variable {q n : ℕ} [NeZero q] {g : ℝ → ℂ}
def rot (M : SL2R) (z : ℍ) : ℂ :=
  ((ent M 1 0 : ℂ) * conj (z : ℂ) + ↑(ent M 1 1)) /
    ((ent M 1 0 : ℂ) * (z : ℂ) + ↑(ent M 1 1))
def angular (g : ℝ → ℂ) (u w : ℝ) (a : ℂ) :=
  ∑' p : ℤ, Positive20.angularCoeff g u w p * a^p
def atom (n : ℕ) (g : ℝ → ℂ) (M : SL2R) (z : ℍ) :=
  (↑(Real.sqrt (M • z).im * Real.sqrt z.im) : ℂ) *
    angular g (2 * Real.pi * (M • z).im) (2 * Real.pi * n * z.im) (rot M z) *
    (eAdd (M • z).re * eAdd (-(n:ℝ) * z.re))
def full (q : ℕ) [NeZero q] (n : ℕ) (g : ℝ → ℂ) (z : ℍ) :=
  ∑' i : Null22.Left q, atom n g (Null22.realM i) z
def strip (q : ℕ) [NeZero q] (n : ℕ) (g : ℝ → ℂ) :=
  ∫ y in Ioi (0:ℝ), (∫ x in Ico (0:ℝ) 1, full q n g (Strip22.point x y)) / (y:ℂ)^2
def kernel (g : ℝ → ℂ) (x s w : ℝ) :=
  N12.η ((1/2:ℝ) * Real.log (w / Jacobian19.lower (x / Real.sqrt (1+s^2)) w)) *
    (N12.η s * g x)
def profile (n : ℕ) (g : ℝ → ℂ) (y c t : ℝ) :=
  (c:ℂ)⁻¹ * kernel g (Profile22.line n c) (t/y) (2*Real.pi*n*y)
theorem zero (n : ℕ) (hg : FoldPairs.test g) (M : SL2R) (hc : ent M 1 0 = 0) (z : ℍ) :
    atom n g M z = 0 := by
  simp only [atom,rot,Unit12.rot_zero M z hc,angular,one_zpow,mul_one,
    (Positive20.diagonal hg _ _).tsum_eq,mul_zero,zero_mul]
theorem rot_same (A B : SL2R) (z : ℍ) {u : ℝ} (hu : u ≠ 0)
    (a : ent A 1 0 = u * ent B 1 0) (b : ent A 1 1 = u * ent B 1 1) :
    rot A z = rot B z := by
  simp only [rot,a,b,Complex.ofReal_mul,mul_assoc,← mul_add]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hu)
#print axioms zero
#print axioms rot_same
end AnglePlus24
end R24
end GoldbachBelowTwo.Hydra051.Independent
