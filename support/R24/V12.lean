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

namespace Unit12

theorem rot (M : SL2R) (z : ℍ) (hc : ent M 1 0 ≠ 0) :
    ((ent M 1 0 : ℂ) * conj (z : ℂ) + ↑(ent M 1 1)) /
      ((ent M 1 0 : ℂ) * (z : ℂ) + ↑(ent M 1 1)) =
    R27.cayley ((z.re + ent M 1 1 / ent M 1 0) / z.im) := by
  have hc' : (ent M 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
  rw [R27.cayley, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_div]
  symm
  rw [← mul_div_mul_left _ _ (mul_ne_zero hc' hy), ← z.re_add_im]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1 <;> field_simp <;> ring

theorem rot_zero (M : SL2R) (z : ℍ) (hc : ent M 1 0 = 0) :
    ((ent M 1 0 : ℂ) * conj (z : ℂ) + ↑(ent M 1 1)) /
      ((ent M 1 0 : ℂ) * (z : ℂ) + ↑(ent M 1 1)) = 1 := by
  have hd : (ent M 1 0 : ℂ) * (z : ℂ) + ↑(ent M 1 1) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ M) z
  apply (div_eq_iff hd).mpr
  simp [hc]

#print axioms rot
#print axioms rot_zero

end Unit12
end R24
end GoldbachBelowTwo.Hydra051.Independent
