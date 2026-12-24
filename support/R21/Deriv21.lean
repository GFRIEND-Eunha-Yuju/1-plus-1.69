import Uniform21
import S17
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
namespace R21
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
namespace Deriv21
open Phase21 Uniform21 Range21
open scoped FourierTransform

def wave (A : Phase21.E → ℝ → ℝ → ℂ) (k : ℤ) (u : ℝ) :=
  Cell17.twist u (Real.exp k) (A (Phase21.par k u))

theorem scaled_deriv {A : Phase21.E → ℝ → ℝ → ℂ} (h : Phase21.Smooth A)
    (hv : Phase21.Vanish A) {f : ℝ → ℂ} {k : ℤ} {u : ℝ} {c : ℂ}
    (he : ∀ z, c * f z = wave A k u z) (z : ℝ) :
    ((Phase21.scale k:ℂ) * c) * deriv f z = wave (nextAmp A) k u z := by
  have eq : wave A k u = fun x => c * f x := funext fun x => (he x).symm
  have d : (Phase21.scale k:ℂ) * deriv (wave A k u) z = wave (nextAmp A) k u z :=
    Cell17.mul_deriv_twist u (Real.exp k) (Phase21.scale k) (P := A (par k u))
      (Cell18.contDiff_fixed (P := A) h _) (hv _) z
  rw [eq,deriv_const_mul_field,← mul_assoc] at d
  exact d

theorem second {g : ℝ → ℂ} (hg : FoldPairs.test g) (k : ℤ) (u z : ℝ) :
    (Phase21.scale k:ℂ)^3 * iteratedDeriv 2 (Cellular21.seed (Heights19.packet g) k u) z =
     wave (nextAmp (nextAmp (amp g))) k u z := by
  have eq : ∀ y, (Phase21.scale k:ℂ) * Cellular21.seed (Heights19.packet g) k u y =
      wave (amp g) k u y := Phase21.identity g k u
  have a := scaled_deriv (smooth_amp hg) (vanish_amp g) eq
  have b := scaled_deriv (step_smooth (smooth_amp hg)) (step_vanish (vanish_amp g)) a z
  rw [show (2:ℕ) = 1 + 1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    pow_succ,sq,mul_assoc (Phase21.scale k:ℂ) (Phase21.scale k:ℂ)]
  exact b

theorem wave_eq (A : Phase21.E → ℝ → ℝ → ℂ) (k : ℤ) (u z : ℝ) :
    wave A k u z = 𝓕 (A (par k u) z) (Uniform21.freq k u z) := rfl

theorem both {g : ℝ → ℂ} (hg : FoldPairs.test g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℤ) (u : ℝ),
      a / Real.exp ((k:ℝ)+1) ≤ u → u ≤ b / Real.exp ((k:ℝ)-1) → ∀ z : ℝ, |z| ≤ 1/2 →
      ‖Cellular21.seed (Heights19.packet g) k u z‖ ≤ D * Phase21.scale k ^ 3 ∧
      ‖iteratedDeriv 2 (Cellular21.seed (Heights19.packet g) k u) z‖ ≤ D * Phase21.scale k ^ 3 := by
  obtain ⟨C,hC,h⟩ := Uniform21.decay (smooth_amp hg) (vanish_amp g) ha hab
  obtain ⟨D,hD,w⟩ := Uniform21.decay (step_smooth (step_smooth (smooth_amp hg)))
    (step_vanish (step_vanish (vanish_amp g))) ha hab
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro k u hl hu z hz
  have hp := ypos k
  have hle := yle k
  constructor
  · refine le_trans (h k u z hl hu hz _ ?_)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [← wave_eq, show wave (amp g) k u z = _ from (Phase21.identity g k u z).symm,
      norm_mul,Complex.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le hle (by decide : (3:ℕ) ≠ 0)) (norm_nonneg _)
  · refine le_trans (w k u z hl hu hz _ ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← wave_eq, ← second hg,norm_mul,norm_pow,Complex.norm_of_nonneg hp.le]
#print axioms second
#print axioms both
end Deriv21
end R21
end GoldbachBelowTwo.Hydra051.Independent
