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
namespace R23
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
namespace Part03

/-- One Whittaker mode against the scaled test function, with measure dy / y². -/
theorem integral (n : ℕ) (hn : 0 < n) (ν c : ℂ) (F : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), ((c * W0 ν (4 * Real.pi * n * y)) *
        ((Real.sqrt y : ℂ) * F (2 * Real.pi * n * y))) / (y : ℂ)^2) =
      2 * (Real.sqrt n : ℂ) * c * Opposite20.moment ν F := by
  let a : ℝ := 2 * Real.pi * n
  let d : ℂ := 2 * (Real.sqrt n : ℂ) * c
  let g (u : ℝ) := F u * besselK ν u / (u : ℂ)
  have ha : 0 < a := by unfold a; positivity
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  calc
    _ = ∫ y in Ioi (0 : ℝ), d * ((a : ℂ) * g (a * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      change 0 < y at hy
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have harg : 4 * Real.pi * n * y / 2 = a * y := by unfold a; ring
      have hr : Real.sqrt (4 * Real.pi * n * y / Real.pi) =
          2 * Real.sqrt n * Real.sqrt y := by
        have hp : 4 * Real.pi * n * y / Real.pi = (2 : ℝ)^2 * n * y := by
          apply (div_eq_iff Real.pi_ne_zero).mpr
          ring
        rw [hp, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      have hs : (Real.sqrt y : ℂ)^2 = (y : ℂ) := by
        exact_mod_cast Real.sq_sqrt hy.le
      simp only [W0, harg, hr, g, d, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [haC, hyC]
      rw [← hs]
      unfold a
      ring_nf
    _ = d * (∫ u in Ioi (0 : ℝ), g u) := by
      rw [integral_const_mul, integral_const_mul, integral_comp_mul_left_Ioi g 0 ha,
        mul_zero, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    _ = _ := rfl

#print axioms integral
end Part03
end R23
end GoldbachBelowTwo.Hydra051.Independent
