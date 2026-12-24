import Range21
import S13
import S16
import S18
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
namespace Uniform21
open scoped FourierTransform
open Phase21 Range21

def nextAmp := Cell18.step Phase21.Y Phase21.V

theorem step_smooth {A : Phase21.E → ℝ → ℝ → ℂ} (h : Phase21.Smooth A) :
    Phase21.Smooth (nextAmp A) := Cell18.contDiff_step (P := A) h ycd vcd

theorem step_vanish {A : Phase21.E → ℝ → ℝ → ℂ} (h : Phase21.Vanish A) :
    Phase21.Vanish (nextAmp A) := Cell18.step_eq_zero Phase21.Y Phase21.V (P := A) h

theorem uniform {A : Phase21.E → ℝ → ℝ → ℂ} (h : Phase21.Smooth A)
    (hv : Phase21.Vanish A) (b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Range21.domain b, ∀ z : ℝ, |z| ≤ 1/2 → ∀ ξ : ℝ,
      (1 + |ξ|^6) * ‖𝓕 (A p z) ξ‖ ≤ M := by
  let P : Phase21.E × ℝ → ℝ → ℂ := fun q v => A q.1 q.2 v
  have sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Phase21.E × ℝ) × ℝ => P z.1 z.2) := by
    have t : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : (Phase21.E × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) := by fun_prop
    exact ContDiff.comp h t
  obtain ⟨M,hM,w⟩ := Cell13.uniform_fourier_decay (P := P)
    ((Range21.compact b).prod (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2))) sm
    (fun q => hv q.1 q.2)
  exact ⟨M,hM,fun p hp z hz => w (p,z) ⟨hp,abs_le.mp hz⟩⟩

def freq (k : ℤ) (u z : ℝ) := (Real.exp (k:ℝ) * Real.exp (4*z) - u)/(2 * Real.pi)

theorem decay {A : Phase21.E → ℝ → ℝ → ℂ} (h : Phase21.Smooth A)
    (hv : Phase21.Vanish A) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (u z : ℝ),
      a / Real.exp ((k:ℝ)+1) ≤ u → u ≤ b / Real.exp ((k:ℝ)-1) → |z| ≤ 1/2 →
      ∀ s : ℂ, Phase21.scale k ^ 3 * ‖s‖ ≤ ‖𝓕 (A (par k u) z) (freq k u z)‖ →
      ‖s‖ ≤ C * Phase21.scale k ^ 3 := by
  obtain ⟨M,hM,H⟩ := uniform h hv b
  obtain ⟨c,hc,G⟩ := Cell16.exists_uniform_exp_gap_lower_bound ha hab
  refine ⟨M/c,div_pos hM hc,?_⟩
  intro k u z hl hu hz s hs
  have uw := (div_pos ha (Real.exp_pos ((k:ℝ)+1))).le.trans hl
  have d := G k u z hl hu hz
  rw [Real.exp_add (k:ℝ) (4*z)] at d
  exact Range21.decay_of_bound (x := freq k u z) (Range21.ypos k) hc d (norm_nonneg s)
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 + |freq k u z|^6)).trans
      (H (par k u) (Range21.membership uw hu) z hz _))
#print axioms decay
#print axioms step_smooth
end Uniform21
end R21
end GoldbachBelowTwo.Hydra051.Independent
