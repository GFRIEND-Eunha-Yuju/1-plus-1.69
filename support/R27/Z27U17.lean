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
namespace R27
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

namespace Lemma17

theorem oscillation (f : ℝ → ℂ) (hf : MemLp f 2 R26.CollarR26.dx) (c : ℂ) (B : ℝ)
    (hb : ∀ᵐ x ∂R26.CollarR26.dx, ‖f x - c‖ ≤ B) :
    (∫ x, ‖f x - (∫ y, f y ∂R26.CollarR26.dx)‖^2 ∂R26.CollarR26.dx) ≤ B^2 := by
  let : IsProbabilityMeasure R26.CollarR26.dx :=
    ⟨by simp [R26.CollarR26.dx, Real.volume_Ioc]⟩
  let m := ∫ y, f y ∂R26.CollarR26.dx
  have hx : MemLp (fun x => f x - m) 2 R26.CollarR26.dx := hf.sub (memLp_const m)
  have hy : MemLp (fun _ : ℝ => m - c) 2 R26.CollarR26.dx := memLp_const _
  have hz : (∫ x, f x - m ∂R26.CollarR26.dx) = 0 := by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const m)]
    simp [integral_const, Measure.real, m]
  have ho : (∫ x, (f x - m) * conj (m - c) ∂R26.CollarR26.dx) = 0 := by
    rw [integral_mul_const, hz, zero_mul]
  have he := R25.Lemma09.mass_add hx hy ho
  simp only [sub_add_sub_cancel] at he
  calc
    (∫ x, ‖f x - m‖^2 ∂R26.CollarR26.dx)
        ≤ (∫ x, ‖f x - c‖^2 ∂R26.CollarR26.dx) := by
      rw [he]
      exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    _ ≤ (∫ _ : ℝ, B^2 ∂R26.CollarR26.dx) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _) ?_
      exact hb.mono fun x h => pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = B^2 := by simp [integral_const, Measure.real]

#print axioms oscillation

end Lemma17
end R27
end GoldbachBelowTwo.Hydra051.Independent
