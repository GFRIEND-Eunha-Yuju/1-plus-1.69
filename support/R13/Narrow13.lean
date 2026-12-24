import J17
import J18
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Strip
open BesselPort214.Ord.T17Paper

def Remaining : Prop :=
  ∃ C L : ℝ, ∀ (b : Bool) (X Y : ℝ), 0 < X → 0 < Y → C * Y < X →
    ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
      ∀ t : ℝ, 1 < t → t ≤ 16 * max X (X / Y) →
        (b = false → 1 < 8 * X) →
        (b = true → max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))) <
          Real.pi * t) →
        ‖formula 0 b f t‖ ≤ L * ((1 + |Real.log Y|) / (1 + Y))

theorem iff_middle : Bounds.Middle ↔ Remaining := by
  rw [J18.middle_iff]
  constructor
  · rintro ⟨C,L,r⟩
    exact ⟨C,L,fun b X Y hx hy d f hf t ht e _ a =>
      r b X Y hx hy d f hf t (by linarith) (fun _ => ht) e a⟩
  rintro ⟨C,L,r⟩
  obtain ⟨M,_,m⟩ := J17.formula_small_t
  obtain ⟨B,_,k⟩ := J17.formula_unit
  refine ⟨max C 1,max L (max M B),?_⟩
  intro b X Y hx hy d f hf t ht hs e a
  have hxy : Y ≤ X := by
    have z := (mul_le_mul_of_nonneg_right (le_max_right C 1) hy.le).trans_lt d
    linarith
  have c := (mul_le_mul_of_nonneg_right (le_max_left C 1) hy.le).trans_lt d
  have h0 : 0 ≤ (1 + |Real.log Y|) / (1 + Y) := by positivity
  cases b
  · rcases le_or_gt t 1 with u|u
    · exact (m X Y hy hxy f hf t ht u).trans (mul_le_mul_of_nonneg_right
        ((le_max_left M B).trans (le_max_right L _)) h0)
    rcases le_or_gt (8 * X) 1 with y|y
    · exact (k X Y hy hxy y f hf t ht).trans (mul_le_mul_of_nonneg_right
        ((le_max_right M B).trans (le_max_right L _)) h0)
    exact (r false X Y hx hy c f hf t u e (fun _ => y) a).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  · exact (r true X Y hx hy c f hf t (hs rfl) e (by simp) a).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)

theorem kernels_iff : R10.Journal.Kernels ↔ Remaining := Bounds.middle.trans iff_middle

#print axioms iff_middle
#print axioms kernels_iff
end Strip
end R13
end GoldbachBelowTwo.Hydra051.Independent
