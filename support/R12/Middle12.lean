import CutK12
import I26
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Bounds
open BesselPort214.Ord.T17Paper
def Middle : Prop :=
  ∃ C L : ℝ, ∀ (b : Bool) (X Y : ℝ), 0 < X → 0 < Y → C*Y < X →
    ∀ f : ℝ → ℂ, Test X Y f → ∀ t : ℝ, 0 < t → (b = true → 1 < t) →
      t ≤ 16 * max X (X/Y) →
      ‖BesselPort214.Ord.T17Paper.formula 0 b f t‖ ≤ L * ((1+|Real.log Y|)/(1+Y))

theorem both (b : Bool) {X Y t : ℝ} {f : ℝ → ℂ}
    (hy : 0 < Y) (hxy : Y ≤ X) (hf : BesselPort214.Ord.T17Paper.Test X Y f)
    (ht : 16 * max X 1 < t) :
    ‖BesselPort214.Ord.T17Paper.formula 0 b f t‖ ≤
        13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3) := by
  cases b
  · exact I12.kernels_tail_false hy hxy hf ht
  · exact I26.kernels_tail_true hy hxy hf ht

theorem decay {X Y t : ℝ} (hy : 0 < Y) (hxy : Y ≤ X) (ht : 16 * max X (X/Y) < t) :
    13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3) ≤ 52000 * ((1+|Real.log Y|)/(1+Y)) := by
  have hx := hy.trans_le hxy
  have h1 : 1 ≤ X/Y := (one_le_div hy).mpr hxy
  have hm := le_max_right X (X/Y)
  have u : X/Y ≤ t := by linarith
  have x : X ≤ t := by linarith [le_max_left X (X/Y)]
  have t1 := h1.trans u
  have tp := hx.trans_le x
  have r : t^2 ≤ t^(5/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le t1 (by norm_num)
  have v : X/t^3 ≤ 1/t^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul,show t^3 = t*t^2 by ring] using mul_le_mul_of_nonneg_right x (sq_nonneg t)
  have c : (X/Y)^2*(1+Y) ≤ 2*t^2 := by
    have e : (X/Y)*Y = X := div_mul_cancel₀ _ hy.ne'
    have h := mul_le_mul u x hx.le tp.le
    calc
      _ = (X/Y)^2 + X/Y*X := by
        linear_combination (X/Y) * e
      _ ≤ _ := by nlinarith [sq_le_sq₀ (by positivity : 0 ≤ X/Y) tp.le |>.mpr u]
  have w := add_le_add (one_div_le_one_div_of_le (by positivity) r) v
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 13000*(X/Y)^2)).trans ?_
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg (Real.log Y)) (sq_nonneg t)]

theorem middle : R10.Journal.Kernels ↔ Middle := by
  constructor
  · rintro ⟨M,_,a⟩
    exact ⟨M,M,fun b X Y hx hy e f hf t ht _ _ => (a b X Y hx hy e f hf t ht).1⟩
  rintro ⟨C,L,h⟩
  have aux (b : Bool) (X Y : ℝ) (hx : 0 < X) (hy : 0 < Y)
      (e : max C 1 * Y < X) (f : ℝ → ℂ) (hf : Test X Y f) (t : ℝ)
      (ht : 0 < t) (hs : b = true → 1 < t) :
      ‖BesselPort214.Ord.T17Paper.formula 0 b f t‖ ≤ max L 52000 * ((1+|Real.log Y|)/(1+Y)) := by
    have a := ((mul_le_mul_of_nonneg_right (le_max_right C 1) hy.le).trans_lt e).le
    rw [one_mul] at a
    rcases le_or_gt t (16*max X (X/Y)) with d|d
    · exact (h b X Y hx hy ((mul_le_mul_of_nonneg_right (le_max_left C 1) hy.le).trans_lt e)
        f hf t ht hs d).trans (mul_le_mul_of_nonneg_right (le_max_left L _) (by positivity))
    have r : 16 * max X 1 < t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl ((one_le_div hy).mpr a)) (by norm_num)) d
    exact ((both b hy a hf r).trans (decay hy a d)).trans
      (mul_le_mul_of_nonneg_right (le_max_right L _) (by positivity))
  refine reduced.mpr ⟨⟨max C 1,max L 52000,?_⟩,⟨max C 1,max L 52000,1,?_⟩,I26.printed3_true⟩
  · exact fun X Y hx hy e f hf t ht => aux false X Y hx hy e f hf t ht (by simp)
  · exact fun X Y hx hy e f hf t ht hs => aux true X Y hx hy e f hf t ht (fun _ => hs)

#print axioms both
#print axioms decay
#print axioms middle
end Bounds
end R12
end GoldbachBelowTwo.Hydra051.Independent
