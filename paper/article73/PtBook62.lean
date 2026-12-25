import SplitRoot62

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Audit236
open Geo208.BookSieve (rhs27)
open Z216.Fold.Print.T17 (mc17 rm17 hc17 wh17 rh17)

namespace GoldbachBelowTwo.Hydra051.Cut59

/-- The two pairs of bounds from T17, Lemmas 2.7 and 2.8, may use unrelated
bases even for the same test. Only the four constants are uniform in q, h, Y. -/
def PtBook62 : Prop := ∀ d : ℝ, 0 < d → ∃ A B C D : ℝ,
  ∀ q : ℕ, 0 < q → ∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
  (∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
    Expansion F 1 ∧ Petersson (areaAt q) q K ∧
    Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h ≤
      rhs27 A d Y q 1 q h ∧
    Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h ≤
      rhs27 B d Y q 1 q h) ∧
  (∃ (G : Maa) (L : HolData) (gb : (table G L).BasisAt q),
    Expansion G 1 ∧ Petersson (areaAt q) q L ∧
    Audit236.point (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) 1 false) h ≤
      C * ((q : ℝ)*h*Y)^d * Y^2 * (h : ℝ)^(2*(7/64) : ℝ) ∧
    Audit236.point (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) 1) h ≤
      D * ((q : ℝ)*h*Y)^d * Y^2)

/-- Apply both bounds to the smaller point value. Only if it is the second
value do we need to transport the resulting `PointNeed` back to the first. -/
private theorem combine_points62 {q h : ℕ} {A C d Y θ : ℝ} {V W : ℕ → ℝ}
    (hy : 1 ≤ Y) (right : V h ≤ rhs27 A d Y q 1 q h)
    (high : W h ≤ C * ((q : ℝ)*h*Y)^d * Y^2 * (h : ℝ)^(2*θ))
    (move : PointNeed (max A C) d Y q h θ W → PointNeed (max A C) d Y q h θ V) :
    PointNeed (max A C) d Y q h θ V := by
  have hY : 0 < Y := zero_lt_one.trans_le hy
  have r : V h ≤ rhs27 (max A C) d Y q 1 q h := by
    refine right.trans ?_
    unfold rhs27
    exact mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity)
  have s : W h ≤ max A C * ((q : ℝ)*h*Y)^d * Y^2 * (h : ℝ)^(2*θ) := by
    refine high.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity)
  rcases le_total (V h) (W h) with e | e
  · exact point_of_two r (e.trans s)
  · exact move (point_of_two (e.trans r) s)

/-- Keep the 2.7 frame, transferring the 2.8 estimates independently by sector. -/
theorem points_of_book62 (books : PtBook62) : Points62 := by
  intro d hd
  obtain ⟨A, B, C, D, levels⟩ := books d hd
  refine ⟨max A C, max B D, ?_⟩
  intro q hq h hh Y hy
  obtain ⟨⟨F, K, base, ei, pe, rm, rh⟩, ⟨G, L, gb, gi, pl, sm, sh⟩⟩ := levels q hq h hh Y hy
  refine ⟨F, K, base, ei, pe, ?_, ?_⟩
  · exact combine_points62 (θ := 7/64) hy rm sm (SwapPt62.maa hh base ei gb gi)
  · refine combine_points62 (C := D) (θ := 0) hy rh ?_
      (SwapPt62.hol (F := F) (G := G) hq hh pe pl)
    simpa only [mul_zero, Real.rpow_zero, mul_one] using sh

#check PtBook62
#check points_of_book62
#print axioms points_of_book62

end GoldbachBelowTwo.Hydra051.Cut59
