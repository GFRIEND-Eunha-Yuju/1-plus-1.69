import PrintedRoot62

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Audit236
open Z216.Fold.Print.T17 (mc17 rm17 hc17 wh17 rh17 charts)

namespace GoldbachBelowTwo.Hydra051.SwapPt62
open Cut59 (PointNeed)

/-- Transfer only the Maaß point bound, at the same positive frequency and cutoff.
No relation between the two holomorphic tables is required. -/
theorem maa {q h : ℕ} {A d Y : ℝ} {F G : Maa} {K L : HolData}
    (hh : 0 < h) (base : (table F K).BasisAt q) (ei : Expansion F 1)
    (gb : (table G L).BasisAt q) (gi : Expansion G 1)
    (p : PointNeed A d Y q h (7/64)
      (Audit236.point (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) 1 false))) :
    PointNeed A d Y q h (7/64)
      (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) := by
  have u : AtM (table F K) q 1 := ⟨base, fun i ↦ ei.read (base.pos i) K⟩
  have v : AtM (table G L) q 1 := ⟨gb, fun i ↦ gi.read (gb.pos i) L⟩
  intro test
  exact (AtM.point u v Y hh).trans_le (p test)

/-- Transfer only the holomorphic point bound in the common Petersson measure.
No Maaß basis or Maaß expansion is required. -/
theorem hol {q h : ℕ} {A d Y : ℝ} {F G : Maa} {K L : HolData}
    (hq : 0 < q) (hh : 0 < h) (pe : Petersson (areaAt q) q K)
    (pl : Petersson (areaAt q) q L)
    (p : PointNeed A d Y q h 0
      (Audit236.point (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) 1))) :
    PointNeed A d Y q h 0
      (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1)) := by
  have u := pe.frame (charts hq).1 F
  have v := pl.frame (charts hq).1 G
  intro test
  exact (Framed.point u v Y hh).trans_le (p test)

#check maa
#check hol
#print axioms maa
#print axioms hol

end GoldbachBelowTwo.Hydra051.SwapPt62
