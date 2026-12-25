import PrintedRoot62
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Estimate62
variable {q : ℕ} {F G : Maa} {K L : HolData} {M d : ℝ}

/-- Finite quadratic forms at infinity. The source book may be chosen afresh
for each test, band and spectral cutoff. No uniform enumeration is used. -/
theorem energy_eq (hq : 0 < q) (base : (table F K).BasisAt q) (ei : Expansion F 1)
    (pe : Petersson (areaAt q) q K) (gb : (table G L).BasisAt q) (gi : Expansion G 1)
    (pl : Petersson (areaAt q) q L) (Y N : ℝ) (a : ℕ → ℂ) :
    energy (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) N a =
    energy (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) 1 false) N a ∧
    energy (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) N a =
    energy (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) 1) N a := by
  have u : AtM (table F K) q 1 := ⟨base,fun i => ei.read (base.pos i) K⟩
  have w : AtM (table G L) q 1 := ⟨gb,fun i => gi.read (gb.pos i) L⟩
  exact ⟨u.cap w Y N a,(pe.frame (charts hq).1 F).cap (pl.frame (charts hq).1 G) Y N a⟩

#print axioms energy_eq
end GoldbachBelowTwo.Hydra051.Estimate62
