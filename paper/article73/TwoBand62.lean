import PtBook62

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve

namespace GoldbachBelowTwo.Hydra051.Cut59

/-- Both cusps have the same price. Only the constants are uniform; the book
may depend on the cusp, spectral cutoff, dyadic scale and test vector. -/
def TwoBand62 : Prop := ∀ d : ℝ, 0 < d → ∃ M P : ℝ, 0 < M ∧ 0 < P ∧
  ∀ q : ℕ, 0 < q → ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ Y : ℝ, 1 ≤ Y → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
  ∃ (G : Maa) (L : HolData) (gb : (table G L).BasisAt q),
    Expansion G σ ∧ Petersson (areaAt q) q L ∧
    Audit236.energy (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) σ false) N a ≤
      M * (Y^2 + N^(1+d)/q) * l2sq N a ∧
    Audit236.energy (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) σ) N a ≤
      P * (Y^2 + N^(1+d)/q) * l2sq N a

/-- Convert each sector at the selected cusp without transporting between cusps. -/
theorem local39_of_two62 (s : TwoBand62) : WitnessMove.Local39 := by
  intro d hd
  obtain ⟨M, P, _, _, levels⟩ := s d hd
  let c := max (4*M) (4*Real.pi*P)
  refine ⟨c, ?_⟩
  intro q hq σ hs Y hy N hn a
  obtain ⟨G, L, gb, eg, pl, em, eh⟩ := levels q hq σ hs Y hy N hn a
  have g : AtM (table G L) q σ := ⟨gb, fun i ↦ eg.read (gb.pos i) L⟩
  have hN : 0 < N := by linarith
  have hl : 0 ≤ l2sq N a := by unfold l2sq; positivity
  have cost {x u C : ℝ} (hu : 0 ≤ u) (huC : u*C ≤ c)
      (hx : x ≤ C * (Y^2 + N^(1+d)/q) * l2sq N a) :
      u*x ≤ |c| * (Y^2 + N^(1+d)/q) * l2sq N a := by
    refine (mul_le_mul_of_nonneg_left hx hu).trans ?_
    rw [← mul_assoc u, ← mul_assoc u]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (huC.trans (le_abs_self c)) (by positivity)) hl
  constructor
  · refine ⟨table G L, g, ?_⟩
    exact (WitnessMove.scaleM22 g Y N hn a).trans_le
      (cost (by norm_num : (0 : ℝ) ≤ 4) (le_max_left (4*M) (4*Real.pi*P)) em)
  · refine ⟨G, L, pl, ?_⟩
    exact (WitnessMove.scaleH22 G L σ Y N hn a).trans_le
      (cost (by positivity : (0 : ℝ) ≤ 4*Real.pi) (le_max_right (4*M) (4*Real.pi*P)) eh)

#check TwoBand62
#check local39_of_two62
#print axioms local39_of_two62
end GoldbachBelowTwo.Hydra051.Cut59
