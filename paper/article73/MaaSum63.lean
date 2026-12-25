import PYRoot62

/-! The Maaß summability clause of `Cut59.PY62` on its own fixed table.
Use the two positive-frequency sieves separately, without changing cusps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000

noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)

namespace GoldbachBelowTwo.Hydra051.MaaSum63
open Cut59 Transfer37 Bridge40

/-- At either cusp, transfer the complete closed cap for each test vector separately.
The source table may depend on every parameter; only the constant is shared. -/
theorem positive_bands {z : ℕ} [NeZero z] {B : Book} (sieve : TwoBand62) (u : TwoM B z) :
    ∃ M : ℝ, Band26 (mc17 u.left.basis.discrete) (mW B) (rm17 B 1 false) z z M 1 ∧
      Band26 (mc17 u.left.basis.discrete) (mW B) (rm17 B (sigmaCusp z 1) false) z 1 M 1 := by
  have hz : 1 ≤ z := NeZero.pos z
  obtain ⟨M, _, _, _, levels⟩ := sieve 1 one_pos
  have pos (σ : SL2R) (hσ : σ = 1 ∨ σ = sigmaCusp z 1) (w : ℕ) (hw : w = z ∨ w = 1)
      (atB : AtM B z σ) :
      Band26 (mc17 u.left.basis.discrete) (mW B) (rm17 B σ false) z w M 1 := by
    intro Y hy N hn a
    obtain ⟨G, L, gb, eg, _, em, _⟩ := levels z hz σ hσ Y hy N hn a
    have g : AtM (table G L) z σ := ⟨gb, fun i ↦ eg.read (gb.pos i) L⟩
    rw [rate_eq hz hw]
    exact (atB.cap g Y N a).trans_le em
  exact ⟨M, pos 1 (Or.inl rfl) z (Or.inl rfl) u.left,
    pos (sigmaCusp z 1) (Or.inr rfl) 1 (Or.inr rfl) u.right⟩

/-- No trace identity, choice of companion table, or convergence hypothesis is needed. -/
theorem hm
    (T24 : ∃ C G L H : ℝ,
      ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
      ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (sieve : TwoBand62)
    (ks : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧
      ∀ i : ℕ, B.ev i < 1/4 → Real.sqrt (1/4 - B.ev i) ≤ 7/64)
    {z : ℕ} [NeZero z] {F : Maa} {K : HolData} (base : (table F K).BasisAt z)
    (ei : Expansion F 1) (ej : Expansion F (sigmaCusp z 1))
    (b : Bool) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (h n : ℕ) (hh : 0 < h) (hn : 0 < n) :
    Summable (mBook (table F K) z b h n f (realLine false f 0)) := by
  have u : TwoM (table F K) z :=
    ⟨⟨base, fun i ↦ ei.read (base.pos i) K⟩, ⟨base, fun i ↦ ej.read (base.pos i) K⟩⟩
  obtain ⟨M, left, pos⟩ := positive_bands sieve u
  have right : Band26 (mc17 base.discrete) (mW (table F K))
      (rm17 (table F K) (sigmaCusp z 1) b) z 1 M 1 := by
    cases b
    · exact pos
    have hz : 1 ≤ z := NeZero.pos z
    have gap : (table F K).Gap := by
      intro i hi
      exact Review207.Scalar216.gap_iff_theta.mp
        (KSReal58.of_book_rows62 ks z hz _ _ (base.cusp i) (base.nz i) _ (base.pos i) hi
          (spec_sq _).symm)
    let page : Book.Page := ⟨table F K, base.discrete, gap⟩
    have hw : RightW (table F K) z := by
      intro i x
      exact ((wseries_iff (B := table F K) (i := i) _).mpr (u.right.read i) x).tsum_eq.symm
    exact negative_band (p := page) hz base hw pos
  have tail := ((annulus_of_lemma24 (page_of_whole T24).lemma24).cover b hf hc hs).2
  exact u.absolute u left right tail hh hn (realLine false f 0)

#check @hm
#print axioms positive_bands
#print axioms hm
end GoldbachBelowTwo.Hydra051.MaaSum63
