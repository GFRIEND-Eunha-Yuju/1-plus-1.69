import KSReal58
import PhaseAtom42

/-! The Maaß summability conjunct in `BridgeRoot61.books` uses only the left
band, the two expansions and the chart, with the root's own T24 and real gap.
This module does not import the root or use any trace or convergence input. -/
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
namespace GoldbachBelowTwo.Hydra051.SeriesSum62
open Transfer37 Bridge40

/-- Rotate the coefficient vector in the copy supplied by `Chart`, then
transfer each complete finite spectral cap back to the original table. -/
theorem right_pos {z : ℕ} [NeZero z] {F : Maa} {K : HolData} {M d : ℝ}
    (base : (table F K).BasisAt z)
    (ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d)
    (ch : Joint41.Chart z F K) (ej : Expansion F (sigmaCusp z 1)) :
    Band26 (mc17 base.discrete) (mW (table F K))
      (rm17 (table F K) (sigmaCusp z 1) false) z 1 M d := by
  have hz : 1 ≤ z := NeZero.pos z
  obtain ⟨G,L,hb,eg,_,hev,_,_,hr⟩ := ch
  have u : AtM (table F K) z (sigmaCusp z 1) := ⟨base,fun i => ej.read (base.pos i) K⟩
  have g : AtM (table G L) z (sigmaCusp z 1) := ⟨hb,fun i => eg.read (hb.pos i) L⟩
  have rot : Band26 (mc17 base.discrete) (mW (table F K))
      (rm17 (table G L) (sigmaCusp z 1) false) z z M d := by
    refine ma.separate_phase (u := fun _ => 1) (s := fun n => eAdd ((n : ℝ) / z))
      (fun _ => norm_one) (fun _ _ => e_unit _) ?_
    intro i n hn
    simp only [rm17, Review101.idx, Bool.false_eq_true, ite_false, Book.wh, one_mul]
    rw [PhaseAtom42.right_rho (K := K) (L := L) hr i hn, mul_div_assoc]
  have he : (table G L).ev = (table F K).ev := hev.symm
  have hw : mW (table G L) = mW (table F K) := by
    funext i
    rw [mW, mW, he]
  have hs (T : ℝ) : mc17 hb.discrete T = mc17 base.discrete T := by
    ext i
    simp only [mc17, Set.Finite.mem_toFinset, Set.mem_setOf_eq, he]
  intro T ht N hn a
  refine (u.cap g T N a).trans_le ?_
  have h := rot T ht N hn a
  rw [rate_eq hz (Or.inl rfl), ← hs T, ← hw] at h
  rw [rate_eq hz (Or.inr rfl)]
  exact h

/-- Both signed right bands with the original constants. Only the negative
sign uses the gap to package the original table for `negative_band`. -/
theorem right_band {z : ℕ} [NeZero z] {F : Maa} {K : HolData} {M d : ℝ}
    (base : (table F K).BasisAt z)
    (ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d)
    (ch : Joint41.Chart z F K) (ej : Expansion F (sigmaCusp z 1))
    (ks : KSReal58.RealGap) (b : Bool) :
    Band26 (mc17 base.discrete) (mW (table F K))
      (rm17 (table F K) (sigmaCusp z 1) b) z 1 M d := by
  have pos := right_pos base ma ch ej
  cases b
  · exact pos
  have hz : 1 ≤ z := NeZero.pos z
  have gap : (table F K).Gap := by
    intro i hi
    exact Review207.Scalar216.gap_iff_theta.mp
      (ks z hz _ _ (base.cusp i) (base.nz i) _ (base.pos i) hi (spec_sq _).symm)
  let page : Book.Page := ⟨table F K,base.discrete,gap⟩
  have hw : RightW (table F K) z := by
    intro i x
    exact ((wseries_iff (B := table F K) (i := i) _).mpr (ej.read (base.pos i) K) x).tsum_eq.symm
  exact negative_band (p := page) hz base hw pos

/-- Exact replacement for the first conjunct of the signed trace input. -/
theorem hm {z : ℕ} [NeZero z] {F : Maa} {K : HolData} {M d : ℝ}
    (base : (table F K).BasisAt z)
    (ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d)
    (ch : Joint41.Chart z F K) (ei : Expansion F 1) (ej : Expansion F (sigmaCusp z 1))
    (T24 : ∃ C G L H : ℝ,
      ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
      ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ks : KSReal58.RealGap) (b : Bool) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (h n : ℕ) (hh : 0 < h) (hn : 0 < n) :
    Summable (mBook (table F K) z b h n f (realLine false f 0)) := by
  have w : TwoM (table F K) z :=
    ⟨⟨base,fun i => ei.read (base.pos i) K⟩,⟨base,fun i => ej.read (base.pos i) K⟩⟩
  have tail := ((annulus_of_lemma24 (page_of_whole T24).lemma24).cover b hf hc hs).2
  exact w.absolute w ma (right_band base ma ch ej ks b) tail hh hn (realLine false f 0)

#check @hm
#print axioms right_pos
#print axioms right_band
#print axioms hm
end GoldbachBelowTwo.Hydra051.SeriesSum62
