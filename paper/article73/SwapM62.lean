import PrintedRoot62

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
namespace GoldbachBelowTwo.Hydra051.SwapM62
open Transfer37 Bridge40

/-- Both sums use the bands of the original table. The replacement table needs only
its basis and its expansions at the two charts, with no matching of row indices. -/
theorem total {q : ℕ} [NeZero q] {F : Maa} {K : HolData} {M d : ℝ}
    (base : (table F K).BasisAt q)
    (ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) q q M d)
    (ch : Joint41.Chart q F K) (ei : Expansion F 1) (ej : Expansion F (sigmaCusp q 1))
    (T24 : ∃ C G L H : ℝ,
      ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
      ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ks : KSReal58.RealGap) (b : Bool) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (h n : ℕ) (hh : 0 < h) (hn : 0 < n)
    (G : Maa) (L : HolData) (gb : (table G L).BasisAt q)
    (gi : Expansion G 1) (gj : Expansion G (sigmaCusp q 1)) :
    (∑' i, mBook (table F K) q b h n f (realLine false f 0) i) =
      ∑' i, mBook (table G L) q b h n f (realLine false f 0) i := by
  have u : TwoM (table F K) q :=
    ⟨⟨base, fun i ↦ ei.read (base.pos i) K⟩, ⟨base, fun i ↦ ej.read (base.pos i) K⟩⟩
  have w : TwoM (table G L) q :=
    ⟨⟨gb, fun i ↦ gi.read (gb.pos i) L⟩, ⟨gb, fun i ↦ gj.read (gb.pos i) L⟩⟩
  have r := SeriesSum62.right_band base ma ch ej ks b
  have tail := ((annulus_of_lemma24 (page_of_whole T24).lemma24).cover b hf hc hs).2
  have a := u.absolute u ma r tail hh hn (realLine false f 0)
  have dG := w.absolute u ma r tail hh hn (realLine false f 0)
  exact u.total w hh hn a dG

#check @total
#print axioms total
end GoldbachBelowTwo.Hydra051.SwapM62
