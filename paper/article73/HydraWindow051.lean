import WindowBridge051
/- A smaller window suffices. Still a conditional theorem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
open Window
theorem exact_window051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaaSources) (ho : HolSources) (tr : Kuznetsov151)
    (di : SmallDI)
    (frames : ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
      ∃ (U : Maa) (K : HolData) (w : TwoM (table U K) z),
        Petersson (areaAt z) z K ∧
        (let A := table U K
         Block (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z |c.ml| δ ∧
         Block (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z |c.mr| δ ∧
         Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
         Block (hc17 A) (wh17 A) (rh17 A 1) z |c.hl| δ ∧
         Block (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z |c.hr| δ ∧
         Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  apply exact_matched051 grh hp bm ma ho tr (toEndpoint tr di)
  intro δ hd
  obtain ⟨c,H⟩ := frames δ hd
  refine ⟨⟨enlarge δ c.ml,enlarge δ c.mr,c.mp,enlarge δ c.hl,enlarge δ c.hr,c.hp⟩,?_⟩
  intro q hq
  obtain ⟨U,K,w,p,ml,mr,mp,hl,hr,hp'⟩ := H q hq
  exact ⟨U,K,w,p,toBand ml hq (Or.inl rfl) hd,toBand mr hq (Or.inr rfl) hd,mp,
    toBand hl hq (Or.inl rfl) hd,toBand hr hq (Or.inr rfl) hd,hp'⟩
end GoldbachBelowTwo.Hydra051
