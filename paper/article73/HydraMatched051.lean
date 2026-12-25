import HydraSources051
import GapMatch051
/-! A source-level reduction using the original trace book for the spectral
floor. Parseval gives spectral inclusion; no auxiliary gap book is required.
The seven analytic antecedents are unchanged. -/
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

theorem matched_basis (ma : MaaSources) (tr : Kuznetsov151) :
    MaassRays ∧ (∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B) := by
  constructor
  · intro q hq
    obtain ⟨D,r,hD,he,_,hs,hb⟩ := ma q hq
    exact ⟨D,hD,he,msparse_of_K D r hs hb⟩
  · intro q hq
    obtain ⟨D,_,hD,_,hf,_,_⟩ := ma q hq
    exact tr.gap_of_onb_match hq hD hf

theorem exact_matched051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaaSources) (ho : HolSources) (tr : Kuznetsov151)
    (di : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (D : Family) (r : ℕ → ℤ → ℂ) (u : ℝ),
          PeterssonONB q D ∧ SeriesDI q D r ∧ 2*u ≤ 1 ∧
          lhs D r (endpoint q N) a ≤
            C * ((q:ℝ)*N)^ε * (2:ℝ)^(2*u) * (1+N/q) * ‖a‖^2)
    (frames : ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
      ∃ (U : Maa) (K : HolData) (w : TwoM (table U K) z),
        Petersson (areaAt z) z K ∧
        (let A := table U K
         Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
         Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
         Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
         Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨em,gap⟩ := matched_basis ma tr
  exact exact_rays051 grh hp bm em (source_holo ho) tr gap di frames

#print axioms exact_matched051
end GoldbachBelowTwo.Hydra051
