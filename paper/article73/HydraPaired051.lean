import JointDiscrete051
/- One scalar trace limit at each test; no independent series assumptions. -/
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
open Window Paper39
open FixedP

/-- Equality is definitional: both choices are made from exactly the same
existence statement, before any loss, vector, or spectral cutoff. -/
theorem Paired151.sameBook (t : Paired151) (tr : Kuznetsov151) {q : ℕ} (hq : 1 ≤ q) :
    t.preBook hq = tr.refBook hq := rfl

theorem exact_paired051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i))
    (he : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H)
    (t : Paired151) (p39 : t.Bands)
    (wh : WindowGrowth.FixedWindows (t.recover hp me p39))
    (p12 : AtScale (t.recover hp me p39))
    (p38 : ∀ δ : ℝ, 0 < δ → ∃ C L : ℝ, 1 ≤ L ∧ ∀ z : ℕ, ∀ hz : 1 ≤ z,
      let A := t.preBook hz
      Single (mc17 (t.both hz).left.basis.discrete) (mW A) (fun i n => A.rho i 1 n) z |C| δ L ∧
      Single (hc17 A) (holWeight A) (holColumn (t.preM hz) (t.preH hz) 1) z |C| δ L) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_bhm051 grh hp bm me he (t.recover hp me p39)
    wh p12 p38 p39

#check @exact_paired051
#print axioms exact_paired051
end GoldbachBelowTwo.Hydra051
