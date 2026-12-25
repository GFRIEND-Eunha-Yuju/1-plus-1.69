import FixedPascadi051
/- P on the two charts of the reference basis. The hypothesis of a common
   witness is discharged, not the analytic inequalities themselves. -/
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
theorem exact_fixed_p051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaaSources) (ho : HolSources) (tr : Kuznetsov151)
    (p12 : AtScale tr)
    (p38 : ∀ δ : ℝ, 0 < δ → ∃ C L : ℝ, 1 ≤ L ∧ ∀ z : ℕ, ∀ hz : 1 ≤ z,
      let A := tr.refBook hz
      Single (mc17 (tr.basis hz).discrete) (mW A) (fun i n => A.rho i 1 n) z |C| δ L ∧
      Single (hc17 A) (holWeight A) (holColumn (tr.refM hz) (tr.refH hz) 1) z |C| δ L)
    (p39 : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ z : ℕ, ∀ hz : 1 ≤ z, ∀ σ : SL2R,
      σ = 1 ∨ σ = sigmaCusp z 1 →
      let A := tr.refBook hz
      Band (mc17 (tr.basis hz).discrete) (mW A) (fun i n => A.rho i σ n) z |C| δ ∧
      Band (hc17 A) (holWeight A) (holColumn (tr.refM hz) (tr.refH hz) σ) z |C| δ) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  refine exact_short051 grh hp bm ma ho tr (residual tr p12) ?_
  intro d hd
  obtain ⟨C,L,hL,H⟩ := p38 d hd
  obtain ⟨D,F⟩ := p39 d hd
  refine ⟨⟨D,D,FixedP.enlarge C d L,D,D,FixedP.enlarge C d L⟩,?_⟩
  intro q hq
  obtain ⟨m,h⟩ := H q hq
  obtain ⟨ml,hl⟩ := F q hq 1 (Or.inl rfl)
  obtain ⟨mr,hr⟩ := F q hq (sigmaCusp q 1) (Or.inr rfl)
  exact ⟨tr.refM hq,tr.refH hq,(tr.refFrames hq).1,(tr.refFrames hq).2,ml,mr,
    FixedP.maass hq hd hL (tr.basis hq) m,hl,hr,FixedP.holo hq hd hL h⟩

#print axioms exact_fixed_p051
end GoldbachBelowTwo.Hydra051
