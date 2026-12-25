import PHalf40
import ExcessSupply36
/-! Recover P12 from the strict rowwise excess on finitely many half-grid widths per level.
First pay for the other grid points, then transport the *full* estimate. No monotonicity
of the subtracted cap and no common choice of exceptional basis are needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.Bridge40
open WitnessMove Excess36

/-- After fixing ε and its uniform constant, only m=1,…,2q−1 can require input.
Even there, a row already below the cap contributes nothing. -/
def GridExcess : Prop := ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧
  ∀ q : ℕ, 1 ≤ q → ∀ m : ℕ, 0 < m → m < 2*q →
  let N := (m:ℝ)/2
  cap ε q N < (endpoint q N)^(7/32:ℝ) →
  ∀ a : Vector12 N, ∃ (B : Book) (hb : B.BasisAt q),
    excess ε q B hb a ≤ J * Excess36.price ε q N * ‖a‖^2

theorem grid_of_one (h : Cut34.OneCut) : GridExcess := by
  intro e he
  obtain ⟨J,hj,H⟩ := Excess36.restrict h e he
  refine ⟨J,hj,?_⟩
  intro q hq m hm _
  have lo : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  exact H q hq ((m:ℝ)/2) (by linarith)

/-- Supply local witnesses for all real widths. On every grid point X=E; after
transport, X is the endpoint of the left half-grid point, still with R=1. -/
theorem fill_grid (p : Local39) (floor : Floors) (grid : GridExcess) :
    ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → P12At C R ε q N := by
  intro e he
  obtain ⟨J,hj,H⟩ := grid e he
  obtain ⟨L,hl,G⟩ := ordinary p he
  have hjl := add_pos_of_pos_of_nonneg hj hl
  refine ⟨J+L,1,hjl,le_rfl,?_⟩
  intro q hq
  obtain ⟨_,A⟩ := p 1 one_pos
  obtain ⟨W,w,_⟩ := (A q hq (sigmaCusp q 1) (Or.inr rfl) 1 le_rfl (1/2) le_rfl 0).1
  have wr : W.Right q := fun i _ => (w.read i).faithful
  have wo := w.basis.canonical.full_onb w.basis.full
  have ws := series_of_right w.basis wr
  apply (p12_grid_iff hjl.le he.le).mpr
  intro m hm
  let N : ℝ := (m:ℝ)/2
  have lo : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hn : 1/2 ≤ N := by unfold N; linarith
  have hp : 0 < N := by linarith
  intro a
  have residual : ∃ (B : Book) (hb : B.BasisAt q),
      excess e q B hb a ≤ J * Excess36.price e q N * ‖a‖^2 := by
    rcases lt_or_ge (cap e q N) ((endpoint q N)^(7/32:ℝ)) with hs|hs
    · have hN := (strict_window hq hn he hs).2
      have hm' : (m:ℝ) < 2*(q:ℝ) := by unfold N at hN; linarith
      have hmq : m < 2*q := by exact_mod_cast hm'
      exact H q hq m hm hmq hs a
    · obtain ⟨D,ho,hf⟩ := floor q hq
      have hg : W.Gap := arch_iff.mp (bound150_iff.mp (bound150_of_onb w.basis ho hf))
      refine ⟨W,w.basis,?_⟩
      rw [vanish w.basis hg hs a]
      unfold Excess36.price
      positivity
  obtain ⟨B,hb,b⟩ := residual
  refine ⟨endpoint q N,_,_,by rw [one_mul],wo,ws,?_⟩
  refine (Cut34.mass hq hb wo ws hn a).trans_le ((split_mass (ε := e) hb a).trans ?_)
  have hs : cap e q N * (1+N^(1+e/2)/q) = Excess36.price e q N :=
    div_mul_cancel₀ _ (by positivity : (1+N^(1+e/2)/q : ℝ) ≠ 0)
  refine (add_le_add b (mul_le_mul_of_nonneg_left (G q hq N hn a B hb)
    (cap_nonneg hn))).trans ?_
  calc
    _ = (J+L)*Excess36.price e q N*‖a‖^2 := by
      rw [show cap e q N * (L * (1+N^(1+e/2)/q)*‖a‖^2) =
        L*(cap e q N * (1+N^(1+e/2)/q))*‖a‖^2 by ring, hs]
      ring
    _ ≤ _ := by unfold Excess36.price N; exact le_of_eq (by ring)

#print axioms grid_of_one
#print axioms fill_grid
end GoldbachBelowTwo.Hydra051.Bridge40
