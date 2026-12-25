import Excess36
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
open Review207.Scalar216 (theta endpoint)
open Audit255.Paper12 (lhs lhs_eq)
namespace GoldbachBelowTwo.Hydra051.Excess36
open WitnessMove Cut34
variable {ε N : ℝ} {q : ℕ} {B : Book}

/-- Only the lower bound for one genuine complete basis is used here. -/
def Floors : Prop := ∀ q : ℕ, 1 ≤ q → ∃ D : Family,
  PeterssonONB q D ∧ (∀ i, 975/4096 ≤ D.ev i)

theorem vanish (hb : B.BasisAt q) (hg : B.Gap)
    (hs : (endpoint q N)^(7/32:ℝ) ≤ cap ε q N) (a : Vector12 N) :
    excess ε q B hb a = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hi' : B.ev i < 1/4 := by
    simpa only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hi
  have h : 2 * theta (B.ev i) ≤ 7/32 := by linarith [hg i hi']
  have hw := (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ endpoint q N from le_max_left _ _) h).trans hs
  unfold theta at hw
  rw [max_eq_right (sub_nonpos.mpr hw),zero_mul]

theorem split_mass (hb : B.BasisAt q) (a : Vector12 N) :
    Cut34.one q B hb a ≤ excess ε q B hb a +
      cap ε q N * (∑ i ∈ (B.fullList hb.discrete).E, atom q B a i) := by
  unfold Cut34.one excess
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (le_max_left _ _)) (sq_nonneg _)

theorem fill (p : Local39) (floor : Floors) (thin : Thin) (he : 0 < ε) :
    ∃ J : ℝ, 0 < J ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    ∃ (B : Book) (hb : B.BasisAt q), excess ε q B hb a ≤ J * price ε q N * ‖a‖^2 := by
  obtain ⟨J,hj,H⟩ := thin ε he
  refine ⟨J,hj,?_⟩
  intro z hz M hm a
  rcases lt_or_ge (cap ε z M) ((endpoint z M)^(7/32:ℝ)) with hs|hs
  · exact H z hz M hm hs a
  obtain ⟨_,G⟩ := p 1 one_pos
  obtain ⟨C,g,_⟩ := (G z hz (sigmaCusp z 1) (Or.inr rfl) 1 le_rfl (1/2) le_rfl 0).1
  obtain ⟨D,ho,hf⟩ := floor z hz
  have hg : C.Gap := arch_iff.mp (bound150_iff.mp (bound150_of_onb g.basis ho hf))
  refine ⟨C,g.basis,?_⟩
  rw [vanish g.basis hg hs a]
  have hp : 0 < M := by linarith
  unfold price
  positivity

/-- The paid mass is recovered with the same epsilon, uniformly in level and
vector. In particular no step assumes q*N ≥ 1. -/
theorem supply (p : Local39) (floor : Floors) (thin : Thin) : OneCut := by
  intro e he
  obtain ⟨J,hj,H⟩ := fill p floor thin he
  obtain ⟨L,hl,G⟩ := ordinary p he
  refine ⟨J+L,add_pos_of_pos_of_nonneg hj hl,?_⟩
  intro z hz M hm a
  obtain ⟨C,hc,h⟩ := H z hz M hm a
  refine ⟨C,hc,(split_mass (ε := e) hc a).trans ?_⟩
  have hp : 0 < M := by linarith
  have hs : cap e z M * (1+M^(1+e/2)/z) = price e z M :=
    div_mul_cancel₀ _ (by positivity : (1+M^(1+e/2)/z : ℝ) ≠ 0)
  refine (add_le_add h (mul_le_mul_of_nonneg_left (G z hz M hm a C hc)
    (cap_nonneg hm))).trans ?_
  calc
    _ = (J+L)*price e z M*‖a‖^2 := by
      rw [show cap e z M * (L * (1+M^(1+e/2)/z)*‖a‖^2) =
        L*(cap e z M * (1+M^(1+e/2)/z))*‖a‖^2 by ring, hs]
      ring
    _ ≤ _ := by unfold price; exact le_of_eq (by ring)

theorem equiv (p : Local39) (floor : Floors) : OneCut ↔ Thin :=
  ⟨restrict, supply p floor⟩

#print axioms vanish
#print axioms split_mass
#print axioms supply
#print axioms equiv
end GoldbachBelowTwo.Hydra051.Excess36
