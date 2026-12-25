import RawPacket59
import Mathlib.NumberTheory.ArithmeticFunction.Misc
/-! Level-uniform arithmetic majorant for the regular and final local rows.
The uncontrolled global input is still the automorphic identification, not
an axiom in this file. In particular the last phase can depend on other primes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open Finset
open scoped Classical
namespace GoldbachBelowTwo.Hydra051.RawProduct59
open RawLocal59 RawFourier59 RawPacket59

/-- Local contribution multiplied by p^(2a). -/
def genuine (p a m : ℕ) [NeZero p] (z : ℂ) : ℝ :=
  (p:ℝ)^a * total p a m (a-1) + ‖packet p a m z‖^2

theorem local_bound {p a m : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    {z : ℂ} (hz : ‖z‖ = 1) : genuine p a m z ≤ (mass p a (m.factorization p):ℝ) := by
  rw [genuine, total_rows hp hm _ (by omega), mass, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  exact add_le_add_right (packet_bound hp ha hm hz) _

def cut (q p : ℕ) := (q.factorization p + 1) / 2
def D (q : ℕ) := ∏ p ∈ q.primeFactors, p^(cut q p)
def major (q m : ℕ) := ∏ p ∈ q.primeFactors, mass p (q.factorization p) (m.factorization p)

lemma factor {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (h : ℕ) :
    mass p a h * p^((a+1)/2) ≤
      (a+1) * (h+1)^2 * p^min h ((a+1)/2) * (p^a)^2 := by
  have h₀ : mass p a h ≤ (a+1) * ((h+1)^2 * p^(2*a-loss a h)) := by
    apply (Nat.mul_le_mul_left_iff hp).mp
    rw [← Nat.mul_assoc p (a+1)]
    apply (mass_bound hp ha h).trans
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; have := Nat.mul_pos hp ha; omega)
  apply (Nat.mul_le_mul_right _ h₀).trans
  rw [← Nat.mul_assoc (a+1), Nat.mul_assoc, ← pow_add, Nat.mul_assoc _ (p^min _ _), ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hp
  have := root_discount a h
  unfold loss at *
  omega

lemma missed {m p : ℕ} (h : p ∉ m.primeFactors) : m.factorization p = 0 := by
  rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at h

lemma partial_tau (s : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (∏ p ∈ s, (m.factorization p + 1)) ≤ m.divisors.card := by
  rw [Nat.card_divisors hm.ne', prod_subset (s₁ := m.primeFactors) (s₂ := s ∪ m.primeFactors)
    (f := fun p => m.factorization p + 1) subset_union_right (fun p _ hn => by rw [missed hn, Nat.zero_add])]
  exact prod_le_prod_of_subset_of_one_le subset_union_left fun _ _ _ => Nat.succ_pos _

lemma partial_dvd (s : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (∏ p ∈ s, p^(m.factorization p)) ∣ m := by
  have e : m = ∏ p ∈ s ∪ m.primeFactors, p^(m.factorization p) :=
    (Nat.prod_primeFactors_pow_factorization hm.ne').trans
      (prod_subset subset_union_right (fun p _ hn => by rw [missed hn, pow_zero]))
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ subset_union_left) (dvd_of_eq e.symm)

lemma D_fits {q : ℕ} (hq : 0 < q) : q ∣ D q ^ 2 ∧ D q ∣ q := by
  constructor
  · apply dvd_trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hq.ne'))
    rw [D, ← prod_pow]
    apply prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul, cut]
    exact pow_dvd_pow _ (by omega)
  · apply dvd_trans _ (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hq.ne').symm)
    exact prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow _ (by unfold cut; omega))

lemma q_exp {p q : ℕ} (hp : p ∈ q.primeFactors) : 0 < q.factorization p :=
  Nat.pos_of_ne_zero (by rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp)

theorem major_bound {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    major q m * D q ≤ q.divisors.card * m.divisors.card^2 * m.gcd (D q) * q^2 := by
  have hp : 0 < D q := Nat.pos_of_dvd_of_pos (D_fits hq).2 hq
  have hg : (∏ p ∈ q.primeFactors, p^min (m.factorization p) (cut q p)) ≤ m.gcd (D q) := by
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp)
    apply Nat.dvd_gcd
    · apply dvd_trans _ (partial_dvd q.primeFactors hm)
      exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (min_le_left _ _)
    · exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (min_le_right _ _)
  have h : ∀ p ∈ q.primeFactors, mass p (q.factorization p) (m.factorization p) * p^cut q p ≤
      (q.factorization p+1) * (m.factorization p+1)^2 * p^min (m.factorization p) (cut q p) *
      (p^q.factorization p)^2 := fun p hp => factor (Nat.prime_of_mem_primeFactors hp).pos (q_exp hp) _
  rw [major, D, ← prod_mul_distrib]
  refine (prod_le_prod h).trans ?_
  simp only [prod_mul_distrib, prod_pow, ← Nat.card_divisors hq.ne',
    ← Nat.prod_primeFactors_pow_factorization hq.ne']
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (partial_tau q.primeFactors hm) 2)) hg)

/-- Same least square-root divisor as Scalar208.root, by definition. -/
def root (q : ℕ) := Nat.find (show ∃ d : ℕ, q ∣ d^2 ∧ d ∣ q from
  ⟨q, by rw [sq]; exact dvd_mul_right _ _, dvd_refl _⟩)

theorem root_eq {q : ℕ} (hq : 0 < q) : root q = D q := by
  have e : ∃ d : ℕ, q ∣ d^2 ∧ d ∣ q := ⟨D q, D_fits hq⟩
  have spec : q ∣ root q ^ 2 ∧ root q ∣ q := Nat.find_spec e
  refine le_antisymm (Nat.find_min' e (D_fits hq)) ?_
  have hr : 0 < root q := Nat.pos_of_dvd_of_pos spec.2 hq
  apply Nat.le_of_dvd hr
  apply dvd_trans _ (partial_dvd q.primeFactors hr)
  apply prod_dvd_prod_of_dvd
  intro p _
  have h := (Nat.factorization_le_iff_dvd hq.ne' (pow_ne_zero 2 hr.ne')).mpr spec.1 p
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
  exact pow_dvd_pow _ (by unfold cut; omega)

/-- The phase-free majorant used before CRT separation has precisely the
required square-root-modulus gain. This estimate is unconditional. -/
theorem price {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (major q m:ℝ) / (q:ℝ)^2 ≤ (q.divisors.card:ℝ) * (m.divisors.card:ℝ)^2 *
      (m.gcd (root q):ℝ) / (root q:ℝ) := by
  rw [root_eq hq]
  have hd : 0 < D q := Nat.pos_of_dvd_of_pos (D_fits hq).2 hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast major_bound hq hm

#print axioms local_bound
#print axioms major_bound
#print axioms root_eq
#print axioms price
end GoldbachBelowTwo.Hydra051.RawProduct59
