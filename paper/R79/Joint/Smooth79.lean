import Tilt79

/-! Smaller primes can be tilted together, since they are in the
presieving set. Their combined cost is controlled by the conductor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Smooth79
open Finset Sift Moment79 Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
variable {P B : Finset ℕ} {p N : ℕ} {c : ℝ}

set_option exponentiation.threshold 10001 in
theorem start_size : 10^20 ≤ Mertens52.start := by
  exact (show 10^20 ≤ E 1 10000 by rw [E_one];exact Nat.pow_le_pow_right (by decide) (by decide)).trans
    ((P20.steps 10000 (by decide)).monotone (by decide : 1 ≤ 2))

attribute [local irreducible] Mertens52.start Mertens52.eps

def change (B : Finset ℕ) (p : ℕ) := if p ∈ B then (1:ℝ)/2 else gShift p
def price (B : Finset ℕ) (p : ℕ) := if p ∈ B then 2*gShift p else 1
def cost (B : Finset ℕ) (p : ℕ) := if p ∈ B then gShift p else 1-gShift p

theorem mertens (he : Even N) (hb : ∀ p ∈ B, p < Mertens52.start) (c : ℝ) :
    AllLevelsMertensCond (change B) ((small N c).filter (fun p ↦ ¬p < Mertens52.start))
      (1 + 1 / 1000) := by
  let A := (small N c).filter fun p ↦ ¬p < Mertens52.start
  have eq (t : ℝ) : sieveV (change B) (A.filter (fun p : ℕ ↦ (p:ℝ) < t)) =
      sieveV gShift (A.filter (fun p : ℕ ↦ (p:ℝ) < t)) := by
    refine prod_congr rfl fun p hp ↦ ?_
    have h : p ∉ B := fun h ↦ (mem_filter.mp (mem_filter.mp hp).1).2 (hb p h)
    rw [change,ite_eq_right h]
  intro w z hw hz
  rw [eq,eq]
  have hv : 0 ≤ sieveV gShift (A.filter (fun p : ℕ ↦ (p:ℝ) < z)) :=
    sieveV_nonneg fun p hp ↦
      (S10.small_gShift he (mem_filter.mp (mem_filter.mp hp).1).1).2.2.le
  refine (PreGen52.condition (is_prime N c) hw hz).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl Mertens52.eps_bounds.2)
    (div_nonneg (log_nonneg (hw.le.trans hz)) (log_nonneg hw.le))) hv

theorem weighted (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hb : B ⊆ small N c) (hl : ∀ p ∈ B, p < Mertens52.start) (up : Bool) (D : ℝ) :
    |response (small N c) B gShift (Kernel53.coeff up N c D)| ≤
      29 * ∏ p ∈ small N c, cost B p := by
  have h₀ (p : ℕ) (hp : p ∈ small N c) : 0 ≤ price B p := by
    have h := (Tilt79.half he hp).1
    unfold price
    split <;> positivity
  have hh (p : ℕ) (hp : p ∈ small N c) : 0 ≤ change B p ∧ change B p ≤ 1 := by
    obtain ⟨h1,h2⟩ := Tilt79.half he hp
    unfold change
    split <;> constructor <;> linarith
  have hit (p : ℕ) (hp : p ∈ small N c) : |gShift p| ≤ price B p * change B p := by
    rw [abs_of_nonneg (Tilt79.half he hp).1]
    unfold price change
    split <;> linarith
  have miss (p : ℕ) (hp : p ∈ small N c) :
      |absent gShift B p| ≤ price B p * (1 - change B p) := by
    obtain ⟨h1,h2⟩ := Tilt79.half he hp
    unfold absent price change
    split <;> rw [abs_le] <;> constructor <;> linarith
  refine (Moment79.bound (is_prime N c) hb hit miss _).trans ?_
  refine (mul_le_mul_of_nonneg_left (budget hn hc hh (mertens he hl c) up D)
    (prod_nonneg h₀)).trans_eq ?_
  rw [mul_left_comm,eulerProd,← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun p _ ↦ ?_)
  unfold price change cost
  split <;> ring

theorem local_sq (he : Even N) (hp : p ∈ small N c) (B : Finset ℕ) :
    (if p ∈ B then (p:ℝ) else 1) * cost B p ^ 2 ≤
      (if p = 3 then (3:ℝ) else 1) * (1-gShift p)^2 := by
  by_cases h : p ∈ B
  · rw [ite_eq_left h,cost,ite_eq_left h]
    by_cases h3 : p = 3
    · subst p; norm_num [gShift]
    have h2 : 2 ≠ p := fun e ↦ (mem_filter.mp hp).2.2 (e ▸ even_iff_two_dvd.mp he)
    have ha := (is_prime N c p hp).two_le
    have h4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have hpos : 0 < (p:ℝ)-1 := by linarith
    rw [ite_eq_right h3,gShift]
    field_simp
    nlinarith only [h4,sq_nonneg ((p:ℝ)-4)]
  · rw [ite_eq_right h,cost,ite_eq_right h,one_mul]
    split <;> nlinarith only [sq_nonneg (1-gShift p)]

theorem square (he : Even N) (hb : B ⊆ small N c) :
    (modulus B:ℝ) * (∏ p ∈ small N c, cost B p)^2 ≤ 3*(Q11.density (small N c))^2 := by
  have h := prod_le_prod₀ (s:=small N c)
    (fun p _ ↦ mul_nonneg (show 0 ≤ (if p ∈ B then (p:ℝ) else 1) by split <;> positivity)
      (sq_nonneg (cost B p))) (fun _ hp ↦ local_sq he hp B)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow] at h
  have eq : ∏ p ∈ small N c, (if p ∈ B then (p:ℝ) else 1) = (modulus B:ℝ) := by
    rw [← prod_filter,show (small N c).filter (· ∈ B) = B from by
      ext p; exact mem_filter.trans ⟨And.right, fun h ↦ ⟨hb h,h⟩⟩,modulus,Nat.cast_prod]
  have le : ∏ p ∈ small N c, (if p = 3 then (3:ℝ) else 1) ≤ 3 := by
    rw [prod_ite_eq']
    split <;> norm_num
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))

theorem response_le (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hb : B ⊆ small N c) (hd : 10^20 ≤ modulus B) (up : Bool) (D : ℝ) :
    |response (small N c) B gShift (Kernel53.coeff up N c D)| ≤
      (1 / 10^8) * Q11.density (small N c) := by
  have hv := (positive_density he c).le
  by_cases h : ∀ p ∈ B, p < Mertens52.start
  · refine (weighted hn he hc hb h up D).trans ?_
    have hd' : (10:ℝ)^20 ≤ modulus B := by exact_mod_cast hd
    have hu := (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans (square he hb)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu,sq_nonneg (Q11.density (small N c))]
  · push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    exact (Tilt79.large hn he hc hb hp (start_size.trans hp') up D).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hv)

#print axioms response_le
end Article169.Smooth79
