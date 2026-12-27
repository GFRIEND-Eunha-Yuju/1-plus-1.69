import Moment79

/-! Tilt one large prime of the conductor. The change to the two-variable
Mertens bound is paid only once, uniformly in every sieve level. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Tilt79
open Finset Sift Moment79 Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {P B : Finset ℕ} {r p N : ℕ} {c : ℝ}

theorem half (he : Even N) (h : p ∈ small N c) : 0 ≤ gShift p ∧ gShift p ≤ 1/2 := by
  have hp := S10.small_gShift he h
  have hne : 2 ≠ p := fun heq ↦ (mem_filter.mp h).2.2 (heq ▸ even_iff_two_dvd.mp he)
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.1.two_le.lt_of_ne hne)
  exact ⟨hp.2.1,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

def changeAt (r p : ℕ) := if p = r then (0.0001:ℝ) else gShift p
def price (r p : ℕ) := if p = r then (1:ℝ)/10^15 else 1

theorem tiny (hr : 10^20 ≤ r) : gShift r ≤ 1/10^19 := by
  have h : (10:ℝ)^20 ≤ r := by exact_mod_cast hr
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem inside (he : Even N) (hr : 10^20 ≤ r) (h : p ∈ small N c) :
    gShift p ≤ changeAt r p ∧ changeAt r p ≤ 1/2 := by
  by_cases e : p = r
  · subst p
    simp only [changeAt,ite_true]
    exact ⟨(tiny hr).trans (by norm_num),by norm_num⟩
  · rw [changeAt,ite_eq_right e]
    exact ⟨le_rfl,(half he h).2⟩

theorem compare (he : Even N) (hr : 10^20 ≤ r) (hs : P ⊆ small N c) :
    sieveV (changeAt r) P ≤ sieveV gShift P ∧
    0.9999 * sieveV gShift P ≤ sieveV (changeAt r) P := by
  refine ⟨prod_le_prod₀ (fun p hp ↦ sub_nonneg.mpr ((inside he hr (hs hp)).2.trans
    (by norm_num : (1:ℝ)/2 ≤ 1))) (fun p hp ↦ sub_le_sub_left (inside he hr (hs hp)).1 1),?_⟩
  have eq : (∏ p ∈ P.erase r, (1-changeAt r p)) = ∏ p ∈ P.erase r, (1-gShift p) := by
    refine prod_congr rfl fun p hp ↦ ?_
    rw [changeAt,ite_eq_right (mem_erase.mp hp).1]
  by_cases h : r ∈ P
  · unfold sieveV
    rw [← mul_prod_erase _ _ h,← mul_prod_erase P (fun p ↦ 1-changeAt r p) h,eq,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p hp ↦
      sub_nonneg.mpr (S10.small_gShift he (hs (mem_of_mem_erase hp))).2.2.le)
    simp only [changeAt,ite_true]
    linarith only [(half he (hs h)).1]
  · rw [erase_eq_of_notMem h] at eq
    change 0.9999 * sieveV gShift P ≤ sieveV (changeAt r) P
    have hv : 0 ≤ sieveV gShift P :=
      sieveV_nonneg fun p hp ↦ (S10.small_gShift he (hs hp)).2.2.le
    change sieveV (changeAt r) P = sieveV gShift P at eq
    rw [eq]
    linarith

theorem mertens (he : Even N) (hr : 10^20 ≤ r) (c : ℝ) :
    AllLevelsMertensCond (changeAt r) ((small N c).filter (fun p ↦ ¬p < Mertens52.start))
      (1 + 1 / 1000) := by
  intro w z hw hz
  have sub (x : ℝ) : (((small N c).filter (fun p ↦ ¬p < Mertens52.start)).filter
      (fun p : ℕ ↦ (p:ℝ) < x)) ⊆ small N c := (filter_subset _ _).trans (filter_subset _ _)
  have h₁ := (compare he hr (sub w)).1
  have h₂ := (compare he hr (sub z)).2
  have hv := sieveV_nonneg (g:=gShift) (P:=((small N c).filter
    (fun p ↦ ¬p < Mertens52.start)).filter (fun p : ℕ ↦ (p:ℝ) < z))
    (fun p hp ↦ (S10.small_gShift he (sub z hp)).2.2.le)
  have hu := PreGen52.condition (is_prime N c) hw hz
  have hε : Mertens52.eps ≤ 0.0001 := by
    have h : (10:ℝ)^5 ≤ 10^10000 := pow_le_pow_right₀ (by norm_num) (by decide)
    unfold Mertens52.eps
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h).trans (by norm_num)
  have hm : 0 ≤ log z / log w := div_nonneg (log_nonneg (hw.le.trans hz)) (log_nonneg hw.le)
  refine (h₁.trans hu).trans ?_
  rw [mul_right_comm (1+Mertens52.eps),mul_right_comm (1+1/1000:ℝ)]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [h₂,hv,mul_le_mul_of_nonneg_right hε hv]) hm

theorem large (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hb : B ⊆ small N c) (h : r ∈ B) (hr : 10^20 ≤ r) (up : Bool) (D : ℝ) :
    |response (small N c) B gShift (Kernel53.coeff up N c D)| ≤
      29 / 10^15 * Q11.density (small N c) := by
  have hh (p : ℕ) (hp : p ∈ small N c) : 0 ≤ changeAt r p ∧ changeAt r p ≤ 1 :=
    ⟨(half he hp).1.trans (inside he hr hp).1, (inside he hr hp).2.trans (by norm_num)⟩
  have hit (p : ℕ) (hp : p ∈ small N c) : |gShift p| ≤ price r p * changeAt r p := by
    rw [abs_of_nonneg (half he hp).1]
    by_cases e : p = r
    · subst p
      simp only [price,changeAt,ite_true]
      linarith only [tiny hr]
    · simp [price,changeAt,e]
  have miss (p : ℕ) (hp : p ∈ small N c) :
      |absent gShift B p| ≤ price r p * (1 - changeAt r p) := by
    obtain ⟨h1,h2⟩ := half he hp
    by_cases e : p = r
    · subst p
      simp only [absent,price,changeAt,ite_true,h,abs_neg,abs_of_nonneg h1]
      linarith only [tiny hr]
    · simp only [price,changeAt,ite_eq_right e,one_mul,absent,abs_le]
      split <;> constructor <;> linarith
  have hx : ∏ p ∈ small N c, price r p = 1/10^15 := by
    rw [prod_eq_single_of_mem r (hb h) (fun p _ e ↦ by simp [price,e])]
    simp [price]
  refine (Moment79.bound (is_prime N c) hb hit miss _).trans ?_
  rw [hx]
  have hv : eulerProd (changeAt r) (small N c) ≤ Q11.density (small N c) :=
    (compare he hr (Subset.refl (small N c))).1
  linarith only [hv,budget hn hc hh (mertens he hr c) up D]

#print axioms large
end Article169.Tilt79
