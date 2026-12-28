import Moment95

/-! Price the reciprocal of a product using the unused width u.
For z_i ≥ a, ∏ (z_i/a) ≥ 1 + ∑ (z_i/a - 1).
The reciprocal price can then be iterated using positive moments only. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Geometric95
open Real Finset
open A95N05 (a pool)
open V04 (size)
open C86N05 (W)
open private Article169.A94N20.eps from A94N20
local notation "eps" => Article169.A94N20.eps
open Moment95 (slack wt moment)
variable {N k m j d : ℕ} {t : ℝ}

theorem positive : 0 < a := by norm_num [a]

theorem cross (s : Finset ℕ) (ha : ∀ p ∈ s, a ≤ size N p) :
    a ^ s.card * (a + (∑ p ∈ s, size N p) - (s.card:ℝ)*a) ≤
      a * ∏ p ∈ s, size N p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hb : ∀ r ∈ s, a ≤ size N r := fun _ h ↦ ha _ (mem_insert_of_mem h)
    have hx : 0 ≤ ∑ r ∈ s, size N r - (s.card:ℝ)*a := by
      have h := sum_le_sum hb
      simpa only [sub_nonneg,sum_const,nsmul_eq_mul] using h
    have hy := ha p (mem_insert_self _ _)
    have h := mul_nonneg (mul_nonneg (pow_nonneg positive.le s.card) hx) (sub_nonneg.mpr hy)
    rw [card_insert_of_notMem hp,prod_insert hp,sum_insert hp,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [h,mul_le_mul_of_nonneg_right (ih hb) (positive.le.trans hy)]

theorem price (hm : m ∈ pool N k t) :
    (m:ℝ)⁻¹ * (a+t-slack N k m t) ≤ wt N m / a^k * a := by
  obtain ⟨_,h0,hs,hk,ha,_⟩ := mem_filter.mp hm
  have h := cross _ ha
  have hp : ∀ p ∈ m.primeFactors, (p:ℝ) ≠ 0 :=
    fun p hp ↦ (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'
  have he : (∏ p ∈ m.primeFactors, (p:ℝ)) = (m:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have ht : (∑ p ∈ m.primeFactors, size N p) = size N m := by
    unfold size
    rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ ↦ (p:ℝ)) hp,he]
  have hw : wt N m = (∏ p ∈ m.primeFactors, size N p) / m := by
    unfold wt
    change (∏ p ∈ m.primeFactors, size N p / (p:ℝ)) = _
    rw [prod_div_distrib,he]
  rw [ht,hk] at h
  rw [hw,slack]
  have hma : 0 < (m:ℝ) := Nat.cast_pos.mpr h0
  have ha' := positive
  field_simp
  linarith only [h]

def budget (k : ℕ) (t : ℝ) (j : ℕ) := Moment95.scale j k * (t+((k:ℝ)+j)*eps)^(k+j) / a^k
def cap (k : ℕ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0,j => budget k t j
  | d+1,j => (a * budget k t j + cap k t d (j+1)) / (a+t)

theorem cost (hn : threshold ≤ N) (ht : 0 ≤ t) (k j : ℕ) :
    (∑ m ∈ pool N k t, wt N m / a^k * slack N k m t ^ j) ≤ budget k t j := by
  have h := div_le_div_of_nonneg_right (Moment95.estimate hn ht k j) (pow_nonneg positive.le k)
  simp only [moment,sum_div] at h
  simp only [div_mul_eq_mul_div]
  exact h

theorem majorant (hn : threshold ≤ N) (ht : 0 ≤ t) (k j d : ℕ) :
    (∑ m ∈ pool N k t, (m:ℝ)⁻¹ * slack N k m t ^ j) ≤ cap k t d j := by
  induction d generalizing j with
  | zero =>
    rw [cap]
    refine le_trans (sum_le_sum fun m hm ↦ ?_) (cost hn ht k j)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Moment95.slack_nn hm) _)
    obtain ⟨_,hm0,hs,hk,ha,_⟩ := mem_filter.mp hm
    have h := A95N05.size_min hm0 hs ha
    rw [hk] at h
    have h₁ := mul_le_mul_of_nonneg_left
      (show a ≤ a+t-slack N k m t by unfold slack; linarith only [h])
      (by positivity : 0 ≤ (m:ℝ)⁻¹)
    exact le_of_mul_le_mul_right (h₁.trans (price hm)) positive
  | succ d ih =>
    rw [cap,le_div_iff₀ (add_pos_of_pos_of_nonneg positive ht)]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (cost hn ht k j) positive.le)
      (ih (j+1)))
    rw [sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun m hm ↦ ?_
    have h := mul_le_mul_of_nonneg_right (price hm) (pow_nonneg (Moment95.slack_nn hm) j)
    rw [pow_succ]
    linarith only [h]

theorem reciprocal (hn : threshold ≤ N) (ht : 0 ≤ t) (k d : ℕ) :
    (∑ m ∈ pool N k t, (m:ℝ)⁻¹) ≤ cap k t d 0 := by
  simpa using majorant hn ht k 0 d

#print axioms reciprocal
end Article169.Geometric95
