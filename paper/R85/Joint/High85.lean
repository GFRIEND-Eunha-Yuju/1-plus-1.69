import Product85
/-! Primitive large-conductor control for bounded products. The dyadic
summation follows Article169.A81N12, using the unit-coefficient estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
open scoped Classical
open Finset Real LeanLab.PNTPort BV
open LeanLab.PNTPort.LargeSieve (primIdx)
namespace Article169.Product85
open private Article169.A81N12.decreasing Article169.A81N12.increasing from A81N12
variable (f g : ℕ → ℂ)
theorem dyadic (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {x : ℝ} (hx : 2 ≤ x) {w : ℕ} (hw : 1 ≤ w) {Q : ℕ} (hQ : 1 ≤ Q) {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), ‖cut f g x w p.2‖ / (p.1.totient : ℝ) ≤
      (2 * K) * (2 + Real.log x) ^ 2 *
        (2*x/U + (Nat.log 2 Q + 1 : ℕ) * (2*x/Real.sqrt w) + 8*Q*Real.sqrt x) := by
  classical
  have hII := sum_bound f g hf hg
  have hK := Kpos
  set S := (primSigma Q).filter (fun p => U < p.1) with hS
  set J := Nat.log 2 Q + 1 with hJ
  set ℓ := 2 + Real.log x with hℓ
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hω : 0 < Real.sqrt w := Real.sqrt_pos.2 (by exact_mod_cast hw)
  have hmemS : ∀ p ∈ S, U < p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive := by
    intro p hp
    simp only [hS, primSigma, mem_filter, mem_sigma, mem_Icc, mem_univ, true_and] at hp
    exact ⟨hp.2, hp.1.1.1, hp.1.1.2, hp.1.2⟩
  have step1 := sum_le_sum_blocks S (fun p => ‖cut f g x w p.2‖ / (p.1.totient : ℝ))
    (fun _ _ => by positivity) J
    (fun j p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)) (by
      intro p hp
      obtain ⟨h1, -, h3, -⟩ := hmemS p hp
      exact dyadic_exists hU h1 h3)
  have hU0 : 0 < U := by linarith
  let T := fun j : ℕ => if U * 2^j < Q then U * 2^j else 0
  refine step1.trans (le_trans (b:=∑ j ∈ range J, (2 * K) * ℓ^2 *
    (x / (U * 2^j) + 2*x/Real.sqrt w + 4*T j*Real.sqrt x)) ?_ ?_)
  case refine_2 =>
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      ← sum_mul,← mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (Article169.A81N12.decreasing (by linarith) hU0 J) le_rfl) ?_) (by positivity)
    have hT : ∑ j ∈ range J, T j ≤ 2 * (Q:ℝ) := Article169.A81N12.increasing hU0 Q J
    exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
  apply sum_le_sum
  intro j _
  set V : ℝ := U * 2 ^ j with hV
  set R : ℕ := min Q ⌊U * 2 ^ (j + 1)⌋₊ with hR
  have hUV : U ≤ V := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hV0 : 0 < V := by linarith
  by_cases hj : V < Q
  case neg =>
    have hempty : S.filter (fun p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact hj (lt_of_lt_of_le hb.1 (Nat.cast_le.mpr (hmemS p ha).2.2.1))
    rw [hempty,sum_empty,show T j = 0 by exact ite_eq_right hj]
    have hx0 : 0 ≤ x := by linarith
    positivity
  rw [show T j = V by exact ite_eq_left hj]
  have hfl1 : 1 ≤ ⌊U * 2 ^ (j + 1)⌋₊ :=
    Nat.le_floor (by push_cast; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := j + 1) (by norm_num)])
  have hR1 : 1 ≤ R := le_min hQ hfl1
  have hRQ : (R : ℝ) ≤ Q := by exact_mod_cast min_le_left _ _
  have hRV : (R : ℝ) ≤ 2 * V := by
    have : (R : ℝ) ≤ ((⌊U * (2 : ℝ) ^ (j + 1)⌋₊ : ℕ) : ℝ) := Nat.cast_le.2 (min_le_right _ _)
    refine this.trans ((Nat.floor_le (by positivity)).trans (le_of_eq ?_))
    rw [hV]; ring
  calc ∑ p ∈ S.filter (fun p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)),
        ‖cut f g x w p.2‖ / (p.1.totient : ℝ)
      ≤ ∑ p ∈ S.filter (fun p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)),
          (p.1 : ℝ) / (p.1.totient : ℝ) * ‖cut f g x w p.2‖ / V := by
        apply sum_le_sum; intro p hp
        have hpj := (mem_filter.1 hp).2.1
        have hd0 : (0 : ℝ) < p.1 := by linarith
        have hd1 : 1 ≤ p.1 := by
          have : (0 : ℕ) < p.1 := by exact_mod_cast hd0
          omega
        have hφ : (0 : ℝ) < p.1.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
        calc ‖cut f g x w p.2‖ / (p.1.totient : ℝ)
            = ((p.1 : ℝ) / (p.1.totient : ℝ) * ‖cut f g x w p.2‖) / (p.1 : ℝ) := by
              field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hV0 hpj.le
    _ ≤ ∑ p ∈ primSigma R, (p.1 : ℝ) / (p.1.totient : ℝ) * ‖cut f g x w p.2‖ / V := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hmemS p hp.1
        have h5 : p.1 ≤ ⌊U * 2 ^ (j + 1)⌋₊ := Nat.le_floor hp.2.2
        simp only [primSigma, mem_sigma, mem_Icc, mem_filter, mem_univ, true_and]
        exact ⟨⟨h2, le_min h3 h5⟩, h4⟩
    _ = (∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖cut f g x w i.2‖) / V := by
        rw [sum_div, ← sum_primIdx_eq R (fun p => (p.1 : ℝ) / (p.1.totient : ℝ) *
          ‖cut f g x w p.2‖ / V)]
    _ ≤ ((2 * K) * ℓ ^ 2 * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x)) / V :=
        div_le_div_of_nonneg_right (hII x hx w hw R hR1) hV0.le
    _ = (2 * K) * ℓ ^ 2 * ((x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) / V) := by ring
    _ ≤ (2 * K) * ℓ ^ 2 * (x / V + 2*x/Real.sqrt w + 4*V*Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show 4*V*Real.sqrt x = 2*(2*V)*Real.sqrt x by ring]
        exact div_block_arith (hU.trans hUV) le_rfl (by positivity) hRV hRV (by linarith) hω
          (Real.sqrt_nonneg _)


theorem size : 2 * K ≤ 3136 := by
  have ht : 6 / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  have h1 : Witness80.C₀ ≤ 56 := by unfold Witness80.C₀; linarith
  unfold K
  rw [sqrt_one]
  linarith

def tail (x : ℝ) (w Q : ℕ) (U : ℝ) :=
  ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), ‖cut f g x w p.2‖ / (p.1.totient : ℝ)

theorem large (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {x U : ℝ} {w Q : ℕ} (hx : 2 ≤ x) (hL : 100 ≤ log x) (hU : 1 ≤ U)
    (hw : log x * U ≤ √w) (hQ : (Q : ℝ) ≤ √x / U) :
    tail f g x w Q U ≤ 50000 * log x ^ 2 * (x/U) := by
  have hL0 : 0 < log x := by linarith
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < √w := lt_of_lt_of_le (by positivity) hw
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hw0)
  unfold tail
  rcases Nat.eq_zero_or_pos Q with h | h
  · have : primSigma Q = ∅ := by rw [h]; rfl
    rw [this, filter_empty, sum_empty]; positivity
  have hQx : (Q:ℝ) ≤ x := by
    refine hQ.trans ((div_le_self (Real.sqrt_nonneg _) hU).trans ?_)
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hJ : ((Nat.log 2 Q + 1 : ℕ):ℝ) ≤ 5/2 * log x := by
    push_cast
    linarith [natLog_two_le h hQx]
  have mid : ((Nat.log 2 Q + 1 : ℕ):ℝ) * (2*x/√w) ≤ 5 * (x / U) := by
    refine (mul_le_mul hJ (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hw) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have last : 8 * Q * √x ≤ 8 * (x/U) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx0.le]
  refine (dyadic f g hf hg hx hw1 h hU).trans ?_
  have hl : (2 + log x) ^ 2 ≤ (102 / 100 * log x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hk := Kpos
  refine (mul_le_mul (mul_le_mul size hl (by positivity) (by positivity))
    (show 2*x/U + ((Nat.log 2 Q + 1 : ℕ):ℝ) * (2*x/√w) + 8*Q*√x ≤
      15 * (x/U) by rw [mul_div_assoc]; linarith) (by positivity) (by positivity)).trans ?_
  linarith only [show 0 ≤ log x ^ 2 * (x/U) by positivity]

#print axioms large
end Article169.Product85
