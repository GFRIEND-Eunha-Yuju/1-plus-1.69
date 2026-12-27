import Correct80
import A80N12

/-! Two scales for the low-modulus input. The interior pays its actual
Abel weight, so only the terminal point needs the longer cutoff.

* `high_bound` sums the two geometric terms in opposite directions.
* `total` bounds the ordinary sieve error by the actual finite `integral`.
* `ordinary` and `real_character` give local alternatives via `Test`.
  Its inputs are signed residue sums. `of_pointwise` is a sufficient
  residue-by-residue criterion. No distribution estimate is assumed in
  `high_bound`, `integrated` or `total`. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A81N12
open Finset Real Wider51 LeanLab.PNTPort
open A80N05 (Pair atMod proj active packet)
open Correct80 (correction adjust dist)
variable {N d q b m k : ℕ} {x y U B : ℝ}

section Dyadic
open BV
open LeanLab.PNTPort.LargeSieve (primIdx)

/-- The two outer terms in the Type II bound are geometric in opposite
directions. Empty blocks are discarded at the upper end. -/
private theorem decreasing (hx : 0 ≤ x) (hu : 0 < U) (J : ℕ) :
    ∑ j ∈ range J, x / (U * 2^j) ≤ 2 * x / U := by
  have h (n : ℕ) : (∑ j ∈ range n, x / (U * 2^j)) + 2*x/(U*2^n) = 2*x/U := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_assoc,pow_succ]
      rw [show x / (U * 2^n) + 2*x/(U*(2^n*2)) = 2*x/(U*2^n) by field_simp; ring]
      exact ih
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*x/(U*2^J))).trans_eq (h J)

private theorem increasing (hu : 0 < U) (Q J : ℕ) :
    ∑ j ∈ range J, (if U * 2^j < Q then U * 2^j else 0) ≤ 2 * (Q:ℝ) := by
  have h (n : ℕ) : (∑ j ∈ range n, (if U * 2^j < Q then U * 2^j else 0)) ≤
      min (U * 2^n) (2 * (Q:ℝ)) := by
    induction n with
    | zero => rw [sum_range_zero]; exact le_min (by positivity) (by positivity)
    | succ n ih =>
      obtain ⟨h1,h2⟩ := le_min_iff.mp ih
      rw [sum_range_succ,pow_succ]
      split
      · apply le_min <;> linarith
      · rw [add_zero]
        exact le_min (by linarith only [h1,show 0 ≤ U * 2^n by positivity]) h2
  exact (h J).trans (min_le_right _ _)

/- Adapted from BV.typeII_total (vendor LCAux). We keep V and the
cutoff on each dyadic summand until after summation. -/
theorem typeII {K₂ : ℝ} (hK₂ : 0 < K₂)
    (hII : ∀ x : ℝ, 2 ≤ x → ∀ w : ℕ, 1 ≤ w → ∀ R : ℕ, 1 ≤ R →
      ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖S4 x w w i.2‖ ≤
        K₂ * (2 + Real.log x) ^ 4 * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x))
    {x : ℝ} (hx : 2 ≤ x) {w : ℕ} (hw : 1 ≤ w) {Q : ℕ} (hQ : 1 ≤ Q) {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), ‖S4 x w w p.2‖ / (p.1.totient : ℝ) ≤
      K₂ * (2 + Real.log x) ^ 4 *
        (2*x/U + (Nat.log 2 Q + 1 : ℕ) * (2*x/Real.sqrt w) + 8*Q*Real.sqrt x) := by
  classical
  set S := (primSigma Q).filter (fun p => U < p.1) with hS
  set J := Nat.log 2 Q + 1 with hJ
  set ℓ := 2 + Real.log x with hℓ
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hω : 0 < Real.sqrt w := Real.sqrt_pos.2 (by exact_mod_cast hw)
  have hmemS : ∀ p ∈ S, U < p.1 ∧ 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive := by
    intro p hp
    simp only [hS, primSigma, mem_filter, mem_sigma, mem_Icc, mem_univ, true_and] at hp
    exact ⟨hp.2, hp.1.1.1, hp.1.1.2, hp.1.2⟩
  have step1 := sum_le_sum_blocks S (fun p => ‖S4 x w w p.2‖ / (p.1.totient : ℝ))
    (fun _ _ => by positivity) J
    (fun j p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)) (by
      intro p hp
      obtain ⟨h1, -, h3, -⟩ := hmemS p hp
      exact dyadic_exists hU h1 h3)
  have hU0 : 0 < U := by linarith
  let T := fun j : ℕ => if U * 2^j < Q then U * 2^j else 0
  refine step1.trans (le_trans (b:=∑ j ∈ range J, K₂ * ℓ^4 *
    (x / (U * 2^j) + 2*x/Real.sqrt w + 4*T j*Real.sqrt x)) ?_ ?_)
  case refine_2 =>
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      ← sum_mul,← mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (decreasing (by linarith) hU0 J) le_rfl) ?_) (by positivity)
    have hT : ∑ j ∈ range J, T j ≤ 2 * (Q:ℝ) := increasing hU0 Q J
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
        ‖S4 x w w p.2‖ / (p.1.totient : ℝ)
      ≤ ∑ p ∈ S.filter (fun p => U * 2 ^ j < p.1 ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)),
          (p.1 : ℝ) / (p.1.totient : ℝ) * ‖S4 x w w p.2‖ / V := by
        apply sum_le_sum; intro p hp
        have hpj := (mem_filter.1 hp).2.1
        have hd0 : (0 : ℝ) < p.1 := by linarith
        have hd1 : 1 ≤ p.1 := by
          have : (0 : ℕ) < p.1 := by exact_mod_cast hd0
          omega
        have hφ : (0 : ℝ) < p.1.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
        calc ‖S4 x w w p.2‖ / (p.1.totient : ℝ)
            = ((p.1 : ℝ) / (p.1.totient : ℝ) * ‖S4 x w w p.2‖) / (p.1 : ℝ) := by
              field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hV0 hpj.le
    _ ≤ ∑ p ∈ primSigma R, (p.1 : ℝ) / (p.1.totient : ℝ) * ‖S4 x w w p.2‖ / V := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hmemS p hp.1
        have h5 : p.1 ≤ ⌊U * 2 ^ (j + 1)⌋₊ := Nat.le_floor hp.2.2
        simp only [primSigma, mem_sigma, mem_Icc, mem_filter, mem_univ, true_and]
        exact ⟨⟨h2, le_min h3 h5⟩, h4⟩
    _ = (∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖S4 x w w i.2‖) / V := by
        rw [sum_div, ← sum_primIdx_eq R (fun p => (p.1 : ℝ) / (p.1.totient : ℝ) *
          ‖S4 x w w p.2‖ / V)]
    _ ≤ (K₂ * ℓ ^ 4 * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x)) / V :=
        div_le_div_of_nonneg_right (hII x hx w hw R hR1) hV0.le
    _ = K₂ * ℓ ^ 4 * ((x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) / V) := by ring
    _ ≤ K₂ * ℓ ^ 4 * (x / V + 2*x/Real.sqrt w + 4*V*Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show 4*V*Real.sqrt x = 2*(2*V)*Real.sqrt x by ring]
        exact div_block_arith (hU.trans hUV) le_rfl (by positivity) hRV hRV (by linarith) hω
          (Real.sqrt_nonneg _)

#print axioms typeII

def high (x U : ℝ) := ∑ p ∈ (primSigma ⌊Real.sqrt x / (1000*U)⌋₊).filter
  (fun p => U < p.1), ‖psiChi x p.2‖ / (p.1.totient : ℝ)

/-- Reuse the Type I decomposition of BV.largeConductor, retaining a free
conductor cutoff. The surviving logarithm on the middle term is negligible. -/
theorem high_bound (hx : 2 ≤ x) (hL1 : 10^38 ≤ log x) (hU1 : 1 ≤ U)
    (hu : U ≤ 10^30 * log x ^ 7) :
    high x U ≤ 25000 * log x ^ 4 * (x / U) := by
  obtain ⟨hK₂,hII⟩ := Witness80.explicit_typeII
  unfold high
  set L := Real.log x with hLdef
  set Q := ⌊Real.sqrt x / (1000*U)⌋₊ with hQdef
  set ℓ := 2 + L with hℓ
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := by linarith
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · have : primSigma Q = ∅ := by rw [hQ0]; rfl
    rw [this, filter_empty, sum_empty]; positivity
  have hQ1 : 1 ≤ Q := hQpos
  -- y = x^{1/20}, w = ⌊y²⌋
  set y := x ^ (1 / 20 : ℝ) with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hxy : x = y ^ 20 := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hsx : Real.sqrt x = y ^ 10 := by
    rw [hxy, show y ^ 20 = (y ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set w := ⌊y ^ 2⌋₊ with hwdef
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  have hw1 : 1 ≤ w := Nat.le_floor (by exact_mod_cast hy2)
  have hwle : (w : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
  have hwge : y ^ 2 / 2 ≤ w := by
    have h1 := Nat.lt_floor_add_one (y ^ 2)
    have h2 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    rw [← hwdef] at h1
    linarith
  have hω : y / 2 ≤ Real.sqrt w := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have hxω : x / Real.sqrt w ≤ 2 * (x / y) := by
    calc x / Real.sqrt w ≤ x / (y / 2) := div_le_div_of_nonneg_left hx0 (by positivity) hω
      _ = 2 * (x / y) := by field_simp
  -- Q
  have hQle : (Q : ℝ) ≤ Real.sqrt x / (1000*U) := Nat.floor_le (by positivity)
  have hQs : (Q : ℝ) ≤ Real.sqrt x := hQle.trans (div_le_self (Real.sqrt_nonneg _) (by linarith))
  have hQx : (Q : ℝ) ≤ x := by
    refine hQs.trans ?_
    rw [Real.sqrt_le_left hx0]; nlinarith
  have hQsx : (Q : ℝ) * Real.sqrt x ≤ x / (1000*U) := by
    calc (Q : ℝ) * Real.sqrt x ≤ Real.sqrt x / (1000*U) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hQle (Real.sqrt_nonneg _)
      _ = x / (1000*U) := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx0]
  have hsQ : Real.sqrt Q ≤ y ^ 5 := by
    rw [show y ^ 5 = Real.sqrt ((y ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc (Q : ℝ) ≤ Real.sqrt x := hQs
      _ = (y ^ 5) ^ 2 := by rw [hsx]; ring
  have hlQ : Real.log Q ≤ L := log_nat_le (by linarith) hQx
  -- decomposition
  have hsplit : ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), ‖psiChi x p.2‖ / p.1.totient ≤
      ∑ p ∈ (primSigma Q).filter (fun p => U < p.1),
        (‖S1 x w p.2‖ + ‖S2 x w w p.2‖ + ‖S3 x w p.2‖) / (p.1.totient : ℝ) +
      ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), ‖S4 x w w p.2‖ / (p.1.totient : ℝ) := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro p _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_psiChi_le_parts x hw1 p.2) (by positivity)
  refine hsplit.trans ?_
  have hTI := typeI_total hx hw1 Q hU1
  have hTII := typeII hK₂ hII hx hw1 hQ1 hU1
  -- Type I numerics
  have hTI' : (Q : ℝ) * ((Real.log 4 + 4) * w + 3 * ((w * w + w : ℕ) : ℝ) * L *
        (Real.sqrt Q * (1 + Real.log Q))) ≤ 6 * ℓ ^ 2 * (x / y) := by
    push_cast
    exact typeI_arith hy1 hL0.le (by positivity) (by rw [← hsx]; exact hQs) hsQ hlQ
      (Real.log_natCast_nonneg Q) (by positivity) hwle hxy
  -- Type II numerics
  have hJ : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := natLog_two_le hQ1 hQx
    push_cast; rw [hℓ]; linarith
  have hys : 1000 * (L*U) ≤ y := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL0.le)
      (by norm_num : 0 ≤ (1000:ℝ))).trans ?_
    rw [← Real.log_le_log_iff (by positivity) hy0,
      log_mul (by norm_num) (by positivity), log_mul hL0.ne' (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow,hydef,
      log_rpow (by linarith : 0 < x),← hLdef]
    have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hL0)
    rw [log_sqrt hL0.le] at hh
    have hs : √L ≤ L / 1000 := by
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr hL1) hL0.le,hL0]
    push_cast
    linarith only [hL1,hh,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hL' : L*(x/y) ≤ 0.001*(x/U) := by
    field_simp
    linarith only [hys,mul_le_mul_of_nonneg_left hys hx0]
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ4 : ℓ^4 ≤ 1.01*L^4 := by
    refine (pow_le_pow_left₀ (by linarith) (show ℓ ≤ 1.001*L by linarith) 4).trans ?_
    rw [mul_pow]
    linarith only [pow_nonneg hL0.le 4]
  have hxy' : x/y ≤ x/U := by
    linarith only [hL',le_mul_of_one_le_left (show 0 ≤ x/y by positivity)
      (show 1 ≤ L by linarith),show 0 ≤ x/U by positivity]
  have hI := (hTI.trans hTI').trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by decide)).trans hℓ4)
      (show (0:ℝ) ≤ 6 by norm_num)) hxy' (by positivity) (by positivity))
  have hj' : ((Nat.log 2 Q+1:ℕ):ℝ) ≤ 3*L := by linarith
  have hxx : 2*x/√w ≤ 4*(x/y) := by rw [mul_div_assoc]; linarith only [hxω]
  have hmid := mul_le_mul hj' hxx (by positivity) (by positivity)
  have hT : 2*x/U + ((Nat.log 2 Q+1:ℕ):ℝ)*(2*x/√w) + 8*Q*√x ≤ 2.02*(x/U) := by
    rw [mul_div_assoc 2 x U]
    rw [show x / (1000*U) = 0.001*(x/U) by ring] at hQsx
    linarith only [hmid,hL',hQsx,show 0 ≤ x/U by positivity]
  have hII' := hTII.trans (mul_le_mul (mul_le_mul Witness80.size hℓ4
    (by positivity) (by norm_num)) hT (by positivity) (by positivity))
  exact (add_le_add hI hII').trans (by linarith only [show 0 ≤ L^4*(x/U) by positivity])
end Dyadic
#print axioms high_bound

/- Cutoff-parametric version of the Invert80 and Correct80 decompositions. -/
open Invert80 (block group)
open A80N05 (in_packet abs_proj)
variable {E : ℝ}
def cut (N : ℕ) (x B : ℝ) (q : ℕ) : ℝ :=
  Chebyshev.psi x - x +
    ∑ p ∈ (atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ B), proj x N p

def lower (N : ℕ) (B : ℝ) :=
  (Wider51.slice N).filter fun d : ℕ => (d:ℝ) ≤ B

theorem down (hq : q ∈ lower N B) (hd : d ∣ q) : d ∈ lower N B := by
  obtain ⟨hq,hu⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨A76N12.down hq hd,
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hq).1).1 hd)).trans hu⟩

theorem truncated (hq : q ∈ slice N) (hL : 1 ≤ B) :
    ∑ d ∈ (lower N B).filter (fun d => d ∣ q), block N x d = cut N x B q := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1
  have h1 : 1 ∈ (lower N B).filter (fun d => d ∣ q) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨A76N12.down hq (one_dvd _),by simpa using hL⟩,one_dvd _⟩
  rw [group hq x _ (fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq0⟩) h1]
  unfold cut
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter,lower]
  exact ⟨fun h => ⟨h.1,h.2.1.2⟩,fun h =>
    ⟨h.1,⟨A76N12.down hq (mem_filter.mp h.1).2,h.2⟩,(mem_filter.mp h.1).2⟩⟩

def tail (N : ℕ) (x B : ℝ) (p : Pair) : ℝ :=
  if (p.1:ℝ) ≤ B then 0 else |proj x N p|

theorem tail_nn (N : ℕ) (x B : ℝ) (p : Pair) : 0 ≤ tail N x B p := by
  unfold tail
  split <;> positivity


theorem high_part (hQ : capN N ≤ ⌊√x / (1000*B)⌋₊) :
    ∑ p ∈ active N, tail N x B p / p.1.totient ≤ high x B := by
  rw [← sum_filter_add_sum_filter_not (active N) (fun p => (p.1:ℝ) ≤ B)]
  have hz : ∑ p ∈ (active N).filter (fun p => (p.1:ℝ) ≤ B), tail N x B p / p.1.totient = 0 := by
    refine sum_eq_zero fun p hp => ?_
    simp [tail,(mem_filter.mp hp).2]
  rw [hz,zero_add]
  let s := (active N).filter (fun p => ¬ (p.1:ℝ) ≤ B)
  have hs : s ⊆ (BV.primSigma ⌊√x / (1000*B)⌋₊).filter
      (fun p => B < p.1) := by
    intro p hp
    obtain ⟨ha,hh⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := in_packet.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨(mem_filter.mp (in_packet.mpr
      ⟨h1,h2.trans hQ,h3⟩ : p ∈ packet ⌊√x / (1000*B)⌋₊)).1,lt_of_not_ge hh⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun p : Pair => ‖BV.psiChi x p.2‖ / p.1.totient) hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_

  rw [tail,ite_eq_right (mem_filter.mp hp).2]
  exact div_le_div_of_nonneg_right (abs_proj x N p) (Nat.cast_nonneg _)

theorem truncated_shift (hb : b ∈ lower N B) (hq : q ∈ slice N) (hL : 1 ≤ B) :
    ∑ d ∈ (lower N B).filter (fun d => d ∣ q), adjust N x b y d =
      cut N x B q - correction b y q := by
  simp only [adjust,sum_sub_distrib,truncated hq hL,sum_ite_eq',mem_filter,hb,true_and,correction]

/-- Invert the actual, signed residue deviations before charging absolute values. -/
def inverse (g : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ d.divisors, (ArithmeticFunction.moebius (d/q):ℝ) * g q

def signedAP (N b : ℕ) (x y : ℝ) (q : ℕ) :=
  (q.totient:ℝ)*F20.psiAP x q N - (x + correction b y q)

def mass (N : ℕ) (B : ℝ) (g : ℕ → ℝ) :=
  ∑ d ∈ lower N B, |g d| * (d.totient:ℝ)⁻¹

def Balanced (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) (B Z : ℝ) : Prop :=
  mass N B (inverse (signedAP N b m (f m))) ≤ 4*B*Z

private theorem inverse_bound {g : ℕ → ℝ} (hd : d ∈ lower N B)
    (h : ∀ q ∈ lower N B, |g q| ≤ (q.totient:ℝ)*E) :
    |inverse g d| ≤ d * E := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (d:ℝ)*E = ∑ b ∈ d.divisors, (b.totient:ℝ) * E := by
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
  rw [he]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul]
  have hu : |(ArithmeticFunction.moebius (d/j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/j))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h j (down hd (Nat.mem_divisors.mp hj).1))

private theorem price {g : ℕ → ℝ} (hL : 0 ≤ B) (hu : 0 ≤ U)
    (h : ∀ q ∈ lower N B, |g q| ≤ (q.totient:ℝ)*U) :
    mass N B (inverse g) ≤ 4 * B * U := by
  let T := lower N B
  have hi : T ⊆ Icc 1 ⌊B⌋₊ := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,Nat.le_floor hb⟩
  have hw : ∑ d ∈ T, (d:ℝ)*(d.totient:ℝ)⁻¹ ≤ 4 * B :=
    ((sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)*(d.totient:ℝ)⁻¹)
      hi (by intros; positivity)).trans (Weight80.mean _)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hu)
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [mul_right_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right (inverse_bound hd h) (by positivity)

theorem of_pointwise {f : ℕ → ℝ} (hB : 0 ≤ B) (hu : 0 ≤ U)
    (h : ∀ q ∈ lower N B, dist N b f m q ≤ U) : Balanced N b f m B U := by
  refine price hB hu fun q hq => ?_
  have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  rw [mul_comm _ U,← div_le_iff₀ ht,← abs_of_pos ht,← abs_div,signedAP,sub_div,
      mul_div_cancel_left₀ _ ht.ne']
  exact h q hq

private theorem induced {f : ℕ → ℝ} {Z : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ U)
    (h : Balanced N b f m B Z) (hp : ∀ q ∈ lower N B, BV.psiBad m q ≤ U) :
    mass N B (adjust N m b (f m)) ≤ 4*B*(Z+U) := by
  let g := signedAP N b m (f m)
  let r := fun q : ℕ => (∑ j ∈ q.divisors, adjust N m b (f m) j) - g q
  have hr : mass N B (inverse r) ≤ 4*B*U := by
    refine price hB hu fun q hq => ?_
    have ha := (mem_filter.mp hq).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have : NeZero q := ⟨by omega⟩
    have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
    have hs := (A80N05.signed h2 (m:ℝ) (mem_filter.mp ha).2.symm).trans (hp q hq)
    rw [abs_sub_comm] at hs
    unfold r g signedAP
    rw [Correct80.complete ha,show ∀ a t u v w : ℝ, a-t+u-v-(w-(t+v)) = a+u-w by
      intros; ring, mul_comm _ U,← div_le_iff₀ ht,← abs_of_pos ht,← abs_div,sub_div,
      abs_of_pos ht,mul_div_cancel_left₀ _ ht.ne']
    exact hs
  rw [mul_add]
  refine le_trans ?_ (add_le_add h hr)
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hd0 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=adjust N m b (f m))
    (g:=fun q => ∑ j ∈ q.divisors, adjust N m b (f m) j)).mp (fun _ _ => rfl) d hd0
  rw [Nat.sum_divisorsAntidiagonal' (fun a u =>
      (ArithmeticFunction.moebius a:ℝ) * ∑ j ∈ u.divisors, adjust N m b (f m) j)] at hi
  have heq : adjust N m b (f m) d = inverse g d + inverse r d := by
    unfold inverse r
    rw [← sum_add_distrib,← hi]
    exact sum_congr rfl fun q _ => by ring
  rw [heq,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem low (hb : b ∈ lower N B) (hn : threshold ≤ N) (he : Even N) (hL : 1 ≤ B) :
    ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ * |cut N x B q - correction b y q| ≤
      0.324021 * log N * mass N B (adjust N x b y) := by
  let T := lower N B
  let g := fun q : ℕ => (q.totient:ℝ)⁻¹
  have hl := log_natCast_nonneg N
  refine le_trans (b:=∑ q ∈ slice N, g q * ∑ d ∈ T with True ∧ d ∣ q, |adjust N x b y d|) ?_ ?_
  · refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← truncated_shift hb hq hL]
    simp only [true_and]
    exact abs_sum_le_sum_abs _ _
  rw [BV.sum_swap_filter (slice N) T (fun _ => True) (fun d q => d ∣ q)
    g (fun d => |adjust N x b y d|),filter_true,mass,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  exact (mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he hd1)
    (abs_nonneg (adjust N x b y d))).trans_eq (by ring)

theorem point (hq : q ∈ slice N) (x : ℝ) (b : ℕ) (y : ℝ) :
    |F20.psiAP x q N - (x + correction b y q) / q.totient| ≤ BV.psiBad x q +
      ((q.totient:ℝ)⁻¹ * |cut N x B q - correction b y q| + (q.totient:ℝ)⁻¹ *
        ∑ p ∈ atMod (capN N) q, tail N x B p) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  have : NeZero q := ⟨by omega⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 x hb.symm) ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_inv_mul,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let s := atMod (capN N) q
  let P := fun p : Pair => (p.1:ℝ) ≤ B
  rw [← sum_filter_add_sum_filter_not s P (proj x N),← sum_filter_add_sum_filter_not s P (tail N x B)]
  have hz : ∑ p ∈ s.filter P, tail N x B p = 0 :=
    sum_eq_zero fun _ hp => ite_eq_left (mem_filter.mp hp).2
  rw [hz,zero_add]
  have key (a t v w : ℝ) : a + (t + v) - (x + w) = (a - x + t - w) + v := by ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun p hp =>
    (ite_eq_right (mem_filter.mp hp).2).symm)

theorem transfer {f : ℕ → ℝ} (hb : b ∈ lower N B) (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N)
    (hQ : capN N ≤ ⌊√(m:ℝ) / (1000*B)⌋₊) (hL : 1 ≤ B) :
    Modal79.discrepancy N b f m ≤ (N:ℝ)/(1+log N)^136 +
      0.324021 * log N * (mass N B (adjust N m b (f m)) + high m B) := by
  have hl := log_natCast_nonneg N
  unfold Modal79.discrepancy
  have key (q : ℕ) : Modal79.target b f m q =
      ((m:ℝ) + correction b (f m) q) / q.totient := by
    unfold Modal79.target Bias79.bias correction
    split <;> simp [add_div]
  simp only [key]
  refine (sum_le_sum (fun q hq => point (B:=B) hq m b (f m))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add (0.324021 * log N)]
  exact add_le_add (A80N05.induction_fee hn (Nat.cast_le.mpr hm))
    (add_le_add (low hb hn he hL) ((A80N05.weight_sum hn he _ (tail_nn N m B)).trans
      (mul_le_mul_of_nonneg_left (high_part hQ) (by positivity))))

#print axioms of_pointwise
#print axioms transfer

open private Article169.Q11.cast_totient_prod from Article169.Q11
open Modal79 (discrepancy target)
open A78N12 (node)
variable {f : ℕ → ℝ} {T A Z : ℝ}

private theorem phi_sq (he : Even N) (hd : Squarefree d) (hc : d.Coprime N) :
    (d:ℝ) ≤ (d.totient:ℝ)^2 := by
  have ho : ¬ 2 ∣ d := fun ht ↦ Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left ht hc) (even_iff_two_dvd.mp he)
  have hp := Nat.prod_primeFactors_of_squarefree hd
  have hp' : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by rw [← Nat.cast_prod,hp]
  have ht := Article169.Q11.cast_totient_prod d.primeFactors
    (fun _ h ↦ (Nat.mem_primeFactors.mp h).1)
  rw [hp] at ht
  have h : (d:ℝ) ≤ (d.totient:ℝ)^2 := by
    rw [ht,← prod_pow,← hp']
    refine prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg _) fun p h ↦ ?_
    obtain ⟨hu,hv,_⟩ := Nat.mem_primeFactors.mp h
    have h2 : 2 ≤ p := hu.two_le
    have hne : p ≠ 2 := fun e ↦ ho (e ▸ hv)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    nlinarith only [h3,sq_nonneg ((p:ℝ)-3)]
  exact h

/-- A secondary term whose conductor is outside the test range costs
at most a millionth of N/log N. No upper bound on its conductor is needed. -/
theorem invisible (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hg : (10^6 * log N^2)^2 ≤ (b:ℝ)) (hv : |f m| ≤ 2*N) :
    discrepancy N b f m ≤ discrepancy N 1 (fun _ => 0) m + 0.000001 * N / log N := by
  have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
  have ht := phi_sq he hd (mem_filter.mp hb).2
  have hp : 10^6 * log N^2 ≤ (b.totient:ℝ) :=
    le_of_sq_le_sq (hg.trans ht) (by positivity)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hx : 0 < (b.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  have h (q : ℕ) :
      |F20.psiAP m q N - target b f m q| ≤
      |F20.psiAP m q N - target 1 (fun _ => 0) m q| +
        (if b ∣ q then 2 * (N:ℝ) * (q.totient:ℝ)⁻¹ else 0) := by
    refine (abs_sub_le _ (target 1 (fun _ => 0) m q) _).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm]
    unfold target Bias79.bias
    by_cases h : b ∣ q
    · simp only [one_dvd,h,ite_true,zero_div,add_zero,add_sub_cancel_left,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)
    simp [h]
  unfold discrepancy
  refine (sum_le_sum (s:=slice N) (fun q _ => h q)).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he h1)
    (by positivity : 0 ≤ 2*(N:ℝ))).trans ?_)
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (log N)),sq_nonneg (log N)]

private theorem sample (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hd : Squarefree b) (hb : b ∈ slice N) (hv : |f (node N k)| ≤ 2*N)
    (hB : log (node N k)^5 ≤ B) (hu : 1000*B ≤ 10^30 * log (node N k)^7)
    (h : Balanced N b f (node N k) B Z) :
    discrepancy N b f (node N k) ≤ 0.000002 * N / log N + 0.324021 * log N *
      (4*B*(Z + (node N k:ℝ)/log (node N k)^10) +
        25000 * log (node N k)^4 * ((node N k:ℝ)/B)) := by
  let m := node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  have hp : 1 ≤ B := (one_le_pow₀ (show 1 ≤ log (node N k) by linarith)).trans hB
  have hQ := (A80N05.node_coverage hn hk).trans (Nat.floor_mono
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hu))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hbase : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ha' := A79N05.tiny hn
    unfold A79N05.remainder at ha'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ha'
  have key (d : ℕ) (g : ℕ → ℝ) (hlo : d ∈ lower N B)
      (hg : Balanced N d g (node N k) B Z) :
      discrepancy N d g m ≤ (1/10^30:ℝ)*N/log N + 0.324021 * log N *
        (4*B*(Z + (m:ℝ)/log m^10) + 25000 * log m^4 * ((m:ℝ)/B)) := by
    have hc := induced (by linarith : 0 ≤ B) (by positivity : 0 ≤ (m:ℝ)/log m^10) hg
      (fun q hq => Single80.bad hn hk (mem_filter.mp hq).1)
    refine (transfer (f:=g) hlo hn he hm hQ hp).trans ?_
    exact add_le_add hbase (mul_le_mul_of_nonneg_left (add_le_add hc
      (high_bound hx ht hp (by linarith))) (by positivity))
  have hu' : (1/10^30:ℝ)*N/log N + 0.000001*N/log N ≤ 0.000002*N/log N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) hl.le
  by_cases hs : (b:ℝ) ≤ B
  · exact (key b f (mem_filter.mpr ⟨hb,hs⟩) h).trans (add_le_add
      ((le_add_of_nonneg_right (by positivity)).trans hu') le_rfl)
  have hlg := A80N05.node_log hn hk
  have hb' : (10^6 * log N^2)^2 ≤ (b:ℝ) := by
    refine le_trans ?_ (hB.trans (le_of_not_ge hs))
    have h1 := pow_le_pow_left₀ (show 0 ≤ 0.99999*log N by positivity) hlg 4
    linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ log (node N k)),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ log N ^ 4 by positivity),
      pow_nonneg hl.le 4]
  have h1 : 1 ∈ lower N B := mem_filter.mpr ⟨A76N12.down hb (one_dvd _),by simpa using hp⟩
  have h0 := key 1 (fun _ => 0) h1 (by
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun d hd' => ?_
    have heq : inverse (signedAP N 1 (node N k) 0) d =
        inverse (signedAP N b (node N k) (f (node N k))) d := by
      refine sum_congr rfl fun q hq => ?_
      have ht' := down hd' (Nat.mem_divisors.mp hq).1
      have hne : ¬ b ∣ q := fun hb' => hs (mem_filter.mp (down ht' hb')).2
      simp [signedAP,correction,hne]
    rw [heq])
  refine (invisible hn he hd hb hb' hv).trans ((add_le_add h0 le_rfl).trans ?_)
  rw [add_right_comm]
  exact add_le_add hu' le_rfl
#print axioms sample

/-- The full test is made at the final atom only. Every other selected
point uses one fewer power of log in the cutoff, two fewer in the tolerance. -/
def Test (N b : ℕ) (f : ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ k ∈ A80N12.sparse N 12, k ≠ 0 →
    let m := node N k
    if m = N-2 then
      Balanced N b f m (10^6 * log m^6) (T * m / (10^6 * log m^8))
    else
      Balanced N b f m (10^8 * log m^5) (0.00025 * m / (10^8 * log m^6))

theorem terminal (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hd : Squarefree b) (hb : b ∈ slice N) (hv : |f (node N k)| ≤ 2*N)
    (hT : 0 ≤ T)
    (h : Balanced N b f (node N k) (10^6 * log (node N k)^6)
      (T * node N k / (10^6 * log (node N k)^8))) :
    discrepancy N b f (node N k) ≤ (1.3*T + 0.0082)*N/log N := by
  let m := node N k
  have hm : (m:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  change 10^38 ≤ log m at ht
  have hp : 1 ≤ log m := by linarith
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hg : 0 < log m := by linarith
  have h0 : 0 < (m:ℝ) := by unfold m; linarith
  have ha : log m^5 ≤ 10^6 * log m^6 :=
    (pow_le_pow_right₀ hp (show 5 ≤ 6 by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hu : 1000 * (10^6 * log m^6) ≤ 10^30 * log m^7 :=
    mul_assoc _ _ _ |>.symm.le.trans (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hp (by decide)) (by positivity) (by positivity))
  refine (sample hn he hk hd hb hv ha hu h).trans ?_
  have h1 : 4*(10^6 * log m^6)*(T*m/(10^6*log m^8) + (m:ℝ)/log m^10) +
      25000*log m^4*((m:ℝ)/(10^6 * log m^6)) ≤ (4*T + 0.02501)*m/log m^2 := by
    field_simp
    linarith only [ht,pow_le_pow_right₀ hp (show 1 ≤ 2 by decide)]
  have h2 := h1.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hk) 2)))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 0.324021 * log N))).trans ?_
  have hN : 0 < (N:ℝ) := h0.trans_le hm
  field_simp
  linarith only [hT]

theorem inner (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hd : Squarefree b) (hb : b ∈ slice N) (hv : |f (node N k)| ≤ 2*N)
    (h : Balanced N b f (node N k) (10^8 * log (node N k)^5)
      (0.00025 * node N k / (10^8 * log (node N k)^6))) :
    discrepancy N b f (node N k) ≤ 0.00041 * node N k + 0.000002*N/log N := by
  let m := node N k
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  change 10^38 ≤ log m at ht
  have hp : 1 ≤ log m := by linarith
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hg : 0 < log m := by linarith
  have h0 : 0 < (m:ℝ) := by unfold m; linarith
  have ha : log m^5 ≤ 10^8 * log m^5 := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hu : 1000 * (10^8 * log m^5) ≤ 10^30 * log m^7 :=
    mul_assoc _ _ _ |>.symm.le.trans (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hp (by decide)) (by positivity) (by positivity))
  refine (sample hn he hk hd hb hv ha hu h).trans ?_
  rw [add_comm (0.00041 * _)]
  refine add_le_add le_rfl ?_
  have h1 : 4*(10^8 * log m^5)*(0.00025*m/(10^8*log m^6) + (m:ℝ)/log m^10) +
      25000*log m^4*((m:ℝ)/(10^8 * log m^5)) ≤ 0.00126*m/log m := by
    field_simp
    linarith only [ht,pow_le_pow_right₀ hp (show 1 ≤ 4 by decide)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 0.324021 * log N)).trans ?_
  have hn' : 0.99999 * log N ≤ log m := A80N05.node_log hn hk
  change _ ≤ 0.00041 * (m:ℝ)
  field_simp
  linarith only [hn',hl]
#print axioms terminal
#print axioms inner

section Quadrature
open A77N12 (middle middle_spec)
open Nodes78 (scale)
open A80N12 (left right ends charge grid indices index raw width node_bounds sparse markedIndex)
open private Article169.A80N12.nearby Article169.A80N12.scale_sqrt
  Article169.A80N12.raw_last Article169.A80N12.original Article169.A80N12.bounds
  Article169.A80N12.step_tiny Article169.A80N12.index_bound
  Article169.A80N12.first_bounds from A80N12
open private Article169.A77N12.cn from A77N12

/-- Integrate the linear envelope against 1/m before summing.
The envelope only pays for the length of the integration interval. -/
theorem linear_charge {K : ℝ} (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (h : ∀ i ∈ indices N K, discrepancy N b f (A80N12.node N K i) ≤
      0.00041 * A80N12.node N K i + 3*((N:ℝ)/√(log N))) :
    charge N b f K ≤ 0.000822 * N := by
  have hp : 0 < log N := by linarith only [Grid80.tall hn]
  have h1 (m : ℕ) (hm : m ∈ middle N 0.000001) :
      ends N b f K m / m ≤ 0.000821 + (6*((N:ℝ)/√(log N)))*(m:ℝ)⁻¹ := by
    have hi := Article169.A80N12.index_bound hn hk hm
    have hl : (left N K m:ℝ) ≤ m :=
      Nat.cast_le.mpr (Article169.A80N12.bounds hn hk hu hm).2.1
    have hr : (right N K m:ℝ) ≤ 1.001 * m := by
      have hs := mul_le_mul_of_nonneg_right (Article169.A80N12.step_tiny hn hk hm)
        (Real.sqrt_nonneg m)
      linarith only [width hn hk hu hm,hl,hs,sq_sqrt (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m]
    have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 2) ((middle_spec _).mp hm).1)
    have ha : discrepancy N b f (left N K m) ≤
        0.00041 * left N K m + 3*((N:ℝ)/√(log N)) :=
      h (index N K m) (mem_range.mpr (by omega))
    have hb : discrepancy N b f (right N K m) ≤
        0.00041 * right N K m + 3*((N:ℝ)/√(log N)) :=
      h (index N K m + 1) (mem_range.mpr (by omega))
    rw [← div_eq_mul_inv,div_le_iff₀ h0,add_mul,div_mul_cancel₀ _ h0.ne',ends]
    linarith only [ha,hb,hl,hr,h0]
  have hc : ((middle N 0.000001).card:ℝ) ≤ N := by
    rw [Nat.cast_le]
    refine le_trans (card_le_card (t:=range N) ?_) (card_range _).le
    exact fun m hm => mem_range.mpr (lt_of_lt_of_le ((middle_spec _).mp hm).2.1 (Nat.sub_le _ _))
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hw := (Nodes78.mass hn).trans (Article169.A80N12.scale_sqrt hn)
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 0.000821))
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6*((N:ℝ)/√(log N))))).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

def rate : ℝ := 4096 / (12:ℕ)

theorem quadrature (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hx : 10^20 ≤ b) (hf : Nodal79.Profile N f)
    (ht : discrepancy N b f (N-2) ≤ A*N/log N)
    (h : ∀ i ∈ indices N rate, discrepancy N b f (raw N rate i) ≤
      0.00041 * raw N rate i + (N:ℝ)/log N) :
    grid N b f rate ≤ (A + 0.00225) * N := by
  have hk : 300 ≤ rate := by norm_num [rate]
  have hu : rate ≤ 10^6 := by norm_num [rate]
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  rw [le_div_iff₀ hp,mul_comm _ (log N)] at ht
  have hs : √(log N) ≤ log N := by
    rw [sqrt_le_iff]
    refine ⟨hp.le,?_⟩
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hq : (N:ℝ) / log N ≤ N / √(log N) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs
  have hc : charge N b f rate ≤ 0.000822 * N := by
    apply linear_charge hn hk hu
    intro i hi
    obtain ⟨j,hj,h1,h2⟩ := Article169.A80N12.nearby hn hk hu hi
    have h4 : 3 * (1/10^30:ℝ) * N / log N ≤ (N:ℝ) / log N :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num)) hp.le
    linarith only [A80N12.variation hn he hd hx hf h1 (node_bounds hn rate i).2,h2,h j hj,h4,hq,
      (Nat.cast_le.mpr h1 : (raw N rate j:ℝ) ≤ A80N12.node N rate i)]
  unfold grid
  refine (add_le_add ht (min_le_right _ _)).trans ?_
  unfold rate at *
  push_cast at *
  linarith only [hc,Nat.cast_nonneg (α:=ℝ) N]
#print axioms quadrature

variable {β σ : ℝ}
open Power79 (value cutValue)

/-- Convert the test to the two bounds used by quadrature, leaving headroom
in the interior for a decaying secondary term. -/
private theorem samples (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (ht : 0 ≤ T) (ht' : T ≤ 0.05) (h : Test N b (value β σ) T) :
    discrepancy N b (value β σ) (N-2) ≤ (1.3*T + 0.0082)*N/log N ∧
    ∀ i ∈ indices N rate, discrepancy N b (value β σ) (raw N rate i) ≤
      0.00041 * raw N rate i + 0.1*N/log N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have aux (i : ℕ) (hi : i ∈ indices N rate) :
      (raw N rate i = N-2 → discrepancy N b (value β σ) (raw N rate i) ≤
        (1.3*T + 0.0082)*N/log N) ∧
      discrepancy N b (value β σ) (raw N rate i) ≤ 0.00041 * raw N rate i + 0.1*N/log N := by
    rw [rate,Article169.A80N12.original hn (show 0 < 12 by decide)]
    let k := markedIndex N 12 i
    have hk : k ∈ sparse N 12 := mem_image_of_mem _ hi
    by_cases hz : k = 0
    · have hz' : markedIndex N 12 i = 0 := hz
      have h0 : 0 < β := by linarith
      simp [hz',node,discrepancy,target,F20.psiAP,Bias79.bias,value,zero_rpow h0.ne']
      constructor <;> intros <;> positivity
    have hm : (node N k:ℝ) ≤ N :=
      Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
    have hv : |value β σ (node N k)| ≤ 2*N := by
      have h0 : 0 < β := by linarith
      have hc := Power79.uncut hβ hu (Power79.node_large hn hz)
      rw [value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (node N k:ℝ)^β / β),← hc]
      refine (mul_le_of_le_one_left (le_min (Nat.cast_nonneg _) (by positivity)) hs).trans ?_
      exact (min_le_left _ _).trans (hm.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) N]))
    have htest := h k hk hz
    dsimp only at htest
    by_cases hm' : node N k = N-2
    · rw [ite_eq_left hm'] at htest
      have hj := terminal hn he hz hd hb hv ht htest
      refine ⟨fun _ => hj, hj.trans ?_⟩
      refine le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) hl.le)
    rw [ite_eq_right hm'] at htest
    refine ⟨fun e => (hm' e).elim, (inner hn he hz hd hb hv htest).trans ?_⟩
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)) hl.le)
  refine ⟨?_,fun i hi => (aux i hi).2⟩
  have hend := Article169.A80N12.raw_last hn (show 300 ≤ rate by norm_num [rate])
  simpa only [hend] using
    (aux (⌊rate * log N⌋₊+1) (mem_range.mpr (Nat.lt_succ_self _))).1 hend

/-- The real secondary term can persist even at beta = 1 for a large
squarefree conductor. In particular it need not lie below either cutoff. -/
theorem corrected (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hx : 10^20 ≤ b) (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (h : Test N b (value β σ) 0.0149) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨ht,hi⟩ := samples hn he hd hb hβ hu hs (by norm_num) (by norm_num) h
  have hf := Power79.profile hβ hu hs N
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hq : grid N b (fun m => σ * cutValue β m) rate ≤
      ((1.3*0.0149 + 0.0082) + 0.00225)*N := by
    apply quadrature hn he hd hx hf
    · have h9 := (Article169.A80N12.first_bounds hn).1.trans (Article169.A80N12.first_bounds hn).2
      simpa only [discrepancy,target,value,Power79.uncut hβ hu h9] using ht
    intro i hmem
    have hv := hi i hmem
    rw [rate,Article169.A80N12.original hn (show 0 < 12 by decide)] at hv ⊢
    have hc (j : ℕ) : cutValue β (node N j) = (node N j:ℝ)^β / β := by
      by_cases hz : j = 0
      · have hpos : 0 < β := by linarith
        simp [node,hz,cutValue,Real.zero_rpow hpos.ne']
      exact Power79.uncut hβ hu (Power79.node_large hn hz)
    simp only [discrepancy,target,value,hc] at hv ⊢
    exact hv.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num)) hl.le))
  exact (A80N12.pooled_grid hn he hd hx hf (by norm_num [rate]) (by norm_num [rate])
    (hq.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)))).imp_right And.left

private theorem ordinary_cost (hn : threshold ≤ N) (he : Even N)
    (ht : discrepancy N b (fun _ => 0) (N-2) ≤ 0.06742*N/log N)
    (hi : ∀ i ∈ indices N rate, discrepancy N b (fun _ => 0) (raw N rate i) ≤
      0.00041 * raw N rate i + (N:ℝ)/log N) :
    Charge55.totalErr N ≤ 0.1056 * H N := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (10^20)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hf : Nodal79.Profile N (fun _ => 0) := by
    simpa only [zero_mul] using Power79.profile (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
      (by norm_num : |(0:ℝ)| ≤ 1) N
  have heq (m : ℕ) : discrepancy N p (fun _ => 0) m = discrepancy N b (fun _ => 0) m := by
    simp [discrepancy,target,Bias79.bias]
  have hg := quadrature (A:=0.06742) (b:=p) hn he hpr.squarefree hp hf
    (by rw [heq]; exact ht) (fun i hmem => by rw [heq]; exact hi i hmem)
  have hv := A80N12.effective hn he hpr.squarefree hp hf
    (show 300 ≤ rate by norm_num [rate]) (by norm_num [rate])
  have hw : Bias79.error N p (Modal79.amplitude N (Modal79.cut N (fun _ => 0))) =
      Charge55.totalErr N := by
    simp [Bias79.error,Bias79.rest,Bias79.bias,Modal79.amplitude,Modal79.cut,Charge55.totalErr]
  rw [hw] at hv
  refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)) le_rfl).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]
#print axioms corrected
#print axioms ordinary_cost

/-- A decaying secondary term (including the ordinary zero profile)
can use the larger A80N17 budget. -/
theorem decay_budget (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : σ = 0 ∨ Decay79.Decays N b β)
    (h : Test N b (value β σ) 0.0455) :
    Charge55.totalErr N ≤ 0.1056 * H N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
  obtain ⟨ht,hi⟩ := samples hn he hd hb hβ hu hs (by norm_num) (by norm_num) h
  have h0 (m : ℕ) (hm : m ≤ N) : discrepancy N b (fun _ => 0) m ≤
      discrepancy N b (value β σ) m + 0.000065*N/log N := by
    rcases hc with hz|hc
    · subst σ
      rw [show value β 0 = fun _ => 0 by funext j; simp [value]]
      exact le_add_of_nonneg_right (by positivity)
    exact (Decay79.comparison hn he h1 hm hβ hs).trans
      (add_le_add le_rfl (Decay79.small hn h1 hc))
  apply ordinary_cost (b:=b) hn he
  · refine (h0 _ (Nat.sub_le _ _)).trans ((add_le_add ht le_rfl).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) hl.le
  intro i hmem
  have hm : raw N rate i ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  refine (h0 _ hm).trans ((add_le_add (hi i hmem) le_rfl).trans ?_)
  rw [add_assoc,← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) hl.le)

private theorem collect (hn : threshold ≤ N) (he : Even N)
    (h : Charge55.totalErr N ≤ 0.1056 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := A80N17.pooled_of_error hn he (by linarith only [h,P13.hpos (above hn)])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

theorem ordinary (hn : threshold ≤ N) (he : Even N)
    (h : Test N 1 (fun _ => 0) 0.0455) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  apply collect hn he
  apply decay_budget hn he squarefree_one hi (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
    (by norm_num : |(0:ℝ)| ≤ 1) (Or.inl rfl)
  rw [show value 1 0 = fun _ => 0 by funext j; simp [value]]
  exact h

/-- No restriction on the upper size of the primitive conductor.
Below 10^20 the displayed decay condition is still needed. -/
theorem real_character (hn : threshold ≤ N) (he : Even N) {r : Pair}
    (hr : r ∈ active N) (hr2 : r.2^2 = 1)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1)
    (hc : 10^20 ≤ r.1 ∨ Decay79.Decays N r.1 β)
    (h : Test N r.1 (value β (-(r.2 N).re))
      (if Decay79.Decays N r.1 β then 0.0455 else 0.0149)) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := A80N05.in_packet.mp (mem_filter.mp hr).1
  have hh : r.1 ∈ slice N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_trans (by decide) hp.1,hp.2.1⟩,(mem_filter.mp hr).2⟩
  have hs : |-(r.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
  have hd := (A80N05.active_real he hr hr2).1
  split at h
  · rename_i hdec
    exact collect hn he (decay_budget hn he hd hh hβ hu hs (Or.inr hdec) h)
  · rename_i hdec
    exact corrected hn he hd hh (hc.resolve_right hdec) hβ hu hs h


/- An unconditional integral of actual signed low-modulus errors. Each cell
can use whichever earlier sample gives the best bound after transport.
Only the sparse samples occur, even if different cells pick different ones. -/
def limit (N m : ℕ) : ℝ :=
  if m = N-2 then 10^6 * log m^6 else 10^8 * log m^5

def actual (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
  let B := limit N m
  0.000002 * N / log N + 0.324021 * log N *
    (mass N B (inverse (signedAP N b m (f m))) + 4*B*((m:ℝ)/log m^10) +
      25000*log m^4*((m:ℝ)/B))

theorem at_raw (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hf : Nodal79.Profile N f) (i : ℕ) :
    discrepancy N b f (raw N rate i) ≤ actual N b f (raw N rate i) := by
  rw [rate,Article169.A80N12.original hn (show 0 < 12 by decide)]
  let k := markedIndex N 12 i
  let m := node N k
  change discrepancy N b f m ≤ actual N b f m
  by_cases hz : m = 0
  · have hf0 := hf.size 0 (Nat.zero_le _)
    have h0 : f 0 = 0 := abs_nonpos_iff.mp (by simpa using hf0)
    simp [hz,actual,discrepancy,target,Bias79.bias,h0,F20.psiAP]
  have hk : k ≠ 0 := fun h => hz (by simp [m,node,h])
  have ht : 10^38 ≤ log m := (Small80.at_node hn hk).2.1
  have hp : 1 ≤ log m := by linarith
  have hl : 0 < log m := by linarith
  have ha : log m^5 ≤ limit N m := by
    unfold limit
    split
    · exact (pow_le_pow_right₀ hp (show 5 ≤ 6 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hu : 1000 * limit N m ≤ 10^30 * log m^7 := by
    unfold limit
    split <;> rw [← mul_assoc] <;> exact mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hp (by decide)) (by positivity) (by positivity)
  have hv : |f m| ≤ 2*N := by
    refine (hf.size m (min_le_left _ _)).trans ?_
    have hm : (m:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) N]
  have hpos : 0 < 4 * limit N m := mul_pos (by norm_num) ((by positivity : 0 < log m^5).trans_le ha)
  let z := mass N (limit N m) (inverse (signedAP N b m (f m)))
  have hh : Balanced N b f m (limit N m) (z/(4*limit N m)) :=
    le_of_eq (mul_div_cancel₀ z hpos.ne').symm
  refine (sample hn he hk hd hb hv ha hu hh).trans_eq ?_
  rw [actual,ite_eq_right hz,mul_add (4 * _),mul_div_cancel₀ z hpos.ne']

def prior (N m : ℕ) := (indices N rate).filter fun i => raw N rate i ≤ m

private theorem nonempty (N m : ℕ) : (prior N m).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  simp [raw]

def envelope (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  (prior N m).inf' (nonempty N m) fun i =>
    actual N b f (raw N rate i) + ((m:ℝ)-raw N rate i)*log N +
      3 * (1/10^30:ℝ) * N / log N

def integral (N b : ℕ) (f : ℕ → ℝ) :=
  log N * actual N b f (N-2) +
    (1.000001 * (∑ m ∈ middle N 0.000001,
      (envelope N b f (left N rate m) + envelope N b f (right N rate m)) / m) +
      0.486034 * N / rate + 0.000000000001 * N)

private theorem cost (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hf : Nodal79.Profile N f) (hd' : Squarefree d) (hx : 10^20 ≤ d)
    (heq : ∀ m, discrepancy N d f m = discrepancy N b f m) :
    grid N d f rate ≤ integral N b f := by
  have h (m : ℕ) (hm : m ≤ N-2) : discrepancy N d f m ≤ envelope N b f m := by
    refine Finset.le_inf' _ _ fun i hi => ?_
    have hv := A80N12.variation hn he hd' hx hf (mem_filter.mp hi).2 hm
    have hw := at_raw hn he hd hb hf i
    rw [← heq] at hw
    exact hv.trans (add_le_add (add_le_add hw le_rfl) le_rfl)
  have hlast := at_raw hn he hd hb hf (⌊rate*log N⌋₊+1)
  rw [Article169.A80N12.raw_last hn (by norm_num [rate]),← heq] at hlast
  refine add_le_add (mul_le_mul_of_nonneg_left hlast (log_natCast_nonneg _))
    ((min_le_right _ _).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1.000001)) le_rfl) le_rfl))
  refine sum_le_sum fun m _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact add_le_add (h _ (node_bounds hn rate _).2) (h _ (node_bounds hn rate _).2)

theorem integrated (hn : threshold ≤ N) (he : Even N) (hd : Squarefree b)
    (hb : b ∈ slice N) (hf : Nodal79.Profile N f) (hx : 10^20 ≤ b) :
    grid N b f rate ≤ integral N b f :=
  cost hn he hd hb hf hd hx (fun _ => rfl)

theorem total (hn : threshold ≤ N) (he : Even N) :
    Charge55.totalErr N ≤ 1.0000001 / log N ^ 2 * integral N 1 (fun _ => 0) +
      0.000000871 * H N := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (10^20)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hf : Nodal79.Profile N (fun _ => 0) := by
    simpa only [zero_mul] using Power79.profile (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
      (by norm_num : |(0:ℝ)| ≤ 1) N
  have hg := cost hn he squarefree_one hi hf hpr.squarefree hp
    (fun _ => by simp [discrepancy,target,Bias79.bias])
  have hv := A80N12.effective hn he hpr.squarefree hp hf
    (show 300 ≤ rate by norm_num [rate]) (by norm_num [rate])
  have hw : Bias79.error N p (Modal79.amplitude N (Modal79.cut N (fun _ => 0))) =
      Charge55.totalErr N := by
    simp [Bias79.error,Bias79.rest,Bias79.bias,Modal79.amplitude,Modal79.cut,Charge55.totalErr]
  rw [hw] at hv
  exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl)

/-- One budget across the whole sparse grid. This allows excesses on
individual samples without a pointwise bound there. -/
theorem pooled_of_integral (hn : threshold ≤ N) (he : Even N)
    (h : integral N 1 (fun _ => 0) ≤ 0.06979 * N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  suffices hp : Joint.Pooled N 1.699998 from ⟨hp,(Budget64.exact_rows hn _).mp hp⟩
  apply A80N17.pooled_of_error hn he
  refine (total hn he).trans ((add_le_add (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)) le_rfl).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

end Quadrature
#print axioms pooled_of_integral
#print axioms at_raw
#print axioms invisible
#print axioms decay_budget
#print axioms ordinary
#print axioms real_character
#print axioms integrated
#print axioms total
end Article169.A81N12
