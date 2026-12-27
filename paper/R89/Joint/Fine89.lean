import D89N01
import D89N04
import D89N06
import B89N05

/-! A Chen bound at fixed height. We use the joint estimate before
separating the first moment, and retain the ordering of both large factors
in the switched triple. The two sieves have different support radii. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Fine89
open Finset Real
open A88N05 (abovePrimes survivors)
variable {N : ℕ}

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.713986464858148740117 * H N < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - C89N03.M N at hm
  linarith only [ht,hm,C89N03.chen hn he,P13.hpos (above hn)]

theorem prime_cut (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a)
    {p : ℕ} (hp : p ∈ abovePrimes N a) :
    (N:ℝ)^(0.166666:ℝ) ≤ p := by
  have hl : (1:ℝ) < N := by exact_mod_cast (above hn)
  exact (rpow_le_rpow_of_exponent_le hl.le (by linarith only [ha] : (0.166666:ℝ) ≤ a)).trans
    (mem_filter.mp hp).2.2.le

theorem rough (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    B89N05.Flex.Rough (abovePrimes N a) N := by
  intro m hm
  have pr := (mem_filter.mp hm).2.1
  refine ⟨pr.one_lt,?_⟩
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp hd]
  exact prime_cut hn ha hm

theorem pairs (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card:ℝ) ≤
      (8.000033196 * (2 * log ((1-a)/a) + 90/log N) + 1/10^99) * H N := by
  have hl : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos hl
  have ht : ∀ t ∈ abovePrimes N a, 0.166666 * log N ≤ log t := by
    intro t ht
    have hN := zero_lt_one.trans hl
    have h := log_le_log (rpow_pos_of_pos hN _) (prime_cut hn ha ht)
    rwa [log_rpow hN] at h
  refine (B89N05.Flex.switch_pairs_rough _ _ hn he
    (A88N05.band_above hn (by linarith only [ha])) (rough hn ha) ht).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (C89N05.region_card hn ha hb)
    (by positivity : 0 ≤ 8.000033196 * CN N / log N)) (le_refl (H N / 10^99))).trans_eq ?_
  unfold H
  ring

theorem excluded (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) :
    (B b N:ℝ) ≤ (8.000033196 * c + 1/10^37) * H N := by
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [D89N06.bridge_finer hn hb hcut,pairs hn he ha ha',hp,
    mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hc hp.le]

theorem log_cut :
    log ((1-0.4777029209736145180)/0.4777029209736145180) ≤ 0.0892475078674770973 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4777029209736145180) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580607 * H N < (D 0.91461917011694 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.91461917011694, Nat.cast_add] at h
  have h' := excluded hn he (b:=0.91461917011694) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.91461917011694 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p91461917011694 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91461917011694 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms chen
#print axioms pairs
#print axioms excluded
#print axioms log_cut
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p91461917011694
end Article169.Fine89
