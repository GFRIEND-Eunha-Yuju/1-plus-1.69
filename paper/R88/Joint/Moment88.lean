import C86N05
/-! A shifted second moment controls the sum over all m*t with t prime.
At a fixed product, the first coordinate injects into its divisors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Switch88
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open C86N05 (region onAP proj twist)
variable {N n q r u : ℕ} {S : Finset ℕ}

open private Article169.A77N12.cn from A77N12
open private Article169.A86N20.log_large from A86N20

def tau (n : ℕ) : ℝ := n.divisors.card

theorem moment (N : ℕ) :
    (∑ n ∈ Icc 0 N, tau n * tau (N-n)) ≤ (N:ℝ) * (1 + log N)^3 := by
  have h : (∑ n ∈ Icc 0 N, tau n ^ 2) ≤ (N:ℝ) * (1 + log N)^3 := by
    rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩ : 0 ∈ Icc 0 N)]
    rw [show (Icc 0 N).erase 0 = Ioc 0 N by ext; simp]
    simpa [tau] using sum_divisors_sq_Ioc 0 N
  have r : (∑ n ∈ Icc 0 N, tau (N-n)^2) = ∑ n ∈ Icc 0 N, tau n^2 := by
    refine sum_bij' (fun n _ => N-n) (fun n _ => N-n) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro n hn; simp only [mem_Icc] at *;omega
  have k := sum_le_sum (s:=Icc 0 N) (fun n _ =>
    show 2 * (tau n * tau (N-n)) ≤ tau n ^ 2 + tau (N-n) ^ 2 from by
      linarith only [sq_nonneg (tau n - tau (N-n))])
  rw [sum_add_distrib,← mul_sum,r] at k
  linarith only [k,h]

theorem region_count (hs : S ⊆ Ioc (w N) N) :
    ∑ x ∈ region S N, tau (N - x.1*x.2) ≤ (N:ℝ) * (1 + log N)^3 := by
  let f := fun x : ℕ × ℕ => x.1*x.2
  have hm : ∀ x ∈ region S N, f x ∈ Icc 0 N :=
    fun x hx => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_sum fun n hn => ?_) (moment N)
  let T := (region S N).filter fun x => f x = n
  have hn0 (x : ℕ × ℕ) (hx : x ∈ T) : 0 < x.1 ∧ 0 < n := by
    obtain ⟨h,hf⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
    have h1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs ha)).1
    exact ⟨h1, hf ▸ Nat.mul_pos h1 (mem_filter.mp (mem_filter.mp hb).1).2.pos⟩
  have hc : T.card ≤ n.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      apply Nat.mem_divisors.mpr
      exact ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,(hn0 x hx).2.ne'⟩
    · intro x hx y hy he
      have e : x.1*x.2 = y.1*y.2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [← he] at e
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (hn0 x hx).1 e)
  calc
    _ = ∑ _ ∈ T, tau (N-n) :=
      sum_congr rfl fun x hx => by rw [show x.1*x.2 = n from (mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

theorem moment_cost (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) :
    ∑ x ∈ region S N, tau (N-x.1*x.2) / log N ^ 6 ≤ H N / 10^130 := by
  have hl := Article169.A86N20.log_large hn
  have hp : 0 < log N := by linarith only [hl]
  have hcn := Article169.A77N12.cn N
  have hc : 0 ≤ CN N := by linarith only [hcn]
  rw [← sum_div]
  have h : (1+log N)^3 ≤ (2 * log N)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hl]) _
  refine (div_le_div_of_nonneg_right ((region_count hs).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) (by positivity)).trans ?_
  rw [H]
  have t : 8 * (10:ℝ)^130 ≤ CN N * log N :=
    (show 8 * (10:ℝ)^130 ≤ 0.66004 * 10^140 by norm_num).trans
      (mul_le_mul hcn hl (by norm_num) hc)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) N)]

#print axioms moment
#print axioms region_count
#print axioms moment_cost
end Article169.Switch88
