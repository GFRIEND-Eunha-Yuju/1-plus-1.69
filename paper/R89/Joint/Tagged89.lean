import A88N05
import Weight88
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Shift89
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open A88N05 (PrimeBand region onAP proj twist)
variable {N n q r u : ℕ} {S B : Finset ℕ}

open Switch88 (atom total test Tagged Admissible single_cost tau moment)

open private Article169.A77N12.cn from A77N12
open private Article169.A86N20.log_large from A86N20
theorem region_count (hB : PrimeBand B N) (hs : S ⊆ Ioc (w N) N) :
    ∑ x ∈ region S B N, tau (N - x.1*x.2) ≤ (N:ℝ) * (1 + log N)^3 := by
  let f := fun x : ℕ × ℕ => x.1*x.2
  have hm : ∀ x ∈ region S B N, f x ∈ Icc 0 N :=
    fun x hx => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_sum fun n hn => ?_) (moment N)
  let T := (region S B N).filter fun x => f x = n
  have hn0 (x : ℕ × ℕ) (hx : x ∈ T) : 0 < x.1 ∧ 0 < n := by
    obtain ⟨h,hf⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
    have h1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs ha)).1
    exact ⟨h1, hf ▸ Nat.mul_pos h1 (hB.point x.2 hb).1.pos⟩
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

theorem moment_cost (hB : PrimeBand B N) (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) :
    ∑ x ∈ region S B N, tau (N-x.1*x.2) / log N ^ 6 ≤ H N / 10^130 := by
  have hl := Article169.A86N20.log_large hn
  have hp : 0 < log N := by linarith only [hl]
  have hcn := Article169.A77N12.cn N
  have hc : 0 ≤ CN N := by linarith only [hcn]
  rw [← sum_div]
  have h : (1+log N)^3 ≤ (2 * log N)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hl]) _
  refine (div_le_div_of_nonneg_right ((region_count hB hs).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) (by positivity)).trans ?_
  rw [H]
  have t : 8 * (10:ℝ)^130 ≤ CN N * log N :=
    (show 8 * (10:ℝ)^130 ≤ 0.66004 * 10^140 by norm_num).trans
      (mul_le_mul hcn hl (by norm_num) hc)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) N)]



theorem product_tag (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S B N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd => hr p hp ?_⟩
  have hpr : p.Prime := Sift.is_prime N _ p hp
  rcases hpr.dvd_mul.mp hd with h|h
  · exact h
  obtain ⟨hq',_,hh⟩ := hb.point x.2 hq
  have e := (Nat.prime_dvd_prime_iff_eq hpr hq').mp h
  subst p
  have hl := (mem_filter.mp hp).2.1
  have hl0 : 0 < log N := by linarith only [Grid80.tall hn]
  exact ((div_lt_iff₀ hl0).mp hl).not_ge hh |>.elim

#print axioms moment_cost
#print axioms product_tag
end Article169.Shift89
