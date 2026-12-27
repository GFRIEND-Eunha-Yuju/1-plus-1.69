import Primitive88
import Moment88
/-! An absolute bound for the cost of losing coprimality at one prime.
The same prime may occur to any multiplicity in the first coordinate.
It can vary from one first coordinate to another. -/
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


def Tagged (N n : ℕ) : Prop :=
  ∃ r, ∀ p ∈ cutPrimes N, p ∣ n → p = r ∧ log N ^ 6 ≤ (p:ℝ)-1

structure Admissible (S : Finset ℕ) (N : ℕ) : Prop where
  range : S ⊆ Ioc (w N) N
  tag : ∀ m ∈ S, Tagged N m

def defect (N n q : ℕ) : ℝ := total N n q / (q.totient:ℝ) - test N n q

theorem unit_zero (hn : n ≤ N) (hq : q ∈ slice N) (hc : n.Coprime q) :
    defect N n q = 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  rw [defect,unit_total hn hq hc,mul_div_cancel_right₀ _ hp.ne',sub_self]

theorem drop_bound (hn : threshold ≤ N) (hle : n ≤ N)
    (ht : ∀ p ∈ cutPrimes N, p ∣ n → p = r ∧ log N ^ 6 ≤ (p:ℝ)-1)
    (hw : weight N q ≠ 0) (hc : ¬ n.Coprime q) :
    r ∣ q ∧ N ≠ n ∧ |defect N n q| ≤ test N n (q/r) / log N ^ 6 := by
  obtain ⟨hm,hs,hp,_⟩ := A86N09.support hn hw
  have hq := (mem_filter.mp hm).1
  have ha := (mem_filter.mp hq).2
  have hq0 : q ≠ 0 := (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1).ne'
  obtain ⟨l,hl,hd,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨rfl,hsz⟩ := ht l (hp (Nat.mem_primeFactors.mpr ⟨hl,hv,hq0⟩)) hd
  have hne : N ≠ n := by
    intro h
    exact hc (h ▸ ha.symm)
  refine ⟨hv,hne,?_⟩
  obtain ⟨u,rfl⟩ := hv
  have hcop := Nat.coprime_of_squarefree_mul hs
  have hnc : n.Coprime u := by
    refine Nat.coprime_of_dvd fun p hpp hpn hpu => ?_
    have hv' := dvd_mul_of_dvd_right hpu l
    have e := (ht p (hp (Nat.mem_primeFactors.mpr ⟨hpp,hv',hq0⟩)) hpn).1
    exact hl.coprime_iff_not_dvd.mp hcop (e ▸ hpu)
  have hl0 : 0 < log N := by linarith only [Grid80.tall hn]
  have ht0 : 0 ≤ test N n u := by unfold test; split <;> norm_num
  rw [defect,erase_exact hle hq hs hl hd hnc,Nat.mul_div_cancel_left _ hl.pos,
    abs_of_nonneg (div_nonneg ht0 ((pow_pos hl0 _).le.trans hsz))]
  exact div_le_div_of_nonneg_left ht0 (pow_pos hl0 _) hsz

theorem single_cost (hn : threshold ≤ N) (hle : n ≤ N) (ht : Tagged N n) :
    ∑ q ∈ Product85.moduli N, |weight N q * defect N n q| ≤ tau (N-n) / log N ^ 6 := by
  obtain ⟨r,ht⟩ := ht
  let F := (Product85.moduli N).filter fun q => r ∣ q ∧ q/r ∈ (N-n).divisors
  have hc : F.card ≤ (N-n).divisors.card := by
    refine card_le_card_of_injOn (fun q => q/r) (fun q h => (mem_filter.mp h).2.2) ?_
    intro x hx y hy h
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2.1).symm.trans
      ((congrArg (r * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2.1))
  have hlt : 0 ≤ log N ^ 6 := by positivity
  calc
    _ ≤ ∑ q ∈ Product85.moduli N, (if r ∣ q ∧ q/r ∈ (N-n).divisors then (1:ℝ) else 0) /
        log N ^ 6 := by
      refine sum_le_sum fun q hq => ?_
      have h0 : 0 ≤ (if r ∣ q ∧ q/r ∈ (N-n).divisors then (1:ℝ) else 0) / log N ^ 6 :=
        div_nonneg (by split <;> norm_num) hlt
      by_cases hw : weight N q = 0
      · rwa [hw,zero_mul,abs_zero]
      by_cases hunit : n.Coprime q
      · rwa [unit_zero hle (mem_filter.mp hq).1 hunit,mul_zero,abs_zero]
      obtain ⟨hr,hne,h⟩ := drop_bound hn hle ht hw hunit
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q)).trans (h.trans_eq ?_)
      have hpos : N-n ≠ 0 := by omega
      simp [test,hr,Nat.mem_divisors,hpos]
    _ ≤ _ := by
      rw [← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hlt

theorem product_tag (hn : threshold ≤ N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd => hr p hp ?_⟩
  have hpr : p.Prime := Sift.is_prime N _ p hp
  rcases hpr.dvd_mul.mp hd with h|h
  · exact h
  have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
  have e := (Nat.prime_dvd_prime_iff_eq hpr hq').mp h
  subst p
  have hh := (mem_filter.mp hq).2
  obtain ⟨_,hl⟩ := mem_filter.mp hp
  have hl0 : 0 < log N := by linarith only [Grid80.tall hn]
  linarith only [(div_lt_iff₀ hl0).mp hl.1,hh,hl0]

#print axioms drop_bound
#print axioms single_cost
#print axioms product_tag
end Article169.Switch88
