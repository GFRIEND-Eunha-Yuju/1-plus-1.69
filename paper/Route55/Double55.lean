import Route55.Band55
import Route55.L17
import Route55.D03
import Route55.D05
import Route55.D06
import Route55.D07
import Route55.D08

/-! Sum the six unordered pair classes and account for their full discrepancies. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Double55
open Finset Sift Kernel53 Ideal53 Scheme53 Charge55 Band55 Duo55
open GoldbachBelowTwo GoldbachBelowTwo.Sieve
variable {N : ℕ}

def keys : Finset (List ℕ) := [[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]].toFinset
def loss (N : ℕ) (t : Finset ℕ) :=
  |test true N (modulus t) ordinary (Duo55.radius N) (realAP N) -
    price true N (modulus t) ordinary (Duo55.radius N) (T09.X N)|

theorem cover (hn : threshold ≤ N) :
    (∑ t ∈ duo N, loss N t) ≤
    ∑ k ∈ keys, ∑ t ∈ (duo N).filter (· ∈ eligible N k), loss N t := by
  simp only [sum_filter]
  rw [sum_comm (s := keys)]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨k,hk,h⟩ := BD08.fits hn ht
  refine le_trans (b := if t ∈ eligible N k then loss N t else 0) (by rw [ite_eq_left hk]) ?_
  exact single_le_sum (f := fun j => if t ∈ eligible N j then loss N t else 0)
    (fun j _ => by split <;> [exact abs_nonneg _; exact le_rfl])
    (show k ∈ keys from List.mem_toFinset.mpr h)

theorem error (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, loss N t) ≤ 18 * totalErr N := by
  refine (cover hn).trans ?_
  have h : (∑ _k ∈ keys, ((1:ℝ) + 2) * totalErr N) = 18 * totalErr N := by
    rw [sum_const, show keys.card = 6 by decide, nsmul_eq_mul]
    norm_num
    ring
  rw [← h]
  refine sum_le_sum fun k _ => ?_
  exact BL17.marks_abs_sum (D := fun _ => Duo55.radius N) (k := k) hn
    (fun _ ht => (mem_filter.mp ht).2)
    (fun _ ht => BD06.size hn (mem_filter.mp ht).1) true (by norm_num)
    (fun _ _ => BL04.beta hn he _)

theorem bound (hn : threshold ≤ N) (he : Even N) :
    moments N ≤ 12.92002 * H N * 1.342892 * 0.09475 + 18 * totalErr N := by
  have hp := P13.hpos (above hn)
  have hrec : 0 ≤ reciprocal N := sum_nonneg fun _ _ => by positivity
  have hprice := price_cap hn he (BD07.pair_factor_le hn le_rfl) (by norm_num)
  rw [BD03.moments_eq hn,pairSum]
  refine le_trans ?_ (add_le_add (mul_le_mul hprice (BD05.harmonic hn)
    hrec (by positivity)) (error hn he))
  rw [reciprocal, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ =>
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (Duo55.radius N)).2.trans ?_
  have h : scalar N (Duo55.radius N) * (1 / ((modulus t).totient : ℝ)) =
      price true N (modulus t) ordinary (Duo55.radius N) (T09.X N) := by
    unfold price scalar
    ring
  rw [h,loss,add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

end Article169.Double55
