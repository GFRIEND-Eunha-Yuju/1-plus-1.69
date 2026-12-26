import Route58.Boost58
import Route58.N07
import Route58.N11

/-! Pay for every repeated anchor using the ordered second moment. This leaves
only complements with exactly one first-band prime in the residual sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.Single58
open Finset Filter Sift Anchor57 Base58
variable {N p : ℕ}

def once (N : ℕ) := (removed N).filter fun p => (start N p).card = 1
def due (N : ℕ) := ∑ p ∈ once N, BM19.boosted N p
def part (N j : ℕ) := ∑ p ∈ once N with (N-p).primeFactorsList.length = j, BM19.boosted N p

theorem ranks (hn : threshold ≤ N) (hp : p ∈ once N) :
    (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 :=
  Boost58.removed_rank hn (mem_filter.mp hp).1

theorem split (hn : threshold ≤ N) : due N = part N 3 + part N 4 := by
  unfold due part
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases ranks hn hp with h|h <;> simp [h]

theorem triple (hn : threshold ≤ N) (hp : p ∈ once N)
    (ht : (N-p).primeFactorsList.length = 3) :
    ∃ r s q : ℕ, BM11.Split N p r s q ∧ start N p = {r} ∧
      shifted ≤ V04.size N s ∧ (r,s) ∈ BM11.region N shifted 0.45649 ∧
      BM19.boosted N p = BN11.price N (r,s) :=
  BN11.one_anchor hn (mem_filter.mp hp).1 ht (mem_filter.mp hp).2

theorem pair_debit (N : ℕ) : bill N ≤ due N + 0.0935 * block N 0 := by
  have sub : removed N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [bill,due,once,BN07.block_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num)))
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rcases BN14.hot_cases (mem_filter.mp hp).1 with ⟨h,_⟩|⟨h,hu⟩
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [offDiag_card,h]
    norm_num
    linarith only [hu]

theorem paid (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    bill N ≤ due N + 0.045262686814 * H N := by
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [pair_debit N,BN07.block_upper hn he,hu,Band55.small_error hn hb,P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.151625483853 * H N < 0.283 * (D b170 N:ℝ) + part N 3 + part N 4 := by
  have h := paid hn he hb
  rw [split hn] at h
  linarith only [h,Boost58.residual hn he hb,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : part N 3 + part N 4 ≤ 0.15162451054 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [residual hn he hb,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.151625483853 * H N < 0.283 * (D b170 N:ℝ) + part N 3 + part N 4 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact residual hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ part N 3 + part N 4 ≤ 0.15162451054 * H N) : Statement312 := by
  intro N he hn
  exact count hn he (h N he hn).1 (h N he hn).2

end Article169.Single58
