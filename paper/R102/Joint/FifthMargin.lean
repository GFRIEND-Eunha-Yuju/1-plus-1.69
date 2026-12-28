import FifthRows
import Rank101
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.FifthMargin
open Finset Real Sift Charge55 Angle Tables Pricing
open FifthRows (rows5 incidence refund)
open A99N04 (cost)
open FifthFees (Checked)
open private Article169.R66A17.pool_of_live from R66A17
variable {N : ℕ}

def four (N : ℕ) := (rows5 N).filter fun p => (V20.low N (N-p)).length = 4
def cap (N p : ℕ) := (0.0000002:ℝ) +
  if (V20.low N (N-p)).length = 4 then 5.7169809 else 0
def reserved (N : ℕ) := ∑ p ∈ rows5 N, max 0 (incidence N p - cap N p)
def limit (N : ℕ) := min
  (0.0000002 * ((rows5 N).card:ℝ) + 5.7169809 * (four N).card)
  (10.476485306053 * H N - refund N - reserved N)

theorem local_cap (hc : Checked) (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ rows5 N) :
    cost N p ≤ cap N p ∧
      cost N p + max 0 (incidence N p - cap N p) ≤ incidence N p := by
  obtain ⟨hi,hs⟩ := FifthRows.support hc hn hp
  have h : cost N p ≤ cap N p := by
    unfold cap
    rcases hs with h|⟨h,k⟩
    · exact h.trans (le_add_of_nonneg_right (by split <;> norm_num))
    rw [ite_eq_left h]
    exact k.trans (by norm_num)
  refine ⟨h,?_⟩
  rw [add_max,max_le_iff]
  constructor <;> linarith only [h,hi]

theorem combined (hc : Checked) (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 ≤ limit N := by
  change (∑ p ∈ rows5 N, cost N p) ≤ _
  unfold limit
  apply le_min
  · have hu := sum_le_sum (s:=rows5 N) fun _ hp => (local_cap hc hn hp).1
    unfold cap at hu
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hu
    unfold four
    linarith only [hu]
  have hs : rows5 N ⊆ V20.survivors N := by
    intro p hp
    have hl := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩
  have eq : FifthRows.bill N (S14.count N) = ∑ p ∈ V20.survivors N, incidence N p := by
    unfold FifthRows.bill FifthRows.incidence
    simp only [S14.count,mul_comm (FifthRows.rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  have h := FifthRows.sieve hn he
  rw [eq,← sum_sdiff hs] at h
  have hh := sum_le_sum (s:=rows5 N) fun _ hp => (local_cap hc hn hp).2
  rw [sum_add_distrib] at hh
  unfold refund reserved
  linarith only [h,hh]

def tail (N : ℕ) := reduced N (charge N) 6 + reduced N (charge N) 7

theorem margin (hc : Checked) (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rank101.available N - Rank101.lower N - limit N - tail N) / 18 < (D b170 N:ℝ) := by
  have h := Rank101.margin hn he
  unfold Rank101.last at h
  rw [show Ico 5 8 = ({5,6,7} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  unfold tail
  linarith only [h,combined hc hn he]

#print axioms combined
#print axioms margin
end Article169.FifthMargin
