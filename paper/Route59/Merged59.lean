import Route59.Net59
import Route59.P01
import Route59.P02
import Route59.P03
import Route59.P04

/-! Charge each progression once over the union of the rank-three and
rank-four sets, retaining the remaining payments in rank four. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5400000
open scoped Classical
namespace Article169.Merged59
open Finset Sift Anchor57 Base59
open private Article169.BP03.recover from Route59.P03
variable {N p : ℕ} {x : ℕ × ℕ}

def region (N : ℕ) := BM11.region N shifted 0.45649
def subregion (N : ℕ) := BM11.region N shifted 0.30433
def third (N : ℕ) (x : ℕ × ℕ) := BP03.orderedHits N x ∩ Base57.clean N
def fourth (N : ℕ) (x : ℕ × ℕ) := if x ∈ subregion N then BP04.fiber N x else ∅
def selected (N : ℕ) (x : ℕ × ℕ) := third N x ∪ fourth N x
def refund (N : ℕ) :=
  ∑ x ∈ subregion N, ∑ p ∈ BP04.fiber N x, ∑ q ∈ (rest N p).erase x.2, Base57.pay N q
def cost (N : ℕ) (f : ℕ × ℕ → ℝ) := ∑ x ∈ region N, BN11.price N x * f x

theorem inside (N : ℕ) : subregion N ⊆ region N := by
  intro x hx
  obtain ⟨hh,hd⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hh
  obtain ⟨ha,hb,hc,he⟩ := V04.mem_band.mp hs
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
    ⟨ha,hb,hc,he.trans (by norm_num)⟩⟩,hd⟩

theorem disjoint (hn : threshold ≤ N) (hx : x ∈ region N) :
    Disjoint (third N x) (fourth N x) := by
  refine disjoint_left.mpr fun p hp h4 => ?_
  obtain ⟨ho,hc⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp (Article169.BP03.recover hn hx ho hc)).2
  unfold fourth at h4
  split at h4
  · have hu := (mem_filter.mp (mem_filter.mp h4).1).2
    omega
  · exact notMem_empty _ h4

theorem dominated (N : ℕ) (x : ℕ × ℕ) :
    ((selected N x).card : ℝ) ≤ actual N x := by
  rw [actual,← Prime55.count_eq,S14.count]
  apply Nat.cast_le.mpr
  refine card_le_card fun p hp => ?_
  rcases mem_union.mp hp with h|h
  · exact (mem_filter.mp (mem_filter.mp (mem_inter.mp h).1).1).1
  · unfold fourth at h
    split at h
    · obtain ⟨ha,hs⟩ := mem_filter.mp h
      have hh := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
      exact mem_filter.mpr ⟨BN09.hot_subset N hh,hs.2.2.2⟩
    · exact False.elim (notMem_empty _ h)

theorem four (N : ℕ) :
    Single58.part N 4 + refund N = cost N (fun x => ((fourth N x).card:ℝ)) := by
  have he : (region N).filter (· ∈ subregion N) = subregion N :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (inside N))
  change (∑ p ∈ active N 4, BM19.boosted N p) + _ = _
  rw [BP04.partition (fun _ hp => BP04.factors hp),refund,← show subregion N = BM11.region N shifted 0.30433 from rfl,← sum_add_distrib,cost]
  symm
  refine Eq.trans (sum_filter_of_ne (p := fun x => x ∈ subregion N)
    (fun x _ h => by_contra fun h0 => h (by simp [fourth,h0]))).symm ?_
  rw [he]
  refine sum_congr rfl fun x hx => ?_
  rw [fourth,ite_eq_left hx,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun _ hp => (BP04.price_eq hp).symm

theorem exact_cost (hn : threshold ≤ N) :
    Single58.part N 3 + Single58.part N 4 + refund N =
      cost N (fun x => ((selected N x).card : ℝ)) := by
  rw [add_assoc,four,BP03.part_three_eq hn]
  change (∑ x ∈ region N, BN11.price N x * ((third N x).card:ℝ)) + _ = _
  unfold cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [selected,card_union_of_disjoint (disjoint hn hx),Nat.cast_add,mul_add]

theorem upper (hn : threshold ≤ N) :
    Single58.part N 3 + Single58.part N 4 + refund N ≤ cost N (actual N) := by
  rw [exact_cost hn]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (dominated N x) (BP03.price_nonneg hx)

end Article169.Merged59
