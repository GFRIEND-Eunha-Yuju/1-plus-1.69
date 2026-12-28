import A98N03
import Article169.Z18
import Article169.M67

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A99N04
open Finset Tables Angle Pricing
open private Article169.M67.coeff Article169.M67.transpose from Article169.M67
variable {N p : ℕ}

def lowKey (s : List ℕ) := s.filter (· < 16)
def eval (s : List ℕ) := ((queries s).map Article169.M67.coeff).sum

def positive : List (List ℕ) :=
  [[0],[1],[1,1],[1,2],[1,6],[1,7],[1,11],[1,13],[1,15],[2,6],[2,11],[2,15],
  [3,6],[3,11],[3,15],[4,6],[4,15],[5,14],[6,6],[6,7],[6,11],[6,13],
  [0,1,2],[0,2,11],[1,1,1],[1,1,2],[1,1,11],[1,2,9],[1,2,11],[1,4,6],[5,15,15],[6,15,15]]

def heavy : List (List ℕ) :=
  [[0],[1],[1,15],[2,15],[3,15],[4,15],[5,14],[5,15,15],[6,13],[6,15,15]]

def test (s : List ℕ) : Bool :=
  let t := lowKey s
  let u := eval t
  if u ≤ 0 then true else
    decide (t ∈ positive ∧ u ≤ 39622642 ∧ (u ≤ 2 ∨ t ∈ heavy))

set_option maxHeartbeats 300000000 in
theorem checked : (Z18.labels 4).all test = true := by decide +kernel
#print axioms checked

def rows4 (N : ℕ) := (live N).filter fun p => (N-p).primeFactorsList.length = 4
def keys (N : ℕ) (xs : List (List ℕ)) :=
  (rows4 N).filter fun p => V20.low N (N-p) ∈ xs
def cost (N p : ℕ) := max (W N (N-p) - pay (charge N) (N-p)) 0

theorem geometry (hn : threshold ≤ N) (hp : p ∈ rows4 N) :
    cost N p = 0 ∨
      (V20.low N (N-p) ∈ positive ∧ cost N p ≤ 3.9622642 ∧
        (cost N p ≤ 0.0000002 ∨ V20.low N (N-p) ∈ heavy)) := by
  obtain ⟨hl,h4⟩ := mem_filter.mp hp
  have ht := List.all_eq_true.mp checked _ ((Z18.live_labels_iff hn hl).mpr h4)
  have eq : eval (lowKey (marks N (N-p))) = units (marks N (N-p)) := by
    rw [V20.units_low,units,Article169.M67.transpose]
    rfl
  have hpay : 0 ≤ pay (charge N) (N-p) :=
    sum_nonneg fun i _ => charge_nonneg N i _
  have hw : W N (N-p) = (units (marks N (N-p)):ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hl).2.1]
  unfold test at ht
  dsimp only at ht
  rw [eq] at ht
  unfold cost
  rw [hw]
  split at ht
  · rename_i h
    have h' : (units (marks N (N-p)):ℝ) ≤ 0 := by exact_mod_cast h
    exact Or.inl (max_eq_right (by linarith))
  · obtain ⟨hs,hu,hc⟩ := of_decide_eq_true ht
    have hu' : (units (marks N (N-p)):ℝ) ≤ 39622642 := by exact_mod_cast hu
    refine Or.inr ⟨hs,max_le (by linarith) (by norm_num),?_⟩
    rcases hc with h|h
    · have h' : (units (marks N (N-p)):ℝ) ≤ 2 := by exact_mod_cast h
      exact Or.inl (max_le (by linarith) (by norm_num))
    exact Or.inr h

theorem support (hn : threshold ≤ N) :
    reduced N (charge N) 4 = ∑ p ∈ keys N positive, cost N p := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro p hp ho
  exact (geometry hn hp).resolve_right fun h => ho (mem_filter.mpr ⟨hp,h.1⟩)

theorem count_bound (hn : threshold ≤ N) :
    reduced N (charge N) 4 ≤ 3.962264 * (keys N heavy).card +
      0.0000002 * (keys N positive).card := by
  change (∑ p ∈ rows4 N, cost N p) ≤ _
  unfold keys
  rw [mul_comm (3.962264:ℝ),mul_comm (0.0000002:ℝ),← nsmul_eq_mul,← nsmul_eq_mul,
    ← sum_const,← sum_const,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rcases geometry hn hp with h|⟨hs,hu,hc⟩
  · rw [h]
    split_ifs <;> norm_num
  rw [ite_eq_left hs]
  split
  · linarith
  · rename_i h
    linarith only [hc.resolve_right h]

#print axioms support
#print axioms count_bound

/-- Further eliminate the heavy labels for which the actual cut fees
leave at most two integer units. -/
def active (N : ℕ) := (keys N heavy).filter fun p =>
  2 + ((U18.band N (N-p) 0 1).card:ℤ)*5660377 +
    ((U18.band N (N-p) 0 5).card:ℤ)*2264151 +
    ((U18.band N (N-p) 0 19).card:ℤ)*7924528 < units (V20.low N (N-p))

lemma activated (hn : threshold ≤ N) (hp : p ∈ rows4 N) (h : 0.0000002 < cost N p) :
    p ∈ active N := by
  have hs := (geometry hn hp).resolve_left (by linarith)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hs.2.2.resolve_left (not_le.mpr h)⟩,?_⟩
  have hl := (mem_filter.mp hp).1
  rw [cost,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,V19.pay_eq_three] at h
  have hx := (lt_max_iff.mp h).resolve_right (by norm_num)
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  linarith only [hx]

theorem trimmed (hn : threshold ≤ N) :
    reduced N (charge N) 4 ≤ (∑ p ∈ active N, cost N p) +
      0.0000002 * ((rows4 N \ active N).card:ℝ) := by
  have hs : active N ⊆ rows4 N := (filter_subset _ _).trans (filter_subset _ _)
  change (∑ p ∈ rows4 N, cost N p) ≤ _
  rw [← sum_sdiff hs,add_comm,mul_comm (0.0000002:ℝ),← nsmul_eq_mul,← sum_const]
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  exact le_of_not_gt fun h => ha (activated hn hp h)

#print axioms trimmed
end Article169.A99N04
