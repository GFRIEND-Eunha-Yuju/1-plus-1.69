import Article169.Band
import Article169.F04
import Article169.F07
import Article169.F08
import Article169.F10
import Article169.F18

/-! Angular costs with a shared sieve allowance at exponent 0.16. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.G17
open Finset Thin Real

variable {N p : ℕ}

theorem angles_card (hn : threshold ≤ N) :
    ((angles N).card : ℝ) = (piece N 3 0).card + ((piece N 3 1).card : ℝ) +
      (piece N 4 1).card := by
  simp only [piece, ← sum_boole, ← sum_add_distrib]
  rw [show ((angles N).card : ℝ) = ∑ _ ∈ angles N, (1:ℝ) by simp]
  refine sum_congr rfl fun p hp => ?_
  rcases F04.angles_cases hn hp with ⟨hr,hc⟩ | ⟨hr,hc⟩ | ⟨hr,hc⟩ <;> simp [hr,hc]

theorem cost_partition (hn : threshold ≤ N) :
    cost N = 18 * ((piece N 3 0).card : ℝ) + term N 3 1 + term N 4 1 := by
  rw [F07.cost_partition (fun _ hp => F04.angles_cases hn hp), F07.term_3_0]

theorem high_le_start (hn : threshold ≤ N) : Cut.high N ≤ highStart N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (above hn))
  exact Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.16:ℝ) ≤ 0.2945))

theorem whole_subset (hn : threshold ≤ N) : Band.whole N ⊆ K05.base N (Cut.high N) := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨ha, fun q hq => hb q ?_⟩
  obtain ⟨hr,hpr⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le (high_le_start hn)),hpr⟩

theorem zero_subset (hn : threshold ≤ N) : piece N 3 0 ⊆ K05.base N (Cut.high N) := by
  intro p hp
  have he := F10.piece_three_zero hp
  rw [F10.emptyCell_eq hn] at he
  exact whole_subset hn (mem_inter.mp (mem_filter.mp he).1).1

/-- Charging the extra weight only on the empty-mark cell. -/
theorem cost_le_pieces (hn : threshold ≤ N) :
    cost N ≤ 14.8301887 * (angles N).card + 3.1698113 * (piece N 3 0).card -
      10.8679245 * (piece N 4 1).card := by
  rw [cost_partition hn, angles_card hn]
  linarith only [F08.term_le N, F18.term_le_card N]

theorem cost_le (hn : threshold ≤ N) :
    cost N ≤ 14.8301887 * (angles N).card + 3.1698113 * (K05.base N (Cut.high N)).card -
      10.8679245 * (piece N 4 1).card := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (zero_subset hn))
  linarith only [cost_le_pieces hn, hc]

/-- Rank-three singletons that also consume a place in the upper sieve. -/
def inside (N : ℕ) := piece N 3 1 ∩ K05.base N (Cut.high N)

theorem shared_card (hn : threshold ≤ N) :
    ((piece N 3 0).card : ℝ) + (inside N).card + (Cut.dead N).card ≤
      (K05.base N (Cut.high N)).card := by
  have hdis : Disjoint (piece N 3 0) (inside N) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have h0 := (mem_filter.mp hp).2.2
    have h1 := (mem_filter.mp (mem_inter.mp hp').1).2.2
    omega
  have sub : piece N 3 0 ∪ inside N ⊆ Angle.live N := by
    intro p hp
    have ha : p ∈ angles N := by
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp (mem_inter.mp h).1).1
    exact (mem_filter.mp ha).1
  have hs : (piece N 3 0 ∪ inside N) ∪ Cut.dead N ⊆ K05.base N (Cut.high N) :=
    union_subset (union_subset (zero_subset hn) inter_subset_right) (R56.dead_subset_base hn)
  have h := card_le_card hs
  rw [card_union_of_disjoint ((Shared.apart N).mono_left sub), card_union_of_disjoint hdis] at h
  exact_mod_cast h

/-- The sixth edge is 0.16675, strictly beyond the cutoff at 0.16. -/
theorem weight_outside (hn : threshold ≤ N) (hp : p ∈ piece N 3 1)
    (hout : p ∉ K05.base N (Cut.high N)) : Tables.W N (N-p) ≤ 7.0188679 := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hpool : p ∈ Sift.pool N := mem_filter.mpr
    ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  have h : ¬ ∀ q ∈ primes (Cut.high N), ¬ q ∣ N-p :=
    fun e => hout (mem_filter.mpr ⟨hpool,e⟩)
  push Not at h
  obtain ⟨q,hq,hd⟩ := h
  obtain ⟨hlt,hpr⟩ := mem_filter.mp hq
  have hq' : q < Cut.high N := mem_range.mp hlt
  have hm := hpr.mem_primeFactors hd (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hr.1))
  have hw := (F18.weight hp hm (hq'.trans_le (high_le_start hn))).1
  have he : Tables.level N q < 6 := by
    by_contra! h6
    have he := Top.edge_le (by decide : 5 < 24) (show 5 < Tables.level N q from h6)
    change (((667:ℚ) / 4000 : ℚ) : ℝ) ≤ _ at he
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hx := log_lt_log (by exact_mod_cast hpr.pos : (0:ℝ) < q)
      (Nat.lt_ceil.mp hq' : (q:ℝ) < (N:ℝ) ^ (0.16:ℝ))
    rw [log_rpow (zero_lt_one.trans hN)] at hx
    push_cast at he
    linarith only [(div_lt_iff₀ (log_pos hN)).mpr hx, he]
  have table : ∀ i : Fin 6, 109811321 ≤ V20.debits.getD i.val 0 := by decide +kernel
  have bound : (109811321:ℝ) ≤ V20.debits.getD (Tables.level N q) 0 := by
    exact_mod_cast table ⟨_,he⟩
  rw [hw, F18.price, V20.debit]
  linarith only [bound]

theorem term_le_inside (hn : threshold ≤ N) :
    term N 3 1 ≤ 7.0188679 * (piece N 3 1).card + 7.8113208 * (inside N).card := by
  have h : 7.8113208 * ((inside N).card : ℝ) = ∑ p ∈ piece N 3 1,
      if p ∈ K05.base N (Cut.high N) then (7.8113208:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    simp only [inside, filter_mem_eq_inter]
  rw [h, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · obtain ⟨q,⟨hm,hl⟩,_⟩ := F18.unique_low hp
    linarith only [(F18.weight hp hm hl).2.2]
  · rw [add_zero]
    exact weight_outside hn hp (by assumption)

/-- A single inequality for all choices of the baseline coefficient.
Each surviving singleton consumes a sieve place, while each rejected one
has weight at most 7.0188679. The high sector is disjoint from both cells. -/
theorem cost_le_shift (hn : threshold ≤ N) {a : ℝ} (ha : a ≤ 18) :
    cost N ≤ a * (angles N).card +
      (18-a) * (((K05.base N (Cut.high N)).card:ℝ) - (Cut.dead N).card) -
      (a-3.9622642) * (piece N 4 1).card - 3.1698113 * (inside N).card -
      (a-7.0188679) * (((piece N 3 1).card:ℝ) - (inside N).card) := by
  rw [cost_partition hn, angles_card hn]
  linarith only [term_le_inside hn, F08.term_le N,
    mul_le_mul_of_nonneg_left (shared_card hn) (sub_nonneg.mpr ha)]

/-- A smaller baseline, useful when the upper sieve count is restrictive. -/
theorem cost_le_effective (hn : threshold ≤ N) :
    cost N ≤ 7.0188679 * (angles N).card +
      10.9811321 * (((K05.base N (Cut.high N)).card:ℝ) - (Cut.dead N).card) -
      3.0566037 * (piece N 4 1).card - 3.1698113 * (inside N).card := by
  linarith only [cost_le_shift hn (by norm_num : (7.0188679:ℝ) ≤ 18)]

/-- At the original baseline every rank-three singleton saves at least 3.1698113. -/
theorem cost_le_sharp (hn : threshold ≤ N) :
    cost N ≤ 14.8301887 * (angles N).card + 3.1698113 * (K05.base N (Cut.high N)).card -
      10.8679245 * (piece N 4 1).card -
      3.1698113 * (((Cut.dead N).card:ℝ) + (piece N 3 1).card) := by
  have h : ((inside N).card:ℝ) ≤ (piece N 3 1).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  linarith only [cost_le_shift hn (by norm_num : (14.8301887:ℝ) ≤ 18), h]

end Article169.G17
