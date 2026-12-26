import Article169.Five
import Article169.V20

/-! Two level-24 factors leave a strict cost budget of 203.
At rank four the signed weight is exactly one ledger unit below zero.
At rank three the seven possible singleton debits survive without a fee. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open scoped Classical

namespace Article169.Z16
open Tables Angle Pricing Finset X08

/-- Removing two final marks leaves at most two entries. If there are
two, even one positive label would exceed the remaining budget. -/
theorem double_shape {N p : ℕ} (hp : p ∈ live N)
    (h3 : 3 ≤ (N-p).primeFactorsList.length) (hh : 2 ≤ (marks N (N-p)).count 24) :
    (∃ i < 7, marks N (N-p) = [i, 24, 24]) ∨ marks N (N-p) = [0, 0, 24, 24] := by
  obtain ⟨he, hb, hc⟩ := X08.budget hp
  let s := marks N (N-p)
  let t := (s.erase 24).erase 24
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h₁ : 24 ∈ s := List.count_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) hh)
  have h₂ : 24 ∈ s.erase 24 := by
    rw [← List.count_pos_iff, List.count_erase_self]
    change 2 ≤ s.count 24 at hh
    omega
  have ht (i : ℕ) (hi : i ∈ t) : i < 25 :=
    hb i (List.mem_of_mem_erase (List.mem_of_mem_erase hi))
  have hperm : s.Perm (t ++ [24, 24]) :=
    ((List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂).cons 24)).trans
      (List.perm_append_comm (l₁ := [24, 24]) (l₂ := t))
  have eq : marks N (N-p) = t ++ [24, 24] := by
    apply hperm.eq_of_pairwise' hs
    refine List.pairwise_append.mpr ⟨(hs.erase 24).erase 24, by simp, ?_⟩
    intro i hi j hj
    have := ht i hi
    simp at hj
    omega
  rw [eq, List.length_append] at he
  rw [eq, List.map_append, List.sum_append] at hc
  change (t.map pr).sum + 946 < 1149 at hc
  have hmin (i : ℕ) (hi : i ∈ t) : 100 ≤ pr i := pr_mono 0 i (Nat.zero_le _) (ht i hi)
  have hcost := List.length_nsmul_le_sum (t.map pr) 100 (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hmin i hi)
  rw [List.length_map, smul_eq_mul] at hcost
  have hl : 1 ≤ t.length ∧ t.length ≤ 2 := by
    simp only [List.length_cons, List.length_nil] at he
    omega
  rw [eq]
  match t with
  | [i] =>
    left
    refine ⟨i, ?_, rfl⟩
    by_contra! hi
    have h : 211 ≤ pr i := pr_mono 7 i hi (ht i (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hc
    omega
  | [i,j] =>
    right
    have hi := hmin i (by simp)
    have hj := hmin j (by simp)
    have hi' : 1 ≤ i → 120 ≤ pr i := fun h => pr_mono 1 i h (ht i (by simp))
    have hj' : 1 ≤ j → 120 ≤ pr j := fun h => pr_mono 1 j h (ht j (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hc
    rw [show i = 0 by omega, show j = 0 by omega]
    rfl
  | [] | _::_::_::_ => simp at hl

/-- Every tariff segment is contained in level 15, including its left endpoint. -/
theorem pay_eq_zero_of_no15 {N m : ℕ} (h : 15 ∉ marks N m) :
    pay (charge N) m = 0 := by
  have hempty : U18.band N m 0 20 = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨hq, hl, hu⟩ := mem_filter.mp hq
    have hlo : (1051 : ℝ) / 4000 ≤ Real.log q / Real.log N := by
      refine le_trans ?_ hl
      change _ ≤ ((483039600 : ℕ) : ℝ) / 1838400000
      norm_num
    have hhi : Real.log q / Real.log N < (589 : ℝ) / 2000 := by
      refine hu.trans_le ?_
      change ((515872275 : ℕ) : ℝ) / 1838400000 ≤ _
      norm_num
    have h15 : 15 ≤ level N q := by
      rw [← card_range 15]
      refine card_le_card fun i hi => mem_filter.mpr ⟨mem_range.mpr
        ((mem_range.mp hi).trans (by decide : 15 < 24)), ?_⟩
      have edges15 : ∀ j ∈ range 15, edges.getD (j+1) 0 ≤ (1051 : ℚ) / 4000 := by
        decide +kernel
      have he := (Rat.cast_le (K := ℝ)).mpr (edges15 i hi)
      push_cast at he
      exact he.trans hlo
    have heq : level N q = 15 := by
      refine le_antisymm (not_lt.mp fun hgt => ?_) h15
      have he := Top.edge_le (by decide : 15 < 24) hgt
      change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ _ at he
      push_cast at he
      exact hhi.not_ge he
    apply h
    rw [marks, List.mem_insertionSort]
    exact List.mem_map.mpr ⟨q, List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq), heq⟩
  refine le_antisymm ?_ (sum_nonneg fun i _ => charge_nonneg N i m)
  simpa only [pay, hempty, card_empty, Nat.cast_zero, mul_zero] using U18.sum_charge_le N m

/-- The endpoints are the exact minimum and maximum over the seven singleton rows. -/
theorem singleton_bounds {i : ℕ} (hi : i < 7) :
    3.1698113 ≤ 18 - V20.debit i ∧ 18 - V20.debit i ≤ 7.8113208 := by
  have ht : ∀ j : Fin 7, 101886792 ≤ V20.debits.getD j.val 0 := by decide +kernel
  have h : (101886792 : ℝ) ≤ V20.debits.getD i 0 := by exact_mod_cast ht ⟨i, hi⟩
  constructor
  · linarith only [(V20.debit_bounds i).2]
  · unfold V20.debit
    linarith only [h]

/-- Labels zero and six attain the two endpoints of the singleton table. -/
theorem singleton_endpoints :
    18 - V20.debit 0 = 3.1698113 ∧ 18 - V20.debit 6 = 7.8113208 := by
  norm_num [V20.debit, V20.debits, List.getD]

/-- At rank three no tariff is payable and the full positive singleton survives. -/
theorem rank_three {N p : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = 3) (hh : 2 ≤ (marks N (N-p)).count 24) :
    ∃ i < 7, marks N (N-p) = [i, 24, 24] ∧ W N (N-p) = 18 - V20.debit i ∧
      pay (charge N) (N-p) = 0 ∧ U20.residual N (N-p) = 18 - V20.debit i ∧
      3.1698113 ≤ W N (N-p) ∧ W N (N-p) ≤ 7.8113208 := by
  rcases double_shape hp hk.ge hh with ⟨i, hi, he⟩ | he
  · have hl : V20.low N (N-p) = [i] := by
      simp [V20.low, he, show i < 16 by omega]
    have hw : W N (N-p) = 18 - V20.debit i := by
      rw [W, ite_eq_left (mem_filter.mp hp).2.1]
      change Joint.combined N p = _
      rw [U04.combined_eq, V20.correction_single hl, sub_eq_add_neg]
    have hz : pay (charge N) (N-p) = 0 := by
      apply pay_eq_zero_of_no15
      rw [he]
      simp
      omega
    have hb := singleton_bounds hi
    refine ⟨i, hi, he, hw, hz, ?_, hw.symm ▸ hb⟩
    rw [U20.residual, hz, sub_zero, hw, max_eq_left (le_trans (by norm_num) hb.1)]
  · have h := (X08.budget hp).1.trans hk
    simp [he] at h

/-- At rank four the two low labels are both zero. The switch is charged once. -/
theorem rank_four {N p : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = 4) (hh : 2 ≤ (marks N (N-p)).count 24) :
    marks N (N-p) = [0, 0, 24, 24] ∧ W N (N-p) = -1 / 10^7 ∧
      pay (charge N) (N-p) = 0 ∧ U20.residual N (N-p) = 0 := by
  rcases double_shape hp (by omega) hh with ⟨i, _, he⟩ | he
  · have h := (X08.budget hp).1.trans hk
    simp [he] at h
  · have hl : V20.low N (N-p) = [0,0] := by simp [V20.low, he]
    have hu : units [0,0] = -1 := by decide +kernel
    have hw : W N (N-p) = -1 / 10^7 := by
      rw [W, ite_eq_left (mem_filter.mp hp).2.1, V20.units_low, hl, hu]
      norm_num
    have hz := pay_eq_zero_of_no15 (N := N) (m := N-p) (by simp [he])
    exact ⟨he, hw, hz, by norm_num [U20.residual, hw, hz]⟩

/-- In terms of distinct prime divisors, two last-band factors incur no fee.
Their residual is positive exactly at rank three. -/
theorem two_factors {N p : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N)
    (hh : 2 ≤ ((N-p).primeFactors.filter fun q => level N q = 24).card) :
    pay (charge N) (N-p) = 0 ∧ U20.residual N (N-p) ≤ 7.8113208 ∧
      (0 < U20.residual N (N-p) ↔ (N-p).primeFactorsList.length = 3) := by
  rw [← Q04.count_marks] at hh
  have hl := (X08.budget hp).1
  rcases double_shape hp (live_rank hn hp).1 hh with ⟨i, _, he⟩ | he
  · have hk : (N-p).primeFactorsList.length = 3 := by rw [← hl, he]; rfl
    obtain ⟨j, hj, _, _, hz, hr, _⟩ := rank_three hp hk hh
    rw [hr]
    have hb := singleton_bounds hj
    exact ⟨hz, hb.2, fun _ => hk, fun _ => lt_of_lt_of_le (by norm_num) hb.1⟩
  · have hk : (N-p).primeFactorsList.length = 4 := by rw [← hl, he]; rfl
    obtain ⟨_, _, hz, hr⟩ := rank_four hp hk hh
    norm_num [hz, hr, hk]

/-- The rank-three part with two distinct prime divisors in the last band. -/
def triples (N : ℕ) :=
  (live N).filter fun p =>
    (N-p).primeFactorsList.length = 3 ∧ 2 ≤ (marks N (N-p)).count 24

/-- Separate the seven singleton debits before estimating their populations. -/
def tripleMass (N : ℕ) : ℝ :=
  ∑ i ∈ range 7, (((live N).filter fun p => marks N (N-p) = [i,24,24]).card : ℝ) *
    (18 - V20.debit i)

/-- The two descriptions of the surviving contribution agree exactly. -/
theorem tripleMass_eq (N : ℕ) :
    tripleMass N = ∑ p ∈ triples N, U20.residual N (N-p) := by
  have hf (i : ℕ) :
      (((live N).filter fun p => marks N (N-p) = [i,24,24]).card : ℝ) *
        (18 - V20.debit i) =
      ∑ p ∈ live N, if marks N (N-p) = [i,24,24] then 18 - V20.debit i else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold tripleMass
  simp_rw [hf]
  rw [sum_comm, triples, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  split
  · rename_i h
    obtain ⟨i, hi, he, _, _, hr, _⟩ := rank_three hp h.1 h.2
    simp only [he, List.cons.injEq, and_true, sum_ite_eq, ite_eq_left (mem_range.mpr hi), hr]
  · rename_i h
    refine sum_eq_zero fun i _ => ite_eq_right fun he => h ?_
    have hl := (X08.budget hp).1
    rw [he] at hl ⊢
    refine ⟨hl.symm, ?_⟩
    simp [List.count_cons]

/-- A uniform upper estimate that only requires the number of triples. -/
theorem tripleMass_le (N : ℕ) :
    tripleMass N ≤ (triples N).card * (7.8113208 : ℝ) := by
  rw [tripleMass_eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h, hk, hh⟩ := mem_filter.mp hp
  obtain ⟨i, hi, _, _, _, hr, _⟩ := rank_three h hk hh
  rw [hr]
  exact (singleton_bounds hi).2

/-- The part of a reduced rank with at most one level-24 mark. -/
def remaining (N k : ℕ) : ℝ :=
  ∑ p ∈ (live N).filter (fun p =>
      (N-p).primeFactorsList.length = k ∧ (marks N (N-p)).count 24 < 2),
    U20.residual N (N-p)

/-- In ranks four and above all pairs of last-band marks may be discarded. -/
theorem reduced_split (N : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    reduced N (charge N) k = remaining N k + if k = 3 then tripleMass N else 0 := by
  let s := (live N).filter fun p => (N-p).primeFactorsList.length = k
  change ∑ p ∈ s, U20.residual N (N-p) = _
  rw [← sum_filter_add_sum_filter_not s (fun p => (marks N (N-p)).count 24 < 2)]
  simp only [s, filter_filter, not_lt, remaining]
  congr 1
  split
  · rename_i h
    rw [h, tripleMass_eq]
    rfl
  · rename_i h
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp, he, hh⟩ := mem_filter.mp hp
    have hl := (X08.budget hp).1.trans he
    rcases double_shape hp (he.symm ▸ hk) hh with ⟨i, _, hm⟩ | hm
    · simp [hm] at hl
      omega
    · have h4 : (N-p).primeFactorsList.length = 4 := by
        rw [← (X08.budget hp).1, hm]
        rfl
      exact (rank_four hp h4 hh).2.2.2

/-- Isolate the only surviving double mark without changing the fees or saving. -/
theorem total_split (N : ℕ) :
    Five.total N = (∑ k ∈ Ico 3 8, remaining N k) + tripleMass N +
      Five.fees N - V17.saving N := by
  have he : (∑ k ∈ Ico 3 8, reduced N (charge N) k) =
      ∑ k ∈ Ico 3 8, (remaining N k + if k = 3 then tripleMass N else 0) :=
    sum_congr rfl fun _ hk => reduced_split N (mem_Ico.mp hk).1
  rw [Five.total, he, sum_add_distrib, sum_ite_eq', ite_eq_left (by decide : 3 ∈ Ico 3 8)]

/-- Bound the exceptional triples by their count, leaving the other terms exact. -/
theorem total_le (N : ℕ) :
    Five.total N ≤ (∑ k ∈ Ico 3 8, remaining N k) + (triples N).card * (7.8113208 : ℝ) +
      Five.fees N - V17.saving N := by
  rw [total_split]
  gcongr
  exact tripleMass_le N

end Article169.Z16
