import Article169.Five

/-! Exact two-sided logarithmic tests for the ranks in the five-rank sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

namespace Article169.Z18
open Tables Angle Sector Real Finset

/-- The logarithmic loss is smaller than one unit of the common edge denominator. -/
private theorem log_loss {L : ℝ} (hL : 10^16 ≤ L) {k : ℕ} (hk : k ≤ 110) :
    (k : ℝ) * log L < L / 18384000 := by
  have h1 : 1 ≤ L := by linarith only [hL]
  have h := log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le h1)
    (by norm_num : (0 : ℝ) < 10^10))
  rw [log_div (by linarith only [h1]) (by norm_num), log_pow, Nat.cast_ofNat] at h
  have hk' : (k : ℝ) ≤ 110 := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_right hk' (log_nonneg h1)).trans_lt ?_
  linarith only [hL, h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]

/-- A single estimate covers every cutoff exponent through 110. -/
theorem log_lower {N p k : ℕ} (hn : threshold ≤ N) (hk : k ≤ 110)
    (hc : (p : ℝ) ≤ N - (N : ℝ) / (log N)^k) :
    1 - 1 / 18384000 < log (N-p : ℕ) / log N := by
  have hL := at_tower hn
  have hpos : 0 < log N := by linarith only [hL]
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd := div_pos hN (pow_pos hpos k)
  have hp : p ≤ N := by exact_mod_cast hc.trans (sub_le_self _ hd.le)
  have hm : (N : ℝ) / (log N)^k ≤ ((N-p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp]
    linarith only [hc]
  have h := log_le_log hd hm
  rw [log_div hN.ne' (pow_pos hpos k).ne', log_pow] at h
  apply (lt_div_iff₀ hpos).mpr
  linarith only [h, log_loss hL hk]

/-- The fifth-power cutoff gives the stated six-decimal lower bound. -/
theorem log_lower_five {N p : ℕ} (hn : threshold ≤ N)
    (hc : (p : ℝ) ≤ N - (N : ℝ) / (log N)^5) :
    0.999999 ≤ log (N-p : ℕ) / log N :=
  le_trans (by norm_num : (0.999999 : ℝ) ≤ 1 - 1 / 18384000)
    (log_lower hn (by decide : 5 ≤ 110) hc).le

private theorem cutoff_le_tiny {N : ℕ} (hn : threshold ≤ N) :
    (N : ℝ) / (log N)^110 ≤ tiny N := by
  have hL := at_tower hn
  have h1 : 1 ≤ log N := by linarith only [hL]
  have h2 : 1 + log N ≤ (log N)^2 := by nlinarith only [hL]
  unfold tiny
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ ((log N)^2)^12 := pow_le_pow_left₀ (by positivity) h2 _
    _ = (log N)^24 := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

/-- Even among all integers below N the excluded interval is negligible. -/
theorem excluded_bound {N : ℕ} (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ range N) :
    ((s.filter fun p : ℕ => (N : ℝ) - N / (log N)^110 < (p : ℝ)).card : ℝ) ≤
      H N / 10^100 := by
  let t := s.filter fun p : ℕ => (N : ℝ) - N / (log N)^110 < (p : ℝ)
  have hb : t.card ≤ (Icc 1 ⌊tiny N⌋₊).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hm, hc⟩ := mem_filter.mp hp
      have hpN := mem_range.mp (hs hm)
      refine mem_Icc.mpr ⟨Nat.sub_pos_of_lt hpN, Nat.le_floor ?_⟩
      rw [Nat.cast_sub hpN.le]
      linarith only [hc, cutoff_le_tiny hn]
    · intro p hp q hq he
      have hpN := mem_range.mp (hs (mem_filter.mp hp).1)
      have hqN := mem_range.mp (hs (mem_filter.mp hq).1)
      change N-p = N-q at he
      omega
  rw [Nat.card_Icc] at hb
  have h0 : 0 ≤ tiny N := by unfold tiny; positivity
  have ht : (t.card : ℝ) ≤ tiny N :=
    (Nat.cast_le.mpr (show t.card ≤ ⌊tiny N⌋₊ by omega)).trans (Nat.floor_le h0)
  linarith only [ht, tiny_bound hn, P13.hpos (above hn)]

/-- The existing live-set truncation already removes this entire interval. -/
theorem live_cutoff {N p : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N) :
    (p : ℝ) ≤ N - (N : ℝ) / (log N)^110 := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨_, hpN, _, h, _⟩ := Exceptions.conditions hc hr
  rw [Nat.cast_sub hpN.le] at h
  linarith only [h, cutoff_le_tiny hn]

/-- There are no live exceptions at exponent 110. -/
theorem live_excluded_empty {N : ℕ} (hn : threshold ≤ N) :
    ((live N).filter fun p : ℕ => (N : ℝ) - N / (log N)^110 < (p : ℝ)) = ∅ :=
  filter_eq_empty_iff.mpr fun _ hp => not_lt.mpr (live_cutoff hn hp)

/-- Every live remainder fills the logarithmic budget to within one price unit. -/
theorem live_log_lower {N p : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N) :
    1 - 1 / 18384000 < log (N-p : ℕ) / log N :=
  log_lower hn (by decide : 110 ≤ 110) (live_cutoff hn hp)

/-- Exact lower endpoints in units of 1/18384000. -/
def lowerPrice (j : ℕ) : ℕ :=
  [1600000,1930320,2196888,2472648,2624316,2789772,3065532,3378060,3590625,
   3644628,3704376,4039884,4223724,4435140,4701708,4830396,5414088,5790960,
   6066720,6342480,6618240,6894000,7169760,7353600,7569612].getD j 0

/-- Band 24 has no successor edge. Reserve the minimum for the other factors. -/
def upperPrice (i j : ℕ) : ℕ :=
  if j = 24 then 18384000 - (i - 1) * 1600000 else lowerPrice (j + 1)

/-- The integer table has no rounding error at any edge. -/
theorem lower_spec {j : ℕ} (hj : j < 25) :
    (lowerPrice j : ℝ) = 18384000 * (edges.getD j 0 : ℝ) := by
  have ht : ∀ a : Fin 25, (lowerPrice a.val : ℚ) = 18384000 * edges.getD a.val 0 :=
    by decide +kernel
  exact_mod_cast ht ⟨j, hj⟩

/-- Lower prices increase with the band, as required for enumeration. -/
theorem lower_mono (i j : ℕ) (h : i ≤ j) (hj : j < 25) : lowerPrice i ≤ lowerPrice j := by
  have ht : ∀ a b : Fin 25, a.val ≤ b.val → lowerPrice a.val ≤ lowerPrice b.val :=
    by decide +kernel
  exact ht ⟨i, h.trans_lt hj⟩ ⟨j, hj⟩ h

/-- At any nonterminal label the next edge is a strict upper bound. -/
theorem below_next {N q : ℕ} (hj : level N q < 24) :
    log q / log N < (edges.getD (level N q + 1) 0 : ℝ) := by
  by_contra! h
  suffices level N q + 1 ≤ level N q by omega
  refine (card_range _).symm.le.trans (card_le_card ?_)
  intro a ha
  have ha' := mem_range.mp ha
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), le_trans ?_ h⟩
  have hb : a + 1 < edges.length := by rw [bands.1]; omega
  have hc : level N q + 1 < edges.length := by rw [bands.1]; omega
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hc]
  rcases (Nat.le_of_lt_succ ha').eq_or_lt with e | e
  · subst a; exact le_rfl
  · exact_mod_cast (List.pairwise_iff_getElem.mp bands.2.1 _ _ hb hc
      (Nat.succ_lt_succ e)).le

/-- The scaled logarithm of one prime lies in its half-open price interval. -/
theorem factor_prices {N p q i : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (hq : q ∈ (N-p).primeFactors) :
    (lowerPrice (level N q) : ℝ) ≤ 18384000 * (log q / log N) ∧
    18384000 * (log q / log N) < (upperPrice i (level N q) : ℝ) := by
  have hj := X08.level_lt N q
  constructor
  · rw [lower_spec hj]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    cases e : level N q with
    | zero =>
      change ((100 / 1149 : ℚ) : ℝ) ≤ _
      push_cast
      exact (mem_filter.mp hp).2.1.2 q hq
    | succ j => exact Top.edge_le (by omega : j < 24) (by omega)
  · unfold upperPrice
    split
    · have hr := Pricing.live_rank hn hp
      have h := U19.live_factor_log_lt hp hi hq
      rw [Nat.cast_sub (by omega : (i-1) * 1600000 ≤ 18384000), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]
      linarith only [h]
    · have hlt : level N q < 24 := by omega
      rw [lower_spec (Nat.succ_lt_succ hlt)]
      exact mul_lt_mul_of_pos_left (below_next hlt) (by norm_num)

private theorem sum_prices {N p : ℕ} (hp : p ∈ live N) (f : ℕ → ℕ) :
    ((marks N (N-p)).map f).sum = ∑ q ∈ (N-p).primeFactors, f (level N q) := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  have hs := (Exceptions.conditions hc hr).2.2.2.2.nodup_primeFactorsList
  rw [marks, List.dedup_eq_self.mpr hs, ((List.perm_insertionSort (· ≤ ·) _).map f).sum_eq,
    List.map_map, Nat.primeFactors, List.sum_toFinset _ hs]
  rfl

/-- The price sums bracket the actual logarithmic mass of the remainder. -/
theorem price_interval {N p i : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) :
    (((marks N (N-p)).map lowerPrice).sum : ℝ) ≤ 18384000 * (log (N-p : ℕ) / log N) ∧
    18384000 * (log (N-p : ℕ) / log N) < (((marks N (N-p)).map (upperPrice i)).sum : ℝ) := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  have hs := (Exceptions.conditions hc hr).2.2.2.2
  have nz : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 := fun q h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have he : (∑ q ∈ (N-p).primeFactors, 18384000 * (log q / log N)) =
      18384000 * (log (N-p : ℕ) / log N) := by
    rw [← mul_sum, ← sum_div, ← log_prod nz, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
  rw [sum_prices hp, sum_prices hp, Nat.cast_sum, Nat.cast_sum, ← he]
  exact ⟨sum_le_sum fun _ h => (factor_prices hn hp hi h).1,
    sum_lt_sum_of_nonempty (Nat.nonempty_primeFactors.mpr hr.1) fun _ h =>
      (factor_prices hn hp hi h).2⟩

/-- At every rank the lower sum is strictly below one and the upper sum reaches one.
The upper sum is integral and the missing mass is less than one price unit. -/
theorem rank_budget {N p i : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) :
    ((marks N (N-p)).map lowerPrice).sum < 18384000 ∧
    18384000 ≤ ((marks N (N-p)).map (upperPrice i)).sum := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hpr, hpN, _⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hlt : log (N-p : ℕ) / log N < 1 := (div_lt_one hN).mpr
    (log_lt_log (by exact_mod_cast Nat.zero_lt_one.trans hr.1) (by exact_mod_cast hm))
  have hgt := live_log_lower hn hp
  obtain ⟨hl, hu⟩ := price_interval hn hp hi
  constructor
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    linarith only [hl, hlt]
  · suffices 18383999 < ((marks N (N-p)).map (upperPrice i)).sum from this
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    linarith only [hu, hgt]

/-- Enumerate sorted candidates using the exact lower budget, then test the upper sum. -/
def labels (i : ℕ) : List (List ℕ) :=
  (X01.enum lowerPrice i 18384000 0).filter fun xs => 18384000 ≤ (xs.map (upperPrice i)).sum

private theorem enum_sound {n b lo : ℕ} {xs : List ℕ} (hb : 0 < b)
    (h : xs ∈ X01.enum lowerPrice n b lo) :
    xs.Pairwise (· ≤ ·) ∧ xs.length = n ∧ (∀ j ∈ xs, lo ≤ j ∧ j < 25) ∧
      (xs.map lowerPrice).sum < b := by
  induction n generalizing xs b lo with
  | zero =>
    rw [X01.enum_zero, List.mem_singleton] at h
    subst xs
    simp [hb]
  | succ n ih =>
    rw [X01.enum_succ] at h
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp h
    rw [List.mem_range'_1] at hj
    split at ht
    · rename_i hc
      obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp ht
      have hcost : lowerPrice j < b := by rw [Nat.succ_mul] at hc; omega
      obtain ⟨hs, he, ha, hl⟩ := ih (Nat.sub_pos_of_lt hcost) hy
      rw [List.pairwise_cons, List.length_cons, List.map_cons, List.sum_cons]
      refine ⟨⟨fun k hk => (ha k hk).1, hs⟩, by omega, ?_, by omega⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := ha k hk
        omega
    · simp at ht

/-- The enumeration implements precisely the two tests on sorted lists of valid labels.
Arithmetic realization may impose further restrictions. -/
theorem labels_iff {xs : List ℕ} {i : ℕ} :
    xs ∈ labels i ↔ xs.Pairwise (· ≤ ·) ∧ xs.length = i ∧ (∀ j ∈ xs, j < 25) ∧
      (xs.map lowerPrice).sum < 18384000 ∧ 18384000 ≤ (xs.map (upperPrice i)).sum := by
  rw [labels, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨hs, he, hb, hl⟩ := enum_sound (by decide : 0 < 18384000) h
    exact ⟨hs, he, fun j hj => (hb j hj).2, hl, hu⟩
  · rintro ⟨hs, he, hb, hl, hu⟩
    exact ⟨X01.mem_enum hs he (fun j hj => ⟨Nat.zero_le _, hb j hj⟩) hl lower_mono, hu⟩

/-- For live remainders the label test also recovers the rank. -/
theorem live_labels_iff {N p i : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N) :
    marks N (N-p) ∈ labels i ↔ (N-p).primeFactorsList.length = i := by
  obtain ⟨he, hb, _⟩ := X08.budget hp
  rw [labels_iff]
  exact ⟨fun h => he.symm.trans h.2.1, fun hi =>
    ⟨List.pairwise_insertionSort _ _, he.trans hi, hb, rank_budget hn hp hi⟩⟩

/-- Lower bounds for the largest label at ranks three through seven. -/
def maxLabelFloor (i : ℕ) : ℕ := [0,0,0,18,13,9,5,4].getD i 0

/-- Even the best upper endpoints below the indicated label leave a deficit. -/
theorem large_mark {i : ℕ} {xs : List ℕ} (hi : i ∈ Ico 3 8) (hx : xs ∈ labels i) :
    ∃ j ∈ xs, maxLabelFloor i ≤ j := by
  obtain ⟨_, he, hb, _, hu⟩ := labels_iff.mp hx
  have htable : ∀ r : Fin 8, ∀ j : Fin 25, j.val < maxLabelFloor r.val →
      upperPrice r.val j.val ≤ 18383999 / r.val := by decide +kernel
  by_contra! h
  have hs := List.sum_le_length_nsmul (xs.map (upperPrice i)) (18383999 / i) (by
    intro u hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    exact htable ⟨i, (mem_Ico.mp hi).2⟩ ⟨j, hb j hj⟩ (h j hj))
  rw [List.length_map, he, smul_eq_mul] at hs
  exact absurd (hu.trans (hs.trans (Nat.mul_div_le _ _))) (by decide)

/-- Restrict each reduced rank in the five-rank sum without an error term. -/
theorem total_eq {N : ℕ} (hn : threshold ≤ N) :
    Five.total N = (∑ i ∈ Ico 3 8, ∑ p ∈ (live N).filter (fun p => marks N (N-p) ∈ labels i),
      U20.residual N (N-p)) + Five.fees N - V17.saving N := by
  have h (i : ℕ) : (live N).filter (fun p => marks N (N-p) ∈ labels i) =
      (live N).filter (fun p => (N-p).primeFactorsList.length = i) :=
    filter_congr fun _ hp => live_labels_iff hn hp
  simp_rw [h]
  rfl

end Article169.Z18
