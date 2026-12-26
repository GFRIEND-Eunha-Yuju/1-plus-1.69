import Article169.Top

/-! The last band starts at 1647/4000. Two such factors are possible at
ranks three and four, but only one can remain from rank five onwards. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open scoped Classical

namespace Article169.V16
open Tables Angle Finset Real

theorem level24_iff {N q : ℕ} :
    level N q = 24 ↔ (1647 : ℝ) / 4000 ≤ log q / log N := by
  constructor
  · intro h
    have e := Top.edge_le (by decide : 23 < 24) (show 23 < level N q by rw [h]; decide)
    change (((1647 : ℚ) / 4000 : ℚ) : ℝ) ≤ _ at e
    norm_num at e
    exact e
  · intro h
    unfold level
    rw [filter_true_of_mem, card_range]
    intro i hi
    have he : ∀ j ∈ range 24, edges.getD (j + 1) 0 ≤ (1647 : ℚ) / 4000 := by
      decide +kernel
    have hb := (Rat.cast_le (K := ℝ)).mpr (he i hi)
    push_cast at hb
    exact hb.trans h

/-- Charge the roughness floor to every factor and the excess to level 24. -/
theorem level24_budget {N p k : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = k) :
    (k : ℝ) * (100 / 1149) +
      (((N-p).primeFactors.filter fun q => level N q = 24).card : ℝ) *
        (1647 / 4000 - 100 / 1149) < 1 := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hp', hpN, _, _, hs⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp'.pos.trans hpN) hp'.pos
  have hpos := lt_trans Nat.zero_lt_one hr.1
  have hn : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hne : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 := fun q h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hcard : (N-p).primeFactors.card = k :=
    (List.toFinset_card_of_nodup hs.nodup_primeFactorsList).trans hk
  have h : (∑ q ∈ (N-p).primeFactors, ((100 : ℝ) / 1149 +
      (if level N q = 24 then 1 else 0) * (1647 / 4000 - 100 / 1149))) < 1 := by
    calc
      _ ≤ ∑ q ∈ (N-p).primeFactors, log q / log N := by
        refine sum_le_sum fun q hq => ?_
        split
        · rename_i hl
          rw [one_mul, add_sub_cancel]
          exact level24_iff.mp hl
        · rw [zero_mul, add_zero]
          exact hr.2 q hq
      _ < 1 := by
        rw [← sum_div, ← Real.log_prod hne, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hs, div_lt_one hn]
        exact log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← sum_mul, sum_boole] at h
  exact h

theorem card_level24_le_two {N p : ℕ} (hp : p ∈ live N) :
    ((N-p).primeFactors.filter fun q => level N q = 24).card ≤ 2 := by
  have h := level24_budget hp rfl
  have hc := card_filter_le (N-p).primeFactors (fun q => level N q = 24)
  have hl : (N-p).primeFactors.card ≤ (N-p).primeFactorsList.length :=
    List.toFinset_card_le _
  by_contra! ht
  have ha : (3 : ℝ) ≤ ((N-p).primeFactors.filter fun q => level N q = 24).card := by
    exact_mod_cast Nat.succ_le_of_lt ht
  have hb : (3 : ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast ((Nat.succ_le_of_lt ht).trans (hc.trans hl))
  linarith only [h, ha, hb]

theorem card_level24_le_one {N p k : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = k) (h5 : 5 ≤ k) :
    ((N-p).primeFactors.filter fun q => level N q = 24).card ≤ 1 := by
  by_contra! ht
  have ha : (2 : ℝ) ≤ ((N-p).primeFactors.filter fun q => level N q = 24).card := by
    exact_mod_cast Nat.succ_le_of_lt ht
  have hb : (5 : ℝ) ≤ k := by exact_mod_cast h5
  linarith only [level24_budget hp hk, ha, hb]

theorem level_ne_24 {N p k q : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = k) (h8 : 8 ≤ k)
    (hq : q ∈ (N-p).primeFactors) : level N q ≠ 24 := by
  intro h
  have hb : (8 : ℝ) ≤ k := by exact_mod_cast h8
  linarith only [U19.live_factor_log_lt hp hk hq, level24_iff.mp h, hb]

/-- Rank-dependent bound in the sorted list used by the weight. -/
theorem count_level24 {N p k : ℕ} (hp : p ∈ live N)
    (hk : (N-p).primeFactorsList.length = k) :
    (marks N (N-p)).count 24 ≤ if 8 ≤ k then 0 else if 5 ≤ k then 1 else 2 := by
  rw [Q04.count_marks]
  split
  · rename_i h8
    have he : ((N-p).primeFactors.filter fun q => level N q = 24) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨h, hl⟩ := mem_filter.mp hq
      exact level_ne_24 hp hk h8 h hl
    rw [he, card_empty]
  · split
    · exact card_level24_le_one hp hk ‹5 ≤ k›
    · exact card_level24_le_two hp

private theorem live_three {m : ℕ} (hm : threshold ≤ m) (hr : rough (m+3) m)
    (hs : Squarefree m) (hk : 3 ≤ m.primeFactorsList.length) (hd : ¬ 3 ∣ m) :
    3 ∈ live (m+3) := by
  have h4 := tower_facts.2.1.trans hm
  have hp : 3 ∈ primes (m+3) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_three⟩
  have ht : Sector.tiny (m+3) < (m : ℝ) := by
    have hl := Sector.at_tower (N := m+3) (hm.trans (Nat.le_add_right _ _))
    have h2 : (2 : ℝ) ≤ 1 + log ((m+3 : ℕ) : ℝ) := by linarith only [hl]
    have hpow := h2.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ 1 + log ((m+3 : ℕ) : ℝ))
      (by decide : 12 ≠ 0))
    unfold Sector.tiny
    apply (div_lt_iff₀ (by linarith only [hpow])).mpr
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m))
    exact_mod_cast (show m + 3 < m * 2 by omega)
  have hc : 3 ∈ Exceptions.clean (m+3) := by
    refine mem_sdiff.mpr ⟨hp, ?_⟩
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact ht.not_ge (by simpa only [Nat.add_sub_cancel] using (mem_filter.mp h).2)
      · exact (mem_filter.mp h).2.2 (by simpa only [Nat.add_sub_cancel] using hs)
    · exact hd ((Nat.dvd_add_left (dvd_refl 3)).mp (Nat.mem_primeFactors.mp h).2.1)
  refine mem_filter.mpr ⟨hc, ?_⟩
  rw [Nat.add_sub_cancel]
  refine ⟨hr, ?_⟩
  rintro (h | ⟨a,b,ha,hb,_,he⟩)
  · simp [Nat.primeFactorsList_prime h] at hk
  · rw [he, (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
      Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at hk
    simp at hk

/-- A product of distinct odd primes in the prescribed size ranges gives
an even witness with fixed prime summand 3. -/
private theorem witness {T m k c d : ℕ} (hT : threshold ≤ T)
    (hl : T ≤ m) (hu : m ≤ 64 * T^80) (ho : Odd m)
    (l : List ℕ) (he : l.prod = m) (hp : ∀ q ∈ l, Nat.Prime q)
    (hn : l.Nodup) (hk : l.length = k) (h3 : 3 ≤ k)
    (ha : ∀ q ∈ l, T^7 ≤ q) (hc : c ∈ l) (hd : d ∈ l)
    (hcd : c ≠ d) (hc' : T^33 ≤ c) (hd' : T^33 ≤ d) :
    ∃ N ≥ T, Even N ∧ 3 ∈ live N ∧ (N-3).primeFactorsList.length = k ∧
      ((N-3).primeFactors.filter fun q => level N q = 24).card = 2 := by
  have ht := tower_facts.2.1.trans hT
  have hm := ht.trans hl
  have hperm := Nat.primeFactorsList_unique he hp
  have hf (q : ℕ) : q ∈ m.primeFactors ↔ q ∈ l :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.trans hperm.mem_iff.symm
  have hs := (Nat.squarefree_iff_nodup_primeFactorsList (show m ≠ 0 by omega)).mpr
    (hperm.nodup_iff.mp hn)
  have hrank := hperm.length_eq.symm.trans hk
  have hnd : ¬ 3 ∣ m := by
    intro h
    have hq := ha 3 ((hf 3).mp (Nat.prime_three.mem_primeFactors h (by omega)))
    have := Nat.le_self_pow (by decide : 7 ≠ 0) T
    omega
  have hlog := Sector.at_tower hT
  have hpos : 0 < log ((m+3 : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < m+3 by omega))
  have hbound : log ((m+3 : ℕ) : ℝ) ≤ 127 + 80 * log T := by
    have hu' : m+3 ≤ 128 * T^80 := by omega
    have h := log_le_log (by positivity : (0 : ℝ) < ((m+3 : ℕ) : ℝ))
      (show ((m+3 : ℕ) : ℝ) ≤ 128 * (T : ℝ)^80 by exact_mod_cast hu')
    have ht' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128)]
  have lower (q n : ℕ) (h : T^n ≤ q) : (n : ℝ) * log T ≤ log q := by
    rw [← log_pow]
    have ht' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    exact log_le_log (by positivity) (by exact_mod_cast h)
  have hr : rough (m+3) m := by
    refine ⟨by omega, fun q hq => (le_div_iff₀ hpos).mpr ?_⟩
    have h := lower q 7 (ha q ((hf q).mp hq))
    rw [Nat.cast_ofNat] at h
    linarith only [h, hbound, hlog]
  have high (q : ℕ) (hq : T^33 ≤ q) : level (m+3) q = 24 := by
    apply level24_iff.mpr
    apply (le_div_iff₀ hpos).mpr
    have h := lower q 33 hq
    rw [Nat.cast_ofNat] at h
    linarith only [h, hbound, hlog]
  have hv := live_three (hT.trans hl) hr hs (hrank.symm ▸ h3) hnd
  refine ⟨m+3, by omega, ho.add_odd (by decide : Odd 3), hv, ?_⟩
  have hle := card_level24_le_two hv
  rw [Nat.add_sub_cancel] at hle ⊢
  exact ⟨hrank, le_antisymm hle (one_lt_card.mpr
    ⟨c, mem_filter.mpr ⟨(hf c).mpr hc, high c hc'⟩,
     d, mem_filter.mpr ⟨(hf d).mpr hd, high d hd'⟩, hcd⟩)⟩

/-- Both exceptional ranks occur arbitrarily far above the threshold.
Bertrand's postulate supplies two primes near T^33 and one or two near T^7. -/
theorem two_level24_examples (B : ℕ) {k : ℕ} (hk : k = 3 ∨ k = 4) :
    ∃ N ≥ max threshold B, Even N ∧ 3 ∈ live N ∧ (N-3).primeFactorsList.length = k ∧
      ((N-3).primeFactors.filter fun q => level N q = 24).card = 2 := by
  suffices ∀ T ≥ threshold, ∃ N ≥ T, Even N ∧ 3 ∈ live N ∧
      (N-3).primeFactorsList.length = k ∧
      ((N-3).primeFactors.filter fun q => level N q = 24).card = 2 from
    this _ (le_max_left _ _)
  intro T hT
  have ht := tower_facts.2.1.trans hT
  have ht' : 0 < T := by omega
  obtain ⟨a,ha,la,ua⟩ := Nat.exists_prime_lt_and_le_two_mul (T^7) (by positivity)
  obtain ⟨b,hb,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (2*T^7) (by positivity)
  obtain ⟨c,hc,lc,uc⟩ := Nat.exists_prime_lt_and_le_two_mul (T^33) (by positivity)
  obtain ⟨d,hd,ld,ud⟩ := Nat.exists_prime_lt_and_le_two_mul (2*T^33) (by positivity)
  have hgap : 2 * (2 * T^7) ≤ T^33 := by
    calc
      _ = 4 * T^7 := by ring
      _ ≤ T * T^7 := Nat.mul_le_mul_right _ ht
      _ = T^8 := by ring
      _ ≤ _ := Nat.pow_le_pow_right ht' (by decide)
  have hab := ua.trans_lt lb
  have hbc := (ub.trans hgap).trans_lt lc
  have hcd := uc.trans_lt ld
  have hta := (Nat.le_self_pow (by decide : 7 ≠ 0) T).trans la.le
  have oa := ha.odd_of_ne_two (by omega)
  have ob := hb.odd_of_ne_two (by omega)
  have oc := hc.odd_of_ne_two (by omega)
  have od := hd.odd_of_ne_two (by omega)
  have hu : a * (b * (c * d)) ≤ 64 * T^80 := by
    refine (Nat.mul_le_mul ua (Nat.mul_le_mul ub (Nat.mul_le_mul uc ud))).trans ?_
    exact le_of_eq (by ring)
  have hlow : T ≤ a * (c * d) :=
    hta.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hc.pos hd.pos))
  have hle : a * (c * d) ≤ a * (b * (c * d)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb.pos)
  rcases hk with rfl | rfl
  · refine witness hT hlow (hle.trans hu) (oa.mul (oc.mul od)) [a,c,d]
      (by simp) (by simp [ha,hc,hd]) ?_ rfl (by decide) ?_
      (c := c) (d := d) (by simp) (by simp) hcd.ne lc.le (by omega)
    · simp
      omega
    · simp
      omega
  · refine witness hT (hlow.trans hle) hu (oa.mul (ob.mul (oc.mul od))) [a,b,c,d]
      (by simp) (by simp [ha,hb,hc,hd]) ?_ rfl (by decide) ?_
      (c := c) (d := d) (by simp) (by simp) hcd.ne lc.le (by omega)
    · simp
      omega
    · simp
      omega

end Article169.V16
