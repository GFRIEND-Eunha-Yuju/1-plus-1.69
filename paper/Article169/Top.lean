import Article169.U19

/-! At rank eleven the logarithmic budget leaves at most two band steps. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
namespace Article169.Top
open Tables Finset Real Angle Pricing

theorem edge_le {N q j : ℕ} (hj : j < 24) (h : j < level N q) :
    ((edges.getD (j+1) 0:ℚ):ℝ) ≤ log q / log N := by
  by_contra hh
  apply not_le_of_gt h
  unfold level
  rw [← card_range j]
  apply card_le_card
  intro i hi
  obtain ⟨hs,ht⟩ := mem_filter.mp hi
  apply mem_range.mpr
  by_contra! hji
  apply hh
  refine le_trans ?_ ht
  have hj' : j+1 < edges.length := by rw [bands.1];omega
  have hi' : i+1 < edges.length := by rw [bands.1];exact Nat.succ_lt_succ (mem_range.mp hs)
  rw [List.getD_eq_getElem _ _ hj',List.getD_eq_getElem _ _ hi']
  rcases hji.eq_or_lt with h'|h'
  · subst i; exact le_rfl
  · exact_mod_cast (List.pairwise_iff_getElem.mp bands.2.1 _ _ hj' hi'
      (Nat.succ_lt_succ h')).le

theorem price {N p q : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = 11) (hq : q ∈ (N-p).primeFactors) :
    (100 + 18 * (level N q : ℝ)) * log N ≤ 1149 * log q := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  have hN : 0 < log N := log_pos (by exact_mod_cast (by have := hr.1; omega : 1 < N))
  have h : (100+18*(level N q:ℝ))/1149 ≤ log q / log N := by
    by_cases h2 : 2 < level N q
    · have hx := edge_le (by decide : 2 < 24) h2
      have hy := U19.live_factor_log_lt hp hi hq
      change (((269:ℚ)/2000:ℚ):ℝ) ≤ _ at hx
      norm_num at hx hy
      linarith
    by_cases h1 : 1 < level N q
    · have hx := edge_le (by decide : 1 < 24) h1
      change (((239:ℚ)/2000:ℚ):ℝ) ≤ _ at hx
      rw [show level N q = 2 by omega]
      norm_num at hx ⊢
      linarith
    by_cases h0 : 0 < level N q
    · have hx := edge_le (by decide : 0 < 24) h0
      change (((21:ℚ)/200:ℚ):ℝ) ≤ _ at hx
      rw [show level N q = 1 by omega]
      norm_num at hx ⊢
      linarith
    · simpa [show level N q = 0 by omega] using hr.2 q hq
  have e := (div_le_div_iff₀ (by norm_num : (0:ℝ) < 1149) hN).mp h
  linarith only [e]

theorem budget {N p : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = 11) :
    (marks N (N-p)).length = 11 ∧ (marks N (N-p)).sum ≤ 2 := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hp',hpN,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hN : 0 < log N := log_pos (by exact_mod_cast (by have := hr.1; omega : 1 < N))
  have hpos := lt_trans Nat.zero_lt_one hr.1
  have hlt := log_lt_log (show 0 < ((N-p:ℕ):ℝ) by exact_mod_cast hpos)
    (show ((N-p:ℕ):ℝ) < N by exact_mod_cast Nat.sub_lt (by omega) hp'.pos)
  have hlist (s : List ℕ) (h : ∀ x ∈ s, x ∈ (N-p).primeFactors) :
      (100*(s.length:ℝ)+18*((s.map (level N)).sum:ℝ))*log N ≤
        1149*(s.map (fun q : ℕ => log (q:ℝ))).sum := by
    induction s with
    | nil => simp
    | cons x s ih =>
      have hu := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hv := price hp hi (h x List.mem_cons_self)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hu,hv]
  have he := hlist (N-p).primeFactorsList (fun _ h => Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
  have e : ((N-p).primeFactorsList.map (fun r : ℕ => (r:ℝ))).prod = ((N-p:ℕ):ℝ) := by
    rw [← Nat.cast_list_prod,Nat.prod_primeFactorsList hpos.ne']
  have hnz : ∀ x ∈ (N-p).primeFactorsList.map (fun r : ℕ => (r:ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hq).ne'
  rw [← e, log_list_prod hnz,List.map_map] at hlt
  simp only [Function.comp_def] at hlt
  rw [hi,Nat.cast_ofNat] at he
  rw [marks,List.dedup_eq_self.mpr hsq.nodup_primeFactorsList]
  have hperm := List.perm_insertionSort (· ≤ ·) ((N-p).primeFactorsList.map (level N))
  rw [hperm.length_eq,hperm.sum_eq,List.length_map]
  refine ⟨hi, ?_⟩
  by_contra! hb
  have ht : (3:ℝ) ≤ (((N-p).primeFactorsList.map (level N)).sum:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hb)
  linarith only [he,hlt,hN,mul_le_mul_of_nonneg_right ht hN.le]

theorem zeros (xs : List ℕ) (n : ℕ) (hlen : xs.length = n+2)
    (hs : xs.sum ≤ 2) (ho : xs.Pairwise (· ≤ ·)) :
    ∃ a b, a ≤ b ∧ a + b ≤ 2 ∧ xs = List.replicate n 0 ++ [a,b] := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [a,b] => exact ⟨a,b,(List.pairwise_cons.mp ho).1 b (by simp),by simpa using hs,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hu,hsort⟩ := List.pairwise_cons.mp ho
      rw [List.length_cons] at hlen
      have h := List.length_nsmul_le_sum xs x hu
      rw [smul_eq_mul] at h
      rw [List.sum_cons] at hs
      have hx : x = 0 := by
        by_contra hh
        have hn : 2 ≤ xs.length := by omega
        have hm := Nat.mul_le_mul_right x hn
        omega
      subst x
      obtain ⟨a,b,hab,hs',e⟩ := ih xs (by omega) (by omega) hsort
      exact ⟨a,b,hab,hs',by rw [List.replicate_succ,List.cons_append,e]⟩

end Article169.Top
