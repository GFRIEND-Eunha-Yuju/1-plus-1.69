import Article169.Thin

/-! Switch rank three with one low factor to ordered shifted-prime rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.F18
open Finset Tables Thin Real
variable {N p r q s : ℕ}

private theorem cut_iff (hN : 1 < N) (hr : r.Prime) (b : ℝ) :
    Cut.z N b ≤ r ↔ b ≤ log r / log N := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [Cut.z, Nat.ceil_le, le_div_iff₀ (log_pos hn),
    ← log_rpow (zero_lt_one.trans hn),
    log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hn) _) (by exact_mod_cast hr.pos)]

theorem low_iff (hN : 1 < N) (hr : r.Prime) :
    level N r < 16 ↔ r < highStart N := by
  rw [← not_le, ← not_le (a := highStart N), highStart, cut_iff hN hr]
  refine not_congr ⟨fun h => ?_, V20.level_ge⟩
  have ht := Top.edge_le (by decide : 15 < 24) (show 15 < level N r from h)
  change ((589 / 2000 : ℚ) : ℝ) ≤ _ at ht
  push_cast at ht
  exact le_trans (by norm_num) ht

theorem mem_late : r ∈ latePrimes N ↔ r.Prime ∧ Cut.low N ≤ r ∧ r < highStart N := by
  simp only [latePrimes, primes, mem_sdiff, mem_filter, mem_range]
  grind

private theorem shape (hN : 1 < N) (hr : r.Prime) (hq : q.Prime) (hs : s.Prime)
    (hrq : r < q) (hqs : q < s) (hf : (N-p).primeFactorsList = [r,q,s]) :
    smallCount N p = 1 ↔ r < highStart N ∧ highStart N ≤ q := by
  have hd : [r,q,s].Nodup := by simp [hrq.ne, hqs.ne, (hrq.trans hqs).ne]
  rw [smallCount, V20.low, marks, hf, List.dedup_eq_self.mpr hd,
    ((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq]
  simp only [List.map_cons, List.map_nil, List.filter_cons, decide_eq_true_eq,
    low_iff hN hr, low_iff hN hq, low_iff hN hs]
  split_ifs <;> simp <;> omega

/-- The small prime is first, and the two larger primes are strictly ordered. -/
theorem ordered (hp : p ∈ piece N 3 1) :
    ∃ r q s : ℕ, (N-p).primeFactorsList = [r,q,s] ∧ r ∈ latePrimes N ∧
      q.Prime ∧ s.Prime ∧ highStart N ≤ q ∧ q < s ∧ r*q*s = N-p := by
  obtain ⟨ha, hi, hj⟩ := mem_filter.mp hp
  obtain ⟨hc, hrough, _⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hpr, hpN, _, _, hsq⟩ := Exceptions.conditions hc hrough
  have hN := hpr.one_lt.trans hpN
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  have hprime : ∀ x ∈ (N-p).primeFactorsList, x.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  unfold rank at hi
  obtain ⟨r,q,s,hf⟩ : ∃ r q s, (N-p).primeFactorsList = [r,q,s] := by
    match he : (N-p).primeFactorsList with
    | [r,q,s] => exact ⟨r,q,s,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [he] at hi
  rw [hf] at hsort ht hprime
  have hr := hprime r (by simp)
  have hq := hprime q (by simp)
  have hs := hprime s (by simp)
  have hrq := (List.pairwise_cons.mp hsort).1 q (by simp)
  have hqs := (List.pairwise_cons.mp hsort.tail).1 s (by simp)
  obtain ⟨hlo, hhi⟩ := (shape hN hr hq hs hrq hqs hf).mp hj
  have hmem : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])
  have hmin : Cut.low N ≤ r := (cut_iff hN hr _).mpr (hrough.2 r hmem)
  exact ⟨r,q,s,hf,mem_late.mpr ⟨hr,hmin,hlo⟩,hq,hs,hhi,hqs,by simpa [mul_assoc] using ht⟩

/-- The cutoff is strict at the small prime and inclusive at every other prime. -/
theorem unique_low (hp : p ∈ piece N 3 1) :
    ∃! r, r ∈ (N-p).primeFactors ∧ r < highStart N := by
  obtain ⟨r,q,s,hf,hr,_,_,hqh,hqs,_⟩ := ordered hp
  simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨r, ⟨Or.inl rfl, (mem_late.mp hr).2.2⟩, ?_⟩
  rintro t ⟨ht, h⟩
  omega

theorem other_high (hp : p ∈ piece N 3 1) (hr : r ∈ (N-p).primeFactors)
    (hl : r < highStart N) (hq : q ∈ (N-p).primeFactors) (hne : q ≠ r) :
    (N:ℝ) ^ (0.2945:ℝ) ≤ q := by
  apply Nat.ceil_le.mp
  exact le_of_not_gt fun h => hne ((unique_low hp).unique ⟨hq,h⟩ ⟨hr,hl⟩)

/-- The exact singleton weight, including the switch at label zero. -/
def price (N r : ℕ) := 18 - V20.debit (level N r)

theorem weight (hp : p ∈ piece N 3 1) (hr : r ∈ (N-p).primeFactors)
    (hl : r < highStart N) :
    W N (N-p) = price N r ∧ 3.1698113 ≤ W N (N-p) ∧ W N (N-p) ≤ 14.8301887 := by
  obtain ⟨hc, hrough, _⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hpr, hpN, _⟩ := Exceptions.conditions hc hrough
  have hN := hpr.one_lt.trans hpN
  have hhigh (q : ℕ) (hq : q ∈ (N-p).primeFactors) (hne : q ≠ r) :
      0.2945 ≤ log q / log N :=
    (cut_iff hN (Nat.prime_of_mem_primeFactors hq) _).mp
      (Nat.ceil_le.mpr (other_high hp hr hl hq hne))
  obtain ⟨hw, hb⟩ := V20.W_high_complement hrough hr hhigh
  refine ⟨hw, hb, ?_⟩
  have htab : ∀ j : Fin 16, 31698113 ≤ V20.debits.getD j.val 0 := by decide +kernel
  have hj := (low_iff hN (Nat.prime_of_mem_primeFactors hr)).mpr hl
  have h : (31698113:ℝ) ≤ V20.debits.getD (level N r) 0 := by
    exact_mod_cast htab ⟨_,hj⟩
  rw [hw, V20.debit]
  linarith only [h]

/-- The middle prime satisfies the strict square bound. -/
def middle (N r : ℕ) :=
  (primes N).filter fun q => highStart N ≤ q ∧ r*q*q < N

/-- Last primes giving a prime at the shift N - r*q*s. -/
def shifted (N r q : ℕ) :=
  (primes N).filter fun s => q < s ∧ r*q*s < N ∧ (N-r*q*s).Prime

def cleanRow (N r q : ℕ) :=
  (shifted N r q).filter fun s => N-r*q*s ∈ Exceptions.clean N

def triples (N : ℕ) :=
  (latePrimes N).sigma fun r => (middle N r).sigma (cleanRow N r)

private theorem factors (hr : r.Prime) (hq : q.Prime) (hs : s.Prime)
    (hrq : r < q) (hqs : q < s) : (r*q*s).primeFactorsList = [r,q,s] := by
  have h := (Nat.perm_primeFactorsList_mul (mul_ne_zero hr.ne_zero hq.ne_zero) hs.ne_zero).trans
    ((Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).append_right _)
  rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq,
    Nat.primeFactorsList_prime hs] at h
  exact h.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
    (by simp [hrq.le, hqs.le, (hrq.trans hqs).le])

private theorem not_two {m : ℕ} (h : m.primeFactorsList.length = 3) : ¬ Two m := by
  rintro (hm | ⟨a,b,ha,hb,_,rfl⟩)
  · simp [Nat.primeFactorsList_prime hm] at h
  · rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq] at h
    simp [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at h

/-- The inverse shift recovers a clean rank-three prime with the prescribed factors. -/
theorem recover (h : (⟨r,⟨q,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ triples N) :
    N-r*q*s ∈ piece N 3 1 ∧ (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
  obtain ⟨hr, ht⟩ := mem_sigma.mp h
  obtain ⟨hq, hs⟩ := mem_sigma.mp ht
  obtain ⟨hpr, hmin, hrh⟩ := mem_late.mp hr
  obtain ⟨hq', hqh, _⟩ := mem_filter.mp hq
  obtain ⟨ht', hc⟩ := mem_filter.mp hs
  obtain ⟨hs', hqs, hlt, _⟩ := mem_filter.mp ht'
  have hqr := (mem_filter.mp hq').2
  have hsr := (mem_filter.mp hs').2
  have hN := hqr.one_lt.trans (mem_range.mp (mem_filter.mp hq').1)
  have hrq := hrh.trans_le hqh
  have hf : (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
    rw [Nat.sub_sub_self hlt.le, factors hpr hqr hsr hrq hqs]
  have hj := (shape hN hpr hqr hsr hrq hqs hf).mpr ⟨hrh,hqh⟩
  have hi : (N-(N-r*q*s)).primeFactorsList.length = 3 := by rw [hf]; rfl
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc, ?_, not_two hi⟩, hj.le⟩,
    hi, hj⟩, hf⟩
  refine ⟨?_, fun t ht => ?_⟩
  · rw [Nat.sub_sub_self hlt.le]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hpr.one_lt hqr.one_le) hsr.one_le
  have hpt := Nat.prime_of_mem_primeFactors ht
  apply (cut_iff hN hpt Sift.ordinary).mp
  change Cut.low N ≤ t
  simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hmin
  · exact hmin.trans hrq.le
  · exact hmin.trans (hrq.trans hqs).le

def shift (N : ℕ) (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) := N - x.1*x.2.1*x.2.2

/-- Each clean shifted prime corresponds to exactly one ordered triple. -/
theorem shift_bij (N : ℕ) :
    Set.BijOn (shift N) (↑(triples N)) (↑(piece N 3 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r,q,s⟩ h
    exact (recover h).1
  · rintro ⟨r,q,s⟩ h ⟨a,b,c⟩ h' e
    have hx := (recover h).2
    change N-r*q*s = N-a*b*c at e
    rw [e, (recover h').2] at hx
    simp only [List.cons.injEq, and_true] at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    rfl
  · intro p hp
    obtain ⟨r,q,s,hf,hr,hq,hs,hqh,hqs,he⟩ := ordered hp
    obtain ⟨hc, hrough, _⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hpr,hpN,_⟩ := Exceptions.conditions hc hrough
    have hlt := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
    have hu := he.trans_lt hlt
    have hm (t : ℕ) (ht : t ∈ [r,q,s]) : t ∈ primes N := by
      have ht' : t ∈ (N-p).primeFactors :=
        Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors ht').trans_lt hlt),
        Nat.prime_of_mem_primeFactors ht'⟩
    have e : N-r*q*s = p := by rw [he, Nat.sub_sub_self hpN.le]
    refine ⟨⟨r,q,s⟩, ?_, e⟩
    change (⟨r,⟨q,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ triples N
    simp only [triples, mem_sigma, middle, cleanRow, shifted, mem_filter, e]
    exact ⟨hr, ⟨hm q (by simp), hqh, (Nat.mul_le_mul_left _ hqs.le).trans_lt hu⟩,
      ⟨hm s (by simp), hqs, hu, hpr⟩, hc⟩

/-- Exact switch with the multiplicity of the last prime kept in each row. -/
theorem term_eq (N : ℕ) :
    term N 3 1 = ∑ r ∈ latePrimes N, ∑ q ∈ middle N r,
      price N r * ((cleanRow N r q).card : ℝ) := by
  have hb := shift_bij N
  calc
    term N 3 1 = ∑ x ∈ triples N, price N x.1 := by
      symm
      refine sum_bij (fun x _ => shift N x) (fun _ h => hb.mapsTo h)
        (fun _ hx _ hy he => hb.injOn hx hy he) ?_ ?_
      · intro p hp
        obtain ⟨x,hx,he⟩ := hb.surjOn hp
        exact ⟨x,hx,he⟩
      · rintro ⟨r,q,s⟩ h
        obtain ⟨hp,hf⟩ := recover h
        have hr := (mem_late.mp (mem_sigma.mp h).1).2.2
        exact (weight hp (r := r)
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])) hr).1.symm
    _ = _ := by
      simp only [triples, sum_sigma]
      simp only [sum_const, nsmul_eq_mul, mul_comm]

/-- Dropping the clean-set restriction gives a double sum of shifted prime counts. -/
theorem term_le (N : ℕ) :
    term N 3 1 ≤ ∑ r ∈ latePrimes N, ∑ q ∈ middle N r,
      price N r * ((shifted N r q).card : ℝ) := by
  rw [term_eq]
  refine sum_le_sum fun r _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ?_
  unfold price
  linarith only [(V20.debit_bounds (level N r)).2]

/-- Only the last low band needs the larger coefficient. -/
theorem term_le_split (N : ℕ) :
    term N 3 1 ≤ 11.7735849 * ((piece N 3 1).card : ℝ) +
      3.0566038 * (((piece N 3 1).filter fun p => 15 ∈ V20.low N (N-p)).card : ℝ) := by
  let f (p : ℕ) := if 15 ∈ V20.low N (N-p) then (3.0566038:ℝ) else 0
  have hsum : (∑ p ∈ piece N 3 1, f p) =
      3.0566038 * (((piece N 3 1).filter fun p => 15 ∈ V20.low N (N-p)).card : ℝ) := by
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨r,q,s,hf,hr,_,_,_,_,_⟩ := ordered hp
  have hm : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])
  obtain ⟨hpr,_,hl⟩ := mem_late.mp hr
  obtain ⟨hw,_,hu⟩ := weight hp hm hl
  unfold f
  split
  · linarith only [hu]
  · rename_i h
    have hN := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1.1
    have hi := (low_iff (show 1 < N by omega) hpr).mpr hl
    have hne : level N r ≠ 15 := by
      intro he
      apply h
      rw [V20.low, List.mem_filter, marks, List.mem_insertionSort]
      exact ⟨List.mem_map.mpr ⟨r, List.mem_dedup.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hm), he⟩, by decide⟩
    have ht : ∀ j : Fin 15, 62264151 ≤ V20.debits.getD j.val 0 := by decide +kernel
    have hd : (62264151:ℝ) ≤ V20.debits.getD (level N r) 0 := by
      exact_mod_cast ht ⟨level N r, by omega⟩
    rw [hw, price, V20.debit]
    linarith only [hd]

theorem term_le_card (N : ℕ) :
    term N 3 1 ≤ 14.8301887 * ((piece N 3 1).card : ℝ) := by
  refine (term_le_split N).trans ?_
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (card_filter_le (piece N 3 1) fun p => 15 ∈ V20.low N (N-p))
  linarith only [h]

end Article169.F18
