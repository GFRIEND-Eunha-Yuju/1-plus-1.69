import Article169

/-! Singleton queries and their signed contributions to the pooled sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.J12a
open Finset Tables Sift

variable {N m p q i : ℕ} {r : Row}

/-- The upper singleton pass stops strictly before 24. The special key records
the presence of level zero once, irrespective of its multiplicity. -/
theorem count_singleton (s : List ℕ) (i : ℕ) :
    (queries s).count [i] =
      if i < 24 then s.count i else if i = 2001 then min 1 (s.count 0) else 0 := by
  by_cases hlo : i < 16
  · rw [Q04.count_queries_singleton s i hlo, ite_eq_left (show i < 24 by omega)]
  have other (t : List ℕ) (n : ℕ) (hn : 1 ≠ n) :
      (t.sublistsLen n).count [i] = 0 :=
    List.count_eq_zero.mpr fun h => hn (List.mem_sublistsLen.mp h).2
  have single (t : List ℕ) : (t.map fun j => [j]).count [i] = t.count i :=
    List.count_map_of_injective t (fun j => [j]) (by intro a b h; simpa using h) i
  have low : (s.filter (· < 16)).count i = 0 := by
    rw [List.count_eq_zero]
    simp [hlo]
  have high : (s.filter fun j => 16 ≤ j ∧ j < 24).count i =
      if i < 24 then s.count i else 0 := by
    split
    · exact List.count_filter (by simp [Nat.le_of_not_lt hlo, *])
    · rw [List.count_eq_zero]
      simp [*]
  have sw : (if 0 ∈ s then [[2001]] else []).count [i] =
      if i = 2001 then min 1 (s.count 0) else 0 := by
    by_cases hi : i = 2001
    · subst i
      by_cases hz : 0 ∈ s
      · simp [hz]
      · simp [hz, List.count_eq_zero.mpr hz]
    rw [ite_eq_right hi]
    split <;> simp [Ne.symm hi]
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.count_append, sw,
    other _ 2 (by decide), other _ 3 (by decide), other _ 4 (by decide),
    List.sublistsLen_one, single, List.count_reverse, low, high]
  by_cases hi : i = 2001
  · subst i
    norm_num
  simp [hi]

/-- Sorting changes no singleton multiplicity, even when several labels agree. -/
theorem count_perm {s t : List ℕ} (h : s.Perm t) (i : ℕ) :
    (queries s).count [i] = (queries t).count [i] := by
  rw [count_singleton, count_singleton, h.count_eq i, h.count_eq 0]

/-- In sorted marks, each distinct prime contributes once to its level. -/
theorem count_marks (N m i : ℕ) :
    (queries (marks N m)).count [i] =
      if i < 24 then (m.primeFactors.filter fun q => level N q = i).card
      else if i = 2001 then min 1 (m.primeFactors.filter fun q => level N q = 0).card
      else 0 := by
  rw [count_singleton, Q04.count_marks, Q04.count_marks]

/-- The entire singleton part of the original table, including the switch sign. -/
theorem singleton_rows :
    ((rows.filter fun r => r.key.length == 1).map fun r => (r.key, r.sign)) =
      ((List.range 16).map fun i => ([i], (-1 : ℤ))) ++ [([2001], 1)] := by
  decide +kernel

theorem singleton_spec (hr : r ∈ rows) (hk : r.key = [i]) :
    (i < 16 ∧ r.sign = -1) ∨ (i = 2001 ∧ r.sign = 1) := by
  have hm : (r.key, r.sign) ∈
      ((rows.filter fun t => t.key.length == 1).map fun t => (t.key,t.sign)) :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [hk]⟩,rfl⟩
  rw [singleton_rows,hk] at hm
  simpa [eq_comm] using hm

/-- All singleton rows have negative effective incidence. -/
theorem incidence_singleton (hr : r ∈ rows) (hk : r.key = [i]) (s : List ℕ) :
    incidence (queries s) r =
      -((if i = 2001 then min 1 (s.count 0) else s.count i : ℕ) : ℤ) := by
  rcases singleton_spec hr hk with ⟨hi,hs⟩ | ⟨rfl,hs⟩
  · have he : i ≠ 2001 := by omega
    simp [incidence,hk,hs,he,Q04.count_queries_singleton s i hi]
  · simp [incidence,hk,hs,count_singleton]

/-- The per-row charge on a complement before the roughness test. -/
def multiplicity (N m i : ℕ) : ℕ :=
  if i = 2001 then min 1 (m.primeFactors.filter fun q => level N q = 0).card
  else (m.primeFactors.filter fun q => level N q = i).card

theorem term_singleton (hr : r ∈ rows) (hk : r.key = [i]) (N m : ℕ) :
    term N m r = if rough N m then -(multiplicity N m i : ℝ) else 0 := by
  rw [term, incidence_singleton hr hk, Q04.count_marks, Q04.count_marks]
  simp only [multiplicity, Int.cast_neg, Int.cast_natCast]

theorem rowSum_singleton (hr : r ∈ rows) (hk : r.key = [i]) (N : ℕ) :
    rowSum N r = -(∑ p ∈ (primes N).filter (fun p => rough N (N-p)),
      (multiplicity N (N-p) i : ℝ)) := by
  simp only [rowSum, term_singleton hr hk, sum_filter, ← sum_neg_distrib, neg_ite, neg_zero]

/-- Eligible prime divisors carrying a given low label. -/
def band (N i : ℕ) := (G19.late N).filter fun q => level N q = i

/-- Intersecting the band with the divisors of a surviving complement counts
each prime once, including when its square divides the complement. -/
theorem band_hits (hi : i < 16) (hp : p ∈ pool N) (hm : rough N (N-p)) :
    ((N-p).primeFactors.filter fun q => level N q = i) =
      (band N i).filter fun q => q ∣ N-p := by
  have hN : 1 < N := hm.1.trans_le (Nat.sub_le _ _)
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  ext q
  constructor
  · intro h
    obtain ⟨hf,hl⟩ := mem_filter.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hf
    have hlo : Cut.low N ≤ q := by
      rw [Cut.low, Cut.z, Nat.ceil_le, ← Real.log_le_log_iff
        (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) (by exact_mod_cast hpr.pos),
        Real.log_rpow (zero_lt_one.trans hNr), ← le_div_iff₀ (Real.log_pos hNr)]
      exact hm.2 q hf
    have hhi : q < Thin.highStart N := (F18.low_iff hN hpr).mp (hl.trans_lt hi)
    have hlate := F18.mem_late.mpr ⟨hpr,hlo,hhi⟩
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨hlate,F11.not_dvd_of_hit hp hpr hd⟩,hl⟩,hd⟩
  · intro h
    obtain ⟨hb,hd⟩ := mem_filter.mp h
    obtain ⟨hl,he⟩ := mem_filter.mp hb
    have hpr := (F18.mem_late.mp (mem_filter.mp hl).1).1
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,(Nat.zero_lt_of_lt hm.1).ne'⟩,he⟩

/-- A low singleton row counts all distinct factors with its label.
The switch changes the roughness cutoff once. -/
theorem sumAP_singleton (hr : r ∈ rows) (hk : r.key = [i]) (N : ℕ) :
    sumAP N (small N ordinary) (weight N r) =
      if i = 2001 then
        sumAP N (small N shifted) (fun _ => 1) - sumAP N (small N ordinary) (fun _ => 1)
      else -(∑ q ∈ band N i, F11.siftedAP N q (small N ordinary) (fun _ => 1)) := by
  rw [row_pool]
  rcases singleton_spec hr hk with ⟨hi,_⟩ | ⟨rfl,hs⟩
  · have he : i ≠ 2001 := by omega
    rw [ite_eq_right he]
    simp only [F11.siftedAP, expand _ _ _ (is_prime N ordinary)]
    rw [sum_comm (s := band N i), ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
    rw [term_singleton hr hk, multiplicity, ite_eq_right he]
    by_cases hm : rough N (N-p)
    · rw [ite_eq_left hm, band_hits hi hp hm, ← sum_boole]
      simp only [indicator, ite_eq_left (h.mp hm), one_mul]
    · simp [indicator,hm,mt h.mpr hm]
  · rw [ite_eq_left rfl, expand _ _ _ (is_prime N shifted),
      expand _ _ _ (is_prime N ordinary), ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
    have h' : Q01.roughNext N (N-p) ↔ ∀ q ∈ small N shifted, ¬q ∣ N-p :=
      root_iff hp shifted
    have he : term N (N-p) r = term N (N-p) Q01.sw := by
      simp [term,incidence,hk,hs,Q01.sw]
    rw [he, Q01.switch_term]
    simp only [indicator, ← h, ← h', mul_one]

/-- Integer amplitude of an ordinary singleton, excluding the separate switch. -/
def amplitude (i : ℕ) := if i = 0 then 95094340 else V20.debits.getD i 0

/-- The actual amplitude and order of every key of length zero or one. -/
theorem short_table :
    ((rows.filter fun r => decide (r.key.length < 2)).map fun r => (r.key,r.amp)) =
      ([],180000000) :: (((List.range 16).map fun i => ([i], amplitude i)) ++
        [([2001],53207547)]) := by
  decide +kernel

def roots (N : ℕ) (c : ℝ) := sumAP N (small N c) (fun _ => 1)

def bandCount (N i : ℕ) :=
  ∑ q ∈ band N i, F11.siftedAP N q (small N ordinary) (fun _ => 1)

/-- Total singleton deduction in integer ledger units before division by 10^7. -/
def singletonLoss (N : ℕ) : ℝ :=
  (∑ i ∈ range 16, (amplitude i : ℝ) * bandCount N i) +
    53207547 * (roots N ordinary - roots N shifted)

def poolValue (N : ℕ) (r : Row) : ℝ :=
  (r.amp : ℝ) * sumAP N (small N ordinary) (weight N r)

private def evalShort (N : ℕ) (k : List ℕ × ℕ) : ℝ :=
  (k.2 : ℝ) * (if k.1 = [] then roots N ordinary
    else if k.1 = [2001] then roots N shifted - roots N ordinary
    else -bandCount N (k.1.headD 0))

private theorem eval_short (N : ℕ) (hr : r ∈ rows) (hl : r.key.length < 2) :
    poolValue N r = evalShort N (r.key,r.amp) := by
  rcases Nat.eq_zero_or_pos r.key.length with h|h
  · have hk := List.length_eq_zero_iff.mp h
    have hs := ((Budget.selectors r hr).1 hk).1
    have hw : weight N r = fun _ => 1 := by
      funext p
      simp [weight,incidence,hk,hs,Q07.query_empty_count]
    simp only [poolValue,hw,evalShort,hk,ite_true,roots]
  obtain ⟨i,hk⟩ := List.length_eq_one_iff.mp (show r.key.length = 1 by omega)
  rw [poolValue, sumAP_singleton hr hk, evalShort]
  simp only [hk, List.cons_ne_nil, ↓reduceIte, List.cons.injEq, and_true, List.headD_cons]
  rfl

/-- The root and all seventeen singleton rows collapse to two rough counts
and sixteen sums of sifted progressions. -/
theorem short_balance (N : ℕ) :
    ((rows.filter fun r => decide (r.key.length < 2)).map (poolValue N)).sum =
      180000000 * roots N ordinary - singletonLoss N := by
  have hm : (rows.filter fun r => decide (r.key.length < 2)).map (poolValue N) =
      (((rows.filter fun r => decide (r.key.length < 2)).map
        fun r => (r.key,r.amp)).map (evalShort N)) := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr => eval_short N (List.mem_filter.mp hr).1
      (of_decide_eq_true (List.mem_filter.mp hr).2)
  have he : ((List.range 16).map (fun i => evalShort N ([i],amplitude i))).sum =
      -(∑ i ∈ range 16, (amplitude i : ℝ) * bandCount N i) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h : i ≠ 2001 := by have := mem_range.mp hi; omega
    simp [evalShort,h]
  rw [hm, short_table, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [evalShort,singletonLoss]
  ring

/-- All higher rows retain their original signs and query multiplicities. -/
def higher (N : ℕ) : ℝ :=
  ((rows.filter fun r => decide (2 ≤ r.key.length)).map (poolValue N)).sum

private theorem account_pool (N : ℕ) (xs : List Row) :
    (∑ p ∈ pool N, account N (N-p) xs) = (xs.map (poolValue N)).sum := by
  induction xs with
  | nil => simp [account]
  | cons r rs ih =>
    simp only [account, List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum,
      poolValue, row_pool] at ih ⊢
    rw [ih]

/-- The original pooled inequality with every singleton contribution evaluated. -/
theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔
      (R - 18*er) * H N * 10^7 + singletonLoss N ≤ 180000000 * roots N ordinary + higher N := by
  rw [Joint.pooled_iff N er 0, ← euler, Joint.on_pool]
  simp_rw [raw]
  rw [← sum_div, account_pool, ← List.sum_map_filter_add_sum_map_filter_not
    (fun r : Row => r.key.length < 2) (poolValue N) rows, short_balance,
    le_div_iff₀ (by norm_num)]
  simp only [not_lt, higher]
  constructor <;> intro h <;> linarith only [h]

end Article169.J12a
