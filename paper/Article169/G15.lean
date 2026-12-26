import Article169.Band
import Article169.F06
import Article169.F08
import Article169.F18

/-! Switch the rank-four contribution with one low mark to shifted prime counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.G15
open Finset Thin Tables Real

variable {N p r q s t : ℕ}

def first (N : ℕ) := (latePrimes N).filter fun r => level N r ≤ 1
def second (N r : ℕ) :=
  (primes N).filter fun q => highStart N ≤ q ∧ q*q*q ≤ N/r
def third (N r q : ℕ) :=
  (primes N).filter fun s => q < s ∧ q*s*s ≤ N/r
def shifted (N r q s : ℕ) :=
  (primes N).filter fun t => s < t ∧ q*s*t ≤ N/r ∧ (N-r*q*s*t).Prime
def cleanRow (N r q s : ℕ) :=
  (shifted N r q s).filter fun t => N-r*q*s*t ∈ Exceptions.clean N
def quads (N : ℕ) :=
  (first N).sigma fun r => (second N r).sigma fun q => (third N r q).sigma (cleanRow N r q)

private theorem cut_iff (hN : 1 < N) (hr : r.Prime) :
    Cut.low N ≤ r ↔ Sift.ordinary ≤ log r / log N := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [Cut.low, Cut.z, Nat.ceil_le, le_div_iff₀ (log_pos hn),
    ← log_rpow (zero_lt_one.trans hn),
    log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hn) _) (by exact_mod_cast hr.pos)]

private theorem shape (hN : 1 < N) (hr : r.Prime) (hq : q.Prime) (hs : s.Prime)
    (ht : t.Prime) (hrq : r < q) (hqs : q < s) (hst : s < t)
    (hf : (N-p).primeFactorsList = [r,q,s,t]) :
    smallCount N p = 1 ↔ r < highStart N ∧ highStart N ≤ q := by
  have hd : [r,q,s,t].Nodup := by
    simp [hrq.ne,hqs.ne,hst.ne,(hrq.trans hqs).ne,(hqs.trans hst).ne,
      (hrq.trans (hqs.trans hst)).ne]
  rw [smallCount, V20.low, marks, hf, List.dedup_eq_self.mpr hd,
    ((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq]
  simp only [List.map_cons, List.map_nil, List.filter_cons, decide_eq_true_eq,
    F18.low_iff hN hr, F18.low_iff hN hq, F18.low_iff hN hs, F18.low_iff hN ht]
  split_ifs <;> simp <;> omega

theorem label_weight (hp : p ∈ piece N 4 1) (hm : r ∈ (N-p).primeFactors)
    (hl : r < highStart N) :
    level N r ≤ 1 ∧ W N (N-p) = Band.value N r := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hpr,hpN,_⟩ := Exceptions.conditions hc hr
  obtain ⟨i,hi,he⟩ := F08.low_label hp
  have hj := (F18.low_iff (hpr.one_lt.trans hpN) (Nat.prime_of_mem_primeFactors hm)).mpr hl
  have h : level N r ∈ V20.low N (N-p) := by
    rw [V20.low, List.mem_filter, marks, List.mem_insertionSort]
    exact ⟨List.mem_map.mpr ⟨r, List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hm), rfl⟩, decide_eq_true hj⟩
  rw [he, List.mem_singleton] at h
  subst i
  exact ⟨hi, F06.W_single hr he⟩

/-- The low prime comes first in the strictly increasing factor list. -/
theorem ordered (hp : p ∈ piece N 4 1) :
    ∃ r q s t : ℕ, (N-p).primeFactorsList = [r,q,s,t] ∧ r ∈ first N ∧
      highStart N ≤ q ∧ q < s ∧ s < t ∧ r*q*s*t = N-p := by
  obtain ⟨ha,hi,hj⟩ := mem_filter.mp hp
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hpr,hpN,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hN := hpr.one_lt.trans hpN
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  have hprime : ∀ x ∈ (N-p).primeFactorsList, x.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  unfold rank at hi
  obtain ⟨r,q,s,t,hf⟩ : ∃ r q s t, (N-p).primeFactorsList = [r,q,s,t] := by
    match he : (N-p).primeFactorsList with
    | [r,q,s,t] => exact ⟨r,q,s,t,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [he] at hi
  rw [hf] at hsort ht hprime
  have pr := hprime r (by simp)
  have hrq := (List.pairwise_cons.mp hsort).1 q (by simp)
  have hqs := (List.pairwise_cons.mp hsort.tail).1 s (by simp)
  have hst := (List.pairwise_cons.mp hsort.tail.tail).1 t (by simp)
  obtain ⟨hl, hu⟩ := (shape hN pr (hprime q (by simp)) (hprime s (by simp))
    (hprime t (by simp)) hrq hqs hst hf).mp hj
  have hm : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])
  have hlate := F18.mem_late.mpr ⟨pr,(cut_iff hN pr).mpr (hr.2 r hm),hl⟩
  exact ⟨r,q,s,t,hf,mem_filter.mpr ⟨hlate,(label_weight hp hm hl).1⟩,hu,hqs,hst,
    by simpa [mul_assoc] using ht⟩

private theorem factors (hr : r.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrq : r < q) (hqs : q < s) (hst : s < t) :
    (r*q*s*t).primeFactorsList = [r,q,s,t] := by
  have h := (Nat.perm_primeFactorsList_mul (mul_ne_zero hr.ne_zero hq.ne_zero)
    (mul_ne_zero hs.ne_zero ht.ne_zero)).trans
    ((Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).append
      (Nat.perm_primeFactorsList_mul hs.ne_zero ht.ne_zero))
  rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq,
    Nat.primeFactorsList_prime hs, Nat.primeFactorsList_prime ht] at h
  rw [mul_assoc (r*q)]
  exact h.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
    (by simp [hrq.le,hqs.le,hst.le,(hrq.trans hqs).le,(hqs.trans hst).le,
      (hrq.trans (hqs.trans hst)).le])

private theorem not_two {m : ℕ} (h : m.primeFactorsList.length = 4) : ¬ Two m := by
  rintro (hm | ⟨a,b,ha,hb,_,rfl⟩)
  · simp [Nat.primeFactorsList_prime hm] at h
  · rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq] at h
    simp [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at h

abbrev Quad := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
def shift (N : ℕ) (x : Quad) := N - x.1*x.2.1*x.2.2.1*x.2.2.2

theorem recover (h : (⟨r,q,s,t⟩ : Quad) ∈ quads N) :
    N-r*q*s*t ∈ piece N 4 1 ∧ (N-(N-r*q*s*t)).primeFactorsList = [r,q,s,t] := by
  obtain ⟨hr,h⟩ := mem_sigma.mp h
  obtain ⟨hq,h⟩ := mem_sigma.mp h
  obtain ⟨hs,h⟩ := mem_sigma.mp h
  obtain ⟨hrp,hmin,hl⟩ := F18.mem_late.mp (mem_filter.mp hr).1
  obtain ⟨hq',hu,_⟩ := mem_filter.mp hq
  obtain ⟨hs',hqs,_⟩ := mem_filter.mp hs
  obtain ⟨ht,hc⟩ := mem_filter.mp h
  obtain ⟨ht',hst,_,hp⟩ := mem_filter.mp ht
  have pq := (mem_filter.mp hq').2
  have ps := (mem_filter.mp hs').2
  have pt := (mem_filter.mp ht').2
  have hN := pq.one_lt.trans (mem_range.mp (mem_filter.mp hq').1)
  have hrq := hl.trans_le hu
  have hlt : r*q*s*t < N := by have hpos : 0 < N-r*q*s*t := hp.pos; omega
  have hf : (N-(N-r*q*s*t)).primeFactorsList = [r,q,s,t] := by
    rw [Nat.sub_sub_self hlt.le, factors hrp pq ps pt hrq hqs hst]
  have hj := (shape hN hrp pq ps pt hrq hqs hst hf).mpr ⟨hl,hu⟩
  have hi : (N-(N-r*q*s*t)).primeFactorsList.length = 4 := by rw [hf]; rfl
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc, ?_, not_two hi⟩, hj.le⟩,
    hi, hj⟩, hf⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Nat.sub_sub_self hlt.le]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
      (one_lt_mul_of_lt_of_le hrp.one_lt pq.one_le) ps.one_le) pt.one_le
  apply (cut_iff hN (Nat.prime_of_mem_primeFactors hx)).mp
  simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hmin
  · exact hmin.trans hrq.le
  · exact hmin.trans (hrq.trans hqs).le
  · exact hmin.trans ((hrq.trans hqs).trans hst).le

/-- Ordered factors make the shift a bijection across all rows. -/
theorem shift_bij (N : ℕ) :
    Set.BijOn (shift N) (↑(quads N)) (↑(piece N 4 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r,q,s,t⟩ h
    exact (recover h).1
  · rintro ⟨r,q,s,t⟩ h ⟨a,b,c,d⟩ h' e
    have hx := (recover h).2
    change N-r*q*s*t = N-a*b*c*d at e
    rw [e, (recover h').2] at hx
    simp only [List.cons.injEq, and_true] at hx
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
    rfl
  · intro p hp
    obtain ⟨r,q,s,t,hf,hr,hu,hqs,hst,he⟩ := ordered hp
    obtain ⟨hc,hrough,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hpr,hpN,_⟩ := Exceptions.conditions hc hrough
    have hlt := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
    have hm (x : ℕ) (hx : x ∈ [r,q,s,t]) : x ∈ primes N := by
      have hx' : x ∈ (N-p).primeFactors :=
        Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors hx').trans_lt hlt),
        Nat.prime_of_mem_primeFactors hx'⟩
    have e : N-r*q*s*t = p := by rw [he, Nat.sub_sub_self hpN.le]
    have hprod : q*s*t ≤ N/r := by
      apply (Nat.le_div_iff_mul_le (F18.mem_late.mp (mem_filter.mp hr).1).1.pos).mpr
      rw [mul_comm, ← mul_assoc, ← mul_assoc]
      exact (he.trans_lt hlt).le
    have hs : q*s*s ≤ N/r := (Nat.mul_le_mul_left _ hst.le).trans hprod
    have hq : q*q*q ≤ N/r :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hqs.le) hqs.le).trans hs
    refine ⟨⟨r,q,s,t⟩, ?_, e⟩
    change (⟨r,q,s,t⟩ : Quad) ∈ quads N
    simp only [quads, mem_sigma, second, third, cleanRow, shifted, mem_filter, e]
    exact ⟨hr, ⟨hm q (by simp), hu, hq⟩, ⟨hm s (by simp), hqs, hs⟩,
      ⟨hm t (by simp), hst, hprod, hpr⟩, hc⟩

/-- The last prime is counted with the exact weight of the unique low factor. -/
theorem term_eq (N : ℕ) :
    term N 4 1 = ∑ r ∈ first N, ∑ q ∈ second N r, ∑ s ∈ third N r q,
      Band.value N r * ((cleanRow N r q s).card : ℝ) := by
  have hb := shift_bij N
  calc
    term N 4 1 = ∑ x ∈ quads N, Band.value N x.1 := by
      symm
      refine sum_bij (fun x _ => shift N x) (fun _ h => hb.mapsTo h)
        (fun _ hx _ hy he => hb.injOn hx hy he) ?_ ?_
      · intro p hp
        obtain ⟨x,hx,he⟩ := hb.surjOn hp
        exact ⟨x,hx,he⟩
      · rintro ⟨r,q,s,t⟩ h
        obtain ⟨hp,hf⟩ := recover h
        have hl := (F18.mem_late.mp (mem_filter.mp (mem_sigma.mp h).1).1).2.2
        exact (label_weight hp (r := r)
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])) hl).2.symm
    _ = _ := by
      simp only [quads, sum_sigma]
      simp only [sum_const, nsmul_eq_mul, mul_comm]

/-- Drop the cleanliness condition while retaining both primality tests. -/
theorem term_le (N : ℕ) :
    term N 4 1 ≤ ∑ r ∈ first N, ∑ q ∈ second N r, ∑ s ∈ third N r q,
      Band.value N r * ((shifted N r q s).card : ℝ) := by
  rw [term_eq]
  refine sum_le_sum fun r _ => sum_le_sum fun q _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ?_
  unfold Band.value
  linarith only [(V20.debit_bounds (level N r)).2]

end Article169.G15
