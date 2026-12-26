import Article169.Band
import Article169.F04
import Article169.F07
import Article169.F18

/-! Switch the unmarked rank-three term to rows indexed by the two smallest primes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.G14
open Finset Thin Tables

variable {N p r q s : ℕ}

/-- The least factor is at least the cutoff and its cube is strictly below N. -/
def outer (N : ℕ) :=
  (primes N).filter fun r => highStart N ≤ r ∧ r^3 < N

/-- The strict square condition leaves room for a larger final prime. -/
def middle (N r : ℕ) :=
  (primes N).filter fun q => r < q ∧ r*q*q < N

def triples (N : ℕ) :=
  (outer N).sigma fun r => (middle N r).sigma (F18.cleanRow N r)

/-- Squarefreeness orders the three prime divisors strictly, even at the cutoff. -/
theorem ordered (hp : p ∈ piece N 3 0) :
    ∃ r q s : ℕ, (N-p).primeFactorsList = [r,q,s] ∧ r ∈ outer N ∧
      q ∈ middle N r ∧ s ∈ F18.cleanRow N r q ∧ N-r*q*s = p := by
  obtain ⟨ha, hi, hj⟩ := mem_filter.mp hp
  obtain ⟨hc, hrough, _⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hpr, hpN, _, _, hsq⟩ := Exceptions.conditions hc hrough
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  unfold rank at hi
  obtain ⟨r,q,s,hf⟩ : ∃ r q s, (N-p).primeFactorsList = [r,q,s] := by
    match he : (N-p).primeFactorsList with
    | [r,q,s] => exact ⟨r,q,s,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [he] at hi
  rw [hf] at hsort ht
  have hrq := (List.pairwise_cons.mp hsort).1 q (by simp)
  have hqs := (List.pairwise_cons.mp hsort.tail).1 s (by simp)
  have he : r*q*s = N-p := by simpa [mul_assoc] using ht
  have hlt := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
  have hu := he.trans_lt hlt
  have hmid := (Nat.mul_le_mul_left (r*q) hqs.le).trans_lt hu
  have hcube : r^3 < N := by
    rw [pow_succ, sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left r hrq.le) hrq.le).trans_lt hmid
  have hfac (t : ℕ) (ht : t ∈ [r,q,s]) : t ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
  have hm (t : ℕ) (ht : t ∈ [r,q,s]) : t ∈ primes N :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors (hfac t ht)).trans_lt hlt),
      Nat.prime_of_mem_primeFactors (hfac t ht)⟩
  have hr := hfac r (by simp)
  have hmin : highStart N ≤ r := by
    rw [F04.smallCount_eq, card_eq_zero] at hj
    apply le_of_not_gt
    intro h
    have hl := (F18.low_iff (hpr.one_lt.trans hpN) (Nat.prime_of_mem_primeFactors hr)).mpr h
    exact (Finset.eq_empty_iff_forall_notMem.mp hj r) (mem_filter.mpr ⟨hr, hl⟩)
  have e : N-r*q*s = p := by rw [he, Nat.sub_sub_self hpN.le]
  refine ⟨r,q,s,hf,mem_filter.mpr ⟨hm r (by simp), hmin, hcube⟩,
    mem_filter.mpr ⟨hm q (by simp), hrq, hmid⟩, ?_, e⟩
  simp only [F18.cleanRow, F18.shifted, mem_filter, e]
  exact ⟨⟨hm s (by simp), hqs, hu, hpr⟩, hc⟩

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

/-- Recover the shifted prime and its unique ordered complement. -/
theorem recover (h : (⟨r,⟨q,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ triples N) :
    N-r*q*s ∈ piece N 3 0 ∧ (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
  obtain ⟨hr, ht⟩ := mem_sigma.mp h
  obtain ⟨hq, hs⟩ := mem_sigma.mp ht
  obtain ⟨hr', hmin, _⟩ := mem_filter.mp hr
  obtain ⟨hq', hrq, _⟩ := mem_filter.mp hq
  obtain ⟨hs', hc⟩ := mem_filter.mp hs
  obtain ⟨hs'', hqs, hlt, _⟩ := mem_filter.mp hs'
  have hpr := (mem_filter.mp hr').2
  have hpq := (mem_filter.mp hq').2
  have hps := (mem_filter.mp hs'').2
  have hN := hpr.one_lt.trans (mem_range.mp (mem_filter.mp hr').1)
  have hf : (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
    rw [Nat.sub_sub_self hlt.le, factors hpr hpq hps hrq hqs]
  have hi : (N-(N-r*q*s)).primeFactorsList.length = 3 := by rw [hf]; rfl
  have high (t : ℕ) (ht : t ∈ (N-(N-r*q*s)).primeFactors) :
      0.2945 ≤ Real.log t / Real.log N := by
    apply F04.level16_iff.mp
    apply le_of_not_gt
    intro hl
    have hlow := (F18.low_iff hN (Nat.prime_of_mem_primeFactors ht)).mp hl
    simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    apply hlow.not_ge
    rcases ht with rfl | rfl | rfl
    · exact hmin
    · exact hmin.trans hrq.le
    · exact hmin.trans (hrq.trans hqs).le
  have hj : smallCount N (N-r*q*s) = 0 := by rw [smallCount, V20.low_nil high]; rfl
  have hrough : rough N (N-(N-r*q*s)) := by
    refine ⟨?_, fun t ht => le_trans (by norm_num) (high t ht)⟩
    rw [Nat.sub_sub_self hlt.le]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hpr.one_lt hpq.one_le) hps.one_le
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc, hrough, not_two hi⟩,
    by omega⟩, hi, hj⟩, hf⟩

theorem shift_bij (N : ℕ) :
    Set.BijOn (F18.shift N) (↑(triples N)) (↑(piece N 3 0)) := by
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
    obtain ⟨r,q,s,_,hr,hq,hs,he⟩ := ordered hp
    exact ⟨⟨r,q,s⟩, mem_sigma.mpr ⟨hr, mem_sigma.mpr ⟨hq, hs⟩⟩, he⟩

/-- Every clean ordered triple contributes exactly eighteen. -/
theorem term_eq (N : ℕ) :
    term N 3 0 = ∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * ((F18.cleanRow N r q).card : ℝ) := by
  have hb := shift_bij N
  have hc : (triples N).card = (piece N 3 0).card := by
    refine card_bij (fun x _ => F18.shift N x) (fun _ h => hb.mapsTo h)
      (fun _ hx _ hy he => hb.injOn hx hy he) ?_
    intro p hp
    obtain ⟨x,hx,he⟩ := hb.surjOn hp
    exact ⟨x,hx,he⟩
  rw [F07.term_3_0, ← hc]
  simp only [triples, card_sigma, Nat.cast_sum, mul_sum]

/-- Dropping the clean restriction leaves two simultaneous primality tests. -/
theorem term_le (N : ℕ) :
    term N 3 0 ≤ ∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * ((F18.shifted N r q).card : ℝ) := by
  rw [term_eq]
  exact sum_le_sum fun r _ => sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by norm_num)

/-- Sieve the shifted form along primes strictly larger than the middle factor. -/
def sifted (N r q : ℕ) (S : Finset ℕ) :=
  (primes N).filter fun s => q < s ∧ r*q*s < N ∧
    ∀ ℓ ∈ S, ¬ r*q*s ≡ N [MOD ℓ]

/-- A shifted prime lost to the sieve must equal the remainder modulo the row product. -/
theorem row_le {S : Finset ℕ} (hS : S ⊆ primes (r*q)) :
    (F18.shifted N r q).card ≤ (sifted N r q S).card +
      if N % (r*q) ∈ S then 1 else 0 := by
  let E : Finset ℕ := if N % (r*q) ∈ S then {N / (r*q)} else ∅
  have sub : F18.shifted N r q ⊆ sifted N r q S ∪ E := by
    intro s hs
    obtain ⟨hprime, hqs, hlt, hp⟩ := mem_filter.mp hs
    by_cases h : N-r*q*s ∈ S
    · have hsmall := mem_range.mp (mem_filter.mp (hS h)).1
      have hm : N % (r*q) = N-r*q*s := by
        calc
          _ = (N-r*q*s + r*q*s) % (r*q) := by rw [Nat.sub_add_cancel hlt.le]
          _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
      have he : s = N / (r*q) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hsmall)
        have hd := Nat.mod_add_div N (r*q)
        omega
      apply mem_union_right
      unfold E
      rw [hm, ite_eq_left h, mem_singleton]
      exact he
    · apply mem_union_left
      refine mem_filter.mpr ⟨hprime, hqs, hlt, ?_⟩
      intro ℓ hℓ he
      have eq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp (hS hℓ)).2 hp).mp he.dvd'
      exact h (eq ▸ hℓ)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  by_cases h : N % (r*q) ∈ S <;> simp [E, h]

/-- Row-dependent sieving sets are allowed, with at most one endpoint per row. -/
theorem term_le_sifted (N : ℕ) (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ r ∈ outer N, ∀ q ∈ middle N r, S r q ⊆ primes (r*q)) :
    term N 3 0 ≤ ∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * (((sifted N r q (S r q)).card : ℝ) + if N % (r*q) ∈ S r q then 1 else 0) := by
  refine (term_le N).trans (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    (Nat.cast_le (α := ℝ)).mpr (row_le (N := N) (hS r hr q hq))

end Article169.G14
