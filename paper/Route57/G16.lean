import Route57.Base57
import Article169.G14
import Article169.V18

/-! Recover the excess multiplicity in the Chen bound and switch exactly
the triples with a unique factor below the seventeenth edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.BG16
open Finset Tables BE16 Real
variable {N p r q s : ℕ}

/-- The first prime is in the ordinary sieve interval below exponent 0.315. -/
def outer (N : ℕ) := (primes N).filter fun r =>
  Sift.ordinary ≤ V04.size N r ∧ V04.size N r < 0.315

def middle (N r : ℕ) := (primes N).filter fun q =>
  0.315 ≤ V04.size N q ∧ r*q*q < N

def rows (N : ℕ) := (outer N).sigma fun r => (middle N r).sigma (F18.cleanRow N r)

private theorem edge (N r : ℕ) : level N r < 17 ↔ V04.size N r < 0.315 := by
  rw [← not_le, V18.le_level_iff (by decide) (by decide)]
  change ¬ (((63/200 : ℚ) : ℝ) ≤ V04.size N r) ↔ _
  norm_num

private theorem mono (hN : 1 < N) (hr : r.Prime) (h : r ≤ q) :
    V04.size N r ≤ V04.size N q :=
  div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hr.pos)
    (by exact_mod_cast h)) (log_pos (by exact_mod_cast hN : (1:ℝ) < N)).le

private theorem shape (hN : 1 < N) (hr : r.Prime) (hq : q.Prime)
    (hrq : r < q) (hqs : q < s) (hf : (N-p).primeFactorsList = [r,q,s]) :
    k N p = 1 ↔ V04.size N r < 0.315 ∧ 0.315 ≤ V04.size N q := by
  have hd : [r,q,s].Nodup := by simp [hrq.ne,hqs.ne,(hrq.trans hqs).ne]
  rw [k,marks,hf,List.dedup_eq_self.mpr hd,
    ((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq]
  simp only [List.map_cons,List.map_nil,List.filter_cons,decide_eq_true_eq,edge]
  have h₁ := mono hN hr hrq.le
  have h₂ := mono hN hq hqs.le
  split_ifs <;> simp <;> grind

theorem ordered (hp : p ∈ triple N) :
    ∃ r q s : ℕ, r ∈ outer N ∧ q ∈ middle N r ∧ s ∈ F18.cleanRow N r q ∧ N-r*q*s = p := by
  obtain ⟨ha,hk,hi⟩ := mem_filter.mp hp
  obtain ⟨hc,hr,_⟩ := mem_filter.mp ha
  obtain ⟨hpr,hpN,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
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
  have hf' (t : ℕ) (h : t ∈ [r,q,s]) : t ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
  have hm (t : ℕ) (h : t ∈ [r,q,s]) : t ∈ primes N :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors (hf' t h)).trans_lt hlt),
      Nat.prime_of_mem_primeFactors (hf' t h)⟩
  obtain ⟨hl,hh⟩ := (shape (hpr.one_lt.trans hpN) (mem_filter.mp (hm r (by simp))).2
    (mem_filter.mp (hm q (by simp))).2 hrq hqs hf).mp hk
  have e : N-r*q*s = p := by rw [he,Nat.sub_sub_self hpN.le]
  refine ⟨r,q,s,mem_filter.mpr ⟨hm r (by simp),hr.2 r (hf' r (by simp)),hl⟩,
    mem_filter.mpr ⟨hm q (by simp),hh,(Nat.mul_le_mul_left _ hqs.le).trans_lt hu⟩,?_,e⟩
  simp only [F18.cleanRow,F18.shifted,mem_filter,e]
  exact ⟨⟨hm s (by simp),hqs,hu,hpr⟩,hc⟩

theorem recover (h : (⟨r,⟨q,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ rows N) :
    N-r*q*s ∈ triple N ∧ (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
  obtain ⟨ha,hb⟩ := mem_sigma.mp h
  obtain ⟨hc,hd⟩ := mem_sigma.mp hb
  obtain ⟨hr',hl,hrl⟩ := mem_filter.mp ha
  obtain ⟨hq',hqh,_⟩ := mem_filter.mp hc
  obtain ⟨he,hclean⟩ := mem_filter.mp hd
  obtain ⟨hs',hqs,hlt,_⟩ := mem_filter.mp he
  have hr := (mem_filter.mp hr').2
  have hq := (mem_filter.mp hq').2
  have hs := (mem_filter.mp hs').2
  have hN := hr.one_lt.trans (mem_range.mp (mem_filter.mp hr').1)
  have hrq : r < q := lt_of_not_ge fun h => hrl.not_ge (hqh.trans (mono hN hq h))
  have hf : (N-(N-r*q*s)).primeFactorsList = [r,q,s] := by
    rw [Nat.sub_sub_self hlt.le]
    have hp := (Nat.perm_primeFactorsList_mul (mul_ne_zero hr.ne_zero hq.ne_zero) hs.ne_zero).trans
      ((Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).append_right _)
    rw [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq,
      Nat.primeFactorsList_prime hs] at hp
    exact hp.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
      (by simp [hrq.le,hqs.le,(hrq.trans hqs).le])
  have hi : (N-(N-r*q*s)).primeFactorsList.length = 3 := by rw [hf]; rfl
  have ht : ¬ Two (N-(N-r*q*s)) := by
    rintro (hp | ⟨a,b,ha,hb,_,hab⟩)
    · simp [Nat.primeFactorsList_prime hp] at hi
    · rw [hab,(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq] at hi
      simp [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb] at hi
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hclean,?_,ht⟩,
    (shape hN hr hq hrq hqs hf).mpr ⟨hrl,hqh⟩,hi⟩,hf⟩
  refine ⟨?_,fun t ht => ?_⟩
  · rw [Nat.sub_sub_self hlt.le]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hr.one_lt hq.one_le) hs.one_le
  apply hl.trans (mono hN hr ?_)
  simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList,hf,List.mem_cons,
    List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact le_rfl
  · exact hrq.le
  · exact (hrq.trans hqs).le

/-- With the clean restriction, switching counts each triple exactly once. -/
theorem triple_eq (N : ℕ) :
    (triple N).card = ∑ r ∈ outer N, ∑ q ∈ middle N r, (F18.cleanRow N r q).card := by
  have hc : (rows N).card = (triple N).card := by
    refine card_bij (fun x _ => F18.shift N x) ?_ ?_ ?_
    · rintro ⟨r,q,s⟩ h
      exact (recover h).1
    · rintro ⟨r,q,s⟩ h ⟨a,b,c⟩ h' e
      have hx := (recover h).2
      change N-r*q*s = N-a*b*c at e
      rw [e,(recover h').2] at hx
      simp only [List.cons.injEq,and_true] at hx
      obtain ⟨rfl,rfl,rfl⟩ := hx
      rfl
    · intro p hp
      obtain ⟨r,q,s,hr,hq,hs,he⟩ := ordered hp
      exact ⟨⟨r,q,s⟩,mem_sigma.mpr ⟨hr,mem_sigma.mpr ⟨hq,hs⟩⟩,he⟩
  simp only [← hc,rows,card_sigma]

/-- Sieve the last prime with a separate choice of primes in each row. -/
theorem triple_le_sifted (N : ℕ) (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ r ∈ outer N, ∀ q ∈ middle N r, S r q ⊆ primes (r*q)) :
    (triple N).card ≤ ∑ r ∈ outer N, ∑ q ∈ middle N r,
      ((G14.sifted N r q (S r q)).card + if N % (r*q) ∈ S r q then 1 else 0) := by
  rw [triple_eq]
  exact sum_le_sum fun r hr => sum_le_sum fun q hq =>
    (card_le_card (filter_subset _ _)).trans (G14.row_le (hS r hr q hq))

/-- Recover the whole loss at multiplicities three and above. -/
def excess (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, ((k N p - 2 : ℕ) : ℝ)

theorem exact_hits (N : ℕ) :
    (((V20.survivors N).filter fun p => k N p = 1).card : ℝ) =
      2 * (((V20.survivors N).filter fun p => 0 < k N p).card : ℝ) -
      (∑ p ∈ V20.survivors N, (k N p:ℝ)) + excess N := by
  rw [← sum_boole,← sum_boole,mul_sum,← sum_sub_distrib,excess,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : 2 ≤ k N p
  · rw [Nat.cast_sub h,ite_eq_right (by omega : k N p ≠ 1),
      ite_eq_left (by omega : 0 < k N p)]
    push_cast
    ring
  rcases (show k N p = 0 ∨ k N p = 1 by omega) with he|he <;> norm_num [he]

/-- The third binomial moment pays a positive correction even without exact multiplicities. -/
theorem third (hn : threshold ≤ N) :
    3/55 * (∑ p ∈ V20.survivors N, ((k N p).choose 3 : ℝ)) ≤ excess N := by
  have tab : ∀ i : Fin 12, 3 * i.val.choose 3 ≤ 55 * (i.val - 2) := by decide +kernel
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have h : k N p ≤ 11 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [marks,List.length_insertionSort,List.length_map]
    exact (List.dedup_sublist _).length_le.trans (Q05.rough_length (tower_facts.2.1.trans hn) hm hr)
  have hz : (3:ℝ) * ((k N p).choose 3 : ℝ) ≤ 55 * ((k N p - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 3 * (k N p).choose 3 ≤ 55 * (k N p - 2) from tab ⟨k N p,Nat.lt_succ_of_le h⟩)
  linarith only [hz]

/-- A strengthened Chen inequality with the complete multiplicity correction. -/
theorem chen_excess (hn : threshold ≤ N) :
    2 * (((V20.survivors N).filter fun p => 0 < k N p).card : ℝ) -
      (∑ p ∈ V20.survivors N, (k N p:ℝ)) + excess N -
      (triple N).card - H N/10^107 ≤ (D b170 N:ℝ) := by
  rw [← exact_hits]
  have hs : ((V20.survivors N).filter fun p => k N p = 1) ⊆
      (triple N ∪ Exceptions.removed N) ∪ (primes N).filter (fun p => Fits b170 (N-p)) := by
    intro p hp
    obtain ⟨ha,hk⟩ := mem_filter.mp hp
    have hb : p ∈ primes N := (mem_filter.mp (mem_filter.mp ha).1).1
    by_cases hc : p ∈ Exceptions.removed N
    · exact mem_union_left _ (mem_union_right _ hc)
    rcases one_hit hn ha (mem_sdiff.mpr ⟨hb,hc⟩) hk with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
    · exact mem_union_left _ (mem_union_left _ h)
  have ht : (((V20.survivors N).filter fun p => k N p = 1).card : ℝ) ≤
      ((triple N).card : ℝ) + (Exceptions.removed N).card + D b170 N := by
    unfold D
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [ht,Exceptions.removed_card hn]

/-- Only the two larger factors remain to be counted after switching. -/
theorem chen_third (hn : threshold ≤ N) :
    2 * (((V20.survivors N).filter fun p => 0 < k N p).card : ℝ) -
      (∑ p ∈ V20.survivors N, (k N p:ℝ)) +
      3/55 * (∑ p ∈ V20.survivors N, ((k N p).choose 3 : ℝ)) -
      (∑ r ∈ outer N, ∑ q ∈ middle N r, ((F18.cleanRow N r q).card:ℝ)) -
      H N/10^107 ≤ (D b170 N:ℝ) := by
  have h := chen_excess hn
  rw [triple_eq] at h
  simp only [Nat.cast_sum] at h
  linarith only [h,third hn]

end Article169.BG16
