import Article169.Five

/-! Ordered prime prefixes and a cofactor sieve for the reduced ranks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open scoped Classical

namespace Article169.Z17
open Finset Tables Angle Pricing Sift

def row (N n : ℕ) := (live N).filter fun q => (N-q).primeFactorsList.length = n

/-- The first k factors in increasing order, retained as a set on squarefree rows. -/
def least (k m : ℕ) := (m.primeFactorsList.take k).toFinset

def rest (k m : ℕ) := (m.primeFactorsList.drop k).prod

def ordered (N n k : ℕ) (t : Finset ℕ) :=
  (row N n).filter fun q => least k (N-q) = t

variable {N n k q : ℕ} {t : Finset ℕ}

private theorem facts (h : q ∈ live N) :
    q.Prime ∧ q < N ∧ Squarefree (N-q) := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp h
  obtain ⟨hp, hl, _, _, hs⟩ := Exceptions.conditions hc hr
  exact ⟨hp, hl, hs⟩

private theorem strict (h : q ∈ live N) :
    (N-q).primeFactorsList.Pairwise (· < ·) :=
  ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    (facts h).2.2.nodup_primeFactorsList).pairwise

theorem least_subset (k m : ℕ) : least k m ⊆ m.primeFactors := by
  intro p hp
  exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp hp))

theorem least_mem (h : q ∈ row N n) (hk : k ≤ n) :
    least k (N-q) ∈ (primes N).powersetCard k := by
  obtain ⟨hl, he⟩ := mem_filter.mp h
  obtain ⟨hp, hq, hs⟩ := facts hl
  refine mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro p hmem
    have ha := least_subset k (N-q) hmem
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors ha).trans_lt
      (Nat.sub_lt (hp.pos.trans hq) hp.pos)), Nat.prime_of_mem_primeFactors ha⟩
  · rw [least, List.toFinset_card_of_nodup hs.nodup_primeFactorsList.take,
      List.length_take, he, min_eq_left hk]

theorem recover (h : q ∈ live N) (k : ℕ) :
    modulus (least k (N-q)) * rest k (N-q) = N-q := by
  obtain ⟨_, hq, hs⟩ := facts h
  rw [modulus, least, List.prod_toFinset _ hs.nodup_primeFactorsList.take]
  change (((N-q).primeFactorsList.take k).map id).prod * rest k (N-q) = N-q
  rw [List.map_id, rest, ← List.prod_append, List.take_append_drop,
    Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hq)]

private theorem larger (h : q ∈ live N) {a r : ℕ} (ha : a ∈ least k (N-q))
    (hr : r ∈ (N-q).primeFactorsList.drop k) : a < r := by
  have hs := strict h
  rw [← List.take_append_drop k (N-q).primeFactorsList] at hs
  exact (List.pairwise_append.mp hs).2.2 a (List.mem_toFinset.mp ha) r hr

/-- Keep exactly the block obtained by omitting the largest prime. -/
theorem ordered_block (N k : ℕ) (t : Finset ℕ) :
    ordered N (k+1) k t =
      (U20.block N k t).filter fun q => least k (N-q) = t := by
  ext q
  simp only [ordered, row, U20.block, mem_filter]
  exact ⟨fun ⟨h, e⟩ => ⟨⟨h, e ▸ least_subset k (N-q)⟩, e⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- Each row has one prefix, with no multiplicity depending on the rank. -/
theorem reduced_ordered (N : ℕ) (hk : k ≤ n) :
    reduced N (charge N) n = ∑ t ∈ (primes N).powersetCard k,
      ∑ q ∈ ordered N n k t, U20.residual N (N-q) := by
  change (∑ q ∈ row N n, U20.residual N (N-q)) = _
  simp only [ordered, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_ite_eq, ite_eq_left (least_mem hq hk)]

theorem reduced_blocks (N k : ℕ) :
    reduced N (charge N) (k+1) = ∑ t ∈ (primes N).powersetCard k,
      ∑ q ∈ (U20.block N k t).filter (fun q => least k (N-q) = t),
        U20.residual N (N-q) := by
  simpa only [ordered_block] using reduced_ordered N (Nat.le_succ k)

/-- On a full block, comparing with the quotient recovers the prefix without sorting. -/
theorem ordered_quotient (N : ℕ) (ht : t.card = k) :
    ordered N (k+1) k t = (U20.block N k t).filter
      (fun q => ∀ a ∈ t, a < (N-q) / modulus t) := by
  rw [ordered_block]
  refine filter_congr fun p hp => ?_
  obtain ⟨hr, hs⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp hr).1
  have hf := (facts hl).2.2
  have hc : (N-p).primeFactors.card = k+1 :=
    (List.toFinset_card_of_nodup hf.nodup_primeFactorsList).trans (mem_filter.mp hr).2
  have hone : ((N-p).primeFactors \ t).card = 1 := by
    rw [card_sdiff_of_subset hs, hc, ht]
    omega
  obtain ⟨r, er⟩ := card_eq_one.mp hone
  have he : (N-p) / modulus t = r := by
    rw [modulus, ← Nat.prod_primeFactors_sdiff_of_squarefree hf hs, er, prod_singleton]
  rw [he]
  have hd (a : ℕ) (ha : a ∈ (N-p).primeFactors) (hn : a ∉ least k (N-p)) :
      a ∈ (N-p).primeFactorsList.drop k := by
    have hm := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp ha
    rw [← List.take_append_drop k (N-p).primeFactorsList, List.mem_append] at hm
    exact hm.resolve_left (fun hx => hn (List.mem_toFinset.mpr hx))
  constructor
  · intro e a ha
    have hm : r ∈ (N-p).primeFactors \ t := er.symm ▸ mem_singleton_self _
    obtain ⟨hpr, hout⟩ := mem_sdiff.mp hm
    rw [← e] at ha hout
    exact larger hl ha (hd r hpr hout)
  · intro ho
    have hcard := (mem_powersetCard.mp (least_mem (n := k+1) hr (Nat.le_succ k))).2
    by_contra ne
    obtain ⟨a, ha, hat⟩ := not_subset.mp (show ¬least k (N-p) ⊆ t from
      fun h => ne (eq_of_subset_of_card_le h (ht.trans hcard.symm).le))
    obtain ⟨b, hb, hbt⟩ := not_subset.mp (show ¬t ⊆ least k (N-p) from
      fun h => ne (eq_of_subset_of_card_le h (hcard.trans ht.symm).le).symm)
    have hm := mem_sdiff.mpr ⟨least_subset k (N-p) ha, hat⟩
    rw [er, mem_singleton] at hm
    have hab := larger hl ha (hd b (hs hb) hbt)
    exact (ho b hb).not_ge (hm ▸ hab.le)

theorem reduced_quotient (N k : ℕ) :
    reduced N (charge N) (k+1) = ∑ t ∈ (primes N).powersetCard k,
      ∑ q ∈ (U20.block N k t).filter (fun q => ∀ a ∈ t, a < (N-q) / modulus t),
        U20.residual N (N-q) := by
  rw [reduced_ordered N (Nat.le_succ k)]
  refine sum_congr rfl fun t ht => ?_
  rw [ordered_quotient N (mem_powersetCard.mp ht).2]

/-- The third coordinate keeps the whole cofactor after the least two factors. -/
def triple (N q : ℕ) : ℕ × ℕ × ℕ :=
  ((N-q).primeFactorsList.getD 0 0, (N-q).primeFactorsList.getD 1 0, rest 2 (N-q))

private theorem split_two (h : q ∈ row N n) (hn : 2 ≤ n) :
    ∃ a b l, (N-q).primeFactorsList = a :: b :: l ∧ l.length + 2 = n ∧
      triple N q = (a,b,l.prod) ∧ a*b*l.prod = N-q := by
  obtain ⟨hl, he⟩ := mem_filter.mp h
  have hp := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt (facts hl).2.1)
  match heq : (N-q).primeFactorsList with
  | [] | [_] => simp [heq] at he; omega
  | a :: b :: l =>
    rw [heq, List.length_cons, List.length_cons] at he
    rw [heq, List.prod_cons, List.prod_cons, ← mul_assoc] at hp
    exact ⟨a, b, l, rfl, he, by rw [triple, rest, heq]; rfl, hp⟩

theorem triple_inj (N : ℕ) (hn : 2 ≤ n) :
    Set.InjOn (triple N) (↑(row N n) : Set ℕ) := by
  have back (p : ℕ) (hp : p ∈ row N n) :
      (triple N p).1 * (triple N p).2.1 * (triple N p).2.2 = N-p := by
    obtain ⟨a, b, l, _, _, e, g⟩ := split_two hp hn
    rw [e]
    exact g
  intro p hp q hq e
  have eq := back p hp
  rw [e, back q hq] at eq
  have h₁ := (facts (mem_filter.mp hp).1).2.1
  have h₂ := (facts (mem_filter.mp hq).1).2.1
  omega

theorem rank_three (h : q ∈ row N 3) :
    ∃ a b c : ℕ, triple N q = (a,b,c) ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      a < b ∧ b < c ∧ a*b*c = N-q := by
  obtain ⟨a,b,l,e,hl,ht,he⟩ := split_two h (by decide)
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  have hs := strict (mem_filter.mp h).1
  have hp : ∀ x ∈ (N-q).primeFactorsList, x.Prime :=
    fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  rw [e] at hs hp
  simp only [List.prod_singleton] at ht he
  exact ⟨a,b,c,ht,hp a (by simp),hp b (by simp),hp c (by simp),
    (List.pairwise_cons.mp hs).1 b (by simp),
    (List.pairwise_cons.mp hs.tail).1 c (by simp),he⟩

theorem rank_four (h : q ∈ row N 4) :
    ∃ a b c d : ℕ, triple N q = (a,b,c*d) ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
      d.Prime ∧ a < b ∧ b < c ∧ c < d ∧ a*b*(c*d) = N-q := by
  obtain ⟨a,b,l,e,hl,ht,he⟩ := split_two h (by decide)
  obtain ⟨c,d,rfl⟩ : ∃ c d, l = [c,d] := by
    match l with
    | [c,d] => exact ⟨c,d,rfl⟩
    | [] | [_] | _::_::_::_ => simp at hl
  have hs := strict (mem_filter.mp h).1
  have hp : ∀ x ∈ (N-q).primeFactorsList, x.Prime :=
    fun _ hx => Nat.prime_of_mem_primeFactorsList hx
  rw [e] at hs hp
  simp only [List.prod_cons, List.prod_nil, mul_one] at ht he
  exact ⟨a,b,c,d,ht,hp a (by simp),hp b (by simp),hp c (by simp),hp d (by simp),
    (List.pairwise_cons.mp hs).1 b (by simp), (List.pairwise_cons.mp hs.tail).1 c (by simp),
    (List.pairwise_cons.mp hs.tail.tail).1 d (by simp),he⟩

/-- A tail of length j is at least (a+1)^j for every prefix prime a. -/
private theorem pow_le (a : ℕ) {l : List ℕ} (h : ∀ p ∈ l, a < p) :
    (a+1)^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- Primality is required on a one-factor tail. Longer tails use only size and sieving. -/
def base (N j : ℕ) (t : Finset ℕ) :=
  (Icc 2 ((N-2) / modulus t)).filter fun r =>
    (N - modulus t * r).Prime ∧ (j = 1 → r.Prime) ∧ ∀ a ∈ t, (a+1)^j ≤ r

/-- Remove every smaller prime and every prime below the global roughness threshold. -/
def forbidden (N : ℕ) (t : Finset ℕ) :=
  (primes N).filter fun p =>
    (∃ a ∈ t, p ≤ a) ∨ Real.log p / Real.log N < 100 / 1149

def cofactors (N j : ℕ) (t : Finset ℕ) :=
  (base N j t).filter fun r => ∀ p ∈ forbidden N t, ¬p ∣ r

theorem ordered_recover (h : q ∈ ordered N n k t) :
    modulus t * rest k (N-q) = N-q := by
  obtain ⟨hr, rfl⟩ := mem_filter.mp h
  exact recover (mem_filter.mp hr).1 k

theorem rest_inj (N n k : ℕ) (t : Finset ℕ) :
    Set.InjOn (fun q => rest k (N-q)) (↑(ordered N n k t) : Set ℕ) := by
  intro p hp q hq he
  change rest k (N-p) = rest k (N-q) at he
  have e := ordered_recover hp
  rw [he, ordered_recover hq] at e
  have hl := (facts (mem_filter.mp (mem_filter.mp hp).1).1).2.1
  have hr := (facts (mem_filter.mp (mem_filter.mp hq).1).1).2.1
  omega

theorem rest_mem (h : q ∈ ordered N n k t) (hk : k < n) :
    rest k (N-q) ∈ cofactors N (n-k) t := by
  have eq := ordered_recover h
  obtain ⟨hr, ht⟩ := mem_filter.mp h
  obtain ⟨hl, he⟩ := mem_filter.mp hr
  obtain ⟨hp, hq, _⟩ := facts hl
  let l := (N-q).primeFactorsList.drop k
  have len : l.length = n-k := by simp only [l, List.length_drop, he]
  have pr : ∀ p ∈ l, p.Prime :=
    fun _ hmem => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop hmem)
  have perm : l.Perm (rest k (N-q)).primeFactorsList := Nat.primeFactorsList_unique rfl pr
  have hgt : 1 < rest k (N-q) := by
    apply (Nat.primeFactorsList_ne_nil _).mp
    intro hz
    have hh := perm.length_eq
    rw [hz, List.length_nil, len] at hh
    omega
  have hm : 0 < modulus t := Nat.pos_of_ne_zero fun hz => by
    rw [hz, zero_mul] at eq
    omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hgt, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [Nat.le_div_iff_mul_le hm, mul_comm, eq]
    exact Nat.sub_le_sub_left hp.two_le N
  · rw [eq, Nat.sub_sub_self hq.le]
    exact hp
  · intro hj
    obtain ⟨p, ep⟩ := List.length_eq_one_iff.mp (len.trans hj)
    have hpr := pr p (by rw [ep]; simp)
    change Nat.Prime l.prod
    rwa [ep, List.prod_singleton]
  · intro a ha
    rw [← len]
    exact pow_le a (l := l) fun _ hm' => larger hl (ht.symm ▸ ha) hm'
  · intro p hmem hd
    obtain ⟨ha, hb⟩ := mem_filter.mp hmem
    have pm := Nat.mem_primeFactors.mpr ⟨(mem_filter.mp ha).2, hd, by omega⟩
    have he' : p ∈ l := perm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp pm)
    rcases hb with ⟨a,hat,hle⟩ | hlog
    · exact hle.not_gt (larger hl (ht.symm ▸ hat) he')
    · exact hlog.not_ge ((mem_filter.mp hl).2.1.2 p
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_of_mem_drop he')))

/-- The image is exact before the live restrictions are relaxed. -/
theorem ordered_image (N n k : ℕ) (t : Finset ℕ) :
    (∑ q ∈ ordered N n k t, U20.residual N (N-q)) =
      ∑ r ∈ (ordered N n k t).image (fun q => rest k (N-q)),
        U20.residual N (modulus t * r) := by
  rw [sum_image (rest_inj N n k t)]
  exact sum_congr rfl fun q hq => congrArg (U20.residual N) (ordered_recover hq).symm

def cofactorSum (N n k : ℕ) :=
  ∑ t ∈ (primes N).powersetCard k, ∑ r ∈ cofactors N (n-k) t,
    U20.residual N (modulus t * r)

theorem reduced_le_cofactors (N : ℕ) (hk : k < n) :
    reduced N (charge N) n ≤ cofactorSum N n k := by
  rw [reduced_ordered N hk.le]
  refine sum_le_sum fun t _ => ?_
  rw [ordered_image]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right _ _)
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact rest_mem hp hk

/-- In the one-factor case the cofactor is strictly larger than the entire prefix. -/
theorem last_subset (N : ℕ) (t : Finset ℕ) :
    cofactors N 1 t ⊆ (U20.candidates N t).filter (fun r => ∀ a ∈ t, a < r) := by
  intro r hr
  obtain ⟨hb, _⟩ := mem_filter.mp hr
  obtain ⟨hi, hp, hpr, ho⟩ := mem_filter.mp hb
  have hlt : ∀ a ∈ t, a < r := by
    intro a ha
    change a+1 ≤ r
    simpa only [pow_one] using ho a ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), hpr rfl⟩,
      fun h => (hlt r h).false, hp⟩, hlt⟩

theorem reduced_le_last (N k : ℕ) :
    reduced N (charge N) (k+1) ≤ ∑ t ∈ (primes N).powersetCard k,
      ∑ r ∈ (U20.candidates N t).filter (fun r => ∀ a ∈ t, a < r),
        U20.residual N (modulus t * r) := by
  refine (reduced_le_cofactors N (Nat.lt_succ_self k)).trans ?_
  unfold cofactorSum
  rw [show k.succ - k = 1 by omega]
  exact sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (last_subset N t)
    (fun _ _ _ => le_max_right _ _)

theorem rank_three_upper (N : ℕ) : reduced N (charge N) 3 ≤ cofactorSum N 3 2 :=
  reduced_le_cofactors N (by decide)

theorem rank_four_upper (N : ℕ) : reduced N (charge N) 4 ≤ cofactorSum N 4 2 :=
  reduced_le_cofactors N (by decide)

/-- With the exact tail test, different ranks cannot use the same tuple. -/
def triples (N n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (primes N).biUnion fun a => ((primes N).filter (a < ·)).biUnion fun b =>
    ((cofactors N (n-2) {a,b}).filter fun r =>
      r.primeFactorsList.length = n-2 ∧ r.primeFactorsList.Nodup).image fun r => (a,b,r)

theorem triple_mem (h : q ∈ row N n) (hn : 2 < n) : triple N q ∈ triples N n := by
  obtain ⟨a,b,l,e,hl,ht,_⟩ := split_two h hn.le
  have hlive := (mem_filter.mp h).1
  have hs := strict hlive
  rw [e] at hs
  have hab := (List.pairwise_cons.mp hs).1 b (by simp)
  have he : least 2 (N-q) = {a,b} := by simp [least, e]
  have hp := (mem_powersetCard.mp (least_mem h hn.le)).1
  rw [he] at hp
  have ho : q ∈ ordered N n 2 {a,b} := mem_filter.mpr ⟨h,he⟩
  have hc := rest_mem ho hn
  rw [rest, e] at hc
  have pr : ∀ p ∈ l, p.Prime := by
    intro p hmem
    apply Nat.prime_of_mem_primeFactorsList (n := N-q)
    rw [e]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
  have perm : l.Perm l.prod.primeFactorsList := Nat.primeFactorsList_unique rfl pr
  have nd := (facts hlive).2.2.nodup_primeFactorsList
  rw [e] at nd
  rw [ht]
  exact mem_biUnion.mpr ⟨a, hp (by simp), mem_biUnion.mpr
    ⟨b, mem_filter.mpr ⟨hp (by simp),hab⟩, mem_image.mpr ⟨l.prod, mem_filter.mpr
      ⟨hc, perm.length_eq.symm.trans (by omega), perm.nodup_iff.mp nd.tail.tail⟩,rfl⟩⟩⟩

theorem triples_disjoint (N : ℕ) {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j) :
    Disjoint (triples N i) (triples N j) := by
  have len {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ triples N m) :
      x.2.2.primeFactorsList.length = m-2 := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,h'⟩ := mem_biUnion.mp h
    obtain ⟨_,hr,rfl⟩ := mem_image.mp h'
    exact (mem_filter.mp hr).2.1
  exact disjoint_left.mpr fun _ ha hb => hne (by have := (len ha).symm.trans (len hb); omega)

theorem reduced_le_triples (N : ℕ) (hn : 2 < n) :
    reduced N (charge N) n ≤ ∑ x ∈ triples N n, U20.residual N (x.1 * x.2.1 * x.2.2) := by
  have sub : (row N n).image (triple N) ⊆ triples N n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact triple_mem hp hn
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _))
  rw [sum_image (triple_inj N hn.le)]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  obtain ⟨a,b,l,_,_,ht,he⟩ := split_two (q := p) (N := N) hp hn.le
  rw [ht]
  exact congrArg (U20.residual N) he.symm

/-- Signed residual before taking its positive part. -/
def net (N : ℕ) (t : Finset ℕ) (r : ℕ) :=
  W N (modulus t * r) - pay (charge N) (modulus t * r)

def vectorSum (N n k : ℕ) (v : Finset ℕ → ℕ → ℝ) :=
  ∑ t ∈ (primes N).powersetCard k, ∑ r ∈ cofactors N (n-k) t, v t r * net N t r

/-- The cube bound is sharp. A zero-one selector attains the positive part. -/
theorem vector_iff (N n k : ℕ) (B : ℝ) :
    cofactorSum N n k ≤ B ↔
    ∀ v : Finset ℕ → ℕ → ℝ, (∀ t r, v t r ∈ Set.Icc (0 : ℝ) 1) →
      vectorSum N n k v ≤ B := by
  constructor
  · intro hb v hv
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun r _ => ?_) hb
    change v t r * net N t r ≤ max (net N t r) 0
    rcases le_total (net N t r) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (hv t r).1 h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h (hv t r).2).trans (le_max_left _ _)
  · intro h
    let v := fun t r => if 0 ≤ net N t r then (1 : ℝ) else 0
    have hv : ∀ t r, v t r ∈ Set.Icc (0 : ℝ) 1 := by
      intro t r
      unfold v
      split <;> simp
    refine le_trans (le_of_eq ?_) (h v hv)
    refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
    change max (net N t r) 0 = v t r * net N t r
    unfold v
    by_cases ha : 0 ≤ net N t r
    · rw [max_eq_left ha, ite_eq_left ha, one_mul]
    · rw [max_eq_right (le_of_not_ge ha), ite_eq_right ha, zero_mul]

theorem vector_majorant (hk : k < n) {B : ℝ}
    (h : ∀ v : Finset ℕ → ℕ → ℝ, (∀ t r, v t r ∈ Set.Icc (0 : ℝ) 1) →
      vectorSum N n k v ≤ B) :
    reduced N (charge N) n ≤ B :=
  (reduced_le_cofactors N hk).trans ((vector_iff N n k B).mpr h)

/-- Disabling the last prime test leaves a rough cofactor in the same size window. -/
def window (N j : ℕ) (t : Finset ℕ) (test : Bool) :=
  if test then base N j t else
    (Icc 2 ((N-2) / modulus t)).filter fun r =>
      (N - modulus t * r).Prime ∧ ∀ a ∈ t, (a+1)^j ≤ r

private theorem base_subset (N j : ℕ) (t : Finset ℕ) (test : Bool) :
    base N j t ⊆ window N j t test := by
  cases test with
  | true => exact Subset.rfl
  | false =>
    intro r hr
    obtain ⟨hi, hp, _, h⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hi, hp, h⟩

open Bonferroni

/-- An even Bonferroni truncation on the remaining factor, with a depth per prefix. -/
def sieve (N n k : ℕ) (test : Bool) (d : Finset ℕ → ℕ) :=
  ∑ t ∈ (primes N).powersetCard k,
    alt (forbidden N t).toList (2*d t) (fun ds =>
      ∑ r ∈ window N (n-k) t test, atom r (U20.residual N (modulus t * r)) ds)

theorem cofactor_le_sieve (N n k : ℕ) (test : Bool) (d : Finset ℕ → ℕ) :
    cofactorSum N n k ≤ sieve N n k test d := by
  refine sum_le_sum fun t _ => ?_
  rw [distribute _ _ _ (fun r => atom r (U20.residual N (modulus t * r)))]
  let P := fun r : ℕ => ∀ p ∈ forbidden N t, ¬p ∣ r
  have sub : cofactors N (n-k) t ⊆ (window N (n-k) t test).filter P := by
    intro r hr
    obtain ⟨ha,hb⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨base_subset N (n-k) t test ha,hb⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := fun r => U20.residual N (modulus t * r))
    sub (fun _ _ _ => le_max_right _ _)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun r _ => ?_
  have h := Bonferroni.sign r (U20.residual N (modulus t * r)) (le_max_right _ _)
    (forbidden N t).toList (2*d t)
  simpa only [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg, avoid, mem_toList, P] using h

theorem sieve_exact (N n k : ℕ) (d : Finset ℕ → ℕ)
    (hd : ∀ t ∈ (primes N).powersetCard k, (forbidden N t).card ≤ 2*d t) :
    sieve N n k true d = cofactorSum N n k := by
  refine sum_congr rfl fun t ht => ?_
  rw [distribute _ _ _ (fun r => atom r (U20.residual N (modulus t * r))),
    cofactors, sum_filter]
  change (∑ r ∈ base N (n-k) t, _) = _
  refine sum_congr rfl fun r _ => ?_
  rw [full _ _ _ _ (by simpa only [length_toList] using hd t ht)]
  simp only [avoid, mem_toList]

theorem reduced_le_sieve (N : ℕ) (hk : k < n) (test : Bool) (d : Finset ℕ → ℕ) :
    reduced N (charge N) n ≤ sieve N n k test d :=
  (reduced_le_cofactors N hk).trans (cofactor_le_sieve N n k test d)

/-- A rank may choose its own prefix length, last-prime test and truncation depths. -/
def budget (N : ℕ) (width : ℕ → ℕ) (test : ℕ → Bool) (d : ℕ → Finset ℕ → ℕ) :=
  (∑ n ∈ Ico 3 8, sieve N n (width n) (test n) (d n)) + Five.fees N - V17.saving N

theorem total_le (N : ℕ) (width : ℕ → ℕ) (test : ℕ → Bool) (d : ℕ → Finset ℕ → ℕ)
    (hw : ∀ n ∈ Ico 3 8, width n < n) :
    Five.total N ≤ budget N width test d := by
  refine sub_le_sub ?_ le_rfl
  exact add_le_add_left (sum_le_sum fun n hn => reduced_le_sieve N (hw n hn) (test n) (d n)) _

theorem loss_le (hn : threshold ≤ N) (width : ℕ → ℕ) (test : ℕ → Bool)
    (d : ℕ → Finset ℕ → ℕ) (hw : ∀ n ∈ Ico 3 8, width n < n) :
    loss N (W N) ≤ budget N width test d + H N / 10^100 :=
  (Five.total_bound hn).trans (add_le_add_left (total_le N width test d hw) _)

/-- All five ranks share one disjoint sum over ordered triples. -/
theorem total_le_triples (N : ℕ) :
    Five.total N ≤ (∑ x ∈ (Ico 3 8).biUnion (triples N),
      U20.residual N (x.1 * x.2.1 * x.2.2)) + Five.fees N - V17.saving N := by
  have hd : (↑(Ico 3 8) : Set ℕ).PairwiseDisjoint (triples N) := by
    intro i hi j hj hne
    exact triples_disjoint N (le_trans (by decide : 2 ≤ 3) (mem_Ico.mp hi).1)
      (le_trans (by decide : 2 ≤ 3) (mem_Ico.mp hj).1) hne
  rw [sum_biUnion hd]
  refine sub_le_sub (add_le_add_left ?_ _) le_rfl
  exact sum_le_sum fun n hn => reduced_le_triples N (mem_Ico.mp hn).1

/-- Signed estimates can be supplied independently in each rank. -/
theorem total_le_vector (N : ℕ) (width : ℕ → ℕ) (B : ℕ → ℝ)
    (hw : ∀ n ∈ Ico 3 8, width n < n)
    (hv : ∀ n ∈ Ico 3 8, ∀ v : Finset ℕ → ℕ → ℝ, (∀ t r, v t r ∈ Set.Icc (0 : ℝ) 1) →
      vectorSum N n (width n) v ≤ B n) :
    Five.total N ≤ (∑ n ∈ Ico 3 8, B n) + Five.fees N - V17.saving N := by
  refine sub_le_sub (add_le_add_left ?_ _) le_rfl
  exact sum_le_sum fun n hn => vector_majorant (hw n hn) (hv n hn)

end Article169.Z17
