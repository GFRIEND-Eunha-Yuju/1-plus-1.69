import Route59.Base59

/-! A single first-band prime and the smaller remaining prime determine the row.
The ordered prime-cofactor count is exact on the clean set. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.BP03
open Finset Sift Anchor57 Base57
variable {N p : ℕ} {x : ℕ × ℕ}

/-- Keep divisibility as well as primality of the quotient. -/
def primeHits (N : ℕ) (x : ℕ × ℕ) : Finset ℕ :=
  ((V20.survivors N).filter fun p => modulus {x.1,x.2} ∣ N-p).filter fun p =>
    ((N-p) / (x.1*x.2)).Prime

/-- Mark the smaller side prime so that the exchanged pair cannot be charged again. -/
def orderedHits (N : ℕ) (x : ℕ × ℕ) : Finset ℕ :=
  (primeHits N x).filter fun p => x.2 < (N-p) / (x.1*x.2)

def primeActual (N : ℕ) (x : ℕ × ℕ) : ℝ := (primeHits N x).card
def orderedActual (N : ℕ) (x : ℕ × ℕ) : ℝ := (orderedHits N x).card

theorem orderedActual_le_primeActual (N : ℕ) (x : ℕ × ℕ) :
    orderedActual N x ≤ primeActual N x :=
  Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem primeActual_le_actual (N : ℕ) (x : ℕ × ℕ) :
    primeActual N x ≤ Anchor57.actual N x := by
  rw [primeActual, Anchor57.actual, ← Prime55.count_eq, S14.count]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem price_nonneg (hx : x ∈ BM11.region N shifted 0.45649) :
    0 ≤ BN11.price N x := by
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
  have hl := (BM19.band_size hr).1
  have hu := (V04.mem_band.mp hs).2.2.1
  rw [BN11.price, pay, sub_nonneg, max_le_iff, y]
  unfold ordinary at hl
  unfold shifted at hu
  constructor <;> linarith only [hl,hu]

private theorem active_clean (hp : p ∈ Base59.active N 3) : p ∈ clean N :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1

/-- The witness supplied by the one-anchor decomposition has prime cofactor. -/
private theorem pick (hn : threshold ≤ N) (hp : p ∈ Base59.active N 3) :
    ∃ x ∈ BM11.region N shifted 0.45649, p ∈ orderedHits N x ∧
      BM19.boosted N p = BN11.price N x := by
  obtain ⟨ho,ht⟩ := mem_filter.mp hp
  obtain ⟨r,s,q,h,_,_,hx,he⟩ := Single58.triple hn ho ht
  have eq : (N-p) / (r*s) = q := by
    rw [h.prod, Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  refine ⟨(r,s),hx,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_inter.mp (active_clean hp)).1,h.hit⟩,?_⟩,?_⟩,he⟩
  · exact eq.symm ▸ h.pq
  · exact eq.symm ▸ h.order

/-- The row can be read off the sorted factor list, independently of the witness. -/
private theorem shape (hx : x ∈ BM11.region N shifted 0.45649) (hp : p ∈ orderedHits N x) :
    (N-p).primeFactorsList = [x.1,x.2,(N-p) / (x.1*x.2)] ∧ start N p = {x.1} := by
  rcases x with ⟨r,s⟩
  let q := (N-p) / (r*s)
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hsN,_,hl,_⟩ := V04.mem_band.mp hs
  have pr : r.Prime := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  have ps : s.Prime := (mem_filter.mp hsN).2
  obtain ⟨hprime,ho⟩ := mem_filter.mp hp
  obtain ⟨hh,hq⟩ := mem_filter.mp hprime
  obtain ⟨hv,hd⟩ := mem_filter.mp hh
  change q.Prime at hq
  change s < q at ho
  change shifted ≤ V04.size N s at hl
  have hN : (1:ℝ) < N := by
    exact_mod_cast ps.one_lt.trans (mem_range.mp (mem_filter.mp hsN).1)
  have mono {a b : ℕ} (ha : a.Prime) (hab : a ≤ b) : V04.size N a ≤ V04.size N b :=
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha.pos)
      (by exact_mod_cast hab)) (Real.log_pos hN).le
  have hr0 : V04.size N r < shifted := (Q01.level_zero_iff N r).mp (mem_filter.mp hr).2
  have hrs : r < s := lt_of_not_ge fun h => hr0.not_ge (hl.trans (mono ps h))
  rw [modulus, prod_pair hne] at hd
  have he : N-p = r*s*q := (Nat.mul_div_cancel' hd).symm
  have hf : (N-p).primeFactorsList = [r,s,q] := by
    rw [he]
    have e := (Nat.perm_primeFactorsList_mul (mul_ne_zero pr.ne_zero ps.ne_zero) hq.ne_zero).trans
      ((Nat.perm_primeFactorsList_mul pr.ne_zero ps.ne_zero).append_right _)
    rw [Nat.primeFactorsList_prime pr, Nat.primeFactorsList_prime ps,
      Nat.primeFactorsList_prime hq] at e
    exact e.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
      (by simp [hrs.le,ho.le,(hrs.trans ho).le])
  refine ⟨hf,?_⟩
  obtain ⟨hpool,hrough⟩ := mem_filter.mp hv
  have ha : start N p = (N-p).primeFactors.filter fun t => Tables.level N t = 0 :=
    (J12a.band_hits (by decide) hpool hrough).symm
  ext t
  rw [ha, mem_filter, Nat.mem_primeFactors_iff_mem_primeFactorsList, hf, mem_singleton]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h,ht⟩
    have ht' : V04.size N t < shifted := (Q01.level_zero_iff N t).mp ht
    rcases h with h|h|h
    · exact h
    · subst t
      exact False.elim (ht'.not_ge hl)
    · subst t
      exact False.elim (ht'.not_ge (hl.trans (mono ps ho.le)))
  · rintro rfl
    exact ⟨Or.inl rfl,(mem_filter.mp hr).2⟩

private theorem recover (hn : threshold ≤ N) (hx : x ∈ BM11.region N shifted 0.45649)
    (hp : p ∈ orderedHits N x) (hc : p ∈ clean N) : p ∈ Base59.active N 3 := by
  obtain ⟨hf,ha⟩ := shape hx hp
  have ht : (N-p).primeFactorsList.length = 3 := by rw [hf]; rfl
  have hcost := BN11.cost_three hn hc ht
  unfold y ordinary at hcost
  have hk : (start N p).card = 1 := by rw [ha, card_singleton]
  have hb : 0 < BM19.boosted N p := by
    rw [BM19.boosted, hk, Nat.cast_one, one_mul]
    linarith only [hcost]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc,hb⟩,ht.ge⟩,hk⟩,ht⟩

/-- Exact one-anchor transfer. Removing the clean restriction only enlarges the sum. -/
theorem part_three_eq (hn : threshold ≤ N) :
    Single58.part N 3 = ∑ x ∈ BM11.region N shifted 0.45649,
      BN11.price N x * ((orderedHits N x ∩ clean N).card : ℝ) := by
  change (∑ p ∈ Base59.active N 3, BM19.boosted N p) = _
  calc
    _ = ∑ p ∈ Base59.active N 3, ∑ x ∈ BM11.region N shifted 0.45649,
        if p ∈ orderedHits N x then BN11.price N x else 0 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨x,hx,hpx,he⟩ := pick hn hp
      rw [sum_eq_single_of_mem x hx, ite_eq_left hpx, he]
      intro z hz hne
      refine ite_eq_right fun hpz => hne ?_
      have eq := (shape hz hpz).1.symm.trans (shape hx hpx).1
      simp only [List.cons.injEq] at eq
      exact Prod.ext eq.1 eq.2.1
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      have e : (Base59.active N 3).filter (fun p => p ∈ orderedHits N x) =
          orderedHits N x ∩ clean N := by
        ext p
        rw [mem_filter, mem_inter]
        exact ⟨fun h => ⟨h.2,active_clean h.1⟩, fun h => ⟨recover hn hx h.1 h.2,h.1⟩⟩
      rw [← sum_filter, e, sum_const, nsmul_eq_mul, mul_comm]

theorem part_three_le_orderedActual (hn : threshold ≤ N) :
    Single58.part N 3 ≤ ∑ x ∈ BM11.region N shifted 0.45649,
      BN11.price N x * orderedActual N x := by
  rw [part_three_eq hn]
  exact sum_le_sum fun _ hx => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) (price_nonneg hx)

theorem part_three_le_primeActual (hn : threshold ≤ N) :
    Single58.part N 3 ≤ ∑ x ∈ BM11.region N shifted 0.45649,
      BN11.price N x * primeActual N x :=
  (part_three_le_orderedActual hn).trans (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (orderedActual_le_primeActual N x) (price_nonneg hx))

/-- A bound in terms of actual progression counts on the narrower single-anchor region. -/
theorem part_three_le_actual (hn : threshold ≤ N) :
    Single58.part N 3 ≤ ∑ x ∈ BM11.region N shifted 0.45649,
      BN11.price N x * Anchor57.actual N x :=
  (part_three_le_primeActual hn).trans (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (primeActual_le_actual N x) (price_nonneg hx))

end Article169.BP03
