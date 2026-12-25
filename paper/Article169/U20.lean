import Article169.Joint

/-! Finite incidence identities for both parts of Joint.Groups. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.U20
open Tables Angle Pricing Sift

private theorem facts {N q : ℕ} (h : q ∈ live N) :
    q ∈ pool N ∧ q.Prime ∧ q < N ∧ Squarefree (N-q) := by
  obtain ⟨hc,hr,_⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,hl,hd,_,hs⟩ := Exceptions.conditions hc hr
  exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1,hr.1,hd⟩,hp,hl,hs⟩

private theorem factors {N q : ℕ} (h : q ∈ live N) :
    (N-q).primeFactors ⊆ primes N := by
  intro r hr
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd
    (Nat.pos_of_ne_zero hz) hd).trans_lt (Nat.sub_lt (by omega) (facts h).2.1.pos)),hp⟩

def fiber (N m : ℕ) := (live N).filter fun q => m ∣ N-q

private theorem recover {N m q : ℕ} (h : q ∈ fiber N m) :
    m * ((N-q)/m) = N-q :=
  Nat.mul_div_cancel' (Finset.mem_filter.mp h).2

theorem complement_inj (N m : ℕ) :
    Set.InjOn (fun q => (N-q)/m) (↑(fiber N m) : Set ℕ) := by
  intro a ha b hb he
  have eq := (recover ha).symm.trans ((congrArg (m * ·) he).trans (recover hb))
  have ha' := (facts (Finset.mem_filter.mp ha).1).2.2.1
  have hb' := (facts (Finset.mem_filter.mp hb).1).2.2.1
  omega

/-- Includes the empty fiber at modulus zero. -/
theorem card_fiber (N m : ℕ) : (fiber N m).card ≤ (N-2)/m := by
  have h : (fiber N m).card ≤ (Finset.Icc 1 ((N-2)/m)).card := by
    refine Finset.card_le_card_of_injOn (fun q => (N-q)/m) ?_ (complement_inj N m)
    intro q hq
    obtain ⟨_,hp,hl,_⟩ := facts (Finset.mem_filter.mp hq).1
    have e := recover hq
    refine Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right (Nat.sub_le_sub_left hp.two_le N)⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz), mul_zero] at e
    omega
  simpa using h

theorem card_product (N : ℕ) (t : Finset ℕ) :
    ((live N).filter fun q => N-q = modulus t).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
  have la := (facts ha).2.2.1
  have lb := (facts hb).2.2.1
  omega

def liveWeight (N q : ℕ) : ℝ := if q ∈ live N then 1 else 0

theorem ap_card (N m : ℕ) : ap N (liveWeight N) m = ((fiber N m).card : ℝ) := by
  have sub : live N ⊆ pool N := fun _ h => (facts h).1
  unfold ap
  rw [← Finset.sum_subset sub (by
    intro q _ hq
    simp [liveWeight,hq])]
  change _ = (((live N).filter fun q => m ∣ N-q).card : ℝ)
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro q hq
  simp only [liveWeight,ite_eq_left hq,Q10.dvd_sub_iff_modEq (facts hq).2.2.1.le]

def band (N i : ℕ) := (primes N).filter fun r : ℕ =>
  (cuts.getD i 0:ℝ)/1838400000 ≤ Real.log r / Real.log N ∧
  Real.log r / Real.log N < (cuts.getD (i+1) 0:ℝ)/1838400000

/-- Exact transposition with the original half-open endpoints. -/
theorem charge_ap (N i : ℕ) :
    (∑ q ∈ live N, charge N i (N-q)) =
      (∑ r ∈ band N i, ap N (liveWeight N) r) * (penalties.getD i 0:ℝ) / 10^7 := by
  simp only [ap_card,fiber,← Finset.sum_boole]
  rw [Finset.sum_comm,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [Finset.sum_boole]
  have eq : ((band N i).filter fun r => r ∣ N-q) =
      ((N-q).primeFactors.filter fun r : ℕ =>
        (cuts.getD i 0:ℝ)/1838400000 ≤ Real.log r / Real.log N ∧
        Real.log r / Real.log N < (cuts.getD (i+1) 0:ℝ)/1838400000) := by
    ext r
    simp only [band,Finset.mem_filter]
    exact ⟨fun ⟨⟨hp,hb⟩,hd⟩ => ⟨Nat.mem_primeFactors.mpr
      ⟨(Finset.mem_filter.mp hp).2,hd,(facts hq).2.2.2.ne_zero⟩,hb⟩,
      fun ⟨hr,hb⟩ => ⟨⟨factors hq hr,hb⟩,(Nat.mem_primeFactors.mp hr).2.1⟩⟩
  rw [eq]
  rfl

def residual (N n : ℕ) := max (W N n - pay (charge N) n) 0

def block (N k : ℕ) (t : Finset ℕ) :=
  ((live N).filter fun q => (N-q).primeFactorsList.length = k+1).filter
    fun q => t ⊆ (N-q).primeFactors

private theorem rank_card {N q : ℕ} (h : q ∈ live N) :
    (N-q).primeFactors.card = (N-q).primeFactorsList.length :=
  List.toFinset_card_of_nodup (facts h).2.2.2.nodup_primeFactorsList

/-- Each squarefree rank k+1 term occurs in exactly k+1 blocks. -/
theorem reduced_blocks (N k : ℕ) :
    ((k+1:ℕ):ℝ) * reduced N (charge N) (k+1) =
    ∑ t ∈ (primes N).powersetCard k, ∑ q ∈ block N k t, residual N (N-q) := by
  unfold block
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold reduced
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q hq
  by_cases hr : (N-q).primeFactorsList.length = k+1
  · simp only [hr,ite_true]
    rw [← Finset.sum_filter]
    have eq : (((primes N).powersetCard k).filter fun t => t ⊆ (N-q).primeFactors) =
        (N-q).primeFactors.powersetCard k := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (factors hq),h.2⟩,h.1⟩⟩
    rw [eq,Finset.sum_const,Finset.card_powersetCard,rank_card hq,hr,
      Nat.choose_succ_self_right,nsmul_eq_mul]
    rfl
  · simp [hr]

def candidates (N : ℕ) (t : Finset ℕ) :=
  (primes ((N-2) / modulus t + 1)).filter fun r =>
    r ∉ t ∧ (N - modulus t * r).Prime

private theorem block_mem {N k q : ℕ} {t : Finset ℕ} (ht : t.card = k)
    (h : q ∈ block N k t) :
    q ∈ fiber N (modulus t) ∧ (N-q)/modulus t ∈ candidates N t := by
  obtain ⟨hr,hs⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hr
  obtain ⟨_,hp,hlt,hf⟩ := facts hl
  have hd : modulus t ∣ N-q := (Q10.forall_dvd_iff_prod_dvd t _
    (fun _ ha => Nat.prime_of_mem_primeFactors (hs ha))).mp
      (fun _ ha => (Nat.mem_primeFactors.mp (hs ha)).2.1)
  have hm : q ∈ fiber N (modulus t) := Finset.mem_filter.mpr ⟨hl,hd⟩
  have hc : ((N-q).primeFactors \ t).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs,rank_card hl,he,ht]
    omega
  obtain ⟨r,er⟩ := Finset.card_eq_one.mp hc
  have hmem := Finset.mem_sdiff.mp (er.symm ▸ Finset.mem_singleton_self r :
    r ∈ (N-q).primeFactors \ t)
  have eq : (N-q)/modulus t = r := by
    unfold modulus
    rw [← Nat.prod_primeFactors_sdiff_of_squarefree hf hs,er,Finset.prod_singleton]
  refine ⟨hm,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_left hp.two_le N))),?_⟩,?_,?_⟩⟩
  · rw [eq]
    exact Nat.prime_of_mem_primeFactors hmem.1
  · rw [eq]
    exact hmem.2
  · rw [recover hm,Nat.sub_sub_self hlt.le]
    exact hp

theorem card_block (N k : ℕ) (t : Finset ℕ) (ht : t.card = k) :
    (block N k t).card ≤ (candidates N t).card :=
  Finset.card_le_card_of_injOn (fun q => (N-q)/modulus t)
    (fun _ h => (block_mem ht h).2)
    ((complement_inj N (modulus t)).mono (fun _ h => (block_mem ht h).1))

/-- Dropping the remaining live restrictions gives a prime-pair upper sum. -/
theorem reduced_le_pairs (N k : ℕ) :
    ((k+1:ℕ):ℝ) * reduced N (charge N) (k+1) ≤
    ∑ t ∈ (primes N).powersetCard k, ∑ r ∈ candidates N t, residual N (modulus t * r) := by
  rw [reduced_blocks]
  refine Finset.sum_le_sum ?_
  intro t ht
  have h := (Finset.mem_powersetCard.mp ht).2
  let f := fun q => (N-q)/modulus t
  have hi : Set.InjOn f (↑(block N k t) : Set ℕ) :=
    (complement_inj N (modulus t)).mono (fun _ ha => (block_mem h ha).1)
  have sub : (block N k t).image f ⊆ candidates N t := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    exact (block_mem h hq).2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => le_max_right _ _))
  rw [Finset.sum_image hi]
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro q hq
  rw [show modulus t * f q = N-q from recover (block_mem h hq).1]

/-- Keep the small-prime sieve but discard the other live restrictions. -/
theorem charge_le_sifted_ap (N i : ℕ) :
    (∑ q ∈ live N, charge N i (N-q)) ≤
      (∑ r ∈ band N i, ap N (fun q => indicator (small N ordinary) (N-q)) r) *
        (penalties.getD i 0:ℝ) / 10^7 := by
  rw [charge_ap]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)) (by norm_num)
  intro r _
  unfold ap
  refine Finset.sum_le_sum ?_
  intro q hq
  by_cases hm : q ≡ N [MOD r]
  · simp only [ite_eq_left hm]
    by_cases hl : q ∈ live N
    · have hs := (root_iff hq ordinary).mp (Finset.mem_filter.mp hl).2.1
      simp only [liveWeight,indicator,ite_eq_left hl,ite_eq_left hs,le_refl]
    · simp only [liveWeight,ite_eq_right hl,indicator]
      split <;> norm_num
  · simp only [ite_eq_right hm,le_refl]

end Article169.U20
