import Side75A20

/-! Invert the ordered four-prime projection, including its exceptional rows.
The three visible primes and the prime quotient are strictly increasing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Next75A08
open Finset Sift Base59 Anchor57 Side75A20 BM19
variable {N p r s t u : ℕ} {x : Side75A20.Cell}

private theorem mono {a b : ℕ} (ha : a.Prime) (hab : a ≤ b) :
    V04.size N a ≤ V04.size N b :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha.pos)
    (by exact_mod_cast hab)) (Real.log_natCast_nonneg _)

theorem factors (hx : (r,s,t) ∈ cells N) (hh : p ∈ hits N (r,s,t)) :
    let q := (N-p)/(r*s*t)
    r.Prime ∧ s.Prime ∧ t.Prime ∧ q.Prime ∧ r < s ∧ s < t ∧ t < q ∧
    (N-p).primeFactorsList = [r,s,t,q] := by
  obtain ⟨hm,hl,hst,_⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hs,ht⟩ := mem_product.mp hs
  have pr : r.Prime := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  have ps : s.Prime := (mem_filter.mp hs).2
  have pt : t.Prime := (mem_filter.mp ht).2
  have hr0 : V04.size N r < shifted := (Q01.level_zero_iff N r).mp (mem_filter.mp hr).2
  have hrs : r < s := lt_of_not_ge fun h ↦ hr0.not_ge (hl.trans (mono ps h))
  let q := (N-p)/(r*s*t)
  obtain ⟨hd,hq,ho⟩ := (mem_filter.mp hh).2
  change q.Prime at hq
  change t < q at ho
  change s < t at hst
  refine ⟨pr,ps,pt,hq,hrs,hst,ho,?_⟩
  have he : N-p = r*s*t*q := (Nat.mul_div_cancel' hd).symm
  change (N-p).primeFactorsList = [r,s,t,q]
  rw [he]
  have e := (Nat.perm_primeFactorsList_mul
    (mul_ne_zero (mul_ne_zero pr.ne_zero ps.ne_zero) pt.ne_zero) hq.ne_zero).trans
    (((Nat.perm_primeFactorsList_mul (mul_ne_zero pr.ne_zero ps.ne_zero) pt.ne_zero).trans
      ((Nat.perm_primeFactorsList_mul pr.ne_zero ps.ne_zero).append_right _)).append_right _)
  rw [Nat.primeFactorsList_prime pr,Nat.primeFactorsList_prime ps,
    Nat.primeFactorsList_prime pt,Nat.primeFactorsList_prime hq] at e
  exact e.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
    (by simp [hrs.le,hst.le,ho.le,(hrs.trans hst).le,(hst.trans ho).le,
        ((hrs.trans hst).trans ho).le])

theorem unique {y : Side75A20.Cell} (hx : x ∈ cells N) (hh : p ∈ hits N x)
    (hy : y ∈ cells N) (hk : p ∈ hits N y) : x = y := by
  rcases x with ⟨r,s,t⟩
  rcases y with ⟨a,b,c⟩
  obtain ⟨_,_,_,_,_,_,_,h⟩ := factors hx hh
  obtain ⟨_,_,_,_,_,_,_,k⟩ := factors hy hk
  have e := h.symm.trans k
  simp only [List.cons.injEq] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2.1)

theorem toll_le (hx : x ∈ cells N) : toll N x ≤ 1 := by
  have hr := (band_size (mem_product.mp (mem_filter.mp hx).1).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hr]
  refine max_le zero_le_one ((div_le_one hd).mpr ?_)
  dsimp only [BN11.price]
  linarith only [show 0 ≤ Base57.pay N x.2.1 from le_max_left _ _,
    show 0 ≤ Base57.pay N x.2.2 from le_max_left _ _]

/-- No hidden payment on the largest prime, including before the positive-part test. -/
theorem recover (hn : threshold ≤ N) (hx : (r,s,t) ∈ cells N)
    (hh : p ∈ hits N (r,s,t)) (hc : p ∈ Exceptions.clean N) :
    Base57.pay N ((N-p)/(r*s*t)) = 0 ∧
    toll N (r,s,t) = R70A01.positive N p ∧
    (0 < toll N (r,s,t) → p ∈ active N 4) := by
  let q := (N-p)/(r*s*t)
  obtain ⟨pr,ps,pt,pq,hrs,hst,htq,hf⟩ := factors hx hh
  change (N-p).primeFactorsList = [r,s,t,q] at hf
  change t < q at htq
  have hr : r ∈ J12a.band N 0 := (mem_product.mp (mem_filter.mp hx).1).1
  have hl : shifted ≤ V04.size N s := (mem_filter.mp hx).2.1
  have hst' := mono (N := N) ps hst.le
  have htq' := mono (N := N) pt htq.le
  have hs : ordinary ≤ V04.size N s :=
    le_trans (by norm_num [ordinary,shifted] : ordinary ≤ shifted) hl
  have hrt : Tables.rough N (N-p) := by
    constructor
    · have he : N-p = r*s*t*q := (Nat.mul_div_cancel' (mem_filter.mp hh).2.1).symm
      rw [he]
      exact lt_of_lt_of_le pq.one_lt
        (Nat.le_mul_of_pos_left q (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos))
    intro a ha
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,hf] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact (band_size hr).1
    · exact hs
    · exact hs.trans hst'
    · exact (hs.trans hst').trans htq'
  have hv : p ∈ Base57.clean N := mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hh).1,hrt.1,(Exceptions.conditions hc hrt).2.2.1⟩,hrt⟩,hc⟩
  have ha : start N p = {r} := by
    have hpool := (mem_filter.mp (mem_inter.mp hv).1).1
    have he : start N p = (N-p).primeFactors.filter fun z ↦ Tables.level N z = 0 :=
      (J12a.band_hits (by decide) hpool hrt).symm
    ext a
    rw [he,mem_filter,Nat.mem_primeFactors_iff_mem_primeFactorsList,hf,mem_singleton]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨h,h0⟩
      have h' : V04.size N a < shifted := (Q01.level_zero_iff N a).mp h0
      rcases h with h|h|h|h
      · exact h
      · subst a; exact (h'.not_ge hl).elim
      · subst a; exact (h'.not_ge (hl.trans hst')).elim
      · subst a; exact (h'.not_ge ((hl.trans hst').trans htq')).elim
    · rintro rfl
      exact ⟨Or.inl rfl,(mem_filter.mp hr).2⟩
  have hsum (f : ℕ → ℝ) : ∑ a ∈ (N-p).primeFactors, f a = f r + f s + f t + f q := by
    have he : (N-p).primeFactors = {r,s,t,q} := by
      ext a
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,hf]
      simp
    rw [he,sum_insert (by simp [hrs.ne,(hrs.trans hst).ne,((hrs.trans hst).trans htq).ne]),
      sum_insert (by simp [hst.ne,(hst.trans htq).ne]),sum_pair htq.ne]
    ring
  have hz : Base57.pay N q = 0 := by
    have hL := Disjoint57.large hn hv
    rw [← (BG19.clean_sizes hv).2,hsum] at hL
    exact max_eq_left (by unfold Base57.y; linarith only [hL,(band_size hr).2,hst',htq'])
  have hb : boosted N p = BN11.price N (r,s) - Base57.pay N t := by
    rw [boosted,ha,card_singleton,Nat.cast_one,one_mul,Base57.cost,hsum,hz,
      start_pay (show r ∈ start N p by simp [ha])]
    dsimp only [BN11.price]
    ring
  have he : toll N (r,s,t) = R70A01.positive N p := by
    rw [R70A01.positive,hb,R66A11.cap,ha,sum_singleton]; rfl
  refine ⟨hz,he,fun hp ↦ ?_⟩
  rw [he,R70A01.positive] at hp
  have hd : 0 < R66A11.cap N p := by
    rw [R66A11.cap,ha,sum_singleton]
    have hl' := (band_size hr).1
    unfold ordinary at hl'
    linarith only [hl']
  have hpos := (div_pos_iff_of_pos_right hd).mp
    ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have h4 : (N-p).primeFactorsList.length = 4 := by rw [hf]; rfl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hpos⟩,
    by omega⟩,by rw [ha,card_singleton]⟩,h4⟩

#print axioms recover

def row (N p : ℕ) := ∑ x ∈ cells N, if p ∈ hits N x then toll N x else 0

theorem one_cell (hx : x ∈ cells N) (hp : p ∈ hits N x) : row N p = toll N x := by
  rw [row,sum_eq_single_of_mem x hx,ite_eq_left hp]
  exact fun y hy hne ↦ ite_eq_right fun h ↦ hne (unique hy h hx hp)

theorem row_le_one (N p : ℕ) : row N p ≤ 1 := by
  by_cases h : ∃ x ∈ cells N, p ∈ hits N x
  · obtain ⟨x,hx,hp⟩ := h
    rw [one_cell hx hp]
    exact toll_le hx
  rw [row,sum_eq_zero fun x hx ↦ ite_eq_right fun hp ↦ h ⟨x,hx,hp⟩]
  exact zero_le_one

theorem clean_row (hn : threshold ≤ N) (hc : p ∈ Exceptions.clean N) :
    row N p = if p ∈ active N 4 then boosted N p / R66A11.cap N p else 0 := by
  by_cases h : p ∈ active N 4
  · obtain ⟨⟨r,s,t⟩,hx,hp,_⟩ := witness hn h
    rw [one_cell hx hp,ite_eq_left h,(recover hn hx hp hc).2.1,R70A01.positive]
    have ha := (mem_filter.mp (R64A06.active_positive h)).2
    obtain ⟨a,hr⟩ := card_eq_one.mp (BP01.active_data h).2.2
    have hl := (start_size (show a ∈ start N p by simp [hr])).1
    unfold ordinary at hl
    exact max_eq_right (div_nonneg ha.le (by
      rw [R66A11.cap,hr,sum_singleton]; linarith only [hl]))
  rw [ite_eq_right h,row]
  refine sum_eq_zero fun x hx ↦ ?_
  split
  · rename_i hp
    rcases x with ⟨r,s,t⟩
    exact le_antisymm (le_of_not_gt fun ht ↦ h ((recover hn hx hp hc).2.2 ht)) (le_max_left _ _)
  rfl

theorem transpose (N : ℕ) : orderedFour N = ∑ p ∈ primes N, row N p := by
  unfold row orderedFour
  rw [sum_comm (s := primes N)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact congrArg (fun a : Finset ℕ ↦ (a.card : ℝ) * toll N x) (by
    ext p
    rw [mem_filter]
    exact ⟨fun h ↦ ⟨(mem_filter.mp h).1,h⟩,fun h ↦ h.2⟩)

theorem exact_gap (hn : threshold ≤ N) :
    orderedFour N = R66A11.rankWeight N 4 +
      ∑ p ∈ primes N \ Exceptions.clean N, row N p := by
  have hs : active N 4 ⊆ Exceptions.clean N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).2
  have h : (∑ p ∈ Exceptions.clean N, row N p) = R66A11.rankWeight N 4 := by
    rw [sum_congr rfl (fun p hp ↦ clean_row hn hp),← sum_filter]
    rw [show (Exceptions.clean N).filter (fun p ↦ p ∈ active N 4) = active N 4 by
      ext p; exact mem_filter.trans (and_iff_right_of_imp fun h ↦ hs h)]
    rfl
  rw [transpose,← h,sum_sdiff_eq_sub (show Exceptions.clean N ⊆ primes N from sdiff_subset)]
  ring

theorem upper (hn : threshold ≤ N) :
    orderedFour N ≤ R66A11.rankWeight N 4 + H N / 10^107 := by
  rw [exact_gap hn]
  have hs : primes N \ Exceptions.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
    exact by_contra fun hh ↦ ho (mem_sdiff.mpr ⟨hp,hh⟩)
  have h := sum_le_sum (s := primes N \ Exceptions.clean N) fun p _ ↦ row_le_one N p
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact add_le_add le_rfl (h.trans ((Nat.cast_le.mpr (card_le_card hs)).trans
    (Exceptions.removed_card hn)))

theorem quantitative (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + orderedFour N + (160/283)*BQ14.correction N ≤
      1.901227972509 * H N + (8442/283) * Charge55.totalErr N + H N / 10^107 := by
  have hs : active N 4 ⊆ single N \ active N 3 := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp (R64A06.active_positive hp)).1,fun hh ↦ ?_⟩
    have hi := (mem_filter.mp hp).2
    have hj := (mem_filter.mp hh).2
    omega
  have h : R66A11.rankWeight N 4 ≤ ∑ p ∈ single N \ active N 3, R70A01.positive N p :=
    (sum_le_sum fun _ _ ↦ le_max_right _ _).trans
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ le_max_left _ _)
  linarith only [h,upper hn,R70A01.explicit hn he]

#print axioms exact_gap
#print axioms quantitative

/-- Mark just the smallest side. The two unmarked factors must be distinct
primes above that side, excluding every ordered rank-three hit. -/
def twoPrimes (N : ℕ) (y : ℕ × ℕ) :=
  (V20.survivors N).filter fun p ↦ modulus {y.1,y.2} ∣ N-p ∧
    ∃ t u : ℕ, t.Prime ∧ u.Prime ∧ y.2 < t ∧ t < u ∧ (N-p)/(y.1*y.2) = t*u

def small (N : ℕ) (a : ℝ) :=
  (R70A01.panel N).filter fun y ↦ V04.size N y.2 < a

def front (N : ℕ) (a : ℝ) :=
  (cells N).filter fun x ↦ V04.size N x.2.1 < a

def mass (N : ℕ) (a : ℝ) := ∑ x ∈ front N a, toll N x * ((hits N x).card:ℝ)

def large (N : ℕ) (a : ℝ) :=
  ∑ x ∈ cells N with ¬ V04.size N x.2.1 < a, toll N x * ((hits N x).card:ℝ)

theorem partition (N : ℕ) (a : ℝ) : orderedFour N = mass N a + large N a :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem small_side (hx : (r,s,t) ∈ cells N) : V04.size N s < 0.30433 := by
  obtain ⟨hm,_,hst,_,hf⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have hl := (band_size hr).1
  have ps : s.Prime := (mem_filter.mp (mem_product.mp hs).1).2
  have ht := mono (N := N) ps hst.le
  unfold ordinary at hl
  dsimp only at hl hf
  linarith only [hl,hf,ht]

theorem full (N : ℕ) : orderedFour N = mass N 0.30433 := by
  have h : front N 0.30433 = cells N :=
    filter_true_of_mem fun x hx ↦ small_side hx
  rw [mass,h]; rfl

theorem select_side {a : ℝ} (hx : (r,s,t) ∈ front N a) (hp : p ∈ hits N (r,s,t))
    (hv : p ∈ V20.survivors N) :
    (r,s) ∈ small N a ∧ p ∈ twoPrimes N (r,s) ∧ toll N (r,s,t) ≤ R70A01.fee N (r,s) := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨pr,ps,pt,pu,hrs,hst,htu,_⟩ := factors hx hp
  let u := (N-p)/(r*s*t)
  have he : N-p = r*s*t*u := (Nat.mul_div_cancel' (mem_filter.mp hp).2.1).symm
  have hd : s ∣ N-p := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left s r) t) u
  have hr : r ∈ J12a.band N 0 := (mem_product.mp (mem_filter.mp hx).1).1
  have hs' : s ∈ primes N := (mem_product.mp (mem_product.mp (mem_filter.mp hx).1).2).1
  have hu := small_side hx
  have ha := (band_size hr).2
  have hy : (r,s) ∈ R70A01.panel N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨hs',F11.not_dvd_of_hit (mem_filter.mp hv).1 ps hd,(mem_filter.mp hx).2.1,
        by linarith only [hu]⟩⟩,hrs.ne⟩,?_⟩
    dsimp only [R70A01.level]
    linarith only [ha,hu]
  refine ⟨mem_filter.mpr ⟨hy,hs⟩,mem_filter.mpr ⟨hv,?_,t,u,pt,pu,hst,htu,?_⟩,
    max_le (R70A01.fee_bounds hy).1 ?_⟩
  · change modulus {r,s} ∣ N-p
    rw [modulus,prod_pair hrs.ne,he,mul_assoc (r*s)]
    exact dvd_mul_right _ _
  · change (N-p)/(r*s) = t*u
    rw [he,mul_assoc (r*s),Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]
  · have hl := (band_size hr).1
    unfold ordinary at hl
    exact div_le_div_of_nonneg_right (sub_le_self _ (le_max_left _ _))
      (show 0 ≤ 0.178 + V04.size N r by linarith only [hl])

theorem disjoint_count (N : ℕ) (y : ℕ × ℕ) :
    ((twoPrimes N y).card:ℝ) + BP03.orderedActual N y ≤ Anchor57.actual N y := by
  have hd : Disjoint (twoPrimes N y) (BP03.orderedHits N y) := by
    refine disjoint_left.mpr fun p hp hh ↦ ?_
    obtain ⟨t,u,pt,pu,_,_,he⟩ := (mem_filter.mp hp).2.2
    have hf := (mem_filter.mp (mem_filter.mp hh).1).2
    rw [he] at hf
    exact Nat.not_prime_mul pt.ne_one pu.ne_one hf
  rw [Anchor57.actual,← Prime55.count_eq,S14.count,BP03.orderedActual,← Nat.cast_add,
    ← card_union_of_disjoint hd]
  refine Nat.cast_le.mpr (card_le_card (union_subset ?_ ?_))
  · exact fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  · exact fun _ hp ↦ (mem_filter.mp (mem_filter.mp hp).1).1

#print axioms select_side
#print axioms disjoint_count

def bill (N : ℕ) (a : ℝ) :=
  ∑ y ∈ small N a, R70A01.fee N y * ((twoPrimes N y).card:ℝ)

def third (N : ℕ) (a : ℝ) :=
  ∑ y ∈ small N a, R70A01.fee N y * BP03.orderedActual N y

/-- Retain the exact second side payment on each positive clean hit. -/
def extra (N p : ℕ) (a : ℝ) :=
  ∑ x ∈ front N a, if p ∈ hits N x then
    (if 0 < toll N x then Base57.pay N x.2.2 / (0.178 + V04.size N x.1) else 0) else 0

def credit (N : ℕ) (a : ℝ) := ∑ p ∈ Exceptions.clean N, extra N p a

theorem credit_nonneg (N : ℕ) (a : ℝ) : 0 ≤ credit N a := by
  refine sum_nonneg fun p _ ↦ sum_nonneg fun x hx ↦ ?_
  have h := (band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  unfold ordinary at h
  exact ite_nonneg (ite_nonneg (div_nonneg (le_max_left _ _) (by linarith only [h]))
    le_rfl) le_rfl

theorem alternate (hn : threshold ≤ N) (a : ℝ) :
    mass N a + credit N a ≤ bill N a + H N / 10^107 := by
  let F := fun p ↦ ∑ x ∈ front N a, if p ∈ hits N x then toll N x else 0
  let B := fun p ↦ ∑ y ∈ small N a, if p ∈ twoPrimes N y then R70A01.fee N y else 0
  have eq : mass N a = ∑ p ∈ primes N, F p := by
    unfold mass F
    rw [sum_comm (s := primes N)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact congrArg (fun z : Finset ℕ ↦ (z.card:ℝ)*toll N x) (by
      ext p
      rw [mem_filter]
      exact ⟨fun h ↦ ⟨(mem_filter.mp h).1,h⟩,fun h ↦ h.2⟩)
  have hb : (∑ p ∈ Exceptions.clean N, B p) ≤ bill N a := by
    unfold B bill
    rw [sum_comm]
    refine sum_le_sum fun y hy ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (fun p hp ↦ (mem_filter.mp hp).2))) (R70A01.fee_bounds (mem_filter.mp hy).1).1
  have hc : (∑ p ∈ Exceptions.clean N, F p) + credit N a ≤ bill N a := by
    rw [credit,← sum_add_distrib]
    refine le_trans (sum_le_sum fun p hp ↦ ?_) hb
    have hn' (y) (hy : y ∈ small N a) :
        0 ≤ if p ∈ twoPrimes N y then R70A01.fee N y else 0 :=
      ite_nonneg (R70A01.fee_bounds (mem_filter.mp hy).1).1 le_rfl
    by_cases h : ∃ x ∈ front N a, p ∈ hits N x
    · obtain ⟨⟨r,s,t⟩,hx,hh⟩ := h
      have ee : extra N p a = if 0 < toll N (r,s,t) then
          Base57.pay N t / (0.178 + V04.size N r) else 0 := by
        unfold extra
        rw [sum_eq_single_of_mem _ hx,ite_eq_left hh]
        · exact fun y hy he ↦ ite_eq_right fun hk ↦
            he (unique (mem_filter.mp hy).1 hk (mem_filter.mp hx).1 hh)
      unfold F
      rw [ee,sum_eq_single_of_mem _ hx,ite_eq_left hh]
      · by_cases ht : 0 < toll N (r,s,t)
        · have ha := (recover hn (mem_filter.mp hx).1 hh hp).2.2 ht
          have hv := (mem_inter.mp (mem_filter.mp
            (mem_filter.mp (R64A06.active_positive ha)).1).1).1
          obtain ⟨hy,hp',hu⟩ := select_side hx hh hv
          have hs := single_le_sum (s := small N a)
            (f := fun y ↦ if p ∈ twoPrimes N y then R70A01.fee N y else 0) hn' hy
          rw [ite_eq_left hp'] at hs
          rw [ite_eq_left ht]
          refine le_trans (le_of_eq ?_) hs
          have hpos := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
          rw [toll,max_eq_right hpos.le]
          dsimp only [R70A01.fee]
          rw [← add_div,sub_add_cancel]
        rw [ite_eq_right ht,add_zero]
        exact (le_of_not_gt ht).trans (sum_nonneg hn')
      · exact fun y hy he ↦ ite_eq_right fun hk ↦
          he (unique (mem_filter.mp hy).1 hk (mem_filter.mp hx).1 hh)
    · unfold F extra
      rw [sum_eq_zero fun x hx ↦ ite_eq_right fun hp ↦ h ⟨x,hx,hp⟩,
        sum_eq_zero fun x hx ↦ ite_eq_right fun hp ↦ h ⟨x,hx,hp⟩,zero_add]
      exact sum_nonneg hn'
  have ho : (∑ p ∈ primes N \ Exceptions.clean N, F p) ≤ H N / 10^107 := by
    have h : ∀ p, F p ≤ row N p := fun p ↦
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ ↦ ite_nonneg (le_max_left _ _) le_rfl)
    have he := upper hn
    rw [exact_gap hn] at he
    exact (sum_le_sum fun p _ ↦ h p).trans (le_of_add_le_add_left he)
  rw [eq,← sum_sdiff (show Exceptions.clean N ⊆ primes N from sdiff_subset),add_comm]
  linarith only [hc,ho]

theorem shared_low (hn : threshold ≤ N) (he : Even N) :
    mass N 0.1165 + credit N 0.1165 + third N 0.1165 ≤
      0.098138897734 * H N + (315/283) * Charge55.totalErr N + H N / 10^107 := by
  have h : bill N 0.1165 + third N 0.1165 ≤
      0.098138897734 * H N + (315/283) * Charge55.totalErr N := by
    unfold bill third
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum fun x hx ↦ ?_) (R70A01.low_actual hn he)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (disjoint_count N x)
      (R70A01.fee_bounds (mem_filter.mp hx).1).1
  linarith only [h,alternate hn 0.1165]

#print axioms alternate
#print axioms shared_low

theorem one_side (hn : threshold ≤ N) :
    orderedFour N + credit N 0.30433 ≤ bill N 0.30433 + H N / 10^107 := by
  rw [full]
  exact alternate hn _

def orderedThree (N : ℕ) :=
  ∑ y ∈ R70A01.panel N, R70A01.fee N y * BP03.orderedActual N y

/-- Only the two tails remain. Their original prime quotient tests and
their weights (including weight one) have not been relaxed. -/
def tails (N : ℕ) :=
  (∑ y ∈ R70A01.panel N with ¬ V04.size N y.2 < 0.1165,
    R70A01.fee N y * BP03.orderedActual N y) + large N 0.1165

theorem ordered_upper (hn : threshold ≤ N) (he : Even N) :
    orderedThree N + orderedFour N + credit N 0.1165 ≤ tails N +
      0.098138897734 * H N + (315/283) * Charge55.totalErr N + H N / 10^107 := by
  have h := shared_low hn he
  unfold third small at h
  unfold orderedThree tails
  rw [partition N 0.1165,
    ← sum_filter_add_sum_filter_not (R70A01.panel N) (fun y ↦ V04.size N y.2 < 0.1165)]
  linarith only [h]

theorem exact_ordered_gap (hn : threshold ≤ N) :
    orderedThree N + orderedFour N -
      (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) ≤
        H N / 10^107 + 2 * (H N / 10^150) := by
  unfold orderedThree
  linarith only [R70A01.ordered_gap hn,upper hn]

open Filter

theorem global_upper : ∀ᶠ N : ℕ in atTop, Even N →
    orderedThree N + orderedFour N + (160/283)*BQ14.correction N <
      1.901227972510 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  unfold orderedThree
  linarith only [quantitative hn he,R70A01.ordered_gap hn,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.525885061235033 * H N + credit N 0.1165 - tails N < (D b170 N:ℝ) := by
  filter_upwards [Side75A20.ordered_floor,Prefix54.eventual,eventually_ge_atTop threshold]
    with N hf hb hn he
  have h := ordered_upper hn he
  unfold orderedThree at h
  linarith only [hf he,h,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms one_side
#print axioms ordered_upper
#print axioms global_upper
#print axioms floor

/-- No uniform discount on the terminal strip: every hit carries weight one. -/
theorem peak_exact (N : ℕ) :
    large N 0.2945 = ∑ x ∈ cells N with ¬ V04.size N x.2.1 < 0.2945,
      ((hits N x).card : ℝ) := by
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  have hst := (mem_filter.mp hx).2.2.1
  obtain ⟨hr,hm⟩ := mem_product.mp (mem_filter.mp hx).1
  have ps := (mem_filter.mp (mem_product.mp hm).1).2
  have ht := (le_of_not_gt hs).trans (mono (N := N) ps hst.le)
  have ha := (band_size hr).1
  unfold ordinary at ha
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [ha]
  have h₁ : Base57.pay N x.2.1 = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hs))
  have h₂ : Base57.pay N x.2.2 = 0 := max_eq_left (sub_nonpos.mpr ht)
  dsimp only [toll,BN11.price]
  rw [h₁,h₂,sub_zero,sub_zero,div_self hd.ne',max_eq_right zero_le_one,one_mul]

theorem four_upper (hn : threshold ≤ N) (he : Even N) :
    orderedFour N ≤ 1.901227972509 * H N + (8442/283) * Charge55.totalErr N +
      H N / 10^107 := by
  have h : 0 ≤ R66A11.rankWeight N 3 := by
    refine sum_nonneg fun p hp ↦ div_nonneg (mem_filter.mp (R64A06.active_positive hp)).2.le ?_
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    have hl := (start_size (show r ∈ start N p by simp [hr])).1
    unfold ordinary at hl
    rw [R66A11.cap,hr,sum_singleton]
    linarith only [hl]
  linarith only [h,quantitative hn he,BQ14.correction_nonneg N]

#print axioms peak_exact
#print axioms four_upper
end Article169.Next75A08
