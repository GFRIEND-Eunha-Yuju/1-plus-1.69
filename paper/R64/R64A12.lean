import Route60.Pool60

/-! A marked single is charged to one actual ordered pair, keeping both logarithms.
Other pairs and additional off-band divisors give two separate nonnegative remainders. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.R64A12
open Finset Sift Anchor57 Base60 Shift59
open private Article169.BM04.price_pair from Route57.M04
variable {N i p q : ℕ}

/-- Signed charge on long single anchors having no hit in either of bands 1 and 2. -/
def unmarkedCharge (N : ℕ) : ℝ :=
  ∑ p ∈ long N \ Direct60.marked N, (BM19.boosted N p + 0.2945)

theorem unmarked_eq (N : ℕ) :
    long N \ Direct60.marked N = (long N).filter fun p ↦ b N p = 0 := by
  ext p
  rw [mem_sdiff,mem_filter]
  by_cases hp : p ∈ long N
  · simp [hp,Direct60.marked,(mem_filter.mp hp).1]
  · simp [hp]

private def price (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  0.178 + V04.size N x.1 + V04.size N x.2

private def floorPrice : ℝ := 0.283 + 100/1149

private def cost (N i : ℕ) : ℝ := ∑ x ∈ pairs N i, price N x * actual N x

private theorem price_range {x : ℕ × ℕ} (hi : i = 1 ∨ i = 2)
    (hx : x ∈ J12a.band N 0 ×ˢ J12a.band N i) :
    floorPrice ≤ price N x ∧ price N x ≤ 1 := by
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  have h := (mem_filter.mp hq).2
  have h1 : Range52.edge 1 ≤ V04.size N x.2 :=
    (V18.le_level_iff (by decide : 1 ≤ 1) (by decide)).mp (by omega)
  have h3 : V04.size N x.2 < Range52.edge 3 :=
    lt_of_not_ge fun ht ↦ (show Tables.level N x.2 < 3 by omega).not_ge
      ((V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mpr ht)
  norm_num [Range52.edge,Tables.edges,List.getD] at h1 h3
  unfold ordinary at hl
  unfold price floorPrice
  constructor <;> linarith only [hl,hu,h1,h3]

private def span (i : ℕ) : ℚ :=
  Tables.edges.getD (i+1) 0 - Tables.edges.getD i 0 + 1/10^12

private def area (i : ℕ) : ℚ :=
  (0.178 * BL09.width 0 + span 0) * BL09.width i + BL09.width 0 * span i

private theorem mass (hn : threshold ≤ N) (hi : i = 1 ∨ i = 2) :
    (∑ x ∈ pairs N i, price N x * Z13.a x.1 * Z13.a x.2) ≤ (area i : ℝ) := by
  have hi' : i < 16 := by omega
  have hprod : pairs N i = J12a.band N 0 ×ˢ J12a.band N i := by
    refine filter_eq_self.mpr fun x hx ↦ ?_
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    intro e
    have hz := (mem_filter.mp hr).2
    rw [e,(mem_filter.mp hq).2] at hz
    omega
  let A := Z13.a
  let M := fun r ↦ V04.size N r * A r
  let R := J12a.band N 0
  let S := J12a.band N i
  have ha {j : ℕ} (hj : j < 16) : (∑ q ∈ J12a.band N j, A q) ≤ (BL09.width j : ℝ) :=
    BL09.band_numeric hn hj
  have hm {j : ℕ} (hj : j < 16) : (∑ q ∈ J12a.band N j, M q) ≤ (span j : ℝ) := by
    simpa [M,A,Z13.a,V04.size,div_eq_mul_inv,span,Range52.edge] using BE15.moment hn hj
  have hp (j : ℕ) : 0 ≤ ∑ q ∈ J12a.band N j, A q := by
    refine sum_nonneg fun q hq ↦ div_nonneg zero_le_one (sub_nonneg.mpr ?_)
    exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
  have eq : (∑ x ∈ R ×ˢ S, price N x * A x.1 * A x.2) =
      (0.178 * (∑ r ∈ R, A r) + ∑ r ∈ R, M r) * (∑ q ∈ S, A q) +
        (∑ r ∈ R, A r) * ∑ q ∈ S, M q := by
    rw [sum_product,mul_sum (s := R),← sum_add_distrib,sum_mul_sum,sum_mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold M price
    ring
  rw [hprod,eq,area]
  push_cast
  refine add_le_add (mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_left (ha (by decide : 0 < 16)) (by norm_num))
    (hm (by decide : 0 < 16))) (ha hi') (hp i) ?_) ?_
  · norm_num [span,BL09.width,Tables.edges,List.getD]
  · refine (mul_le_mul_of_nonneg_left (hm hi') (hp 0)).trans
      (mul_le_mul_of_nonneg_right (ha (by decide : 0 < 16)) ?_)
    rcases hi with rfl | rfl <;> norm_num [span,Tables.edges,List.getD]

private theorem cost_upper (hn : threshold ≤ N) (he : Even N) (hi : i = 1 ∨ i = 2) :
    cost N i ≤ 12.902353 * H N * (BM10.cap i : ℝ) * (area i : ℝ) +
      6 * Charge55.totalErr N := by
  have hi' : i < 16 := by omega
  have h := BM08.error hn he hi' (BM06.eligible hn hi') (fun _ ht ↦ BM07.size hn hi' ht)
  have hc := BM10.cap0 hi'
  have hp := P13.hpos (above hn)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (mass hn hi) (by positivity)) h)
  rw [Anchor57.loss,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N i) (T09.X N) +
      Anchor57.err N i {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N i)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨hl,hu⟩ := price_range hi hm
  have hz := (show 0 ≤ floorPrice by norm_num [floorPrice]).trans hl
  refine (mul_le_mul_of_nonneg_left ha hz).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) hu)
  have hb := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi') hc
  exact (mul_le_mul_of_nonneg_left hb hz).trans_eq (by unfold Z13.a; ring)

private theorem both (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    cost N 1 + cost N 2 < 0.280102506386268 * H N := by
  have h : 12.902353 * (BM10.cap 1 * area 1 + BM10.cap 2 * area 2) ≤
      (0.28010250638626797 : ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hc
  have hp := P13.hpos (above hn)
  linarith only [cost_upper hn he (i := 1) (.inl rfl),cost_upper hn he (i := 2) (.inr rfl),
    mul_le_mul_of_nonneg_right hc hp.le,Band55.small_error hn hb,hp]

open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BQ13.bands_disjoint from Route60.Q13

private def extra (N p : ℕ) : ℝ :=
  ∑ x ∈ start N p ×ˢ off N p, (price N x - floorPrice)

private theorem extra_nonneg (N p : ℕ) : 0 ≤ extra N p := by
  refine sum_nonneg fun x hx ↦ sub_nonneg.mpr ?_
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  have ht := (mem_filter.mp hq).1
  rw [Article169.BQ01.other_eq] at ht
  rcases mem_union.mp ht with h | h
  · exact (price_range (.inl rfl) (mem_product.mpr ⟨(mem_filter.mp hr).1,h⟩)).1
  · exact (price_range (.inr rfl) (mem_product.mpr ⟨(mem_filter.mp hr).1,h⟩)).1

private theorem transpose (N : ℕ) {i : ℕ} (hi : i ≠ 0) :
    cost N i - floorPrice * block N i =
      ∑ p ∈ V20.survivors N, ∑ x ∈ start N p ×ˢ Direct60.bandHits N p i,
        (price N x - floorPrice) := by
  rw [cost,block,mul_sum,← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [sum_congr rfl (fun x hx ↦ congrArg (fun t ↦ (price N x - floorPrice) * t)
    (BM13.actual_of_pair hx))]
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_filter,BQ13.pair_support N p hi]
  rfl

private theorem ledger (N : ℕ) :
    (∑ p ∈ V20.survivors N, extra N p) + floorPrice * mixed N = cost N 1 + cost N 2 := by
  have hx : (∑ p ∈ V20.survivors N, extra N p) =
      (cost N 1 - floorPrice * block N 1) + (cost N 2 - floorPrice * block N 2) := by
    rw [transpose N (by decide : 1 ≠ 0),transpose N (by decide : 2 ≠ 0),← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    have hd := (Article169.BQ13.bands_disjoint (N := N) (by decide : 1 ≠ 2)).mono
      (filter_subset (fun q ↦ q ∣ N-p) _) (filter_subset (fun q ↦ q ∣ N-p) _)
    rw [extra,off,Article169.BQ01.other_eq,filter_union,sum_product,
      Direct60.bandHits,Direct60.bandHits,sum_product,sum_product,← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ sum_union hd
  rw [hx,BQ13.mixed_eq]
  ring

private theorem survivor (hp : p ∈ Direct60.marked N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

theorem marked_long (hn : threshold ≤ N) : Direct60.marked N ⊆ long N := by
  intro p hp
  obtain ⟨hs,hb⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs,le_of_not_gt fun h ↦ ?_⟩
  have hl := (Band59.price hn (mem_filter.mpr ⟨hs,h⟩)).1
  rw [BQ01.card (survivor hp)] at hb
  obtain ⟨q,hq⟩ := card_pos.mp hb
  have hu : Base57.pay N q ≤ ∑ t ∈ Base59.rest N p, Base57.pay N t :=
    single_le_sum (f := Base57.pay N) (fun _ _ ↦ le_max_left _ _)
      (BQ03.off_subset_rest (survivor hp) hq)
  have hq' : 0.2945 - V04.size N q ≤ Base57.pay N q := le_max_right _ _
  linarith only [hl,hu,hq',BQ03.off_size hq,BQ02.point hs,BQ02.gain_nonneg N p]

/-- All payments on marked singles outside bands 0, 1 and 2. -/
def laterDebit (N : ℕ) : ℝ :=
  ∑ p ∈ Direct60.marked N, ∑ q ∈ Base59.rest N p \ off N p, Base57.pay N q

private theorem point (hp : p ∈ Direct60.marked N) :
    BM19.boosted N p + 0.2945 + (∑ q ∈ Base59.rest N p \ off N p, Base57.pay N q) +
        0.1895 * ((b N p : ℝ) - 1) ≤ extra N p + floorPrice := by
  obtain ⟨hs,hb⟩ := mem_filter.mp hp
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hs).2
  have hl := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold ordinary at hl
  have hw := BQ02.point hs
  rw [hr,sum_singleton] at hw
  have hc := BQ01.card (survivor hp)
  have hu : (1 : ℝ) ≤ ((off N p).card : ℝ) := by
    rw [← hc]
    exact_mod_cast (show 1 ≤ b N p from hb)
  have hpay : (∑ q ∈ off N p, Base57.pay N q) =
      ((off N p).card : ℝ) * 0.2945 - ∑ q ∈ off N p, V04.size N q := by
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_congr rfl fun q hq ↦ max_eq_right (by
      unfold Base57.y
      linarith only [BQ03.off_size hq])
  rw [extra,hr,sum_product,sum_singleton,sum_sdiff_eq_sub (BQ03.off_subset_rest (survivor hp)),
    hpay,hc]
  simp only [price,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,floorPrice]
  linarith only [hw,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem multiplicities (N : ℕ) :
    ((Direct60.marked N).card : ℝ) ≤ hitsOne N ∧ hitsOne N ≤ mixed N := by
  constructor
  · rw [Direct60.marked,← sum_boole,hitsOne]
    refine sum_le_sum fun p _ ↦ ?_
    split
    · exact_mod_cast (show 1 ≤ b N p from ‹0 < b N p›)
    · exact Nat.cast_nonneg _
  · have hs : Base59.single N ⊆ V20.survivors N :=
      fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p ↦ (a N p : ℝ) * b N p)
      hs fun _ _ _ ↦ by positivity)
    exact sum_le_sum fun p hp ↦ by rw [a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]

/-- The first excess counts ordered pairs left after assigning one to each marked single.
The second counts further off-band hits of those same singles. -/
def correction (N : ℕ) : ℝ :=
  (0.283 + 100/1149) * (mixed N - ((Direct60.marked N).card : ℝ)) +
    0.1895 * (hitsOne N - ((Direct60.marked N).card : ℝ)) + laterDebit N

theorem correction_nonneg (N : ℕ) : 0 ≤ correction N := by
  obtain ⟨hl,hu⟩ := multiplicities N
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hl.trans hu)))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hl)))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_left _ _)

private theorem split_charge (hn : threshold ≤ N) :
    shiftedNet N 0.2945 + correction N ≤ unmarkedCharge N + (cost N 1 + cost N 2) := by
  have hh : (∑ p ∈ Direct60.marked N, (b N p : ℝ)) = hitsOne N := by
    rw [Direct60.marked,sum_filter,hitsOne]
    refine sum_congr rfl fun p _ ↦ ?_
    split
    · rfl
    · rw [Nat.eq_zero_of_not_pos ‹¬ 0 < b N p›,Nat.cast_zero]
  have h := sum_le_sum (s := Direct60.marked N) (fun _ hp ↦ point hp)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,hh,sum_const,
    nsmul_eq_mul,mul_one] at h
  conv_rhs at h => rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hs : Direct60.marked N ⊆ V20.survivors N := fun _ hp ↦ survivor hp
  have hu := sum_le_sum_of_subset_of_nonneg (f := extra N) hs (fun p _ _ ↦ extra_nonneg N p)
  rw [unmarkedCharge,sum_sdiff_eq_sub (marked_long hn),← ledger,shiftedNet,correction,laterDebit]
  unfold floorPrice at h ⊢
  linarith only [h,hu]

/-- Signed long terms with b = 0 have to finance every unused mixed pair. -/
theorem charge_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.453056692270122 * H N + correction N <
      unmarkedCharge N + 0.5775 * ((Band59.short N).card : ℝ) := by
  have hc := BQ15.combine hn he hb
  unfold Base60.charge at hc
  linarith only [hc,BQ15.band hn he hb,both hn he hb,split_charge hn]

/-- A necessary bound for failure of the article's count, with all corrections retained. -/
theorem necessary (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N : ℝ) ≤ (3439258 : ℝ)/10^12 * H N) :
    0.453054706098627 * H N + correction N < unmarkedCharge N := by
  have hs : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [charge_floor hn he hb,hs,hf]

theorem eventual : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    (D b170 N : ℝ) ≤ (3439258 : ℝ)/10^12 * H N →
      0.453054706098627 * H N < unmarkedCharge N := by
  filter_upwards [Prefix54.eventual,Filter.eventually_ge_atTop threshold] with N hb hn he hf
  exact (le_add_of_nonneg_right (correction_nonneg N)).trans_lt (necessary hn he hb hf)

#print axioms Article169.R64A12.necessary
#print axioms Article169.R64A12.eventual
end Article169.R64A12
