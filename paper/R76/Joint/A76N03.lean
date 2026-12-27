import Next75A01
import Next75A18
import Next75A14

/-! Side exponents in [0.15175,0.16675). The numerator estimate is
valid past the transition at 3. Interpolate the product of the sieve
factor and the residual, retaining two positive curvature terms. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A76N03
open Finset Filter Real Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A18.pair from Side75A18
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R70A13.bag_label from R70A13
open private Article169.BN15.lower_moment Article169.BN15.moment
  Article169.BN15.param Article169.BN15.gap_bounds Article169.BN15.local_pos from Route58.N15
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.R64A03.price_pair from R64A03
open private Article169.Next75A14.upper from Next75A14
open private Article169.Next75A18.limits Article169.Next75A18.anchor Article169.Next75A18.X
  Article169.Next75A18.W Article169.Next75A18.widths Article169.Next75A18.error
  Article169.Next75A18.restricted Article169.Next75A18.bound from Next75A18
attribute [local irreducible] Mertens52.eps
variable {N i r q : ℕ} {z : ℕ × ℕ}

def strip (N : ℕ) := (panel N).filter fun z =>
  0.15175 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.16675

def mass (N : ℕ) := ∑ z ∈ strip N, Panel74.residue N z * BP03.orderedActual N z

private def Xmax : ℝ := 0.105 - 100/1149
private def gap (N q : ℕ) : ℝ := 0.16675 - V04.size N q
private def plane (x y : ℝ) : ℝ :=
  0.274091719849 - 4.90780678723*x - 5.63265118531*y + 24.53716794123*x*y

def curve (x y : ℝ) : ℝ :=
  2.95*x*(Xmax-x) + 19.8*y*(0.015-y)

private def diff (x y : ℝ) : ℝ :=
  (plane x y - curve x y)*(0.283-x)*(0.228149+x+y) -
  (137/2400-x-y)*(3.56214525001/11.49)

/-- Endpoint polynomials in the anchor gap. The basis used below is
1, x, X-x, x(X-x), x(X-x)^2, x^3(X-x). -/
private theorem major {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Xmax)
    (hy : 0 ≤ y) (hy' : y ≤ 0.015) : 0 ≤ diff x y := by
  have hg := sub_nonneg.mpr hx'
  have h0 : 0 ≤ diff x 0 ∧ 0 ≤ diff x 0.015 := by
    unfold Xmax at hx' hg
    unfold diff plane curve Xmax
    constructor <;> linarith only [hx,hg,mul_nonneg hx hg,
      mul_nonneg hx (sq_nonneg (0.105 - 100/1149 - x)),
      mul_nonneg (pow_nonneg hx 3) hg]
  have hl : 0 ≤ 5.63265118531 - 24.53716794123*x - 19.8*(0.228149+x+y) := by
    unfold Xmax at hx'
    linarith only [hx',hy']
  have hs : 0 ≤ 0.283-x := by unfold Xmax at hx'; linarith only [hx']
  have hp := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) (mul_nonneg hs hl)
  have hk := add_nonneg (mul_nonneg (sub_nonneg.mpr hy') h0.1) (mul_nonneg hy h0.2)
  unfold diff plane curve at hk ⊢
  linarith only [hk,hp]

private theorem side (hn : threshold ≤ N) (hq : q ∈ J12a.band N 5) :
    0 ≤ gap N q ∧ gap N q ≤ 0.015 := by
  have h := Article169.Next75A18.limits hn (by decide : 5 < 16) hq
  norm_num [Range52.edge,Tables.edges,List.getD] at h
  unfold gap
  constructor <;> linarith only [h]

private theorem anchor (hr : r ∈ J12a.band N 0) :
    0 ≤ BN15.gap N r ∧ BN15.gap N r ≤ Xmax := by
  have h := BM19.band_size hr
  unfold ordinary at h
  unfold BN15.gap Xmax
  constructor <;> linarith only [h]

private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 5) :
    BN15.actual N r q ≤ (3.56214525001/11.49)/(0.228149+BN15.gap N r+gap N q) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have he : 0.228149+BN15.gap N r+gap N q = u := by unfold u BN15.gap gap; ring
  obtain ⟨ha,hb⟩ := anchor hr
  obtain ⟨hc,hd⟩ := side hn hq
  unfold Xmax at hb
  have hu : ordinary ≤ u := by unfold ordinary; linarith only [ha,hc,he]
  have hs : 0 < u*11.49 := by unfold ordinary at hu; linarith only [hu]
  have ht : u*11.49 ≤ 3.00023201 := by linarith only [he,hb,hd]
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hm : (N:ℝ) ^ u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (log r/log N + log q/log N) by rfl,rpow_sub h0,rpow_add h0,
      rpow_def_of_pos h0 (log r/log N),rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',exp_log hr0,exp_log hq0]
  have heps : 25000 * Mertens52.eps ≤ 1/10^14 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  have ht' := mul_le_mul_of_nonneg_right heps hs.le
  have h := (le_div_iff₀ hs).mp (Article169.Next75A14.upper hs ht)
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,he,
      show (3.56214525001/11.49)/u = 3.56214525001/(u*11.49) by
        have hp : 0 < u := by linarith only [hs]
        field_simp,
      le_div_iff₀ hs]
  linarith only [ht',h,ht]

private theorem point (hn : threshold ≤ N) (hz : z ∈ pairs N 5) :
    Panel74.residue N z ≤ 685/3396 ∧
    Panel74.residue N z * BN15.actual N z.1 z.2 ≤
      plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hx,hx'⟩ := anchor hr
  obtain ⟨hy,hy'⟩ := side hn hq
  have hm := major hx hx' hy hy'
  unfold Xmax at hx'
  let x := BN15.gap N z.1
  let y := gap N z.2
  have hn' : 0 ≤ 137/2400-x-y := by unfold x y; linarith only [hx',hy']
  have hd : 0 < 0.283-x := by unfold x; linarith only [hx']
  have hq' : 0 < 0.228149+x+y := by unfold x y; linarith only [hx,hy]
  have hp : Panel74.residue N z ≤ (137/2400-x-y)/(0.283-x) := by
    have hl : V04.size N z.2 < 0.2945 := by unfold gap at hy; linarith only [hy]
    refine max_le (div_nonneg hn' hd.le) ?_
    rw [R70A01.fee,R70A04.price,← sub_div,
      show 0.178 + V04.size N z.1 = 0.283-x by unfold x BN15.gap; ring]
    refine div_le_div_of_nonneg_right ?_ hd.le
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high x y BN15.gap gap
    rw [max_eq_left (sub_nonpos.mpr hl.le),max_eq_right (sub_nonneg.mpr hl.le),
        max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    exact le_of_eq (by ring)
  refine ⟨hp.trans ((div_le_iff₀ hd).mpr (by unfold x y; linarith only [hx,hy])),?_⟩
  refine (mul_le_mul hp (factor hn hr hq) (BN15.factor hn (by decide : 5 < 16) hr hq).1
    (div_nonneg hn' hd.le)).trans ?_
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos hd hq'),← mul_assoc]
  exact sub_nonneg.mp hm

private def term (N : ℕ) (z : ℕ × ℕ) :=
  (plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2)) *
    Z13.a z.1 * Z13.a z.2

def saving (N : ℕ) := ∑ z ∈ pairs N 5,
  curve (BN15.gap N z.1) (gap N z.2) * Z13.a z.1 * Z13.a z.2

theorem saving_nonneg (hn : threshold ≤ N) : 0 ≤ saving N := by
  refine sum_nonneg fun z hz => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨ha,hb⟩ := anchor hr
  obtain ⟨hc,hd⟩ := side hn hq
  exact mul_nonneg (mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) ha) (sub_nonneg.mpr hb))
    (mul_nonneg (mul_nonneg (by norm_num) hc) (sub_nonneg.mpr hd)))
    (Article169.BN15.local_pos hn hr)) (Article169.BN15.local_pos hn hq)

private abbrev err (N i : ℕ) := Article169.Next75A18.error N i
private abbrev W (N i : ℕ) := Article169.Next75A18.W N i
private abbrev X (N : ℕ) := Article169.Next75A18.X N
private def Y (N : ℕ) := ∑ p ∈ J12a.band N 5, gap N p * Z13.a p

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    (∑ z ∈ pairs N 5, Panel74.residue N z * BP03.orderedActual N z) ≤
      BE11.base N * (∑ z ∈ pairs N 5, term N z) + 685/3396 * err N 5 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [err,Article169.Next75A18.error,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hne := (mem_filter.mp hz).2
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hprice := Article169.R64A03.price_pair he pr pq hne hlev
  have ho := ((BP03.orderedActual_le_primeActual N z).trans
    (BP03.primeActual_le_actual N z)).trans (ha.trans (add_le_add hprice le_rfl))
  obtain ⟨hp,hm⟩ := point hn hz
  refine (mul_le_mul_of_nonneg_left ho (show 0 ≤ Panel74.residue N z from le_max_left _ _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Article169.BN15.local_pos hn hr))
    (Article169.BN15.local_pos hn hq)) hb
  exact le_trans (le_of_eq (by unfold Z13.a; ring)) h

private theorem integrate (N : ℕ) :
    (∑ z ∈ pairs N 5, term N z) + saving N =
      0.274091719849 * (W N 0 * W N 5) - 4.90780678723 * (X N * W N 5) -
      5.63265118531 * (W N 0 * Y N) + 24.53716794123 * (X N * Y N) := by
  unfold saving W X Y Article169.Next75A18.W Article169.Next75A18.X
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 5)]
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold term plane
  ring

private theorem estimate (hn : threshold ≤ N) :
    (∑ z ∈ pairs N 5, term N z) + saving N ≤ 0.003316126233 := by
  rw [integrate]
  have ha : 0.001738828923 ≤ X N := Article169.Next75A18.anchor hn
  have hb : 0.00071806393675 ≤ Y N := by
    have h := Article169.BN15.lower_moment hn (by decide : 5 < 16)
      (by norm_num : (0:ℚ) ≤ 0.16675)
    rw [show ((0.16675:ℚ):ℝ) = 0.16675 by norm_num,
      show Article169.BN15.moment 5 0.16675 = 2872255747/4000000000000 by decide +kernel] at h
    exact le_trans (by norm_num) h
  have h0 : 0.187682162 ≤ W N 0 ∧ W N 0 ≤ 0.187682164 := by
    have h := Article169.Next75A18.widths hn (by decide : 0 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold W <;> linarith only [h]
  have h5 : 0.094261253 ≤ W N 5 ∧ W N 5 ≤ 0.094261255 := by
    have h := Article169.Next75A18.widths hn (by decide : 5 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold W <;> linarith only [h]
  have hy : Y N ≤ 0.015 * W N 5 := by
    unfold Y W Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (side hn hp).2
      (Article169.BN15.local_pos hn hp)
  have ht := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 4.90780678723 * W N 5 - 24.53716794123 * Y N by linarith only [hy,h5])
  have hu := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 5.63265118531 * W N 0 - 24.53716794123 * 0.001738828923 by linarith only [h0])
  have hv := mul_nonneg (sub_nonneg.mpr h0.2)
    (show 0 ≤ 0.274091719849 * W N 5 - 5.63265118531 * 0.00071806393675 by linarith only [h5])
  linarith only [ht,hu,hv,h5.2]

private theorem sub (hn : threshold ≤ N) : strip N ⊆ pairs N 5 := by
  intro z hz
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  apply Article169.Side75A18.pair hn hp (by decide)
  · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
    exact hl
  · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
    exact hu

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    mass N + BE11.base N * saving N ≤
      0.003316126233 * BE11.base N + 685/3396 * err N 5 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hu : mass N ≤ (∑ z ∈ pairs N 5, Panel74.residue N z * BP03.orderedActual N z) :=
    sum_le_sum_of_subset_of_nonneg (sub hn) (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  linarith only [hu,sieve hn he,mul_le_mul_of_nonneg_left (estimate hn) hb]

/-- Distinct positive side labels are disjoint even after forgetting orientation.
This allows the old and new strips to share a single discrepancy budget. -/
private theorem errors (hn : threshold ≤ N) (he : Even N) :
    err N 3 + err N 4 + err N 5 ≤ 3 * totalErr N := by
  let S : Finset ℕ := {3,4,5}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have hd : (↑S : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i ha j hb hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (hi i ha).1 ht
    have b := Article169.R70A13.bag_label hn (hi j hb).1 ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ S.biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (hi i hj).1 ht⟩
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (hi i hj).1 ht
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = err N i := by
    rw [bag,sum_image (pair_inj (hi i h).2)]
    rfl
  rw [sum_biUnion hd,sum_congr rfl heq] at h
  simp [S] at h
  linarith only [h]

private theorem ep (N i : ℕ) : 0 ≤ err N i := sum_nonneg fun _ _ => abs_nonneg _

theorem curved (hn : threshold ≤ N) (he : Even N) :
    mass N + BE11.base N * saving N ≤
      0.003316126233 * BE11.base N + 685/1132 * totalErr N := by
  linarith only [raw hn he,errors hn he,ep N 3,ep N 4]

/-- Bound the quadratic moment from below by nesting equally spaced
intervals about a fixed midpoint. The annular layers have positive mass. -/
private def box (N : ℕ) (c w : ℝ) :=
  (primes (Cut.z N (c+w)) \ primes (Cut.z N (c-w))).filter fun p => ¬ p ∣ N

private def quad (N : ℕ) (c w : ℝ) :=
  ∑ p ∈ box N c w, (w^2 - (V04.size N p - c)^2) * Z13.a p

private theorem qstep (hn : threshold ≤ N) {c w v : ℝ} (hw : 0 ≤ w)
    (h : w ≤ v) (ha : 0.01 ≤ c-v) (hb : c+v ≤ 1) :
    c * quad N c w + (v^2-w^2)*(2*w-c*(2/10^12)) ≤ c * quad N c v := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hc : 0 < c := by linarith
  have hlo : 0.01 ≤ c-w := by linarith
  have hg := BD11.interval_lower hn hlo (by linarith : c-w ≤ c+w) (by linarith)
  have hlt : w/c < 1 := (div_lt_one hc).mpr (by linarith)
  have hl := sum_range_le_log_div (div_nonneg hw hc.le) hlt 1
  rw [show (1+w/c)/(1-w/c) = (c+w)/(c-w) by
    field_simp] at hl
  norm_num only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at hl
  have hmass : 2*w-c*(2/10^12) ≤ c * (∑ p ∈ box N c w, Z13.a p) := by
    have hs := mul_le_mul_of_nonneg_left (show 2*(w/c)-2/10^12 ≤
      (∑ p ∈ box N c w, Z13.a p) from
      le_trans (sub_le_sub_right (show 2*(w/c) ≤ log ((c+w)/(c-w)) by linarith only [hl]) _) hg) hc.le
    rw [mul_sub, mul_left_comm c 2, mul_div_cancel₀ _ hc.ne'] at hs
    exact hs
  have mono : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hm : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  have hin : box N c w ⊆ box N c v := by
    intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hl'⟩ := mem_sdiff.mp hs
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm (mono (by linarith)) hu,
      fun ht => hl' (hm (mono (by linarith)) ht)⟩,hd⟩
  have hpos (p : ℕ) (hp : p ∈ box N c v) :
      0 ≤ (v^2 - (V04.size N p - c)^2) * Z13.a p := by
    obtain ⟨hu,hl'⟩ := mem_sdiff.mp (mem_filter.mp hp).1
    obtain ⟨hp',hpr⟩ := mem_filter.mp hu
    have hlo' : c-v ≤ V04.size N p := le_of_not_gt fun h =>
      hl' (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hpr).mpr h),hpr⟩)
    have hhi' := (Article169.BP11.cut_iff hn hpr).mp (mem_range.mp hp')
    change V04.size N p < c+v at hhi'
    refine mul_nonneg (sub_nonneg.mpr ?_) (div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast hpr.one_le)))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo') (sub_nonneg.mpr hhi'.le)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass
    (sub_nonneg.mpr (pow_le_pow_left₀ hw h 2)))) ?_
  rw [mul_left_comm (v^2-w^2),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  unfold quad
  rw [mul_sum,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hin (fun p hp _ => hpos p hp))
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

/-- A discrete lower bound for the quadratic moment. No approximation
to the distribution of primes beyond BD11.interval_lower is used. -/
private theorem qbound (hn : threshold ≤ N) (c d : ℝ) (hd : 0 ≤ d) (n : ℕ)
    (ha : 0.01 ≤ c-n*d) (hb : c+n*d ≤ 1) :
    (2/3)*((n:ℝ)^3-n)*d^3-c*(2/10^12)*(n*d)^2 ≤ c * quad N c (n*d) := by
  induction n with
  | zero =>
    simp [quad,box]
  | succ n ih =>
    push_cast at ha hb ⊢
    have h := ih (by linarith only [ha,hd]) (by linarith only [hb,hd])
    have ht := qstep hn (show 0 ≤ (n:ℝ)*d by positivity)
      (show (n:ℝ)*d ≤ (n+1)*d by linarith only [hd]) ha hb
    linarith only [ht,h,mul_nonneg hd (sq_nonneg ((n:ℝ)*d))]

private def Qx (N : ℕ) :=
  ∑ p ∈ J12a.band N 0, BN15.gap N p * (Xmax - BN15.gap N p) * Z13.a p
private def Qy (N : ℕ) :=
  ∑ p ∈ J12a.band N 5, gap N p * (0.015 - gap N p) * Z13.a p

private theorem lowerX (hn : threshold ≤ N) : 0.000005034533828 ≤ Qx N := by
  let c : ℝ := (0.105 + 100/1149)/2
  let d : ℝ := (0.105 - 100/1149)/200000
  have h := qbound hn c d (by norm_num [d]) 100000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Qx N = quad N c (↑(100000:ℕ)*d) := by
    rw [Qx,quad,box,BD11.band_eq hn (by decide : 0 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(100000:ℕ)*d = Range52.edge (0+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(100000:ℕ)*d = Range52.edge 0 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold BN15.gap Xmax c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

private theorem lowerY (hn : threshold ≤ N) : 0.000001766091051 ≤ Qy N := by
  let c : ℝ := 0.15925
  let d : ℝ := 0.015/200000
  have h := qbound hn c d (by norm_num [d]) 100000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Qy N = quad N c (↑(100000:ℕ)*d) := by
    rw [Qy,quad,box,BD11.band_eq hn (by decide : 5 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(100000:ℕ)*d = Range52.edge (5+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(100000:ℕ)*d = Range52.edge 5 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold gap c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

theorem saving_lower (hn : threshold ≤ N) : 0.000007962939 ≤ saving N := by
  have eq : saving N = 2.95 * (Qx N * W N 5) + 19.8 * (W N 0 * Qy N) := by
    unfold saving Qx Qy W Article169.Next75A18.W
    rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 5)]
    simp only [sum_product,sum_mul_sum]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
    unfold curve
    ring
  have hl := BD11.band_numeric hn (by decide : 5 < 16)
  norm_num [BL09.width,List.getD] at hl
  have h5 : 0.094261253 ≤ W N 5 := by
    change 0.094261253 ≤ ∑ p ∈ J12a.band N 5, 1/((p:ℝ)-1)
    simp only [one_div]
    linarith only [hl]
  have h0 : 0.187682162 ≤ W N 0 := BD11.band0 hn
  have hx := mul_le_mul (lowerX hn) h5 (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.000005034533828).trans (lowerX hn))
  have hy := mul_le_mul h0 (lowerY hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.187682162).trans h0)
  rw [eq]
  linarith only [hx,hy]

theorem shared (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.003308163294 * BE11.base N + 685/1132 * totalErr N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [curved hn he,mul_le_mul_of_nonneg_left (saving_lower hn) hbase]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.042683090600831 * H N + 685/1132 * totalErr N := by
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [shared hn he,hbase,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → mass N < 0.042683090600831 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [shared hn he,hbase,hu,P13.hpos (above hn)]

open Next75A18 (tailFrom)

theorem split (N : ℕ) :
    tailFrom N 0.15175 = mass N + tailFrom N 0.16675 := by
  unfold tailFrom mass strip
  rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < 0.16675),
      filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.15175 ≤ 0.042683090600831 * H N + 685/1132 * totalErr N +
      tailFrom N 0.16675 := by
  rw [split]
  exact add_le_add (analytic hn he) le_rfl

/-- Keep the discrepancy in bands 3 and 4 separate until summing with band 5. -/
private theorem previous (hn : threshold ≤ N) (he : Even N) :
    Next75A18.mass N ≤ 0.002402192351 * BE11.base N + 505/3396 * (err N 3 + err N 4) := by
  have h3 : (Next75A18.strip N).filter (fun z => V04.size N z.2 < 0.14275) ⊆ pairs N 3 := by
    intro z hz
    obtain ⟨hs,hu⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  have h4 : (Next75A18.strip N).filter (fun z => ¬ V04.size N z.2 < 0.14275) ⊆ pairs N 4 := by
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  rw [Next75A18.mass,← sum_filter_add_sum_filter_not (Next75A18.strip N) (fun z => V04.size N z.2 < 0.14275)]
  refine (add_le_add (Article169.Next75A18.restricted hn he (Or.inl rfl) h3)
    (Article169.Next75A18.restricted hn he (Or.inr rfl) h4)).trans ?_
  norm_num [Article169.Next75A18.bound,err]
  exact le_of_eq (by ring)

/-- A single 685/1132 loss covers all three bands, not a separate
loss on each of the two sides of 0.15175. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    Next75A18.mass N + mass N ≤ 0.005710355645 * BE11.base N +
      685/1132 * totalErr N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [previous hn he,raw hn he,errors hn he,ep N 3,ep N 4,
    mul_le_mul_of_nonneg_left (saving_lower hn) hbase]

theorem combined_upper (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.1345 ≤ 0.073677024287333 * H N + 685/1132 * totalErr N +
      tailFrom N 0.16675 := by
  rw [Next75A18.split,split]
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [combined hn he,hbase,P13.hpos (above hn)]

theorem panel_tail (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N + Next75A01.missed N 0.1345 ≤
      0.084829064287333 * H N + 1101/1132 * totalErr N + tailFrom N 0.16675 := by
  have eq : Panel74.tail N = Next75A01.joint N 0.1345 + tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg₂ (· + ·) rfl (sum_congr ?_ (fun _ _ => rfl))
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  linarith only [eq,Next75A01.joint_saved hn he,combined_upper hn he]

def remaining (N : ℕ) := R66A12.bill N (R70A04.price N) + tailFrom N 0.16675 -
  Panel74.surplus N - Next75A01.missed N 0.1345

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.535563331613584 * H N + 0.628453822193705 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547 + 1101/1132) * totalErr N - remaining N <
        (D b N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  unfold remaining
  linarith only [Next75A14.rank_floor hn he, Rank70.debit_le hn, Panel74.priced hn he,
    Refund74.analytic hn he,panel_tail hn he]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    0.535563331613583 * H N - remaining N < (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  linarith only [count hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170),
    hu,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms saving_lower
#print axioms shared
#print axioms analytic
#print axioms eventual
#print axioms combined
#print axioms combined_upper
#print axioms panel_tail
#print axioms count
#print axioms eventual_count
end Article169.A76N03
