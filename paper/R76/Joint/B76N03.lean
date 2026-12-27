import A76N03
import A76N11

/-! Side label 7 covers [0.18375,0.1953125). Both curvature coefficients
vary across the other coordinate. Their mixed moments are retained
until the final monotone estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.B76N03
open Finset Filter Real Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A18.pair from Side75A18
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R70A13.bag_label from R70A13
open private Article169.BN15.lower_moment Article169.BN15.moment
  Article169.BN15.param Article169.BN15.gap_bounds Article169.BN15.local_pos from Route58.N15
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.R64A03.price_pair from R64A03
open private Article169.Next75A18.limits Article169.Next75A18.anchor Article169.Next75A18.X
  Article169.Next75A18.W Article169.Next75A18.widths Article169.Next75A18.error
  from Next75A18
open private Article169.A76N03.qbound Article169.A76N03.quad Article169.A76N03.box
  Article169.A76N03.lowerX Article169.A76N03.Qx Article169.A76N03.Xmax from A76N03
attribute [local irreducible] Mertens52.eps
variable {N i r q : ℕ} {z : ℕ × ℕ}

def strip (N : ℕ) := (panel N).filter fun z =>
  0.18375 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.1953125

def mass (N : ℕ) := ∑ z ∈ strip N, Panel74.residue N z * BP03.orderedActual N z

def missed (N : ℕ) :=
  ∑ z ∈ strip N, residue N z * (Anchor57.actual N z - BP03.orderedActual N z)

private def Xmax : ℝ := 0.105 - 100/1149
private def gap (N q : ℕ) : ℝ := 0.1953125 - V04.size N q
private def plane (x y : ℝ) : ℝ :=
  0.47008915386333 - 5.91039174368236*x - 7.41453154737398*y + 40.11723356924*x*y

def curve (x y : ℝ) : ℝ :=
  (13.01875 - 300*y)*x*(Xmax-x) + (29.215 + 270*(Xmax-x))*y*(0.0115625-y)

private def diff (x y : ℝ) : ℝ :=
  (plane x y - curve x y)*(0.283-x)*(0.1995865+x+y) -
  (4111/48000-x-y)*(3.56214520001/11.49)

/-- Endpoint polynomials in the anchor gap. The basis used below is
1, x, X-x, x(X-x), x(X-x)^2, x(X-x)^3. -/
private theorem major {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Xmax)
    (hy : 0 ≤ y) (hy' : y ≤ 0.0115625) : 0 ≤ diff x y := by
  have hg := sub_nonneg.mpr hx'
  have h0 : 0 ≤ diff x 0 ∧ 0 ≤ diff x 0.0115625 := by
    unfold Xmax at hx' hg
    unfold diff plane curve Xmax
    constructor <;> linarith only [hx,hg,mul_nonneg hx hg,
      mul_nonneg hx (sq_nonneg (0.105 - 100/1149 - x)),
      mul_nonneg hx (pow_nonneg hg 3)]
  have hl : 0 ≤ 7.41453154737398 - 40.11723356924*x - 300*x*(Xmax-x) -
      (29.215+270*(Xmax-x))*(0.1995865+x+y) := by
    have hd := mul_nonneg (sub_nonneg.mpr hy') hg
    unfold Xmax at hd hg ⊢
    linarith only [hd,sub_nonneg.mpr hy',hg,sq_nonneg (0.105-100/1149-x)]
  have hs : 0 ≤ 0.283-x := by unfold Xmax at hx'; linarith only [hx']
  have hp := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) (mul_nonneg hs hl)
  have hk := add_nonneg (mul_nonneg (sub_nonneg.mpr hy') h0.1) (mul_nonneg hy h0.2)
  unfold diff plane curve at hk ⊢
  linarith only [hk,hp]

private theorem side (hn : threshold ≤ N) (hq : q ∈ J12a.band N 7) :
    0 ≤ gap N q ∧ gap N q ≤ 0.0115625 := by
  have h := Article169.Next75A18.limits hn (by decide : 7 < 16) hq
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
    (hq : q ∈ J12a.band N 7) :
    BN15.actual N r q ≤ (3.56214520001/11.49)/(0.1995865+BN15.gap N r+gap N q) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have he : 0.1995865+BN15.gap N r+gap N q = u := by unfold u BN15.gap gap; ring
  obtain ⟨ha,hb⟩ := anchor hr
  obtain ⟨hc,hd⟩ := side hn hq
  unfold Xmax at hb
  have hu : ordinary ≤ u := by unfold ordinary; linarith only [ha,hc,he]
  have hs : 0 < u*11.49 := by unfold ordinary at hu; linarith only [hu]
  have ht : u*11.49 ≤ 3 := by linarith only [he,hb,hd]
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
  have h := (le_div_iff₀ hs).mp (show buchstabF cBuchstab (u*11.49) ≤
      3.5621452/(u*11.49) by
    rw [buchstabF_on_zero_three _ hs ht]
    exact div_le_div_of_nonneg_right BP15.constant_upper hs.le)
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,he,
      show (3.56214520001/11.49)/u = 3.56214520001/(u*11.49) by
        have hp : 0 < u := by linarith only [hs]
        field_simp,
      le_div_iff₀ hs]
  linarith only [ht',h,ht]

private theorem point (hn : threshold ≤ N) (hz : z ∈ pairs N 7) :
    Panel74.residue N z ≤ 4111/13584 ∧
    Panel74.residue N z * BN15.actual N z.1 z.2 ≤
      plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hx,hx'⟩ := anchor hr
  obtain ⟨hy,hy'⟩ := side hn hq
  have hm := major hx hx' hy hy'
  unfold Xmax at hx'
  let x := BN15.gap N z.1
  let y := gap N z.2
  have hn' : 0 ≤ 4111/48000-x-y := by unfold x y; linarith only [hx',hy']
  have hd : 0 < 0.283-x := by unfold x; linarith only [hx']
  have hq' : 0 < 0.1995865+x+y := by unfold x y; linarith only [hx,hy]
  have hp : Panel74.residue N z ≤ (4111/48000-x-y)/(0.283-x) := by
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
  refine (mul_le_mul hp (factor hn hr hq) (BN15.factor hn (by decide : 7 < 16) hr hq).1
    (div_nonneg hn' hd.le)).trans ?_
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos hd hq'),← mul_assoc]
  exact sub_nonneg.mp hm

private def term (N : ℕ) (z : ℕ × ℕ) :=
  (plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2)) *
    Z13.a z.1 * Z13.a z.2

def saving (N : ℕ) := ∑ z ∈ pairs N 7,
  curve (BN15.gap N z.1) (gap N z.2) * Z13.a z.1 * Z13.a z.2

private abbrev W (N i : ℕ) := Article169.Next75A18.W N i
private abbrev X (N : ℕ) := Article169.Next75A18.X N
private def Y (N : ℕ) := ∑ p ∈ J12a.band N 7, gap N p * Z13.a p

theorem strip_sub (hn : threshold ≤ N) : strip N ⊆ pairs N 7 := by
  intro z hz
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  apply Article169.Side75A18.pair hn hp (by decide)
  · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
    exact hl
  · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
    exact hu

theorem missed_nonneg (N : ℕ) : 0 ≤ missed N :=
  sum_nonneg fun z _ ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))

theorem actual_eq (N : ℕ) :
    mass N + missed N = ∑ z ∈ strip N, residue N z * Anchor57.actual N z := by
  rw [mass,missed,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Weighted discrepancy on the actual keys, available before aggregation. -/
def localError (N : ℕ) :=
  ∑ z ∈ strip N, residue N z * Article169.BM15.discrepancy N {z.1,z.2}

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    mass N + missed N ≤ BE11.base N * (∑ z ∈ pairs N 7, term N z) + localError N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [actual_eq]
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N, term N z) + localError N)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn) ?_) hb) le_rfl)
  · rw [localError,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    have hm := strip_sub hn hz
    have hx := hm
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hne := (mem_filter.mp hx).2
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
      rw [add_comm,← sub_le_iff_le_add]
      exact le_abs_self _
    have hp := Article169.R64A03.price_pair he pr pq hne hlev
    refine (mul_le_mul_of_nonneg_left (ha.trans (add_le_add hp le_rfl))
      (show 0 ≤ residue N z from le_max_left _ _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (point hn hm).2 (Article169.BN15.local_pos hn hr))
      (Article169.BN15.local_pos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr))
      (Article169.BN15.local_pos hn hq)
    exact (mul_nonneg (le_max_left _ _) (BN15.factor hn (by decide : 7 < 16) hr hq).1).trans
      (point hn hz).2

def bandError (N : ℕ) := ∑ t ∈ bag N 7, Article169.BM15.discrepancy N t

theorem band_error (hn : threshold ≤ N) (he : Even N) :
    bandError N ≤ 3 * totalErr N := by
  rw [show (3:ℝ) = 1+2 by norm_num]
  exact BM17.mixed_abs_sum (D := BE07.radius N) hn
    (fun _ ht ↦ ⟨[0,7],BM06.eligible hn (by decide : 7 < 16) ht⟩)
    (fun _ ht ↦ BM15.support hn (by decide : 7 < 16) ht) true (by norm_num)
    (fun _ _ ↦ BL04.beta hn he _)

private theorem local_le (hn : threshold ≤ N) :
    localError N ≤ (4111/13584) * bandError N := by
  rw [bandError,bag,sum_image (pair_inj (by decide : 7 ≠ 0)),mul_sum]
  have h : (0:ℝ) ≤ (4111/13584) := by norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (strip_sub hn) (fun _ _ _ ↦ mul_nonneg h (abs_nonneg _)))
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (point hn (strip_sub hn hz)).1
    (abs_nonneg _)

private theorem integrate (N : ℕ) :
    (∑ z ∈ pairs N 7, term N z) + saving N =
      0.47008915386333 * (W N 0 * W N 7) - 5.91039174368236 * (X N * W N 7) -
      7.41453154737398 * (W N 0 * Y N) + 40.11723356924 * (X N * Y N) := by
  unfold saving W X Y Article169.Next75A18.W Article169.Next75A18.X
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 7)]
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold term plane
  ring

private def Qy (N : ℕ) :=
  ∑ p ∈ J12a.band N 7, gap N p * (0.0115625 - gap N p) * Z13.a p

private theorem lowerY (hn : threshold ≤ N) : 0.000000679662274 ≤ Qy N := by
  let c : ℝ := 0.18953125
  let d : ℝ := 0.0115625/200000
  have h := Article169.A76N03.qbound hn c d (by norm_num [d]) 100000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Qy N = Article169.A76N03.quad N c (↑(100000:ℕ)*d) := by
    rw [Qy,Article169.A76N03.quad,Article169.A76N03.box,BD11.band_eq hn (by decide : 7 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(100000:ℕ)*d = Range52.edge (7+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(100000:ℕ)*d = Range52.edge 7 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold gap c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

private abbrev Qx (N : ℕ) := Article169.A76N03.Qx N

private theorem mixed (N : ℕ) :
    saving N =
      (13.01875 * (Qx N * W N 7) - 300 * (Qx N * Y N)) +
      ((29.215+270*Xmax) * (W N 0 * Qy N) - 270 * (X N * Qy N)) := by
  unfold saving Qx Qy Article169.A76N03.Qx W X Y Article169.Next75A18.W Article169.Next75A18.X
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 7)]
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold curve Xmax Article169.A76N03.Xmax
  ring

private theorem estimate (hn : threshold ≤ N) :
    (∑ z ∈ pairs N 7, term N z) ≤ 0.0042783206818783 := by
  have ha : 0.001738828923 ≤ X N := Article169.Next75A18.anchor hn
  have hb : 0.00035638671775 ≤ Y N := by
    have h := Article169.BN15.lower_moment hn (by decide : 7 < 16)
      (by norm_num : (0:ℚ) ≤ 0.1953125)
    rw [show ((0.1953125:ℚ):ℝ) = 0.1953125 by norm_num,
      show Article169.BN15.moment 7 0.1953125 = 1425546871/4000000000000 by decide +kernel] at h
    exact le_trans (by norm_num) h
  have h0 : 0.187682162 ≤ W N 0 ∧ W N 0 ≤ 0.187682164 := by
    have h := Article169.Next75A18.widths hn (by decide : 0 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold W <;> linarith only [h]
  have h7 : 0.061024700 ≤ W N 7 ∧ W N 7 ≤ 0.061024702 := by
    have h := Article169.Next75A18.widths hn (by decide : 7 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold W <;> linarith only [h]
  have hy : Y N ≤ 0.0115625 * W N 7 := by
    unfold Y W Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (side hn hp).2
      (Article169.BN15.local_pos hn hp)
  have hx : X N ≤ Xmax * W N 0 := by
    unfold X W Article169.Next75A18.X Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (anchor hp).2
      (Article169.BN15.local_pos hn hp)
  have sx := mul_le_mul_of_nonneg_right
    (show 0.000005034533828 ≤ Qx N from Article169.A76N03.lowerX hn)
    (show 0 ≤ 13.01875 * W N 7 - 300 * Y N by linarith only [hy,h7])
  have sy := mul_le_mul_of_nonneg_right (lowerY hn)
    (show 0 ≤ (29.215+270*Xmax) * W N 0 - 270 * X N by linarith only [hx,h0])
  have ht := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 5.91039174368236 * W N 7 - 40.11723356924 * Y N -
      270*0.000000679662274 by linarith only [hy,h7])
  have hu := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 7.41453154737398 * W N 0 - 40.11723356924 * 0.001738828923 -
      300*0.000005034533828 by linarith only [h0])
  have hv := mul_nonneg (sub_nonneg.mpr h0.2)
    (show 0 ≤ 0.47008915386333 * W N 7 - 7.41453154737398 * 0.00035638671775 -
      (29.215+270*Xmax) * 0.000000679662274 by unfold Xmax; linarith only [h7])
  have hm := mixed N
  unfold Xmax at hm sy hv
  linarith only [integrate N,hm,sx,sy,ht,hu,hv,h7.2]

theorem exact_price (hn : threshold ≤ N) (he : Even N) :
    mass N + missed N ≤ 0.0042783206818783 * BE11.base N + localError N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [sieve hn he,mul_le_mul_of_nonneg_left (estimate hn) hb]

theorem shared (hn : threshold ≤ N) (he : Even N) :
    mass N + missed N ≤ 0.0042783206818783 * BE11.base N + 4111/13584 * bandError N :=
  (exact_price hn he).trans (add_le_add le_rfl (local_le hn))

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    mass N + missed N ≤ 0.055200403684795 * H N + 4111/4528 * totalErr N := by
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [shared hn he,band_error hn he,hbase,P13.hpos (above hn)]

open Next75A18 (tailFrom)

theorem split (N : ℕ) :
    tailFrom N 0.18375 = mass N + tailFrom N 0.1953125 := by
  unfold tailFrom mass strip
  rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < 0.1953125),
      filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

theorem tail_saved (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.18375 + missed N ≤ 0.055200403684795 * H N +
      4111/4528 * totalErr N + tailFrom N 0.1953125 := by
  linarith only [split N,analytic hn he]

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.18375 ≤ 0.055200403684795 * H N +
      4111/4528 * totalErr N + tailFrom N 0.1953125 := by
  linarith only [tail_saved hn he,missed_nonneg N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    tailFrom N 0.18375 + missed N < 0.055200403684795 * H N + tailFrom N 0.1953125 := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [split N,shared hn he,band_error hn he,hbase,hu,P13.hpos (above hn)]

#print axioms exact_price
#print axioms tail_upper
#print axioms eventual

open private Article169.A76N03.previous Article169.A76N03.raw
  Article169.A76N03.err Article169.A76N03.ep from A76N03

private abbrev err (N i : ℕ) := Article169.A76N03.err N i

/-- One discrepancy budget for all labels from 3 through 7. -/
private theorem errors (hn : threshold ≤ N) (he : Even N) :
    err N 3 + err N 4 + err N 5 + err N 6 + err N 7 ≤ 3 * totalErr N := by
  let S : Finset ℕ := {3,4,5,6,7}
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

private theorem joint_errors (hn : threshold ≤ N) (he : Even N) :
    err N 3 + err N 4 + err N 5 + A76N11.bandError N + bandError N ≤ 3 * totalErr N := by
  rw [A76N11.bandError,bandError,bag,bag,sum_image (pair_inj (by decide : 6 ≠ 0)),
    sum_image (pair_inj (by decide : 7 ≠ 0))]
  exact errors hn he

theorem combined (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.1345 + A76N11.missed N true + missed N ≤
      0.0150786888365983 * BE11.base N + 4111/4528 * totalErr N +
      tailFrom N 0.1953125 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have hj := joint_errors hn he
  unfold err at hj
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,split]
  linarith only [Article169.A76N03.previous hn he,Article169.A76N03.raw hn he,
    mul_le_mul_of_nonneg_left (A76N03.saving_lower hn) hb,A76N11.full_shared hn he,
    shared hn he,hj,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5,h6]

theorem combined_upper (hn : threshold ≤ N) (he : Even N) :
    tailFrom N 0.1345 + A76N11.missed N true + missed N ≤
      0.194550566146951 * H N + 4111/4528 * totalErr N + tailFrom N 0.1953125 := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [combined hn he,hb,P13.hpos (above hn)]

theorem eventual_tail : ∀ᶠ N : ℕ in atTop, Even N →
    tailFrom N 0.18375 < 0.055200403684795 * H N + tailFrom N 0.1953125 := by
  filter_upwards [eventual] with N h he
  linarith only [h he,missed_nonneg N]

theorem eventual_combined : ∀ᶠ N : ℕ in atTop, Even N →
    tailFrom N 0.1345 + A76N11.missed N true + missed N <
      0.194550566146951 * H N + tailFrom N 0.1953125 := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [combined hn he,hbase,hu,P13.hpos (above hn)]

#print axioms combined_upper
#print axioms eventual_tail
#print axioms eventual_combined
end Article169.B76N03
