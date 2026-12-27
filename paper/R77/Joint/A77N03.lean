import Middle76

/-! Joint price for both middle-left strips. Integrate the exact increments
in the nested intervals, retain the ordered-quotient rebates, and spend
one discrepancy budget over all the disjoint positive labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A77N03
open Finset Filter Real Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.A76N03.quad Article169.A76N03.qstep Article169.A76N03.box
  Article169.A76N03.Qx Article169.A76N03.Xmax Article169.A76N03.Qy
  Article169.A76N03.gap Article169.A76N03.W Article169.A76N03.raw
  Article169.A76N03.previous Article169.A76N03.err Article169.A76N03.ep from A76N03
open private Article169.BN15.lower_moment Article169.BN15.moment
  Article169.BN15.local_pos from Route58.N15
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.Next75A18.anchor Article169.Next75A18.X Article169.Next75A18.W
  Article169.Next75A18.widths Article169.Next75A18.error from Next75A18
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.R70A13.bag_label from R70A13
open private Article169.BP11.cut_iff from Route59.P11
attribute [local irreducible] Mertens52.eps
variable {N i r q : ℕ} {z : ℕ × ℕ}

/-- Exact sum of 2*j*((j+1)^2-j^2) for j from 0 through n-1. -/
private theorem qbound (hn : threshold ≤ N) (c d : ℝ) (hd : 0 ≤ d) (n : ℕ)
    (ha : 0.01 ≤ c-n*d) (hb : c+n*d ≤ 1) :
    (1/3)*(n:ℝ)*(n-1)*(4*n+1)*d^3-c*(2/10^12)*(n*d)^2 ≤ c * Article169.A76N03.quad N c (n*d) := by
  induction n with
  | zero =>
    simp [Article169.A76N03.quad,Article169.A76N03.box]
  | succ n ih =>
    push_cast at ha hb ⊢
    have h := ih (by linarith only [ha,hd]) (by linarith only [hb,hd])
    have ht := Article169.A76N03.qstep hn (show 0 ≤ (n:ℝ)*d by positivity)
      (show (n:ℝ)*d ≤ (n+1)*d by linarith only [hd]) ha hb
    linarith only [ht,h]

private theorem lowerX (hn : threshold ≤ N) : 0.000010069067651 ≤ Article169.A76N03.Qx N := by
  let c : ℝ := (0.105 + 100/1149)/2
  let d : ℝ := (0.105 - 100/1149)/2000000000
  have h := qbound hn c d (by norm_num [d]) 1000000000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Article169.A76N03.Qx N = Article169.A76N03.quad N c (↑(1000000000:ℕ)*d) := by
    rw [Article169.A76N03.Qx,Article169.A76N03.quad,Article169.A76N03.box,BD11.band_eq hn (by decide : 0 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(1000000000:ℕ)*d = Range52.edge (0+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(1000000000:ℕ)*d = Range52.edge 0 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold BN15.gap Article169.A76N03.Xmax c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

private theorem lowerY (hn : threshold ≤ N) : 0.000003532182100 ≤ Article169.A76N03.Qy N := by
  let c : ℝ := 0.15925
  let d : ℝ := 0.015/2000000000
  have h := qbound hn c d (by norm_num [d]) 1000000000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Article169.A76N03.Qy N = Article169.A76N03.quad N c (↑(1000000000:ℕ)*d) := by
    rw [Article169.A76N03.Qy,Article169.A76N03.quad,Article169.A76N03.box,BD11.band_eq hn (by decide : 5 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(1000000000:ℕ)*d = Range52.edge (5+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(1000000000:ℕ)*d = Range52.edge 5 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold Article169.A76N03.gap c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

theorem fifth_saving (hn : threshold ≤ N) : 0.0000159258786 ≤ Article169.A76N03.saving N := by
  have eq : Article169.A76N03.saving N = 2.95 * (Article169.A76N03.Qx N * Article169.A76N03.W N 5) + 19.8 * (Article169.A76N03.W N 0 * Article169.A76N03.Qy N) := by
    unfold Article169.A76N03.saving Article169.A76N03.Qx Article169.A76N03.Qy Article169.A76N03.W Article169.Next75A18.W
    rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 5)]
    simp only [sum_product,sum_mul_sum]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
    unfold Article169.A76N03.curve
    ring
  have hl := BD11.band_numeric hn (by decide : 5 < 16)
  norm_num [BL09.width,List.getD] at hl
  have h5 : 0.094261253 ≤ Article169.A76N03.W N 5 := by
    change 0.094261253 ≤ ∑ p ∈ J12a.band N 5, 1/((p:ℝ)-1)
    simp only [one_div]
    linarith only [hl]
  have h0 : 0.187682162 ≤ Article169.A76N03.W N 0 := BD11.band0 hn
  have hx := mul_le_mul (lowerX hn) h5 (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.000010069067651).trans (lowerX hn))
  have hy := mul_le_mul h0 (lowerY hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.187682162).trans h0)
  rw [eq]
  linarith only [hx,hy]


open private Article169.B76N03.W Article169.B76N03.X Article169.B76N03.Y
  Article169.B76N03.Qx Article169.B76N03.Xmax Article169.B76N03.Qy
  Article169.B76N03.gap Article169.B76N03.term Article169.B76N03.integrate
  Article169.B76N03.mixed Article169.B76N03.sieve Article169.B76N03.local_le
  Article169.B76N03.anchor Article169.B76N03.side from B76N03

namespace Seventh
theorem lowerY (hn : threshold ≤ N) : 0.000001359324547 ≤ Article169.B76N03.Qy N := by
  let c : ℝ := 0.18953125
  let d : ℝ := 0.0115625/2000000000
  have h := qbound hn c d (by norm_num [d]) 1000000000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Article169.B76N03.Qy N = Article169.A76N03.quad N c (↑(1000000000:ℕ)*d) := by
    rw [Article169.B76N03.Qy,Article169.A76N03.quad,Article169.A76N03.box,BD11.band_eq hn (by decide : 7 < 16)]
    refine sum_congr ?_ fun p _ => ?_
    · rw [show c + ↑(1000000000:ℕ)*d = Range52.edge (7+1) by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD],
          show c - ↑(1000000000:ℕ)*d = Range52.edge 7 by
            norm_num [c,d,Range52.edge,Tables.edges,List.getD]]
    · unfold Article169.B76N03.gap c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

private theorem estimate (hn : threshold ≤ N) :
    (∑ z ∈ pairs N 7, Article169.B76N03.term N z) ≤ 0.004270832767496 := by
  have ha : 0.001738828923 ≤ Article169.B76N03.X N := Article169.Next75A18.anchor hn
  have hb : 0.00035638671775 ≤ Article169.B76N03.Y N := by
    have h := Article169.BN15.lower_moment hn (by decide : 7 < 16)
      (by norm_num : (0:ℚ) ≤ 0.1953125)
    rw [show ((0.1953125:ℚ):ℝ) = 0.1953125 by norm_num,
      show Article169.BN15.moment 7 0.1953125 = 1425546871/4000000000000 by decide +kernel] at h
    exact le_trans (by norm_num) h
  have h0 : 0.187682162 ≤ Article169.B76N03.W N 0 ∧ Article169.B76N03.W N 0 ≤ 0.187682164 := by
    have h := Article169.Next75A18.widths hn (by decide : 0 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold Article169.B76N03.W <;> linarith only [h]
  have h7 : 0.061024700 ≤ Article169.B76N03.W N 7 ∧ Article169.B76N03.W N 7 ≤ 0.061024702 := by
    have h := Article169.Next75A18.widths hn (by decide : 7 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold Article169.B76N03.W <;> linarith only [h]
  have hy : Article169.B76N03.Y N ≤ 0.0115625 * Article169.B76N03.W N 7 := by
    unfold Article169.B76N03.Y Article169.B76N03.W Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (Article169.B76N03.side hn hp).2
      (Article169.BN15.local_pos hn hp)
  have hx : Article169.B76N03.X N ≤ Article169.B76N03.Xmax * Article169.B76N03.W N 0 := by
    unfold Article169.B76N03.X Article169.B76N03.W Article169.Next75A18.X Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (Article169.B76N03.anchor hp).2
      (Article169.BN15.local_pos hn hp)
  have sx := mul_le_mul_of_nonneg_right
    (show 0.000010069067651 ≤ Article169.B76N03.Qx N from lowerX hn)
    (show 0 ≤ 13.01875 * Article169.B76N03.W N 7 - 300 * Article169.B76N03.Y N by linarith only [hy,h7])
  have sy := mul_le_mul_of_nonneg_right (lowerY hn)
    (show 0 ≤ (29.215+270*Article169.B76N03.Xmax) * Article169.B76N03.W N 0 - 270 * Article169.B76N03.X N by linarith only [hx,h0])
  have ht := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 5.91039174368236 * Article169.B76N03.W N 7 - 40.11723356924 * Article169.B76N03.Y N -
      270*0.000001359324547 by linarith only [hy,h7])
  have hu := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 7.41453154737398 * Article169.B76N03.W N 0 - 40.11723356924 * 0.001738828923 -
      300*0.000010069067651 by linarith only [h0])
  have hv := mul_nonneg (sub_nonneg.mpr h0.2)
    (show 0 ≤ 0.47008915386333 * Article169.B76N03.W N 7 - 7.41453154737398 * 0.00035638671775 -
      (29.215+270*Article169.B76N03.Xmax) * 0.000001359324547 by unfold Article169.B76N03.Xmax; linarith only [h7])
  have hm := Article169.B76N03.mixed N
  unfold Article169.B76N03.Xmax at hm sy hv
  linarith only [Article169.B76N03.integrate N,hm,sx,sy,ht,hu,hv,h7.2]

theorem exact_price (hn : threshold ≤ N) (he : Even N) :
    Article169.B76N03.mass N + Article169.B76N03.missed N ≤ 0.004270832767496 * BE11.base N + Article169.B76N03.localError N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [Article169.B76N03.sieve hn he,mul_le_mul_of_nonneg_left (estimate hn) hb]


theorem shared (hn : threshold ≤ N) (he : Even N) :
    B76N03.mass N + B76N03.missed N ≤
      0.004270832767496 * BE11.base N + 4111/13584 * B76N03.bandError N :=
  (exact_price hn he).trans (add_le_add le_rfl (Article169.B76N03.local_le hn))

end Seventh
#print axioms fifth_saving
#print axioms Seventh.shared

namespace Right
open B76N08 (sides rect strip strip_sub amount charge localError)
open private Article169.B76N08.payment Article169.B76N08.num Article169.B76N08.factor
  Article169.B76N08.qpos Article169.B76N08.range_r Article169.B76N08.V
  Article169.B76N08.Y Article169.B76N08.dy Article169.B76N08.sideWidth
  Article169.B76N08.sideMean from B76N08
private def Xmax : ℝ := 0.105 - 100/1149
private def gap (N q : ℕ) : ℝ := 0.216 - V04.size N q
private def plane (x y : ℝ) : ℝ :=
  1.25240426252119 - 8.00567312300147*x - 11.75430494401408*y + 71.89282824490*x*y

def curve (x y : ℝ) : ℝ :=
  (35.97698 - 561*y)*x*(Xmax-x) + (51.13034 + 500*(Xmax-x))*y*(0.0206875-y)

private def cubic (x y : ℝ) : ℝ :=
  1.25240426252119 - 8.01006478010147*x - 11.76443401491408*y + 71.89282824490*x*y -
    ((34.46 - 561*y + 131*(Xmax-x))*x*(Xmax-x) +
      (48.138 + 500*(Xmax-x) + 221*(0.0206875-y))*y*(0.0206875-y))

/-- Two tangent inequalities reduce the cubic correction to mixed quadratic moments. -/
private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cubic x y ≤ plane x y - curve x y := by
  unfold cubic plane curve
  linarith only [mul_nonneg hx (sq_nonneg (Xmax-x-0.00579)),
    mul_nonneg hy (sq_nonneg (0.0206875-y-0.00677))]

private def diff (x y : ℝ) : ℝ :=
  cubic x y*(0.283-x)*(0.178899+x+y) -
  (0.2045-x-y)*0.310059879

/-- Endpoint polynomials in the anchor gap. The basis used below is
1, x, X-x, x(X-x), x(X-x)^2, x(X-x)^3, x(X-x)^4. -/
private theorem major {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Xmax)
    (hy : 0 ≤ y) (hy' : y ≤ 0.0206875) : 0 ≤ diff x y := by
  have hg := sub_nonneg.mpr hx'
  have h0 : 0 ≤ diff x 0 ∧ 0 ≤ diff x 0.0206875 := by
    unfold Xmax at hx' hg
    unfold diff cubic Xmax
    constructor <;> linarith only [hx,hg,mul_nonneg hx hg,
      mul_nonneg hx (sq_nonneg (0.105 - 100/1149 - x)),
      mul_nonneg hx (pow_nonneg hg 3),mul_nonneg hx (pow_nonneg hg 4)]
  have hl : 0 ≤ 11.76443401491408 - 71.89282824490*x - 561*x*(Xmax-x) -
      (48.138+500*(Xmax-x)+221*(0.0206875-y))*(0.178899+x+y) := by
    have hd := mul_nonneg (sub_nonneg.mpr hy') hg
    unfold Xmax at hd hg ⊢
    linarith only [hd,sub_nonneg.mpr hy',hg,sq_nonneg (0.105-100/1149-x),sq_nonneg (0.0206875-y)]
  have hs : 0 ≤ 0.283-x := by unfold Xmax at hx'; linarith only [hx']
  have hp := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) (mul_nonneg hs hl)
  have hk := add_nonneg (mul_nonneg (sub_nonneg.mpr hy') h0.1) (mul_nonneg hy h0.2)
  unfold diff cubic at hk ⊢
  linarith only [hk,hp]


private theorem side (hq : q ∈ sides N) :
    0 ≤ gap N q ∧ gap N q ≤ 0.0206875 := by
  unfold gap
  constructor <;> linarith only [(mem_filter.mp hq).2]

private theorem anchor (hr : r ∈ J12a.band N 0) :
    0 ≤ BN15.gap N r ∧ BN15.gap N r ≤ Xmax := by
  have h := BM19.band_size hr
  unfold ordinary at h
  unfold BN15.gap Xmax
  constructor <;> linarith only [h]

private def term (N : ℕ) (z : ℕ × ℕ) :=
  (plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2)) *
    Z13.a z.1 * Z13.a z.2

def saving (N : ℕ) := ∑ z ∈ rect N,
  curve (BN15.gap N z.1) (gap N z.2) * Z13.a z.1 * Z13.a z.2

private abbrev W (N i : ℕ) := Article169.Next75A18.W N i
private abbrev X (N : ℕ) := Article169.Next75A18.X N
private def Y (N : ℕ) := ∑ p ∈ sides N, gap N p * Z13.a p


private def V (N : ℕ) := ∑ q ∈ sides N, Z13.a q

private theorem both (hz : z ∈ rect N) :
    0 ≤ charge false N z + charge true N z :=
  add_nonneg (Article169.B76N08.payment false hz).2.1.le
    (Article169.B76N08.payment true hz).2.1.le

private theorem point (hz : z ∈ rect N) :
    (charge false N z + charge true N z) *
        (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) ≤
      plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hx,hx'⟩ := anchor hr
  obtain ⟨hy,hy'⟩ := side hq
  have h := major hx hx' hy hy'
  unfold Xmax at hx'
  have hd : 0 < 0.283 - BN15.gap N z.1 := by linarith only [hx']
  have hs : 0 < 0.178899 + BN15.gap N z.1 + gap N z.2 := by linarith only [hx,hy]
  refine le_trans ?_ (tangent hx hy)
  rw [(Article169.B76N08.payment false hz).1,(Article169.B76N08.payment true hz).1,
    ← add_div,div_mul_div_comm]
  simp only [Article169.B76N08.num,Bool.false_eq_true,ite_false,ite_true]
  rw [show 0.178 + V04.size N z.1 = 0.283 - BN15.gap N z.1 by unfold BN15.gap; ring,
      show 0.499899 - (V04.size N z.1 + V04.size N z.2) =
        0.178899 + BN15.gap N z.1 + gap N z.2 by unfold BN15.gap gap; ring,
      div_le_iff₀ (mul_pos hd hs)]
  unfold diff at h
  unfold BN15.gap gap at h ⊢
  linarith only [h]

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    amount N false + amount N true ≤ BE11.base N * (∑ z ∈ rect N, term N z) +
      (localError N false + localError N true) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold amount
  rw [← sum_add_distrib]
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N, term N z) +
      (localError N false + localError N true))
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn) ?_) hb) le_rfl)
  · rw [localError,localError,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul,← add_mul]
    have hm := strip_sub hn hz
    obtain ⟨hr,hq⟩ := mem_product.mp hm
    have hne := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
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
      (both hm)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Article169.B76N08.factor hn hr hq) (both hm)).trans (point hm)) (Article169.BN15.local_pos hn hr))
      (Article169.B76N08.qpos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr)) (Article169.B76N08.qpos hn hq)
    refine le_trans (mul_nonneg (both hz) (div_nonneg (by norm_num) ?_)) (point hz)
    linarith only [(Article169.B76N08.range_r hr).2,(mem_filter.mp hq).2.2]

private theorem integrate (N : ℕ) :
    (∑ z ∈ rect N, term N z) + saving N =
      1.25240426252119 * (W N 0 * V N) - 8.00567312300147 * (X N * V N) -
      11.75430494401408 * (W N 0 * Y N) + 71.89282824490 * (X N * Y N) := by
  unfold saving W X Y Article169.Next75A18.W Article169.Next75A18.X
  unfold rect V
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold term plane
  ring

private def Qy (N : ℕ) :=
  ∑ p ∈ sides N, gap N p * (0.0206875 - gap N p) * Z13.a p


private theorem side_eq (hn : threshold ≤ N) :
    sides N = (primes (Cut.z N 0.216) \ primes (Cut.z N 0.1953125)).filter
      (fun p => ¬ p ∣ N) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hh,hl,hu⟩ := mem_filter.mp hp
    have pr := (Prime55.facts hn hh).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Article169.BP11.cut_iff hn pr).mpr hu),pr⟩,
      fun h => hl.not_gt ((Article169.BP11.cut_iff hn pr).mp
        (mem_range.mp (mem_filter.mp h).1))⟩,(mem_filter.mp hh).2⟩
  intro hp
  obtain ⟨h,hnd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp h
  obtain ⟨hup,pr⟩ := mem_filter.mp hu
  have h1 := (Article169.BP11.cut_iff hn pr).mp (mem_range.mp hup)
  change V04.size N p < 0.216 at h1
  have h0 : 0.1953125 ≤ V04.size N p := le_of_not_gt fun h =>
    hl (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr h),pr⟩)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨F18.mem_late.mpr ⟨pr,?_,?_⟩,hnd⟩,h0,h1⟩
  · exact le_of_not_gt fun e => by
      have hh := (Article169.BP11.cut_iff hn pr).mp e
      unfold ordinary at hh
      linarith only [hh,h0]
  · exact (Article169.BP11.cut_iff hn pr).mpr (by linarith only [h1])

private theorem lowerY (hn : threshold ≤ N) : 0.000007175148108 ≤ Qy N := by
  let c : ℝ := 0.20565625
  let d : ℝ := 0.0206875/2000000000
  have h := qbound hn c d (by norm_num [d]) 1000000000
    (by norm_num [c,d]) (by norm_num [c,d])
  have eq : Qy N = Article169.A76N03.quad N c (↑(1000000000:ℕ)*d) := by
    rw [Qy,Article169.A76N03.quad,Article169.A76N03.box,side_eq hn]
    refine sum_congr ?_ fun p _ => ?_
    · norm_num [c,d]
    · unfold gap c d
      push_cast
      ring
  rw [← eq] at h
  unfold c d at h
  push_cast at h
  linarith only [h]

private theorem widths (hn : threshold ≤ N) : 0.100677567748 ≤ V N ∧ V N ≤ 0.1006775678 := by
  refine ⟨?_,Article169.B76N08.sideWidth hn⟩
  rw [V,side_eq hn]
  have hl : 0.10067756775 ≤ Real.log (0.216/0.1953125) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  exact le_trans (by linarith only [hl] :
    0.100677567748 ≤ Real.log (0.216/0.1953125) - 2/10^12)
    (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))

private theorem moment (hn : threshold ≤ N) : 0.001058854582 ≤ Y N := by
  have h : Y N + Article169.B76N08.Y N = 0.0206875 * V N := by
    unfold Y Article169.B76N08.Y V
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    unfold gap Article169.B76N08.dy
    rw [max_eq_right (sub_nonneg.mpr (mem_filter.mp hp).2.1)]
    ring
  linarith only [h,Article169.B76N08.sideMean hn,(widths hn).1]

private abbrev Qx (N : ℕ) := Article169.A76N03.Qx N

private theorem mixed (N : ℕ) :
    saving N =
      (35.97698 * (Qx N * V N) - 561 * (Qx N * Y N)) +
      ((51.13034+500*Xmax) * (W N 0 * Qy N) - 500 * (X N * Qy N)) := by
  unfold saving Qx Qy Article169.A76N03.Qx W X Y Article169.Next75A18.W Article169.Next75A18.X
  unfold rect V
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold curve Xmax Article169.A76N03.Xmax
  ring

private theorem estimate (hn : threshold ≤ N) :
    (∑ z ∈ rect N, term N z) ≤ 0.019954429093444 := by
  have ha : 0.001738828923 ≤ X N := Article169.Next75A18.anchor hn
  have hb := moment hn
  have h0 : 0.187682162 ≤ W N 0 ∧ W N 0 ≤ 0.187682164 := by
    have h := Article169.Next75A18.widths hn (by decide : 0 < 16)
    norm_num [BL09.width,List.getD] at h
    constructor <;> unfold W <;> linarith only [h]
  have h7 := widths hn
  have hy : Y N ≤ 0.0206875 * V N := by
    unfold Y V
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (side hp).2
      (Article169.B76N08.qpos hn hp)
  have hx : X N ≤ Xmax * W N 0 := by
    unfold X W Article169.Next75A18.X Article169.Next75A18.W
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (anchor hp).2
      (Article169.BN15.local_pos hn hp)
  have sx := mul_le_mul_of_nonneg_right
    (show 0.000010069067651 ≤ Qx N from lowerX hn)
    (show 0 ≤ 35.97698 * V N - 561 * Y N by linarith only [hy,h7])
  have sy := mul_le_mul_of_nonneg_right (lowerY hn)
    (show 0 ≤ (51.13034+500*Xmax) * W N 0 - 500 * X N by linarith only [hx,h0])
  have ht := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 8.00567312300147 * V N - 71.89282824490 * Y N -
      500*0.000007175148108 by linarith only [hy,h7])
  have hu := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 11.75430494401408 * W N 0 - 71.89282824490 * 0.001738828923 -
      561*0.000010069067651 by linarith only [h0])
  have hv := mul_nonneg (sub_nonneg.mpr h0.2)
    (show 0 ≤ 1.25240426252119 * V N - 11.75430494401408 * 0.001058854582 -
      (51.13034+500*Xmax) * 0.000007175148108 by unfold Xmax; linarith only [h7])
  have hm := mixed N
  unfold Xmax at hm sy hv
  linarith only [integrate N,hm,sx,sy,ht,hu,hv,h7.2]

theorem joint_shared (hn : threshold ≤ N) (he : Even N) :
    amount N false + amount N true ≤
      0.019954429093444 * BE11.base N + 409/566 * B76N08.error N := by
  have h : localError N false + localError N true ≤ 409/566 * B76N08.error N := by
    rw [localError,localError,← sum_add_distrib,B76N08.error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn hz
    obtain ⟨hl,hu⟩ := Article169.B76N08.range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(Article169.B76N08.payment false hm).1,(Article169.B76N08.payment true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [Article169.B76N08.num]
    linarith only [hu,hv]
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [sieve hn he,mul_le_mul_of_nonneg_left (estimate hn) hb,h]

end Right
#print axioms Right.joint_shared

open Next75A18 (tailFrom)
open private Article169.Side75A18.pair from Side75A18

private abbrev lossAt (N i : ℕ) := Article169.A76N03.err N i

private theorem right_error (hn : threshold ≤ N) :
    B76N08.error N ≤ lossAt N 8 + lossAt N 9 + lossAt N 10 := by
  have sub : B76N08.strip N ⊆ (pairs N 8 ∪ pairs N 9) ∪ pairs N 10 := by
    intro z hz
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
    by_cases h : V04.size N z.2 < 0.19825
    · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (Article169.Side75A18.pair hn hp (by decide) ?_ ?_)))) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [hl,h]
    by_cases k : V04.size N z.2 < 0.2015
    · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (Article169.Side75A18.pair hn hp (by decide) ?_ ?_)))) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h,k]
    refine mem_union.mpr (Or.inr (Article169.Side75A18.pair hn hp (by decide) ?_ ?_)) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [k,hu]
  let f (z : ℕ × ℕ) := Article169.BM15.discrepancy N {z.1,z.2}
  have h (s t : Finset (ℕ × ℕ)) : (∑ z ∈ s ∪ t, f z) ≤ (∑ z ∈ s, f z) + ∑ z ∈ t, f z :=
    (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (f := f)
      (fun _ _ => abs_nonneg _))).trans_eq sum_union_inter
  exact (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => abs_nonneg _)).trans
    ((h _ _).trans (add_le_add (h _ _) le_rfl))

private theorem errors (hn : threshold ≤ N) (he : Even N) :
    lossAt N 3 + lossAt N 4 + lossAt N 5 + A76N11.bandError N +
      B76N03.bandError N + B76N08.error N ≤ 1.000000000001 * totalErr N := by
  let S : Finset ℕ := {3,4,5,6,7,8,9,10}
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
      (1+1/10^12) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num) ?_
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (hi i hj).1 ht⟩
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (hi i hj).1 ht
    · intro t _
      have hp : (10:ℝ)^13 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (BL04.beta_small hn he le_rfl _).trans
        ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num))
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_biUnion hd,sum_congr rfl heq] at h
  simp [S] at h
  rw [h6,h7]
  linarith only [h,right_error hn]

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    505/3396 * (Article169.A76N03.err N 3 + Article169.A76N03.err N 4) +
      685/3396 * Article169.A76N03.err N 5 + 889/3396 * A76N11.bandError N +
      4111/13584 * B76N03.bandError N + 409/566 * B76N08.error N ≤
        0.722614840991 * totalErr N := by
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := errors hn he
  unfold lossAt at h
  linarith only [h,h6,h7,ht,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5]

/-- The two actual middle charges, with both ordered-quotient rebates. -/
theorem double (hn : threshold ≤ N) (he : Even N) :
    B76N03.mass N + B76N03.missed N + B76N08.amount N false + B76N08.amount N true ≤
      0.024225261860940 * BE11.base N + 4111/13584 * B76N03.bandError N +
        409/566 * B76N08.error N := by
  linarith only [Seventh.shared hn he,Right.joint_shared hn he]

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.18375 +
      B76N03.missed N + B76N08.missed N ≤
    B76N08.outside N + 0.312562553970731 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [double hn he,hb,P13.hpos (above hn),budget hn he,h6,
    Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,Article169.A76N03.ep N 5,
    B76N03.split N,B76N08.split_bill hn,B76N08.split_tail N]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N ≤
    B76N08.outside N + 0.451809830507458 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [double hn he,hb,P13.hpos (above hn),budget hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
def error : ℝ := 104/283 + 0.722614840991

theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Middle76.charge N + 0.462962041277458 * H N + error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge error
  linarith only [h,hx,Next75A01.joint_saved hn he,combined hn he,B76N05.corner hn he]

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.16580146949374110 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + error) * totalErr N - Middle76.charge N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Fusion76.short hn he,reduce hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ b : ℝ, Band59.index ≤ b →
    0.16580146949374109 * H N - Middle76.charge N < (D b N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he b hu
  have hp := P13.hpos (above hn)
  have h := count hn he hu
  unfold error at h
  linarith only [hp,h,Band55.small_error hn hb,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms joint_upper
#print axioms combined
#print axioms reduce
#print axioms count
#print axioms eventual

/-! An alternative which removes the base fee on label 7 as well.
The preceding reduction leaves that fee in B76N08.outside. -/
namespace Left
open B76N03 (strip strip_sub bandError)
open private Article169.B76N03.factor from B76N03
open private Article169.Next75A18.limits from Next75A18

def base (N : ℕ) := ∑ z ∈ strip N, R70A04.price N z * Anchor57.actual N z

private def Xmax : ℝ := 0.105 - 100/1149
private def gap (N q : ℕ) : ℝ := 0.1953125 - V04.size N q
private def plane (x y : ℝ) : ℝ :=
  0.53881296351350 - 0.61157940691229*x - 2.55181394898152*y + 13.80690277767*x*y

def curve (x y : ℝ) : ℝ :=
  (9.84 - 103*y)*x*(Xmax-x) + (10.054 + 95*(Xmax-x))*y*(0.0115625-y)

private def diff (x y : ℝ) : ℝ :=
  (plane x y - curve x y)*(0.283-x)*(0.1995865+x+y) -
  (0.2945/3)*(3.56214520001/11.49)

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
  have hl : 0 ≤ 2.55181394898152 - 13.80690277767*x - 103*x*(Xmax-x) -
      (10.054+95*(Xmax-x))*(0.1995865+x+y) := by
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


theorem positive (hn : threshold ≤ N) (hz : z ∈ pairs N 7) : 0 < R70A04.price N z := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hl := (BM19.band_size hr).1
  have hv := (side hn hq).1
  unfold gap at hv
  unfold ordinary at hl
  unfold R70A04.price R70A04.share R66A12.high
  rw [max_eq_left (by linarith only [hv] : V04.size N z.2 - 0.2945 ≤ 0)]
  exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith only [hl])

private theorem point (hn : threshold ≤ N) (hz : z ∈ pairs N 7) :
    R70A04.price N z ≤ 0.370396 ∧
    R70A04.price N z * BN15.actual N z.1 z.2 ≤
      plane (BN15.gap N z.1) (gap N z.2) - curve (BN15.gap N z.1) (gap N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hx,hx'⟩ := anchor hr
  obtain ⟨hy,hy'⟩ := side hn hq
  have hm := major hx hx' hy hy'
  unfold Xmax at hx'
  let x := BN15.gap N z.1
  let y := gap N z.2
  have hn' : (0:ℝ) ≤ 0.2945/3 := by norm_num
  have hd : 0 < 0.283-x := by unfold x; linarith only [hx']
  have hq' : 0 < 0.1995865+x+y := by unfold x y; linarith only [hx,hy]
  have hp : R70A04.price N z ≤ (0.2945/3)/(0.283-x) := by
    have hl : V04.size N z.2 < 0.2945 := by unfold gap at hy; linarith only [hy]
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hl.le),sub_zero,max_eq_right hn',
      show 0.178 + V04.size N z.1 = 0.283-x by unfold x BN15.gap; ring]
  refine ⟨hp.trans ((div_le_iff₀ hd).mpr (by unfold x; linarith only [hx'])),?_⟩
  refine (mul_le_mul hp
    (show BN15.actual N z.1 z.2 ≤ (3.56214520001/11.49)/(0.1995865+x+y) from
      Article169.B76N03.factor hn hr hq) (BN15.factor hn (by decide : 7 < 16) hr hq).1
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

def localError (N : ℕ) :=
  ∑ z ∈ strip N, R70A04.price N z * Article169.BM15.discrepancy N {z.1,z.2}

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    base N ≤ BE11.base N * (∑ z ∈ pairs N 7, term N z) + localError N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold base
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
      (positive hn hm |>.le)).trans ?_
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
    exact (mul_nonneg (positive hn hz).le (BN15.factor hn (by decide : 7 < 16) hr hq).1).trans
      (point hn hz).2

private theorem local_le (hn : threshold ≤ N) :
    localError N ≤ (0.370396) * bandError N := by
  rw [bandError,bag,sum_image (pair_inj (by decide : 7 ≠ 0)),mul_sum]
  have h : (0:ℝ) ≤ (0.370396) := by norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (strip_sub hn) (fun _ _ _ ↦ mul_nonneg h (abs_nonneg _)))
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (point hn (strip_sub hn hz)).1
    (abs_nonneg _)

private theorem integrate (N : ℕ) :
    (∑ z ∈ pairs N 7, term N z) + saving N =
      0.53881296351350 * (W N 0 * W N 7) - 0.61157940691229 * (X N * W N 7) -
      2.55181394898152 * (W N 0 * Y N) + 13.80690277767 * (X N * Y N) := by
  unfold saving W X Y Article169.Next75A18.W Article169.Next75A18.X
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 7)]
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold term plane
  ring

private def Qy (N : ℕ) :=
  ∑ p ∈ J12a.band N 7, gap N p * (0.0115625 - gap N p) * Z13.a p

private abbrev Qx (N : ℕ) := Article169.A76N03.Qx N

private theorem mixed (N : ℕ) :
    saving N =
      (9.84 * (Qx N * W N 7) - 103 * (Qx N * Y N)) +
      ((10.054+95*Xmax) * (W N 0 * Qy N) - 95 * (X N * Qy N)) := by
  unfold saving Qx Qy Article169.A76N03.Qx W X Y Article169.Next75A18.W Article169.Next75A18.X
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 7)]
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  unfold curve Xmax Article169.A76N03.Xmax
  ring

private theorem estimate (hn : threshold ≤ N) :
    (∑ z ∈ pairs N 7, term N z) ≤ 0.005935682137112 := by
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
    (show 0.000010069067651 ≤ Qx N from lowerX hn)
    (show 0 ≤ 9.84 * W N 7 - 103 * Y N by linarith only [hy,h7])
  have sy := mul_le_mul_of_nonneg_right (show 0.000001359324547 ≤ Qy N from Seventh.lowerY hn)
    (show 0 ≤ (10.054+95*Xmax) * W N 0 - 95 * X N by linarith only [hx,h0])
  have ht := mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 0.61157940691229 * W N 7 - 13.80690277767 * Y N -
      95*0.000001359324547 by linarith only [hy,h7])
  have hu := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 2.55181394898152 * W N 0 - 13.80690277767 * 0.001738828923 -
      103*0.000010069067651 by linarith only [h0])
  have hv := mul_nonneg (sub_nonneg.mpr h0.2)
    (show 0 ≤ 0.53881296351350 * W N 7 - 2.55181394898152 * 0.00035638671775 -
      (10.054+95*Xmax) * 0.000001359324547 by unfold Xmax; linarith only [h7])
  have hm := mixed N
  unfold Xmax at hm sy hv
  linarith only [integrate N,hm,sx,sy,ht,hu,hv,h7.2]

theorem exact_price (hn : threshold ≤ N) (he : Even N) :
    base N ≤ 0.005935682137112 * BE11.base N + localError N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [sieve hn he,mul_le_mul_of_nonneg_left (estimate hn) hb]

theorem base_price (hn : threshold ≤ N) (he : Even N) :
    base N ≤ 0.005935682137112 * BE11.base N + 0.370396 * bandError N :=
  (exact_price hn he).trans (add_le_add le_rfl (local_le hn))


end Left

def outside (N : ℕ) :=
  ∑ z ∈ (R66A12.panel N (R70A04.price N) \ B76N08.strip N) \ B76N03.strip N,
    R70A04.price N z * Anchor57.actual N z

theorem split_outside (hn : threshold ≤ N) :
    B76N08.outside N = outside N + Left.base N := by
  have h : B76N03.strip N ⊆ R66A12.panel N (R70A04.price N) \ B76N08.strip N := by
    intro z hz
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hz
    obtain ⟨hprod,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    obtain ⟨hp',hd,hl,_⟩ := V04.mem_band.mp hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨hr,V04.mem_band.mpr ⟨hp',hd,hl,by linarith only [hu]⟩⟩,hne⟩,
      Left.positive hn (B76N03.strip_sub hn hz)⟩,?_⟩
    exact fun hf => hu.not_ge (mem_filter.mp hf).2.1
  rw [outside,sum_sdiff_eq_sub h]
  exact (sub_add_cancel _ _).symm

theorem full_price (hn : threshold ≤ N) (he : Even N) :
    Left.base N + B76N03.mass N + B76N03.missed N +
      B76N08.amount N false + B76N08.amount N true ≤
    0.389146740304152 * H N + 0.722614840991 * totalErr N := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h := errors hn he
  unfold lossAt at h
  linarith only [double hn he,Left.base_price hn he,hb,h6,h7,ht,h,
    Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,Article169.A76N03.ep N 5,
    P13.hpos (above hn)]

theorem full_upper (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.18375 +
      B76N03.missed N + B76N08.missed N ≤
    outside N + 0.389146740304152 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  linarith only [full_price hn he,split_outside hn,B76N03.split N,
    B76N08.split_bill hn,B76N08.split_tail N]

#print axioms full_upper
private theorem full_budget (hn : threshold ≤ N) (he : Even N) :
    505/3396 * (Article169.A76N03.err N 3 + Article169.A76N03.err N 4) +
      685/3396 * Article169.A76N03.err N 5 + 889/3396 * A76N11.bandError N +
      (4111/13584 + 0.370396) * B76N03.bandError N + 409/566 * B76N08.error N ≤
        0.722614840991 * totalErr N := by
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := errors hn he
  unfold lossAt at h
  linarith only [h,h6,h7,ht,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5]

theorem combined_full (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N ≤
    B76N08.outside N - Left.base N + 0.528394016840879 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [double hn he,hb,P13.hpos (above hn),full_budget hn he,Left.base_price hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

theorem reduce_full (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Middle76.charge N - Left.base N + 0.539546227610879 * H N + error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge error
  linarith only [h,hx,Next75A01.joint_saved hn he,combined_full hn he,B76N05.corner hn he]


/-- Select the better of the actual base debit and its cap.
Their two estimates use exactly the same discrepancy allowance. -/
theorem count_saved (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.16580146949374110 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + error) * totalErr N - Middle76.charge N +
      max 0 (Left.base N - 0.076584186333421 * H N) < (D b N:ℝ) := by
  rcases max_choice (0:ℝ) (Left.base N - 0.076584186333421 * H N) with h|h
  · rw [h,add_zero]
    exact count hn he hb
  rw [h]
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Fusion76.short hn he,reduce_full hn he]

#print axioms reduce_full
#print axioms count_saved
end Article169.A77N03
