import Close75
import R66A10

/-! Keep the anchor in slot one throughout. On the first two side bands
the numerator of the bill is constant. Integrate the Buchstab secants
on the six side cells, then divide by the varying anchor denominator.
The decreasing affine majorant on each anchor cell uses a lower bound
for its first moment. The two bands share one discrepancy budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A76N14
open Finset Filter Real Sift Anchor57 BM19 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ15.e Article169.BQ15.w Article169.BQ15.len
  Article169.BQ15.cell Article169.BQ15.location Article169.BQ15.bounds
  Article169.BQ15.moments Article169.BQ15.parent Article169.BQ15.split3
  Article169.BQ15.blend Article169.BQ15.t Article169.BQ15.atSize
  Article169.BQ15.F Article169.BQ15.cap Article169.BQ15.vertex
  Article169.BQ15.s Article169.BQ15.level from Route60.Q15
open private Article169.BP15.edge Article169.BP15.location from Route59.P15
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.Side75A18.errSum Article169.Side75A18.joint_error from Side75A18
attribute [local irreducible] Mertens52.eps
variable {N i j b r q : ℕ} {x : ℕ × ℕ}

private def e (i : ℕ) := Article169.BQ15.e i
private def len (i : ℕ) := Article169.BQ15.len i
private def w (i : ℕ) := Article169.BQ15.w i
private def top (j i : ℕ) := Article169.BQ15.cap j i + 1/10^10
private def slope (j i : ℕ) := (top j (i+1) - top j i) / len i
private def offset (j i : ℕ) := top j i - slope j i * e i
private def col (j i : ℕ) := offset j i * w i + slope j i * (len i + 1/10^12)
private def row (j b : ℕ) := col j (3*b) + col j (3*b+1) + col j (3*b+2)
private def v (j b : ℕ) := 0.2945/3 * row j b / (0.178 + e j)
private def fall (j b : ℕ) := (v j b - v (j+1) b) / len j
private def base (j b : ℕ) := v j b + fall j b * e j
private def amount (j b : ℕ) := base j b * w j - fall j b * (len j - 1/10^10)
private def limit (b : ℕ) : ℚ := if b = 1 then 0.009491433997025 else 0.008983730923228

private theorem verts : ∀ j ∈ range 4, 100/1149 ≤ e j ∧ e j ≤ 0.105 ∧
    ∀ i ∈ range 9, 3 ≤ i →
      0.105 ≤ e i ∧ e (i+1) ≤ 0.1345 ∧ 0 ≤ offset j i ∧ 0 ≤ slope j i ∧
      top j i = offset j i + slope j i * e i ∧
      top j (i+1) = offset j i + slope j i * e (i+1) := by decide +kernel

private theorem rows : ∀ b ∈ range 3, 0 < b →
    amount 0 b + amount 1 b + amount 2 b ≤ limit b ∧
    ∀ j ∈ range 3, 0 ≤ base j b ∧ 0 ≤ fall j b ∧
      0.2945/3 * row j b = (base j b - fall j b * e j) * (0.178 + e j) ∧
      0.2945/3 * row (j+1) b = (base j b - fall j b * e (j+1)) * (0.178 + e (j+1)) := by
  decide +kernel

private def K (a y : ℝ) := Article169.BQ15.F a y + 1/10^10

private theorem chord {l u z y t : ℝ} (hl : 100/1149 ≤ l) (hu : u ≤ 0.1345)
    (hlu : l < u) (hy : y ≤ 0.1345) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : t*l+(1-t)*u = z) :
    K z y ≤ t*K l y + (1-t)*K u y := by
  have h := BP15.secant (by linarith only [hu,hy] : 1 ≤ (0.499899-u-y)*11.49)
    (by linarith only [hlu] : (0.499899-u-y)*11.49 < (0.499899-l-y)*11.49)
    (by linarith only [hu,hl]) ht ht'
  rw [show (0.499899-u-y)*11.49 + t*((0.499899-l-y)*11.49-(0.499899-u-y)*11.49) =
    (0.499899-z-y)*11.49 by linarith only [he]] at h
  unfold K Article169.BQ15.F
  linarith only [h]

private theorem corner (hj : j < 4) (hi : i < 10) :
    K (e j) (e i) ≤ (top j i:ℝ) := by
  have h := Article169.BQ15.vertex hj (show i < 23 by omega)
  unfold Article169.BQ15.s Article169.BQ15.level at h
  unfold K Article169.BQ15.F top e
  push_cast at h ⊢
  exact add_le_add h le_rfl

private theorem line (hj : j < 4) (hi : i < 9) (hi' : 3 ≤ i)
    {y : ℝ} (hl : (e i:ℝ) ≤ y) (hu : y ≤ e (i+1)) :
    K (e j) y ≤ (offset j i:ℝ) + (slope j i:ℝ)*y := by
  obtain ⟨_,hj',h⟩ := verts j (mem_range.mpr hj)
  obtain ⟨a,b,_,_,h₀,h₁⟩ := h i (mem_range.mpr hi) hi'
  have b' := (Rat.cast_le (K:=ℝ)).mpr b
  have j' := (Rat.cast_le (K:=ℝ)).mpr hj'
  push_cast at b' j'
  have hlt : (e i:ℝ) < e (i+1) := (Article169.BQ15.bounds (show i < 22 by omega)).2.1
  let t := ((e (i+1):ℝ)-y)/((e (i+1):ℝ)-e i)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hlt.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith only [hl])
  have he : t*(e i:ℝ)+(1-t)*(e (i+1):ℝ) = y := by
    have hd := sub_pos.mpr hlt
    unfold t
    field_simp
    ring
  have hch := chord (Article169.BQ15.bounds (show i < 22 by omega)).1 b' hlt
    (show (e j:ℝ) ≤ 0.1345 by linarith only [j']) ht ht' he
  have sym (x y : ℝ) : K x y = K y x := by unfold K Article169.BQ15.F; rw [sub_right_comm]
  rw [sym y,sym _ (e j),sym _ (e j)] at hch
  refine hch.trans ((add_le_add (mul_le_mul_of_nonneg_left (corner hj (by omega : i < 10)) ht)
    (mul_le_mul_of_nonneg_left (corner hj (by omega : i+1 < 10)) (sub_nonneg.mpr ht'))).trans_eq ?_)
  rw [h₀,h₁]
  push_cast
  linarith only [congrArg (fun s : ℝ => (slope j i:ℝ)*s) he]

private theorem column (hn : threshold ≤ N) (hj : j < 4) (hi : i < 9) (hi' : 3 ≤ i) :
    (∑ q ∈ Article169.BQ15.cell N i, K (e j) (V04.size N q) * Z13.a q) ≤ (col j i:ℝ) := by
  have hi0 : i < 22 := by omega
  obtain ⟨hw,_,hu⟩ := Article169.BQ15.moments hn hi0
  obtain ⟨_,_,ha,hm,_⟩ := (verts j (mem_range.mpr hj)).2.2 i (mem_range.mpr hi) hi'
  have ha' : 0 ≤ (offset j i:ℝ) := by exact_mod_cast ha
  have hm' : 0 ≤ (slope j i:ℝ) := by exact_mod_cast hm
  unfold col w len
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw ha')
    (mul_le_mul_of_nonneg_left hu hm'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc,← add_mul]
  obtain ⟨hl,hr⟩ := Article169.BQ15.location hn hq
  exact mul_le_mul_of_nonneg_right (line hj hi hi' hl hr)
    (Article169.BN15.local_pos hn (Article169.BQ15.parent hn hi0 hq))

private theorem node (hn : threshold ≤ N) (hj : j < 4) (hb : b < 3) (hb' : 0 < b) :
    (∑ q ∈ J12a.band N b, K (e j) (V04.size N q) * Z13.a q) ≤ (row j b:ℝ) := by
  rw [Article169.BQ15.split3 hn hb,row,Rat.cast_add,Rat.cast_add]
  exact add_le_add (add_le_add (column hn hj (by omega : 3*b < 9) (by omega))
    (column hn hj (by omega : 3*b+1 < 9) (by omega)))
    (column hn hj (by omega : 3*b+2 < 9) (by omega))

private theorem concave {l u x y z a d t : ℝ} (hd : 0 ≤ d) (hx : 0 < 0.178+x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t*l+(1-t)*u = x)
    (hl : 0.2945/3*y = (a-d*l)*(0.178+l)) (hu : 0.2945/3*z = (a-d*u)*(0.178+u)) :
    (0.2945/3)/(0.178+x) * (t*y+(1-t)*z) ≤ a-d*x := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hx,← he]
  linarith only [congrArg (fun s : ℝ => t*s) hl,congrArg (fun s : ℝ => (1-t)*s) hu,
    mul_nonneg (mul_nonneg hd (mul_nonneg ht (sub_nonneg.mpr ht'))) (sq_nonneg (u-l))]

private def fee (N r : ℕ) : ℝ := (0.2945/3)/(0.178+V04.size N r)

private theorem fee_bounds (hr : r ∈ J12a.band N 0) :
    0 < fee N r ∧ fee N r ≤ 0.37039524238 := by
  have h := (band_size hr).1
  unfold ordinary at h
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h]
  unfold fee
  exact ⟨by positivity,(div_le_iff₀ hd).mpr (by linarith only [h])⟩

private def axis (N b r : ℕ) :=
  fee N r * ∑ q ∈ J12a.band N b, K (V04.size N r) (V04.size N q) * Z13.a q

private theorem axis_le (hn : threshold ≤ N) (hj : j < 3) (hb : b < 3) (hb' : 0 < b)
    (hr : r ∈ Article169.BQ15.cell N j) :
    axis N b r ≤ (base j b:ℝ) - (fall j b:ℝ)*V04.size N r := by
  obtain ⟨hl,hu⟩ := Article169.BQ15.location hn hr
  obtain ⟨ht,ht',he⟩ := Article169.BQ15.blend hj hl hu
  obtain ⟨ha,hab,_,hmax⟩ := Article169.BQ15.bounds (show j < 22 by omega)
  have hd : 0 < 0.178 + V04.size N r := by linarith only [ha,hl]
  obtain ⟨_,hm,hy,hz⟩ := (rows b (mem_range.mpr hb) hb').2 j (mem_range.mpr hj)
  have hm' : 0 ≤ (fall j b:ℝ) := by exact_mod_cast hm
  have hy' := congrArg (fun z : ℚ => (z:ℝ)) hy
  have hz' := congrArg (fun z : ℚ => (z:ℝ)) hz
  push_cast at hy' hz'
  unfold axis fee
  refine le_trans ?_ (concave hm' hd ht ht' he hy' hz')
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (node hn (by omega : j < 4) hb hb') ht)
    (mul_le_mul_of_nonneg_left (node hn (by omega : j+1 < 4) hb hb') (sub_nonneg.mpr ht'))))
    (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hyq : V04.size N q ≤ 0.1345 := by
    have hh := (Article169.BP15.location hn (show b < 16 by omega) hq).2
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl <;>
      norm_num [Article169.BP15.edge, Tables.edges, List.getD] at hh <;> linarith
  rw [← mul_assoc,← mul_assoc (1-_),← add_mul]
  exact mul_le_mul_of_nonneg_right
    (chord ha ((hmax hj).trans (by norm_num)) hab hyq ht ht' he)
    (Article169.BN15.local_pos hn hq)

private theorem anchor_cell (hn : threshold ≤ N) (hj : j < 3) (hb : b < 3) (hb' : 0 < b) :
    (∑ r ∈ Article169.BQ15.cell N j, Z13.a r * axis N b r) ≤ (amount j b:ℝ) := by
  have hj0 : j < 22 := by omega
  obtain ⟨hw,hl,_⟩ := Article169.BQ15.moments hn hj0
  obtain ⟨ha,hm,_⟩ := (rows b (mem_range.mpr hb) hb').2 j (mem_range.mpr hj)
  have ha' : 0 ≤ (base j b:ℝ) := by exact_mod_cast ha
  have hm' : 0 ≤ (fall j b:ℝ) := by exact_mod_cast hm
  unfold amount w len
  push_cast
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hw ha')
    (mul_le_mul_of_nonneg_left hl hm'))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  refine (mul_le_mul_of_nonneg_left (axis_le hn hj hb hb' hr)
    (Article169.BN15.local_pos hn (Article169.BQ15.parent hn hj0 hr))).trans_eq (by ring)

private def model (N : ℕ) (x : ℕ × ℕ) :=
  Z13.a x.1 * (fee N x.1 * (K (V04.size N x.1) (V04.size N x.2) * Z13.a x.2))

theorem model_bound (hn : threshold ≤ N) (hb : b < 3) (hb' : 0 < b) :
    (∑ x ∈ pairs N b, model N x) ≤ (limit b : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (rows b (mem_range.mpr hb) hb').1
  rw [Rat.cast_add,Rat.cast_add] at h
  refine le_trans (b := ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N b, model N x)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
  · intro x hx _
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    have hk : 0 ≤ K (V04.size N x.1) (V04.size N x.2) :=
      (BN15.factor hn (show b < 16 by omega) hr hq).1.trans (Article169.BQ15.atSize hn hr hq)
    exact mul_nonneg (Article169.BN15.local_pos hn hr)
      (mul_nonneg (fee_bounds hr).1.le (mul_nonneg hk (Article169.BN15.local_pos hn hq)))
  rw [sum_product]
  simp only [model,← mul_sum]
  change (∑ r ∈ J12a.band N 0, Z13.a r * axis N b r) ≤ _
  rw [Article169.BQ15.split3 hn (by decide : 0 < 3)]
  exact (add_le_add (add_le_add (anchor_cell hn (by decide : 0 < 3) hb hb')
    (anchor_cell hn (by decide : 1 < 3) hb hb')) (anchor_cell hn (by decide : 2 < 3) hb hb')).trans h

/-- These are ordered pairs, with no factor for the reverse orientation. -/
def part (N b : ℕ) :=
  ∑ x ∈ pairs N b, R70A04.price N x * actual N x

def discrepancy (N b : ℕ) :=
  ∑ x ∈ pairs N b, R70A04.price N x * Article169.BM15.discrepancy N {x.1,x.2}

private theorem flat (hn : threshold ≤ N) (hb : b < 3) (hb' : 0 < b)
    (hx : x ∈ pairs N b) : R70A04.price N x = fee N x.1 := by
  have hq := (mem_product.mp (mem_filter.mp hx).1).2
  have hu : V04.size N x.2 ≤ 0.1345 := by
    have hh := (Article169.BP15.location hn (show b < 16 by omega) hq).2
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl <;>
      norm_num [Article169.BP15.edge, Tables.edges, List.getD] at hh <;> linarith
  unfold R70A04.price R70A04.share R66A12.high fee
  rw [max_eq_left (by linarith : V04.size N x.2 - 0.2945 ≤ 0),sub_zero,
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3)]

private theorem compare (hn : threshold ≤ N) (he : Even N) (hb : b < 3) (hb' : 0 < b) :
    part N b ≤ BE11.base N * (∑ x ∈ pairs N b, model N x) + discrepancy N b := by
  rw [part,discrepancy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let T : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N T) ≤ BN15.actual N x.1 x.2 := by
    unfold T
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : actual N x ≤
      Ideal53.price true N (modulus T) ordinary (BE07.radius N T) (T09.X N) +
      Article169.BM15.discrepancy N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hh : Kernel53.factor true N ordinary (BE07.radius N T) ≤
      K (V04.size N x.1) (V04.size N x.2) := hlev.trans (Article169.BQ15.atSize hn hr hq)
  have hs := Article169.R64A03.price_pair he pr pq hne hh
  rw [flat hn hb hb' hx]
  have hf := (fee_bounds hr).1.le
  refine (mul_le_mul_of_nonneg_left ha hf).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left hs hf).trans_eq (by unfold model Z13.a; ring)) le_rfl

theorem part_bound (hn : threshold ≤ N) (he : Even N) (hb : b < 3) (hb' : 0 < b) :
    part N b ≤ BE11.base N * (limit b:ℝ) + discrepancy N b := by
  have ha : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  exact (compare hn he hb hb').trans (add_le_add
    (mul_le_mul_of_nonneg_left (model_bound hn hb hb') ha) le_rfl)

private theorem error_le (hn : threshold ≤ N) (hb : b < 3) (hb' : 0 < b) :
    discrepancy N b ≤ 0.37039524238 * Article169.Side75A18.errSum N b := by
  rw [discrepancy,Article169.Side75A18.errSum,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [flat hn hb hb' hx]
  exact mul_le_mul_of_nonneg_right
    (fee_bounds (mem_product.mp (mem_filter.mp hx).1).1).2 (abs_nonneg _)

def spare (N : ℕ) := 1.11118572714 * totalErr N - (discrepancy N 1 + discrepancy N 2)

theorem spare_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ spare N := by
  unfold spare
  linarith only [error_le hn (by decide : 1 < 3) (by decide),
    error_le hn (by decide : 2 < 3) (by decide),Article169.Side75A18.joint_error hn he]

theorem both_scaled (hn : threshold ≤ N) (he : Even N) :
    part N 1 + part N 2 ≤ 0.018475164920253 * BE11.base N +
      discrepancy N 1 + discrepancy N 2 := by
  have h₁ := part_bound hn he (by decide : 1 < 3) (by decide)
  have h₂ := part_bound hn he (by decide : 2 < 3) (by decide)
  norm_num [limit] at h₁ h₂
  linarith only [h₁,h₂]

theorem both (hn : threshold ≤ N) (he : Even N) :
    part N 1 + part N 2 + spare N ≤ 0.238372850855147 * H N + 1.11118572714 * totalErr N := by
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold spare
  linarith only [both_scaled hn he,hs,P13.hpos (above hn)]

open private Article169.BP11.cut_iff from Route59.P11

private theorem side_iff (hn : threshold ≤ N) (hb : b < 3) (hb' : 0 < b) :
    q ∈ J12a.band N b ↔ q ∈ primes N ∧ ¬ q ∣ N ∧
      Range52.edge b ≤ V04.size N q ∧ V04.size N q < Range52.edge (b+1) := by
  have h16 : b < 16 := by omega
  constructor
  · intro hq
    have h := (Prime55.facts hn (mem_filter.mp hq).1).1
    have hd := (mem_filter.mp (mem_filter.mp hq).1).2
    have hlt := (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).2
    have hN : q < N := by
      have ht := (Article169.BP11.cut_iff hn h).mpr (show V04.size N q < 1 by unfold V04.size; linarith only [hlt])
      simpa only [Cut.z,Real.rpow_one,Nat.ceil_natCast] using ht
    rw [BD11.band_eq hn h16] at hq
    obtain ⟨hu,hl⟩ := mem_sdiff.mp (mem_filter.mp hq).1
    exact ⟨mem_filter.mpr ⟨mem_range.mpr hN,h⟩,hd,le_of_not_gt fun hx =>
        hl (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn h).mpr hx),h⟩),
      (Article169.BP11.cut_iff hn h).mp (mem_range.mp (mem_filter.mp hu).1)⟩
  · rintro ⟨hq,hd,hl,hu⟩
    have hp := (mem_filter.mp hq).2
    rw [BD11.band_eq hn h16]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr hu),hp⟩,?_⟩,hd⟩
    intro h
    exact hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))

private theorem sides (hn : threshold ≤ N) :
    q ∈ J12a.band N 1 ∪ J12a.band N 2 ↔
    q ∈ V04.band N shifted (0.311545 + 0.089) ∧ V04.size N q < 0.1345 := by
  rw [mem_union,side_iff hn (by decide : 1 < 3) (by decide),
    side_iff hn (by decide : 2 < 3) (by decide),V04.mem_band]
  norm_num [Range52.edge, Tables.edges, List.getD,shifted]
  constructor
  · rintro (⟨hp,hd,hl,hu⟩|⟨hp,hd,hl,hu⟩) <;>
      exact ⟨⟨hp,hd,by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨⟨hp,hd,hl,_⟩,hu⟩
    rcases lt_or_ge (V04.size N q) (239/2000) with h|h
    · left; exact ⟨hp,hd,hl,by linarith⟩
    · right; exact ⟨hp,hd,by linarith,hu⟩

/-- Exact cutoff, sign filter and orientation for the original bill. -/
theorem low_eq (hn : threshold ≤ N) :
    (R66A12.panel N (R70A04.price N)).filter (fun x => V04.size N x.2 < 0.1345) =
      pairs N 1 ∪ pairs N 2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨hp,hu⟩ := mem_filter.mp hx
    obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,hq⟩ := mem_product.mp hm
    rcases mem_union.mp ((sides hn).mpr ⟨hq,hu⟩) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hr,h⟩,hne⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hr,h⟩,hne⟩)
  · intro hx
    have g {k : ℕ} (hk : k < 3) (hk' : 0 < k) (hx : x ∈ pairs N k) :
        x ∈ (R66A12.panel N (R70A04.price N)).filter (fun x => V04.size N x.2 < 0.1345) := by
      obtain ⟨hm,hne⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hm
      have hv : x.2 ∈ J12a.band N 1 ∪ J12a.band N 2 := by
        rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
        · exact mem_union_left _ hq
        · exact mem_union_right _ hq
      obtain ⟨hs,hu⟩ := (sides hn).mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,hne⟩,
        (flat hn hk hk' hx).symm ▸ (fee_bounds hr).1⟩,hu⟩
    rcases mem_union.mp hx with h|h
    · exact g (by decide : 1 < 3) (by decide) h
    · exact g (by decide : 2 < 3) (by decide) h

def unspent (N : ℕ) :=
  ∑ x ∈ R66A12.panel N (R70A04.price N) with 0.1345 ≤ V04.size N x.2,
    R70A04.price N x * actual N x

theorem split_bill (hn : threshold ≤ N) :
    R66A12.bill N (R70A04.price N) = part N 1 + part N 2 + unspent N := by
  have hd : Disjoint (pairs N 1) (pairs N 2) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
    have h2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
    omega
  unfold R66A12.bill
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
    low_eq hn,sum_union hd]
  simp only [not_lt,part,unspent]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + spare N ≤
      0.238372850855147 * H N + 1.11118572714 * totalErr N + unspent N := by
  linarith only [split_bill hn,both hn he]

/- The old pair bound charges two orientations on every bag. On each
nonzero label the map from ordered pairs to bags is injective, so the
second copy can pay for the low bill without increasing totalErr. -/
open private Article169.R70A13.bag_label Article169.R70A13.compare_unit from R70A13
open private Article169.BM15.weighted from Route57.M15
open private Article169.Next75A14.combined_model from Next75A14

def leftOver (N i : ℕ) :=
  2 * (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) - Article169.Side75A18.errSum N i

def reserve (N : ℕ) := ∑ i ∈ range 16, leftOver N i

theorem leftOver_nonneg (N i : ℕ) : 0 ≤ leftOver N i :=
  sub_nonneg.mpr (Article169.BM15.weighted N i (Article169.BM15.discrepancy N) (fun _ => abs_nonneg _))

private theorem single_price (hn : threshold ≤ N) (hb : b < 3) (hb' : 0 < b) :
    discrepancy N b ≤ leftOver N b := by
  have h : (∑ t ∈ bag N b, Article169.BM15.discrepancy N t) =
      Article169.Side75A18.errSum N b := by
    rw [bag,sum_image (R70A01.pair_inj (Nat.ne_of_gt hb'))]
    rfl
  have h0 : 0 ≤ Article169.Side75A18.errSum N b := sum_nonneg fun _ _ => abs_nonneg _
  rw [leftOver,h]
  linarith only [error_le hn hb hb',h0]

def balance (N : ℕ) := reserve N - discrepancy N 1 - discrepancy N 2

theorem balance_nonneg (hn : threshold ≤ N) : 0 ≤ balance N := by
  have hs : ({1,2} : Finset ℕ) ⊆ range 16 := by decide
  have h := sum_le_sum_of_subset_of_nonneg (f := leftOver N) hs
    (fun i _ _ => leftOver_nonneg N i)
  rw [sum_pair (by decide : (1:ℕ) ≠ 2)] at h
  unfold balance reserve
  linarith only [h,single_price hn (by decide : 1 < 3) (by decide),
    single_price hn (by decide : 2 < 3) (by decide)]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) +
      reserve N ≤ 6 * totalErr N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  unfold reserve leftOver Article169.Side75A18.errSum
  rw [sum_sub_distrib,← mul_sum]
  linarith only [h]

private theorem revised (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) + reserve N ≤
      BE11.base N * 0.139875933648524 + 6 * totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := sum_le_sum (s := range 16) fun i hi ↦
    Article169.R70A13.compare_unit hn he (mem_range.mp hi)
  rw [sum_add_distrib,← mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (Article169.Next75A14.combined_model hn) hb,
    shared hn he]

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04696468242433051 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) + reserve N ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R70A14.anchors hn he,revised hn he,BN09.exceptional_card hn]

/-- Subtract the two side bands before normalizing the common mass.
The explicit threshold lets us retain the previous logarithmic coefficient. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.367581410838207 * H N + 0.605954250457760 * (H N / log N) -
      9 * totalErr N + 198 * (H N / 10^150) + part N 1 + part N 2 + balance N <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  have hl := div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ) < 10^240) (K15.huge hn)
  unfold balance
  linarith only [clean_lower hn he,both_scaled hn he,hb,hp,hl,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.367581410838207 * H N + 0.605954250457760 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N + part N 1 + part N 2 + balance N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.367581410838207 * H N + 0.605954250457760 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N - Finish67.charge N + part N 1 + part N 2 + balance N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]


/-- Same signs as Count75.cost. Neither the ordered tail nor the credits
on genuine survivors are dropped. -/
def cost (N : ℕ) := unspent N + Panel74.tail N - Rank75.credit N - balance N

theorem cost_identity (hn : threshold ≤ N) :
    Count75.cost N = part N 1 + part N 2 + balance N + cost N := by
  unfold Count75.cost Reduction74.cost cost
  rw [split_bill hn]
  ring

theorem cost_upper (hn : threshold ≤ N) (he : Even N) :
    Count75.cost N + spare N ≤ 0.238372850855147 * H N + 1.11118572714 * totalErr N +
      unspent N + Panel74.tail N - Rank75.credit N := by
  unfold Count75.cost Reduction74.cost
  linarith only [bill hn he]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.3675705265180517 * H N + 0.605954250457760 * (H N / Real.log N) +
      3 * Base58.triples N - (32426499581/1195675000) * totalErr N -
      cost N < ((Band59.short N).card:ℝ) := by
  have hd := Side75A15.collision_refund hn
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  have hc := cost_identity hn
  unfold Count75.cost Rank75.credit at hc
  linarith only [ha,hc,Incidence75.aggregate hn,R71A12.mixed_lower hn he,
    Moment75.mixed_lower hn he,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,
    QuarticEnvelope74.bound hn he,hd,Rank75.priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.3900700982542217 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9) * totalErr N - cost N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.788531854259731422 * (H N + 0.999999999999 * (H N / Real.log N)) +
      Count75.gain N - 31.982212400001351520237 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.3675705265180517 * H N + 0.605954250457760 * (H N / Real.log N) -
      (32426499581/1195675000) * totalErr N - cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Next75A17.tradeoff hn he
  have hs : ((Band59.short N).card:ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Budget64.S Next75A17.cap at h
  unfold Count75.gain Next75A17.cap Sharp54.bill
  linarith only [h,R70A12.marked_le N,R71A08.base_tight hn he,Sharp54.account hn,
    before hn he,hs,hp,hq]

def middle (N : ℕ) :=
  unspent N - Rank75.credit N - balance N - Next75A01.missed N 0.1345 +
    ∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
      Panel74.residue N x * BP03.orderedActual N x

theorem mid_count (hn : threshold ≤ N) (he : Even N) :
    0.3479226625672217 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      middle N < (D b170 N:ℝ) := by
  have h := Close75.remove_edges hn he
  rw [cost_identity hn] at h
  unfold Close75.middle at h
  rw [split_bill hn] at h
  unfold middle
  linarith only [floor_count hn he,h]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.3900666589962217 * H N + 0.628453822193705 * (H N / log N) <
        cost N + (32426499581/1195675000 + 9) * totalErr N ∧
    0.3479192233092217 * H N + 0.628453822193705 * (H N / log N) <
        middle N + (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N := by
  exact ⟨by linarith only [floor_count hn he,hf],by linarith only [mid_count hn he,hf]⟩

end Article169.A76N14
