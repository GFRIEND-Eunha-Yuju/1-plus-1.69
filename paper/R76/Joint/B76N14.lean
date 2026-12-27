import A76N14
import A76N19

/-! Ordered 03 and 04 bills. Use the full product radius and integrate the
partner secant before dividing by the varying anchor denominator. The
derivative changes sign on this grid. A decreasing fractional price uses
its chord and an increasing one its tangent at the logarithmic mean. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.B76N14
open Finset Filter Real Sift Anchor57 BM19 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ15.e Article169.BQ15.w Article169.BQ15.len
  Article169.BQ15.cell Article169.BQ15.location Article169.BQ15.bounds
  Article169.BQ15.moments Article169.BQ15.parent Article169.BQ15.split3
  Article169.BQ15.blend Article169.BQ15.t Article169.BQ15.atSize
  Article169.BQ15.F Article169.BQ15.cap Article169.BQ15.vertex
  Article169.BQ15.s Article169.BQ15.level from Route60.Q15
open private Article169.BQ15.tail from Route60.Q15
open A76N14 (part discrepancy)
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

private def row (j b : ℕ) := col j (b+6)
private def v (j b : ℕ) := 0.2945/3 * row j b / (0.178 + e j)
private def mid (j : ℕ) := len j / w j
private def grad (j b : ℕ) := 0.2945/3 * (row (j+1) b - row j b) / len j
private def fall (j b : ℕ) :=
  if v (j+1) b ≤ v j b then (v j b - v (j+1) b) / len j
  else (0.2945/3 * row j b - grad j b * (0.178 + e j)) / (0.178+mid j)^2
private def base (j b : ℕ) :=
  if 0 ≤ fall j b then v j b + fall j b * e j
  else grad j b + fall j b * (0.178 + 2*mid j)
private def amount (j b : ℕ) := base j b * w j - fall j b *
    (if 0 ≤ fall j b then len j - 1/10^10 else len j + 1/10^12)
private def limit (b : ℕ) : ℚ := if b = 3 then 0.004689217071139 else 0.004970093980281

private theorem verts : ∀ j ∈ range 4, 100/1149 ≤ e j ∧ e j ≤ 0.105 ∧
    ∀ i ∈ range 11, 9 ≤ i →
      0.105 ≤ e i ∧ e (i+1) ≤ 0.15175 ∧ 0 ≤ offset j i ∧ 0 ≤ slope j i ∧
      top j i = offset j i + slope j i * e i ∧
      top j (i+1) = offset j i + slope j i * e (i+1) := by decide +kernel


private theorem rows : ∀ b ∈ range 5, 3 ≤ b →
    amount 0 b + amount 1 b + amount 2 b ≤ limit b ∧
    ∀ j ∈ range 3, 0 ≤ base j b ∧
      0.2945/3 * row j b = (base j b - fall j b * e j) * (0.178 + e j) -
        max 0 (-fall j b) * (e j-mid j)^2 ∧
      0.2945/3 * row (j+1) b = (base j b - fall j b * e (j+1)) * (0.178 + e (j+1)) -
        max 0 (-fall j b) * (e (j+1)-mid j)^2 := by decide +kernel

private def K (a y : ℝ) := Article169.BQ15.F a y + 1/10^10

private theorem chord {l u z y t : ℝ} (hl : 100/1149 ≤ l) (hu : u ≤ 0.15175)
    (hlu : l < u) (hy : y ≤ 0.15175) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : t*l+(1-t)*u = z) :
    K z y ≤ t*K l y + (1-t)*K u y := by
  have h := BP15.secant (by linarith only [hu,hy] : 1 ≤ (0.499899-u-y)*11.49)
    (by linarith only [hlu] : (0.499899-u-y)*11.49 < (0.499899-l-y)*11.49)
    (by linarith only [hu,hl]) ht ht'
  rw [show (0.499899-u-y)*11.49 + t*((0.499899-l-y)*11.49-(0.499899-u-y)*11.49) =
    (0.499899-z-y)*11.49 by linarith only [he]] at h
  unfold K Article169.BQ15.F
  linarith only [h]

private theorem corner (hj : j < 4) (hi : i < 12) :
    K (e j) (e i) ≤ (top j i:ℝ) := by
  have h := Article169.BQ15.vertex hj (show i < 23 by omega)
  unfold Article169.BQ15.s Article169.BQ15.level at h
  unfold K Article169.BQ15.F top e
  push_cast at h ⊢
  exact add_le_add h le_rfl

private theorem line (hj : j < 4) (hi : i < 11) (hi' : 9 ≤ i)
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
    (show (e j:ℝ) ≤ 0.15175 by linarith only [j']) ht ht' he
  have sym (x y : ℝ) : K x y = K y x := by unfold K Article169.BQ15.F; rw [sub_right_comm]
  rw [sym y,sym _ (e j),sym _ (e j)] at hch
  refine hch.trans ((add_le_add (mul_le_mul_of_nonneg_left (corner hj (by omega : i < 12)) ht)
    (mul_le_mul_of_nonneg_left (corner hj (by omega : i+1 < 12)) (sub_nonneg.mpr ht'))).trans_eq ?_)
  rw [h₀,h₁]
  push_cast
  linarith only [congrArg (fun s : ℝ => (slope j i:ℝ)*s) he]

private theorem column (hn : threshold ≤ N) (hj : j < 4) (hi : i < 11) (hi' : 9 ≤ i) :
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

private theorem node (hn : threshold ≤ N) (hj : j < 4) (hb : b < 5) (hb' : 3 ≤ b) :
    (∑ q ∈ J12a.band N b, K (e j) (V04.size N q) * Z13.a q) ≤ (row j b:ℝ) := by
  have ht : Article169.BQ15.cell N (b+6) = J12a.band N b := by
    simpa only [Nat.add_sub_cancel] using
      (Article169.BQ15.tail hn (by omega : 9 ≤ b+6) (by omega : b+6 < 22))
  rw [← ht]
  exact column hn hj (by omega : b+6 < 11) (by omega)

private theorem signed {l u x y z a d t v : ℝ} (hx : 0 < 0.178+x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : t*l+(1-t)*u = x)
    (hl : 0.2945/3*y = (a-d*l)*(0.178+l) - max 0 (-d)*(l-v)^2)
    (hu : 0.2945/3*z = (a-d*u)*(0.178+u) - max 0 (-d)*(u-v)^2) :
    (0.2945/3)/(0.178+x) * (t*y+(1-t)*z) ≤ a-d*x := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hx,← he]
  rcases le_total 0 d with hd|hd
  · rw [max_eq_left (neg_nonpos.mpr hd)] at hl hu
    linarith only [congrArg (fun s : ℝ => t*s) hl,congrArg (fun s : ℝ => (1-t)*s) hu,
      mul_nonneg (mul_nonneg hd (mul_nonneg ht (sub_nonneg.mpr ht'))) (sq_nonneg (u-l))]
  · rw [max_eq_right (neg_nonneg.mpr hd)] at hl hu
    linarith only [congrArg (fun s : ℝ => t*s) hl,congrArg (fun s : ℝ => (1-t)*s) hu,
      mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg (t*l+(1-t)*u-v))]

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

private theorem axis_le (hn : threshold ≤ N) (hj : j < 3) (hb : b < 5) (hb' : 3 ≤ b)
    (hr : r ∈ Article169.BQ15.cell N j) :
    axis N b r ≤ (base j b:ℝ) - (fall j b:ℝ)*V04.size N r := by
  obtain ⟨hl,hu⟩ := Article169.BQ15.location hn hr
  obtain ⟨ht,ht',he⟩ := Article169.BQ15.blend hj hl hu
  obtain ⟨ha,hab,_,hmax⟩ := Article169.BQ15.bounds (show j < 22 by omega)
  have hd : 0 < 0.178 + V04.size N r := by linarith only [ha,hl]
  obtain ⟨_,hy,hz⟩ := (rows b (mem_range.mpr hb) hb').2 j (mem_range.mpr hj)
  have hy' := congrArg (fun z : ℚ => (z:ℝ)) hy
  have hz' := congrArg (fun z : ℚ => (z:ℝ)) hz
  push_cast at hy' hz'
  unfold axis fee
  refine le_trans ?_ (signed hd ht ht' he hy' hz')
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (node hn (by omega : j < 4) hb hb') ht)
    (mul_le_mul_of_nonneg_left (node hn (by omega : j+1 < 4) hb hb') (sub_nonneg.mpr ht'))))
    (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hyq : V04.size N q ≤ 0.15175 := by
    have hh := (Article169.BP15.location hn (show b < 16 by omega) hq).2
    rcases (show b = 3 ∨ b = 4 by omega) with rfl|rfl <;>
      norm_num [Article169.BP15.edge, Tables.edges, List.getD] at hh <;> linarith
  rw [← mul_assoc,← mul_assoc (1-_),← add_mul]
  exact mul_le_mul_of_nonneg_right
    (chord ha ((hmax hj).trans (by norm_num)) hab hyq ht ht' he)
    (Article169.BN15.local_pos hn hq)

private theorem anchor_cell (hn : threshold ≤ N) (hj : j < 3) (hb : b < 5) (hb' : 3 ≤ b) :
    (∑ r ∈ Article169.BQ15.cell N j, Z13.a r * axis N b r) ≤ (amount j b:ℝ) := by
  have hj0 : j < 22 := by omega
  obtain ⟨hw,hl,hu⟩ := Article169.BQ15.moments hn hj0
  obtain ⟨ha,_⟩ := (rows b (mem_range.mpr hb) hb').2 j (mem_range.mpr hj)
  have ha' : 0 ≤ (base j b:ℝ) := by exact_mod_cast ha
  unfold amount w len
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_mul]
  refine le_trans (b := (base j b:ℝ) * (∑ r ∈ Article169.BQ15.cell N j, Z13.a r) -
      (fall j b:ℝ) * (∑ r ∈ Article169.BQ15.cell N j, V04.size N r * Z13.a r))
    ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hw ha') ?_)
  · rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun r hr => ?_
    refine (mul_le_mul_of_nonneg_left (axis_le hn hj hb hb' hr)
      (Article169.BN15.local_pos hn (Article169.BQ15.parent hn hj0 hr))).trans_eq (by ring)
  split
  · rename_i h
    push_cast
    exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
  · rename_i h
    push_cast
    exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast le_of_not_ge h)

private def model (N : ℕ) (x : ℕ × ℕ) :=
  Z13.a x.1 * (fee N x.1 * (K (V04.size N x.1) (V04.size N x.2) * Z13.a x.2))

private theorem model_bound (hn : threshold ≤ N) (hb : b < 5) (hb' : 3 ≤ b) :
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

private theorem flat (hn : threshold ≤ N) (hb : b < 5) (hb' : 3 ≤ b)
    (hx : x ∈ pairs N b) : R70A04.price N x = fee N x.1 := by
  have hq := (mem_product.mp (mem_filter.mp hx).1).2
  have hu : V04.size N x.2 ≤ 0.15175 := by
    have hh := (Article169.BP15.location hn (show b < 16 by omega) hq).2
    rcases (show b = 3 ∨ b = 4 by omega) with rfl|rfl <;>
      norm_num [Article169.BP15.edge, Tables.edges, List.getD] at hh <;> linarith
  unfold R70A04.price R70A04.share R66A12.high fee
  rw [max_eq_left (by linarith : V04.size N x.2 - 0.2945 ≤ 0),sub_zero,
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3)]

private theorem compare (hn : threshold ≤ N) (he : Even N) (hb : b < 5) (hb' : 3 ≤ b) :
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

theorem part_bound (hn : threshold ≤ N) (he : Even N) (hb : b < 5) (hb' : 3 ≤ b) :
    part N b ≤ BE11.base N * (limit b:ℝ) + discrepancy N b := by
  have ha : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  exact (compare hn he hb hb').trans (add_le_add
    (mul_le_mul_of_nonneg_left (model_bound hn hb hb') ha) le_rfl)

private theorem error_le (hn : threshold ≤ N) (hb : b < 5) (hb' : 3 ≤ b) :
    discrepancy N b ≤ 0.37039524238 * Article169.Side75A18.errSum N b := by
  rw [discrepancy,Article169.Side75A18.errSum,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [flat hn hb hb' hx]
  exact mul_le_mul_of_nonneg_right
    (fee_bounds (mem_product.mp (mem_filter.mp hx).1).1).2 (abs_nonneg _)

open private Article169.BP11.cut_iff from Route59.P11

private theorem side_iff (hn : threshold ≤ N) (hb : b < 5) (hb' : 3 ≤ b) :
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
    q ∈ J12a.band N 3 ∪ J12a.band N 4 ↔
    q ∈ V04.band N shifted (0.311545 + 0.089) ∧ 0.1345 ≤ V04.size N q ∧ V04.size N q < 0.15175 := by
  rw [mem_union,side_iff hn (by decide : 3 < 5) (by decide),
    side_iff hn (by decide : 4 < 5) (by decide),V04.mem_band]
  norm_num [Range52.edge, Tables.edges, List.getD,shifted]
  constructor
  · rintro (⟨hp,hd,hl,hu⟩|⟨hp,hd,hl,hu⟩) <;>
      exact ⟨⟨hp,hd,by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨hp,hd,_,_⟩,hl,hu⟩
    rcases lt_or_ge (V04.size N q) (571/4000) with h|h
    · left; exact ⟨hp,hd,hl,by linarith⟩
    · right; exact ⟨hp,hd,by linarith,hu⟩

/-- Exact cutoff, sign filter and orientation for the original bill. -/
theorem low_eq (hn : threshold ≤ N) :
    (R66A12.panel N (R70A04.price N)).filter (fun x => 0.1345 ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.15175) =
      pairs N 3 ∪ pairs N 4 := by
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
    have g {k : ℕ} (hk : k < 5) (hk' : 3 ≤ k) (hx : x ∈ pairs N k) :
        x ∈ (R66A12.panel N (R70A04.price N)).filter (fun x => 0.1345 ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.15175) := by
      obtain ⟨hm,hne⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hm
      have hv : x.2 ∈ J12a.band N 3 ∪ J12a.band N 4 := by
        rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
        · exact mem_union_left _ hq
        · exact mem_union_right _ hq
      obtain ⟨hs,hu⟩ := (sides hn).mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,hne⟩,
        (flat hn hk hk' hx).symm ▸ (fee_bounds hr).1⟩,hu⟩
    rcases mem_union.mp hx with h|h
    · exact g (by decide : 3 < 5) (by decide) h
    · exact g (by decide : 4 < 5) (by decide) h

def rest (N : ℕ) :=
  ∑ x ∈ R66A12.panel N (R70A04.price N) with 0.15175 ≤ V04.size N x.2,
    R70A04.price N x * actual N x

theorem split_rest (hn : threshold ≤ N) :
    A76N14.unspent N = part N 3 + part N 4 + rest N := by
  have hd : Disjoint (pairs N 3) (pairs N 4) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
    have h2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
    omega
  unfold A76N14.unspent
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.15175),
    filter_filter,filter_filter,low_eq hn,sum_union hd]
  refine congrArg (fun t : ℝ => part N 3 + part N 4 + t) ?_
  unfold rest
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,not_lt]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

def moment (N i : ℕ) :=
  ∑ p ∈ V20.survivors N, ∑ x ∈ pairs N i with x.1 ∣ N-p ∧ x.2 ∣ N-p, R70A04.price N x

theorem transpose (N i : ℕ) : moment N i = part N i := by
  simp only [moment,sum_filter (s := pairs N i)]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,BM01.actual_eq hx,mul_comm]

theorem scaled (hn : threshold ≤ N) (he : Even N) :
    part N 3 + part N 4 ≤ 0.009659311051420 * BE11.base N +
      discrepancy N 3 + discrepancy N 4 := by
  have h₁ := part_bound hn he (by decide : 3 < 5) (by decide)
  have h₂ := part_bound hn he (by decide : 4 < 5) (by decide)
  norm_num [limit] at h₁ h₂
  linarith only [h₁,h₂]

open private Article169.A76N14.error_le Article169.A76N14.single_price from A76N14
open private Article169.R70A13.bag_label from R70A13
open private Article169.A76N19.raw_upper Article169.A76N19.ordered_upper from A76N19
open private Article169.Next75A18.bound Article169.Next75A18.error
  Article169.Next75A18.joint_error from Next75A18
open A76N14 (leftOver reserve leftOver_nonneg)

private theorem bag_eq (N : ℕ) (hb : 0 < b) :
    (∑ t ∈ bag N b, Article169.BM15.discrepancy N t) =
      Article169.Side75A18.errSum N b := by
  rw [bag,sum_image (R70A01.pair_inj (Nat.ne_of_gt hb))]
  rfl

private theorem four_errors (hn : threshold ≤ N) (he : Even N) :
    Article169.Side75A18.errSum N 1 + Article169.Side75A18.errSum N 2 +
    Article169.Side75A18.errSum N 3 + Article169.Side75A18.errSum N 4 ≤
    3 * totalErr N := by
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
  have hs : ({1,2,3,4} : Finset ℕ) ⊆ range 16 := by decide
  have hh := (sum_le_sum_of_subset_of_nonneg
    (f := fun i => ∑ t ∈ bag N i, Article169.BM15.discrepancy N t)
    hs (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans h
  rw [sum_insert (by decide : 1 ∉ ({2,3,4} : Finset ℕ)),
      sum_insert (by decide : 2 ∉ ({3,4} : Finset ℕ)),sum_pair (by decide : (3:ℕ) ≠ 4),
      bag_eq N (by decide : 0 < 1),bag_eq N (by decide : 0 < 2),
      bag_eq N (by decide : 0 < 3),bag_eq N (by decide : 0 < 4)] at hh
  linarith only [hh]

theorem moments34 (hn : threshold ≤ N) (he : Even N) :
    moment N 3 + moment N 4 ≤ 0.124627710906089 * H N + 1.11118572714 * totalErr N := by
  have h := Article169.Next75A18.joint_error hn he
  change Article169.Side75A18.errSum N 3 + Article169.Side75A18.errSum N 4 ≤ _ at h
  rw [transpose,transpose]
  linarith only [scaled hn he,error_le hn (by decide : 3 < 5) (by decide),
    error_le hn (by decide : 4 < 5) (by decide),h,(show BE11.base N ≤ 12.902339539813 * H N from R66A10.scale hn he),P13.hpos (above hn)]

def spare (N : ℕ) := 1.11118572714 * totalErr N -
    (discrepancy N 1 + discrepancy N 2 + discrepancy N 3 + discrepancy N 4)

theorem spare_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ spare N := by
  unfold spare
  linarith only [four_errors hn he,Article169.A76N14.error_le hn (by decide : 1 < 3) (by decide),
    Article169.A76N14.error_le hn (by decide : 2 < 3) (by decide),
    error_le hn (by decide : 3 < 5) (by decide),error_le hn (by decide : 4 < 5) (by decide)]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + spare N ≤
      0.363000561761236 * H N + 1.11118572714 * totalErr N + rest N := by
  rw [A76N14.split_bill hn,split_rest hn]
  unfold spare
  linarith only [A76N14.both_scaled hn he,scaled hn he,(show BE11.base N ≤ 12.902339539813 * H N from R66A10.scale hn he),P13.hpos (above hn)]

def spent (N : ℕ) := discrepancy N 3 + discrepancy N 4 + 505/3396 *
    (Article169.Side75A18.errSum N 3 + Article169.Side75A18.errSum N 4)

def balance (N : ℕ) := A76N14.balance N - spent N

private theorem joint_price (hn : threshold ≤ N) (hb : b < 5) (hb' : 3 ≤ b) :
    discrepancy N b + 505/3396 * Article169.Side75A18.errSum N b ≤ leftOver N b := by
  have h0 : 0 ≤ Article169.Side75A18.errSum N b := sum_nonneg fun _ _ => abs_nonneg _
  rw [leftOver,bag_eq N (by omega : 0 < b)]
  linarith only [error_le hn hb hb',h0]

theorem balance_nonneg (hn : threshold ≤ N) : 0 ≤ balance N := by
  have hs : ({1,2,3,4} : Finset ℕ) ⊆ range 16 := by decide
  have h := sum_le_sum_of_subset_of_nonneg (f := leftOver N) hs
    (fun i _ _ => leftOver_nonneg N i)
  rw [sum_insert (by decide : 1 ∉ ({2,3,4} : Finset ℕ)),
      sum_insert (by decide : 2 ∉ ({3,4} : Finset ℕ)),sum_pair (by decide : (3:ℕ) ≠ 4)] at h
  unfold balance A76N14.balance reserve spent
  linarith only [h,Article169.A76N14.single_price hn (by decide : 1 < 3) (by decide),
    Article169.A76N14.single_price hn (by decide : 2 < 3) (by decide),
    joint_price hn (by decide : 3 < 5) (by decide),joint_price hn (by decide : 4 < 5) (by decide)]

/-- Charge the full divisibility moment and the smaller ordered residue
on the same two bags. The refund keeps the rejected part of the latter. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    part N 3 + part N 4 + Next75A18.mass N + A76N19.refund N 3 + A76N19.refund N 4 ≤
      0.155621612258633 * H N + spent N := by
  have h3 := Article169.A76N19.raw_upper hn he (Or.inl rfl)
  have h4 := Article169.A76N19.raw_upper hn he (Or.inr rfl)
  norm_num [Article169.Next75A18.bound] at h3 h4
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold spent A76N19.refund
  change A76N19.raw N 3 ≤ BE11.base N * (951796633 / 1000000000000) +
    505/3396 * Article169.Side75A18.errSum N 3 at h3
  change A76N19.raw N 4 ≤ BE11.base N * (725197859 / 500000000000) +
    505/3396 * Article169.Side75A18.errSum N 4 at h4
  linarith only [scaled hn he,Article169.A76N19.ordered_upper hn,h3,h4,hs,P13.hpos (above hn)]

def rejected (N i : ℕ) :=
  ∑ p ∈ V20.survivors N, if A76N19.eligible N p then A76N19.row N p i else 0

theorem joint_moments (hn : threshold ≤ N) (he : Even N) :
    moment N 3 + moment N 4 + Next75A18.mass N + rejected N 3 + rejected N 4 +
      balance N ≤ 0.155621612258633 * H N + A76N14.balance N := by
  rw [transpose,transpose]
  have h3 : rejected N 3 ≤ A76N19.refund N 3 := A76N19.transpose hn (Or.inl rfl)
  have h4 : rejected N 4 ≤ A76N19.refund N 4 := A76N19.transpose hn (Or.inr rfl)
  unfold balance
  linarith only [joint hn he,h3,h4]

def cost (N : ℕ) := rest N + Next75A18.tailFrom N 0.15175 - Rank75.credit N -
    balance N - Next75A01.missed N 0.1345

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.2232964459955887 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283) * totalErr N - cost N +
      A76N19.refund N 3 + A76N19.refund N 4 < (D b170 N:ℝ) := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter, filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hf := A76N14.floor_count hn he
  rw [A76N14.cost,split_rest hn,h,Next75A18.split] at hf
  unfold cost balance
  linarith only [hf,Next75A01.joint_saved hn he,joint hn he]

/-- Either lower estimate for the very same refund may be used, never their sum. -/
theorem analytic (hn : threshold ≤ N) (he : Even N) :
    0.2232986474347962 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 3/4*(A76N19.rate 3 + A76N19.rate 4)) *
        totalErr N - cost N + max (A76N19.gain N) (A76N19.oriented N) < (D b170 N:ℝ) := by
  rcases le_total (A76N19.gain N) (A76N19.oriented N) with h|h
  · rw [max_eq_right h]
    linarith only [floor_count hn he,A76N19.oriented_lower hn he]
  · rw [max_eq_left h]
    linarith only [floor_count hn he,A76N19.analytic hn he]

/-- Necessary condition for failure after all four small labels have been removed. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.2232952081767962 * H N + 0.628453822193705 * (H N / Real.log N) +
      max (A76N19.gain N) (A76N19.oriented N) < cost N +
      (32426499581/1195675000 + 9 + 104/283 + 3/4*(A76N19.rate 3 + A76N19.rate 4)) *
        totalErr N := by
  linarith only [analytic hn he,hf]

/-- Same remaining level cutoff as A76N14.middle, with sides 3 and 4 paid. -/
def middle (N : ℕ) :=
  rest N - Rank75.credit N - balance N - Next75A01.missed N 0.1345 +
    ∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
      Panel74.residue N x * BP03.orderedActual N x

theorem mid_count (hn : threshold ≤ N) (he : Even N) :
    0.2232971854347962 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 3/4*(A76N19.rate 3 + A76N19.rate 4)) *
        totalErr N - middle N + max (A76N19.gain N) (A76N19.oriented N) < (D b170 N:ℝ) := by
  have hx : Next75A18.tailFrom N 0.15175 ≤
      (∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
        Panel74.residue N x * BP03.orderedActual N x) + Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom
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
  have hf := analytic hn he
  unfold cost at hf
  unfold middle
  linarith only [hf,hx,Next75A05.high_corner hn he]

end Article169.B76N14
