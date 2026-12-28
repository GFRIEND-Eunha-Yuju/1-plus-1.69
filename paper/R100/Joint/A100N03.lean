import A99N03

/-! Affine recovery of the three variable secant defects. The denominator
is kept local until the cubic lower envelope is applied.

The first tile uses A99N03.area_sum. Tiles 1 through 94 use 100 nested
intervals of maximum depth 0.00024995. Their greater width improves the
area coefficient to 4.1171e-8. The two separate offsets are summed against
the certified widths. In each of the three integrations the affine bound
contributes a factor K and an additive term C.

The signed bound retains the terms of A99N03.signed_full. Its stronger
version signed_residual also keeps the unused third moment error budget.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.A100N03
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.A93N03.mass Article169.A93N03.moment Article169.A93N03.w
  Article169.A93N03.lift_price Article169.A93N03.all_line from A93N03
open private Article169.R71A11.numeric_refined from R71A11
open A92N11 (main rad err)
variable {N i n p : ℕ} {S : Finset ℕ}

open private Article169.R66A10.edge Article169.R66A10.spanQ Article169.R66A10.node
  Article169.R66A10.width Article169.R66A10.tile Article169.R66A10.prime
  Article169.R66A10.tile_nonneg Article169.R66A10.gap Article169.R66A10.gap_bounds
  Article169.R66A10.c Article169.R66A10.F Article169.R66A10.axis
  Article169.R66A10.quad Article169.R66A10.loWt Article169.R66A10.hiWt
  Article169.R66A10.limit Article169.R66A10.zero Article169.R66A10.first
  Article169.R66A10.moments_bound Article169.R66A10.weights Article169.R66A10.endpoints
  Article169.R66A10.f_nonneg Article169.R66A10.Cover Article169.R66A10.coverAll
  Article169.R66A10.exchange Article169.R66A10.valueQ Article169.R66A10.quadQ
  Article169.R66A10.major from R66A10

open private Article169.A95N03.geometry from A95N03
local notation "node" => Article169.R66A10.node
local notation "wd" => Article169.R66A10.width
local notation "tile" => Article169.R66A10.tile

open private Article169.A99N03.area Article169.A99N03.area_sum
  Article169.A99N03.Good Article169.A99N03.axis_mono Article169.A99N03.quad_mono from A99N03
open A99N03 (area area_sum Good axis_mono quad_mono)

open private Article169.A99N03.inner Article169.A99N03.inner_sub from A99N03
open A99N03 (inner inner_sub)

private theorem span_large (hi0 : i ≠ 0) (hi : i < 95) : 0.0005 ≤ node (i+1)-node i := by
  have H : ∀ j ∈ range 95, j ≠ 0 → 0.0005 ≤ Article169.R66A10.spanQ j := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).mpr (H i (mem_range.mpr hi) hi0)
  unfold Article169.R66A10.spanQ at h
  push_cast at h
  exact h

private def depth (k : ℕ) : ℝ := k * 0.0000024995
private def val (k : ℕ) : ℝ := depth k * (0.0004999 - depth k)
private def wt (k : ℕ) : ℝ := 0.996 * (1 - depth k * (20000000 / 4999))
private def inc (k : ℕ) := val (k+1) - val k
private theorem depth_le {k : ℕ} (hk : k ≤ 100) : depth k ≤ 0.00024995 := by
  have h : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  unfold depth
  linarith
private theorem inc_nn {k : ℕ} (hk : k < 100) : 0 ≤ inc k := by
  have h := depth_le (Nat.succ_le_of_lt hk)
  have g : depth k ≤ depth (k+1) := by unfold depth; push_cast; linarith
  unfold inc val
  linarith only [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 0.0004999-depth k-depth (k+1) by linarith)]
private theorem grid (hi : i < 95) :
    0.996 * (wd i:ℝ) * node (i+1) + 1/10^11 ≤ node (i+1) - node i := by
  have h : ∀ j ∈ range 95, 0.996 * wd j * Article169.R66A10.edge (j+1) + 1/10^11 ≤
      Article169.R66A10.edge (j+1)-Article169.R66A10.edge j := by decide +kernel
  have g := (Rat.cast_le (K:=ℝ)).mpr (h i (mem_range.mpr hi))
  push_cast at g
  exact g

private theorem interior (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 95) {k : ℕ} (hk : k ≤ 100) :
    wt k * (wd i:ℝ) ≤ ∑ p ∈ inner N i (depth k), Z13.a p := by
  have ha := (Article169.A95N03.geometry hi).1
  have hs := span_large hi0 hi
  have hb := (Article169.R66A10.weights hi).2.2.2.2
  have h0 : 0 ≤ depth k := by unfold depth; positivity
  have hu := depth_le hk
  have h1 : 0.01 ≤ node i + depth k := by linarith
  have h2 : node i+depth k ≤ node (i+1)-depth k := by linarith
  have h3 : node (i+1)-depth k ≤ 1 := by linarith
  have h4 : 0 < node i+depth k := by linarith
  have h5 := h4.trans_le h2
  have hw : 0 ≤ (wd i:ℝ) := (Article169.R66A10.moments_bound hn hi).1.trans (Article169.R66A10.moments_bound hn hi).2.1
  have ht : 0 ≤ 1-depth k* (20000000 / 4999) := by linarith
  have hw' : 0 ≤ wt k := by unfold wt; positivity
  have hh := mul_nonneg (mul_nonneg hw' hw) h0
  refine le_trans ?_ (BD11.interval_lower hn h1 h2 h3)
  refine le_trans ?_ (sub_le_sub (Real.one_sub_inv_le_log_of_pos (div_pos h5 h4)) le_rfl)
  rw [inv_div,le_sub_iff_add_le,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ h5]
  unfold wt at hh ⊢
  linarith only [hh,hb,h0,mul_le_mul_of_nonneg_right (grid hi) ht,
    mul_le_mul_of_nonneg_right hs h0]

private theorem area_sum_aux (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 95) (hp : p ∈ tile N i)
    (n : ℕ) (hn' : n ≤ 100) :
    (∑ k ∈ range n, if p ∈ inner N i (depth (k+1)) then inc k else 0) ≤ val n ∧
    (∑ k ∈ range n, if p ∈ inner N i (depth (k+1)) then inc k else 0) ≤ area N i p := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    refine ⟨by norm_num [val,depth],?_⟩
    obtain ⟨l,u⟩ := Article169.R66A10.gap_bounds hn hp
    unfold Article169.R66A10.gap at l u
    unfold Article169.R66A10.spanQ at u
    rw [Rat.cast_sub] at u
    exact mul_nonneg l (sub_nonneg.mpr (by unfold Article169.R66A10.node V04.size; linarith only [u]))
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [sum_range_succ]
    split
    · rename_i h
      have ht : _ + inc k ≤ val (k+1) := add_le_of_le_sub_right (by rw [inc,sub_sub_cancel]; exact h1 : (∑ j ∈ range k, if p ∈ inner N i (depth (j+1)) then inc j else 0) ≤ val (k+1)-inc k)
      refine ⟨ht,ht.trans ?_⟩
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hl := log_pos hN
      have hpr := Article169.R66A10.prime hp
      have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
      obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp h).1
      have hp0 : Cut.z N (node i+depth (k+1)) ≤ p := le_of_not_gt fun h =>
        ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
      have hlo : node i + depth (k+1) ≤ V04.size N p := by
        rw [V04.size,le_div_iff₀ hl,← log_rpow h0]
        exact log_le_log (by positivity) (Nat.ceil_le.mp hp0)
      have hhi : V04.size N p ≤ node (i+1)-depth (k+1) := by
        rw [V04.size,div_le_iff₀ hl,← log_rpow h0]
        exact log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le
      unfold area val
      linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi),
        mul_nonneg (show 0 ≤ depth (k+1) by unfold depth; positivity)
          (show 0 ≤ node (i+1)-node i-0.0004999 by linarith only [span_large hi0 hi])]
    · rw [add_zero]
      have g := inc_nn (show k < 100 by omega)
      unfold inc at g
      exact ⟨h1.trans (by linarith only [g]),h2⟩

private theorem numeric : 4.1171e-8 ≤ ∑ k ∈ range 100, inc k * wt (k+1) := by
  let f (k : ℕ) : ℚ := k * 0.0000024995
  let g (k : ℕ) : ℚ := f k * (0.0004999-f k)
  have h : (4.1171e-8:ℚ) ≤ ∑ k ∈ range 100, (g (k+1)-g k)*(0.996*(1-f (k+1)* (20000000 / 4999))) := by
    unfold g f
    decide +kernel
  have q := (Rat.cast_le (K:=ℝ)).mpr h
  unfold g f at q
  push_cast at q
  unfold inc val wt depth
  push_cast
  exact q

private theorem area_large (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 95) :
    4.1171e-8 * (wd i:ℝ) ≤ ∑ p ∈ tile N i, area N i p * Z13.a p := by
  have hw := (Article169.R66A10.moments_bound hn hi).1.trans (Article169.R66A10.moments_bound hn hi).2.1
  refine (mul_le_mul_of_nonneg_right numeric hw).trans ?_
  rw [sum_mul]
  refine le_trans (b := ∑ k ∈ range 100, ∑ p ∈ tile N i,
    (if p ∈ inner N i (depth (k+1)) then inc k else 0) * Z13.a p) ?_ ?_
  · refine sum_le_sum fun k hk => ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (interior hi0 hn hi (Nat.succ_le_of_lt (mem_range.mp hk)))
      (inc_nn (mem_range.mp hk))).trans_eq ?_
    simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
    rw [show (tile N i).filter (fun p => p ∈ inner N i (depth (k+1))) = inner N i (depth (k+1)) by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun h => inner_sub (by unfold depth; positivity) hn h))]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (area_sum_aux hi0 hn hi hp 100 le_rfl).2 (Article169.R66A10.tile_nonneg hp)

private def defect (i : ℕ) : ℝ := if i = 0 then 3.5561e-8 else 4.1171e-8
private def offset (i : ℕ) : ℝ := if i = 0 then 0.000005682 else 0.000005279

private theorem local_area (hn : threshold ≤ N) (hi : i < 95) :
    defect i * (wd i:ℝ) ≤ ∑ p ∈ tile N i, area N i p * Z13.a p := by
  by_cases h : i = 0
  · rw [defect,ite_eq_left h]
    exact area_sum hn hi
  rw [defect,ite_eq_right h]
  exact area_large h hn hi

private def K : ℝ := 0.99999569
private def B : ℝ := 0.000005284
private def M : ℝ := 0.43528601247
private lemma kp : 0 ≤ K := by norm_num [K]
private lemma bp : 0 ≤ B := by norm_num [B]
private lemma mp : 0 ≤ M := by norm_num [M]

private theorem span_le (hi : i < 95) : node (i+1) - node i ≤ 0.0005 := by
  have H : ∀ j ∈ range 95, Article169.R66A10.spanQ j ≤ 0.0005 := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).mpr (H i (mem_range.mpr hi))
  unfold Article169.R66A10.spanQ at h
  push_cast at h
  exact h

-- For D = d-a and T = d-b, clear D²T. The two witnesses use
-- (D-z)²(D+z/2) ≥ 0 with z chosen separately for each tile width.
private theorem cubic (i : ℕ) {D T : ℝ} (hd : 0 < D) (ht : 0 < T) (hs : D - 0.0005 ≤ T) :
    (1-K) * (Article169.R66A10.c / T + 1/10^12) ≤
      Article169.R66A10.c / (D*T) / D * defect i + offset i := by
  have cl : 0.310021 ≤ Article169.R66A10.c := by norm_num [Article169.R66A10.c,ordinary]
  have cu : Article169.R66A10.c ≤ 0.310022 := by norm_num [Article169.R66A10.c,ordinary]
  have v := mul_le_mul_of_nonneg_left hs (sq_nonneg D)
  have w := mul_le_mul_of_nonneg_left cu (sq_nonneg D)
  unfold K defect offset
  by_cases hi : i = 0
  · rw [ite_eq_left hi,ite_eq_left hi]
    have h := mul_nonneg (sq_nonneg (D - 0.15712)) (show 0 ≤ D + 0.07856 by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < D^2*T by positivity)
    field_simp
    linarith only [h,v,w,cl,sq_nonneg D,mul_nonneg (sq_nonneg D) ht.le]
  rw [ite_eq_right hi,ite_eq_right hi]
  have h := mul_nonneg (sq_nonneg (D - 0.16909)) (show 0 ≤ D + 0.084545 by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < D^2*T by positivity)
  field_simp
  linarith only [h,v,w,cl,sq_nonneg D,mul_nonneg (sq_nonneg D) ht.le]

private theorem window (hn : threshold ≤ N) (hi : i < 95) {x y : ℝ}
    (hx : Good x) (hy : Good y) :
    Article169.R66A10.axis N (Article169.R66A10.tile N i) (Article169.R66A10.F x y) ≤ K *
      ((Article169.R66A10.loWt i : ℝ) * Article169.R66A10.F x y (Article169.R66A10.node i) + (Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y (Article169.R66A10.node (i+1))) + offset i * (wd i:ℝ) := by
  obtain ⟨hs,_,_,ha,hb⟩ := Article169.R66A10.weights hi
  have sp : (Article169.R66A10.spanQ i : ℝ) = Article169.R66A10.node (i+1) - Article169.R66A10.node i := by simp only [Article169.R66A10.spanQ,Article169.R66A10.node,Rat.cast_sub]
  let a := Article169.R66A10.node i
  let b := Article169.R66A10.node (i+1)
  let d := 0.499899 - (x+y)
  have hab : a ≤ b := sub_nonneg.mp (sp ▸ hs.le)
  have db : 0 < d-b := by unfold d b; linarith only [hx.2,hy.2,hb]
  have da : 0 < d-a := by linarith only [hab,db]
  have hc : 0 < Article169.R66A10.c := by norm_num [Article169.R66A10.c,ordinary]
  let m := Article169.R66A10.c / ((d-a)*(d-b))
  have hm : 0 ≤ m := by unfold m; positivity
  have he (z : ℝ) (hz : z ≤ b) :
      Article169.R66A10.F x y a + m * (z-a) - Article169.R66A10.F x y z = m * (z-a) * (b-z) / (d-z) := by
    have dz : 0 < d-z := by linarith only [hz,db]
    unfold Article169.R66A10.F
    rw [← sub_sub _ _ a,← sub_sub _ _ z]
    change Article169.R66A10.c / (d-a) + _ + _ - (Article169.R66A10.c / (d-z) + _) = _
    unfold m
    field_simp
    ring
  have heq : Article169.R66A10.F x y b = Article169.R66A10.F x y a + m * (b-a) := by
    have h := he b le_rfl
    rw [sub_self,mul_zero,zero_div] at h
    exact (sub_eq_zero.mp h).symm

  have hmax : (1-K) * Article169.R66A10.F x y b ≤ m / (d-a) * defect i + offset i := by
    unfold Article169.R66A10.F
    rw [← sub_sub _ _ b]
    exact cubic i da db (by unfold a b d; linarith only [span_le hi])
  have pt (p : ℕ) (hp : p ∈ Article169.R66A10.tile N i) :
      Article169.R66A10.F x y (V04.size N p) + m / (d-a) * area N i p ≤
        Article169.R66A10.F x y a + m * (V04.size N p-a) := by
    obtain ⟨hl,hu⟩ := Article169.R66A10.gap_bounds hn hp
    rw [sp] at hu
    change 0 ≤ V04.size N p - a at hl
    change V04.size N p - a ≤ b-a at hu
    have hz : V04.size N p ≤ b := by linarith only [hu]
    rw [add_comm,← le_sub_iff_add_le,he _ hz]
    change m / (d-a) * ((V04.size N p-a)*(b-V04.size N p)) ≤ _
    rw [div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hm hl) (sub_nonneg.mpr hz))
      (by linarith only [hz,db]) (by linarith only [hl])
  have hfit : Article169.R66A10.axis N (Article169.R66A10.tile N i) (Article169.R66A10.F x y) + m / (d-a) *
      (∑ p ∈ Article169.R66A10.tile N i, area N i p * Z13.a p) ≤ Article169.R66A10.F x y a * Article169.R66A10.zero N i + m * Article169.R66A10.first N i := by
    unfold Article169.R66A10.axis Article169.R66A10.zero Article169.R66A10.first
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc,← add_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (pt p hp) (Article169.R66A10.tile_nonneg hp)
  obtain ⟨_,h0,_,h1⟩ := Article169.R66A10.moments_bound hn hi
  have top : Article169.R66A10.F x y a * Article169.R66A10.zero N i + m * Article169.R66A10.first N i ≤
      (Article169.R66A10.loWt i : ℝ) * Article169.R66A10.F x y a + (Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y b := by
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (Article169.R66A10.f_nonneg hx.2 hy.2 ha))
      (mul_le_mul_of_nonneg_left h1 hm)).trans_eq ?_
    rw [heq,show b-a = (Article169.R66A10.spanQ i:ℝ) from sp.symm]
    unfold Article169.R66A10.loWt Article169.R66A10.hiWt
    push_cast
    field_simp
    ring

  let U := (Article169.R66A10.loWt i : ℝ) * Article169.R66A10.F x y a +
    (Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y b
  have hw := (Article169.R66A10.moments_bound hn hi).1.trans h0
  have ub : U ≤ Article169.R66A10.F x y b * (wd i:ℝ) := by
    have hf : Article169.R66A10.F x y a ≤ Article169.R66A10.F x y b := by
      rw [heq]
      exact le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr hab))
    refine (add_le_add (mul_le_mul_of_nonneg_left hf (Article169.R66A10.weights hi).2.1) (le_refl ((Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y b))).trans_eq ?_
    unfold Article169.R66A10.loWt
    push_cast
    ring
  have hred := mul_le_mul_of_nonneg_left (local_area hn hi) (div_nonneg hm da.le)
  have u1 := mul_le_mul_of_nonneg_left ub (show 0 ≤ 1-K by norm_num [K])
  have u2 := mul_le_mul_of_nonneg_right hmax hw
  change _ ≤ K * U + offset i * (wd i:ℝ)
  change _ ≤ U at top
  linarith only [hfit,top,hred,u1,u2]

private theorem widths : (∑ i ∈ range 95, (wd i:ℝ)) ≤ M := by
  have h : (∑ i ∈ range 95, wd i) ≤ 0.43528601247 := by decide +kernel
  have hu := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem axmass (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S 95) :
    (∑ p ∈ S, Z13.a p) ≤ M := by
  have h := Article169.A93N03.mass hn hs
  rw [Rat.cast_sum] at h
  exact h.trans widths

private theorem offsets : (∑ i ∈ range 95, offset i * (wd i:ℝ)) ≤ B * M := by
  have h : (∑ i ∈ range 95, (if i = 0 then 0.000005682 else 0.000005279) * wd i) ≤
      0.000005284 * 0.43528601247 := by decide +kernel
  have hu := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem axis_le (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S 95)
    {x y : ℝ} (hx : Good x) (hy : Good y) :
    Article169.R66A10.axis N S (Article169.R66A10.F x y) ≤ K * Article169.R66A10.quad 95 (Article169.R66A10.F x y) + B * M := by
  let g (p : ℕ) := Article169.R66A10.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.R66A10.f_nonneg hx.2 hy.2 (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range 95, if p ∈ Article169.R66A10.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range 95)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      refine le_trans ?_ (add_le_add le_rfl offsets)
      rw [sum_comm,Article169.R66A10.quad,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := (mem_range.mp hi).trans_le hs.1
      rw [← sum_filter]
      refine le_trans ?_ (window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ by
          have hb := (Article169.R66A10.endpoints hi').2.2
          have hgap := (Article169.R66A10.gap_bounds hn hp).2
          unfold Article169.R66A10.gap Article169.R66A10.spanQ at hgap
          rw [Rat.cast_sub, sub_le_sub_iff_right] at hgap
          exact mul_nonneg (Article169.R66A10.f_nonneg hx.2 hy.2
            (show V04.size N p ≤ 0.1345 from hgap.trans hb))
            (Article169.R66A10.tile_nonneg hp))

private theorem axstep (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S 95)
    {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, Good x → f x ≤ K * g x + b) :
    Article169.R66A10.axis N S f ≤ K * Article169.R66A10.axis N S g + b * M := by
  refine (axis_mono hs hn h).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (axmass hn hs) hb))
  simp only [Article169.R66A10.axis,add_mul,sum_add_distrib,mul_sum,mul_assoc]

private theorem qstep {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, Good x → f x ≤ K * g x + b) :
    Article169.R66A10.quad 95 f ≤ K * Article169.R66A10.quad 95 g + b * M := by
  refine (quad_mono (show 95 ≤ 95 from le_rfl) h).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left widths hb))
  unfold Article169.R66A10.quad
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Article169.R66A10.loWt
  push_cast
  ring

private def C := B * M * M * M
private lemma b1 : 0 ≤ B * M := mul_nonneg bp mp
private lemma b2 : 0 ≤ B * M * M := mul_nonneg b1 mp
private theorem integrated (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S 95) :
    Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N S (fun y ↦ Article169.R66A10.axis N S (Article169.R66A10.F x y))) ≤ K * (K * (K * (Article169.R66A10.valueQ 95 : ℝ) + C) + C) + C := by
  have flip (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F x z y := by unfold Article169.R66A10.F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F z x y := by
    unfold Article169.R66A10.F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ K * Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N S (fun y ↦ Article169.R66A10.quad 95 (Article169.R66A10.F x y))) + C := by
      refine axstep hn hs b2 fun x hx ↦ ?_
      exact axstep hn hs b1 fun y hy ↦ axis_le hn hs hx hy
    _ ≤ K * (K * Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.quad 95 (fun z ↦ Article169.R66A10.quad 95 (Article169.R66A10.F x z))) + C) + C := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine axstep hn hs b2 fun x hx ↦ ?_
      rw [Article169.R66A10.exchange]
      refine qstep b1 fun z hz ↦ ?_
      simp_rw [show (fun y ↦ Article169.R66A10.F x y z) = Article169.R66A10.F x z from funext fun y ↦ flip x y z]
      exact axis_le hn hs hx hz
    _ ≤ K * (K * (K * Article169.R66A10.quad 95 (fun z ↦ Article169.R66A10.quad 95 (fun y ↦ Article169.R66A10.quad 95 (Article169.R66A10.F z y))) + C) + C) + C := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      rw [Article169.R66A10.exchange N S 95 (fun x z ↦ Article169.R66A10.quad 95 (Article169.R66A10.F x z))]
      refine qstep b2 fun z hz ↦ ?_
      rw [Article169.R66A10.exchange]
      refine qstep b1 fun y hy ↦ ?_
      rw [show (fun x ↦ Article169.R66A10.F x z y) = Article169.R66A10.F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hz hy
    _ = _ := by
      unfold Article169.R66A10.valueQ Article169.R66A10.quadQ Article169.R66A10.quad Article169.R66A10.F Article169.R66A10.c ordinary Article169.R66A10.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      0.025163829339447 * (T09.X N * Q11.density (small N ordinary)) := by
  let S := early N
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * 0.025163982726013 := by
    have hn' := (Rat.cast_le (K := ℝ)).mpr Article169.R71A11.numeric_refined
    push_cast at hn'
    have hb := integrated hn (Article169.R66A10.coverAll hn)
    refine le_trans (le_of_eq ?_) (hb.trans ?_)
    · simp only [sum_product,Article169.R66A10.axis,sum_mul]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
      simp only [Article169.R66A10.major]
      ring
    unfold K C M B
    linarith only [hn']
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.43528601247 := axmass hn (Article169.R66A10.coverAll hn)
  have ht : (∑ p ∈ S, Article169.A93N03.w N p) ≤ 0.0474677981803 := by
    have h : Article169.R66A10.edge 95 - Article169.R66A10.edge 0 + (95:ℚ) / 10^12 ≤ 0.0474677981803 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    have hv := Article169.A93N03.moment hn (Article169.R66A10.coverAll hn)
    push_cast at hv
    exact hv.trans hu
  refine (Article169.A93N03.lift_price hn he (Article169.R66A10.coverAll hn).2.1 hi hm ht Article169.A93N03.all_line
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

/-- Unused third moment error budget, with the old error restored once. -/
def residual (N : ℕ) : ℝ :=
  Next75A17.tripleErr N + (4.902e-12 * H N - ∑ t ∈ (early N).powersetCard 3, err N t)

theorem residual_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr (A92N11.error hn he))

theorem slack_residual (hn : threshold ≤ N) (he : Even N) :
    0.00000336567252405 * H N + 0.00000336567742605 * (H N/log N) + residual N ≤ A78N06.tripleSlack N := by
  have hh : (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025163829339447 * (T09.X N * Q11.density (small N ordinary)) +
      (∑ t ∈ (early N).powersetCard 3, err N t) := by
    rw [BG17.moments_eq hn]
    refine le_trans ?_ (add_le_add (main_bound hn he) (le_refl _))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := P13.hpos (above hn)
  unfold A78N06.tripleSlack residual
  linarith only [hh,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.00000336567252405 * H N + 0.00000336567742605 * (H N/log N) ≤ A78N06.tripleSlack N := by
  exact (le_add_of_nonneg_right (residual_nonneg hn he)).trans (slack_residual hn he)

#print axioms main_bound

#print axioms slack

open Angle Tables Pricing
open Rows94 (retained retained_nn)
open A94N09 (scale)
open A95N09.Pool (uplift)
theorem signed_residual (hn : threshold ≤ N) (he : Even N) :
    66.8418245614603 * H N + 66.8418245616772 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N +
      5.8856815 * residual N < Budget64.S N := by
  have h := A97N03.ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained A94N09.Pool.gain uplift scale
  linarith only [h,slack_residual hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.8418245614603 * H N + 66.8418245616772 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5.8856815) (residual_nonneg hn he))) (signed_residual hn he)

#print axioms signed_residual

theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.8421215343902 * H N + 66.8421215346071 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N < Budget64.S N := by
  have h := signed_full hn he
  have hd := A97N09.positive_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.8421215343902 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.5280154297495 ∧
    Budget64.rowFee N < 1.5280154297495 ∧
    66.8421215343902 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.5280154297495 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows

end Article169.A100N03
