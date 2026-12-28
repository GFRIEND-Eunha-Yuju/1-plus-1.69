import A101N03
import A100N13

/-! A separate curvature budget for the pure [0,0,0] triple row.
Use the 144-cell mesh. The short initial cell is paid at full price.
For each regular cell 100 nested interiors give a uniform positive
secant remainder. None of the seven non-pure allowances are spent. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
open scoped Classical
namespace Article169.A102N03
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.A93N03.mass Article169.A93N03.moment Article169.A93N03.w
  Article169.A93N03.lift_price Article169.A93N03.first_line from A93N03
open private Article169.R71A11.numeric_refined from R71A11
open A92N11 (main rad err)
variable {N i n p : ℕ} {S : Finset ℕ}

open private Article169.TripleGrid74.edge Article169.TripleGrid74.spanQ Article169.TripleGrid74.node
  Article169.TripleGrid74.width Article169.TripleGrid74.tile Article169.TripleGrid74.prime
  Article169.TripleGrid74.tile_nonneg Article169.TripleGrid74.gap Article169.TripleGrid74.gap_bounds
  Article169.TripleGrid74.c Article169.TripleGrid74.F Article169.TripleGrid74.axis
  Article169.TripleGrid74.quad Article169.TripleGrid74.loWt Article169.TripleGrid74.hiWt
  Article169.TripleGrid74.limit Article169.TripleGrid74.zero Article169.TripleGrid74.first
  Article169.TripleGrid74.moments_bound Article169.TripleGrid74.weights Article169.TripleGrid74.endpoints
  Article169.TripleGrid74.f_nonneg Article169.TripleGrid74.Cover Article169.TripleGrid74.cover000 Article169.TripleGrid74.tile_upper
  Article169.TripleGrid74.exchange Article169.TripleGrid74.valueQ Article169.TripleGrid74.quadQ
  Article169.TripleGrid74.major from TripleGrid74Core

local notation "node" => Article169.TripleGrid74.node
local notation "wd" => Article169.TripleGrid74.width
local notation "tile" => Article169.TripleGrid74.tile


open private Article169.TripleGrid74.numeric000 from TripleGrid74Core
open private Article169.TripleGrid74.rows from TripleGrid74
open private Article169.BN17.first_sub from Route58.N17
open private Article169.A99N03.Good Article169.A99N03.on_prime from A99N03
open A99N03 (Good on_prime)
private theorem bounds (hi : i < 144) : 0.087 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ 0.105 := by
  have h : ∀ j ∈ range 144, 0.087 ≤ Article169.TripleGrid74.edge j ∧
      Article169.TripleGrid74.edge j ≤ Article169.TripleGrid74.edge (j+1) ∧ Article169.TripleGrid74.edge (j+1) ≤ 0.105 := by decide +kernel
  obtain ⟨l,t,r⟩ := h i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have r' := (Rat.cast_le (K:=ℝ)).mpr r
  push_cast at l' r'
  exact ⟨l',Rat.cast_le.mpr t,r'⟩

private theorem on_grid (hi : i < 144) : Good (node i) ∧ Good (node (i+1)) := by
  obtain ⟨h,k,l⟩ := bounds hi
  exact ⟨⟨h,by linarith⟩,⟨h.trans k,by linarith⟩⟩

private def inner (N i : ℕ) (t : ℝ) :=
  (primes (Cut.z N (Article169.TripleGrid74.node (i+1)-t)) \ primes (Cut.z N (Article169.TripleGrid74.node i+t))).filter (fun p ↦ ¬ p ∣ N)

private theorem inner_sub {t : ℝ} (ht : 0 ≤ t) (hn : threshold ≤ N) :
    inner N i t ⊆ Article169.TripleGrid74.tile N i := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have sub {a b : ℝ} (h : a ≤ b) : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub (sub_le_self _ ht) h1,
    fun h => h2 (sub (le_add_of_nonneg_right ht) h)⟩,hp'⟩


private def area (N i p : ℕ) := (V04.size N p - Article169.TripleGrid74.node i) * (Article169.TripleGrid74.node (i+1)-V04.size N p)

private theorem span_large (hi0 : i ≠ 0) (hi : i < 144) : 0.000125 ≤ node (i+1)-node i := by
  have H : ∀ j ∈ range 144, j ≠ 0 → 0.000125 ≤ Article169.TripleGrid74.spanQ j := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).mpr (H i (mem_range.mpr hi) hi0)
  unfold Article169.TripleGrid74.spanQ at h
  push_cast at h
  exact h

private def depth (k : ℕ) : ℝ := k * 0.00000062495
private def val (k : ℕ) : ℝ := depth k * (0.00012499 - depth k)
private def wt (k : ℕ) : ℝ := 0.999 * (1 - depth k * (200000000 / 12499))
private def inc (k : ℕ) := val (k+1) - val k
private theorem depth_le {k : ℕ} (hk : k ≤ 100) : depth k ≤ 0.000062495 := by
  have h : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  unfold depth
  linarith
private theorem inc_nn {k : ℕ} (hk : k < 100) : 0 ≤ inc k := by
  have h := depth_le (Nat.succ_le_of_lt hk)
  have g : depth k ≤ depth (k+1) := by unfold depth; push_cast; linarith
  unfold inc val
  linarith only [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 0.00012499-depth k-depth (k+1) by linarith)]
private theorem grid (hi : i < 144) :
    0.999 * (wd i:ℝ) * node (i+1) + 1/10^11 ≤ node (i+1) - node i := by
  have h : ∀ j ∈ range 144, 0.999 * wd j * Article169.TripleGrid74.edge (j+1) + 1/10^11 ≤
      Article169.TripleGrid74.edge (j+1)-Article169.TripleGrid74.edge j := by decide +kernel
  have g := (Rat.cast_le (K:=ℝ)).mpr (h i (mem_range.mpr hi))
  push_cast at g
  exact g

private theorem interior (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 144) {k : ℕ} (hk : k ≤ 100) :
    wt k * (wd i:ℝ) ≤ ∑ p ∈ inner N i (depth k), Z13.a p := by
  have ha := (bounds hi).1
  have hs := span_large hi0 hi
  have hb := (Article169.TripleGrid74.weights hi).2.2.2.2
  have h0 : 0 ≤ depth k := by unfold depth; positivity
  have hu := depth_le hk
  have h1 : 0.01 ≤ node i + depth k := by linarith
  have h2 : node i+depth k ≤ node (i+1)-depth k := by linarith
  have h3 : node (i+1)-depth k ≤ 1 := by linarith
  have h4 : 0 < node i+depth k := by linarith
  have h5 := h4.trans_le h2
  have hw : 0 ≤ (wd i:ℝ) := (Article169.TripleGrid74.moments_bound hn hi).1.trans (Article169.TripleGrid74.moments_bound hn hi).2.1
  have ht : 0 ≤ 1-depth k* (200000000 / 12499) := by linarith
  have hw' : 0 ≤ wt k := by unfold wt; positivity
  have hh := mul_nonneg (mul_nonneg hw' hw) h0
  refine le_trans ?_ (BD11.interval_lower hn h1 h2 h3)
  refine le_trans ?_ (sub_le_sub (Real.one_sub_inv_le_log_of_pos (div_pos h5 h4)) le_rfl)
  rw [inv_div,le_sub_iff_add_le,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ h5]
  unfold wt at hh ⊢
  linarith only [hh,hb,h0,mul_le_mul_of_nonneg_right (grid hi) ht,
    mul_le_mul_of_nonneg_right hs h0]

private theorem area_sum_aux (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 144) (hp : p ∈ tile N i)
    (n : ℕ) (hn' : n ≤ 100) :
    (∑ k ∈ range n, if p ∈ inner N i (depth (k+1)) then inc k else 0) ≤ val n ∧
    (∑ k ∈ range n, if p ∈ inner N i (depth (k+1)) then inc k else 0) ≤ area N i p := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    refine ⟨by norm_num [val,depth],?_⟩
    obtain ⟨l,u⟩ := Article169.TripleGrid74.gap_bounds hn hp
    unfold Article169.TripleGrid74.gap at l u
    unfold Article169.TripleGrid74.spanQ at u
    rw [Rat.cast_sub] at u
    exact mul_nonneg l (sub_nonneg.mpr (by unfold Article169.TripleGrid74.node V04.size; linarith only [u]))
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
      have hpr := Article169.TripleGrid74.prime hp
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
          (show 0 ≤ node (i+1)-node i-0.00012499 by linarith only [span_large hi0 hi])]
    · rw [add_zero]
      have g := inc_nn (show k < 100 by omega)
      unfold inc at g
      exact ⟨h1.trans (by linarith only [g]),h2⟩

private theorem numeric : 2.5815e-9 ≤ ∑ k ∈ range 100, inc k * wt (k+1) := by
  let f (k : ℕ) : ℚ := k * 0.00000062495
  let g (k : ℕ) : ℚ := f k * (0.00012499-f k)
  have h : (2.5815e-9:ℚ) ≤ ∑ k ∈ range 100, (g (k+1)-g k)*(0.999*(1-f (k+1)* (200000000 / 12499))) := by
    unfold g f
    decide +kernel
  have q := (Rat.cast_le (K:=ℝ)).mpr h
  unfold g f at q
  push_cast at q
  unfold inc val wt depth
  push_cast
  exact q

private theorem area_large (hi0 : i ≠ 0) (hn : threshold ≤ N) (hi : i < 144) :
    2.5815e-9 * (wd i:ℝ) ≤ ∑ p ∈ tile N i, area N i p * Z13.a p := by
  have hw := (Article169.TripleGrid74.moments_bound hn hi).1.trans (Article169.TripleGrid74.moments_bound hn hi).2.1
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
  exact mul_le_mul_of_nonneg_right (area_sum_aux hi0 hn hi hp 100 le_rfl).2 (Article169.TripleGrid74.tile_nonneg hp)

private def defect (i : ℕ) : ℝ := if i = 0 then 0 else 2.5815e-9
private def offset (i : ℕ) : ℝ := if i = 0 then 0.00000044 else 0.0000001694

private theorem local_area (hn : threshold ≤ N) (hi : i < 144) :
    defect i * (wd i:ℝ) ≤ ∑ p ∈ tile N i, area N i p * Z13.a p := by
  by_cases h : i = 0
  · rw [defect,ite_eq_left h]
    rw [zero_mul]
    refine sum_nonneg fun p hp => mul_nonneg ?_ (Article169.TripleGrid74.tile_nonneg hp)
    obtain ⟨l,hg⟩ := Article169.TripleGrid74.gap_bounds hn hp
    unfold Article169.TripleGrid74.gap Article169.TripleGrid74.spanQ at hg
    rw [Rat.cast_sub, sub_le_sub_iff_right] at hg
    exact mul_nonneg l (sub_nonneg.mpr hg)
  rw [defect,ite_eq_right h]
  exact area_large h hn hi

private def K : ℝ := 0.999999827
private def B : ℝ := 0.000000171
private def M : ℝ := 0.18768216326
private lemma kp : 0 ≤ K := by norm_num [K]
private lemma bp : 0 ≤ B := by norm_num [B]
private lemma mp : 0 ≤ M := by norm_num [M]

private theorem span_le (hi : i < 144) : node (i+1) - node i ≤ 0.000125 := by
  have H : ∀ j ∈ range 144, Article169.TripleGrid74.spanQ j ≤ 0.000125 := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ)).mpr (H i (mem_range.mpr hi))
  unfold Article169.TripleGrid74.spanQ at h
  push_cast at h
  exact h

-- After clearing D²T the regular cells use (D-z)²(D+z/2) ≥ 0.
private theorem cubic (i : ℕ) {D T : ℝ} (hd : 0 < D) (ht : 0 < T) (hs : D - 0.000125 ≤ T) (ht' : 0.125 ≤ T) :
    (1-K) * (Article169.TripleGrid74.c / T + 1/10^12) ≤
      Article169.TripleGrid74.c / (D*T) / D * defect i + offset i := by
  have cl : 0.310021 ≤ Article169.TripleGrid74.c := by norm_num [Article169.TripleGrid74.c,ordinary]
  have cu : Article169.TripleGrid74.c ≤ 0.310022 := by norm_num [Article169.TripleGrid74.c,ordinary]
  have v := mul_le_mul_of_nonneg_left hs (sq_nonneg D)
  have w := mul_le_mul_of_nonneg_left cu (sq_nonneg D)
  unfold K defect offset
  by_cases hi : i = 0
  · rw [ite_eq_left hi,ite_eq_left hi]
    have h : Article169.TripleGrid74.c / T ≤ 2.49 := by
      rw [div_le_iff₀ ht]
      linarith only [cu,ht']
    rw [mul_zero,zero_add]
    linarith only [h]
  rw [ite_eq_right hi,ite_eq_right hi]
  have h := mul_nonneg (sq_nonneg (D - 0.21125)) (show 0 ≤ D + 0.105625 by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < D^2*T by positivity)
  field_simp
  linarith only [h,v,w,cl,sq_nonneg D,mul_nonneg (sq_nonneg D) ht.le]

private theorem window (hn : threshold ≤ N) (hi : i < 144) {x y : ℝ}
    (hx : Good x) (hy : Good y) :
    Article169.TripleGrid74.axis N (Article169.TripleGrid74.tile N i) (Article169.TripleGrid74.F x y) ≤ K *
      ((Article169.TripleGrid74.loWt i : ℝ) * Article169.TripleGrid74.F x y (Article169.TripleGrid74.node i) + (Article169.TripleGrid74.hiWt i : ℝ) * Article169.TripleGrid74.F x y (Article169.TripleGrid74.node (i+1))) + offset i * (wd i:ℝ) := by
  obtain ⟨hs,_,_,ha,hb⟩ := Article169.TripleGrid74.weights hi
  have sp : (Article169.TripleGrid74.spanQ i : ℝ) = Article169.TripleGrid74.node (i+1) - Article169.TripleGrid74.node i := by simp only [Article169.TripleGrid74.spanQ,Article169.TripleGrid74.node,Rat.cast_sub]
  let a := Article169.TripleGrid74.node i
  let b := Article169.TripleGrid74.node (i+1)
  let d := 0.499899 - (x+y)
  have hab : a ≤ b := sub_nonneg.mp (sp ▸ hs.le)
  have db : 0 < d-b := by unfold d b; linarith only [hx.2,hy.2,hb]
  have da : 0 < d-a := by linarith only [hab,db]
  have hc : 0 < Article169.TripleGrid74.c := by norm_num [Article169.TripleGrid74.c,ordinary]
  let m := Article169.TripleGrid74.c / ((d-a)*(d-b))
  have hm : 0 ≤ m := by unfold m; positivity
  have he (z : ℝ) (hz : z ≤ b) :
      Article169.TripleGrid74.F x y a + m * (z-a) - Article169.TripleGrid74.F x y z = m * (z-a) * (b-z) / (d-z) := by
    have dz : 0 < d-z := by linarith only [hz,db]
    unfold Article169.TripleGrid74.F
    rw [← sub_sub _ _ a,← sub_sub _ _ z]
    change Article169.TripleGrid74.c / (d-a) + _ + _ - (Article169.TripleGrid74.c / (d-z) + _) = _
    unfold m
    field_simp
    ring
  have heq : Article169.TripleGrid74.F x y b = Article169.TripleGrid74.F x y a + m * (b-a) := by
    have h := he b le_rfl
    rw [sub_self,mul_zero,zero_div] at h
    exact (sub_eq_zero.mp h).symm

  have hmax : (1-K) * Article169.TripleGrid74.F x y b ≤ m / (d-a) * defect i + offset i := by
    unfold Article169.TripleGrid74.F
    rw [← sub_sub _ _ b]
    exact cubic i da db (by unfold a b d; linarith only [span_le hi])
      (by unfold b; linarith only [hx.2,hy.2,(bounds hi).2.2])
  have pt (p : ℕ) (hp : p ∈ Article169.TripleGrid74.tile N i) :
      Article169.TripleGrid74.F x y (V04.size N p) + m / (d-a) * area N i p ≤
        Article169.TripleGrid74.F x y a + m * (V04.size N p-a) := by
    obtain ⟨hl,hu⟩ := Article169.TripleGrid74.gap_bounds hn hp
    rw [sp] at hu
    change 0 ≤ V04.size N p - a at hl
    change V04.size N p - a ≤ b-a at hu
    have hz : V04.size N p ≤ b := by linarith only [hu]
    rw [add_comm,← le_sub_iff_add_le,he _ hz]
    change m / (d-a) * ((V04.size N p-a)*(b-V04.size N p)) ≤ _
    rw [div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hm hl) (sub_nonneg.mpr hz))
      (by linarith only [hz,db]) (by linarith only [hl])
  have hfit : Article169.TripleGrid74.axis N (Article169.TripleGrid74.tile N i) (Article169.TripleGrid74.F x y) + m / (d-a) *
      (∑ p ∈ Article169.TripleGrid74.tile N i, area N i p * Z13.a p) ≤ Article169.TripleGrid74.F x y a * Article169.TripleGrid74.zero N i + m * Article169.TripleGrid74.first N i := by
    unfold Article169.TripleGrid74.axis Article169.TripleGrid74.zero Article169.TripleGrid74.first
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc,← add_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (pt p hp) (Article169.TripleGrid74.tile_nonneg hp)
  obtain ⟨_,h0,_,h1⟩ := Article169.TripleGrid74.moments_bound hn hi
  have top : Article169.TripleGrid74.F x y a * Article169.TripleGrid74.zero N i + m * Article169.TripleGrid74.first N i ≤
      (Article169.TripleGrid74.loWt i : ℝ) * Article169.TripleGrid74.F x y a + (Article169.TripleGrid74.hiWt i : ℝ) * Article169.TripleGrid74.F x y b := by
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (Article169.TripleGrid74.f_nonneg hx.2 hy.2 ha))
      (mul_le_mul_of_nonneg_left h1 hm)).trans_eq ?_
    rw [heq,show b-a = (Article169.TripleGrid74.spanQ i:ℝ) from sp.symm]
    unfold Article169.TripleGrid74.loWt Article169.TripleGrid74.hiWt
    push_cast
    field_simp
    ring

  let U := (Article169.TripleGrid74.loWt i : ℝ) * Article169.TripleGrid74.F x y a +
    (Article169.TripleGrid74.hiWt i : ℝ) * Article169.TripleGrid74.F x y b
  have hw := (Article169.TripleGrid74.moments_bound hn hi).1.trans h0
  have ub : U ≤ Article169.TripleGrid74.F x y b * (wd i:ℝ) := by
    have hf : Article169.TripleGrid74.F x y a ≤ Article169.TripleGrid74.F x y b := by
      rw [heq]
      exact le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr hab))
    refine (add_le_add (mul_le_mul_of_nonneg_left hf (Article169.TripleGrid74.weights hi).2.1) (le_refl ((Article169.TripleGrid74.hiWt i : ℝ) * Article169.TripleGrid74.F x y b))).trans_eq ?_
    unfold Article169.TripleGrid74.loWt
    push_cast
    ring
  have hred := mul_le_mul_of_nonneg_left (local_area hn hi) (div_nonneg hm da.le)
  have u1 := mul_le_mul_of_nonneg_left ub (show 0 ≤ 1-K by norm_num [K])
  have u2 := mul_le_mul_of_nonneg_right hmax hw
  change _ ≤ K * U + offset i * (wd i:ℝ)
  change _ ≤ U at top
  linarith only [hfit,top,hred,u1,u2]

private theorem widths : (∑ i ∈ range 144, (wd i:ℝ)) ≤ M := by
  have h : (∑ i ∈ range 144, wd i) ≤ 0.18768216326 := by decide +kernel
  have hu := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem mass {S : Finset ℕ} {n : ℕ} (hn : threshold ≤ N)
    (hs : Article169.TripleGrid74.Cover N S n) :
    (∑ p ∈ S, Z13.a p) ≤ ((∑ i ∈ range n, Article169.TripleGrid74.width i : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ Article169.TripleGrid74.tile N i then Z13.a p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ Article169.TripleGrid74.tile N i then Z13.a p else 0)
        (fun i _ ↦ ite_nonneg (Article169.BN17.ap_nonneg (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← sum_filter]
      refine le_trans ?_ (Article169.TripleGrid74.tile_upper hn ((mem_range.mp hi).trans_le hs.1))
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun _ hp _ ↦ Article169.TripleGrid74.tile_nonneg hp)

private theorem axmass (hn : threshold ≤ N) (hs : Article169.TripleGrid74.Cover N S 144) :
    (∑ p ∈ S, Z13.a p) ≤ M := by
  have h := mass hn hs
  rw [Rat.cast_sum] at h
  exact h.trans widths

private theorem offsets : (∑ i ∈ range 144, offset i * (wd i:ℝ)) ≤ B * M := by
  have h : (∑ i ∈ range 144, (if i = 0 then 0.00000044 else 0.0000001694) * wd i) ≤
      0.000000171 * 0.18768216326 := by decide +kernel
  have hu := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem axis_le (hn : threshold ≤ N) (hs : Article169.TripleGrid74.Cover N S 144)
    {x y : ℝ} (hx : Good x) (hy : Good y) :
    Article169.TripleGrid74.axis N S (Article169.TripleGrid74.F x y) ≤ K * Article169.TripleGrid74.quad 144 (Article169.TripleGrid74.F x y) + B * M := by
  let g (p : ℕ) := Article169.TripleGrid74.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.TripleGrid74.f_nonneg hx.2 hy.2 (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range 144, if p ∈ Article169.TripleGrid74.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range 144)
        (f := fun i ↦ if p ∈ Article169.TripleGrid74.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      refine le_trans ?_ (add_le_add le_rfl offsets)
      rw [sum_comm,Article169.TripleGrid74.quad,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := (mem_range.mp hi).trans_le hs.1
      rw [← sum_filter]
      refine le_trans ?_ (window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ by
          have hb := (Article169.TripleGrid74.endpoints hi').2.2
          have hgap := (Article169.TripleGrid74.gap_bounds hn hp).2
          unfold Article169.TripleGrid74.gap Article169.TripleGrid74.spanQ at hgap
          rw [Rat.cast_sub, sub_le_sub_iff_right] at hgap
          exact mul_nonneg (Article169.TripleGrid74.f_nonneg hx.2 hy.2
            (show V04.size N p ≤ 0.1345 from hgap.trans hb))
            (Article169.TripleGrid74.tile_nonneg hp))

private theorem axis_mono (hs : Article169.TripleGrid74.Cover N S n) (hn : threshold ≤ N) {f g : ℝ → ℝ}
    (h : ∀ x, Good x → f x ≤ g x) : Article169.TripleGrid74.axis N S f ≤ Article169.TripleGrid74.axis N S g :=
  sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
    (h _ (on_prime hn (hs.2.1 hp))) (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hn : n ≤ 144) {f g : ℝ → ℝ}
    (h : ∀ x, Good x → f x ≤ g x) : Article169.TripleGrid74.quad n f ≤ Article169.TripleGrid74.quad n g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hu,_,_⟩ := Article169.TripleGrid74.weights ((mem_range.mp hi).trans_le hn)
  obtain ⟨ha,hb⟩ := on_grid ((mem_range.mp hi).trans_le hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
    (mul_le_mul_of_nonneg_left (h _ hb) hu)

private theorem axstep (hn : threshold ≤ N) (hs : Article169.TripleGrid74.Cover N S 144)
    {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, Good x → f x ≤ K * g x + b) :
    Article169.TripleGrid74.axis N S f ≤ K * Article169.TripleGrid74.axis N S g + b * M := by
  refine (axis_mono hs hn h).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (axmass hn hs) hb))
  simp only [Article169.TripleGrid74.axis,add_mul,sum_add_distrib,mul_sum,mul_assoc]

private theorem qstep {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, Good x → f x ≤ K * g x + b) :
    Article169.TripleGrid74.quad 144 f ≤ K * Article169.TripleGrid74.quad 144 g + b * M := by
  refine (quad_mono (show 144 ≤ 144 from le_rfl) h).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left widths hb))
  unfold Article169.TripleGrid74.quad
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Article169.TripleGrid74.loWt
  push_cast
  ring

private def C := B * M * M * M
private lemma b1 : 0 ≤ B * M := mul_nonneg bp mp
private lemma b2 : 0 ≤ B * M * M := mul_nonneg b1 mp
private theorem integrated (hn : threshold ≤ N) (hs : Article169.TripleGrid74.Cover N S 144) :
    Article169.TripleGrid74.axis N S (fun x ↦ Article169.TripleGrid74.axis N S (fun y ↦ Article169.TripleGrid74.axis N S (Article169.TripleGrid74.F x y))) ≤ K * (K * (K * (Article169.TripleGrid74.valueQ 144 : ℝ) + C) + C) + C := by
  have flip (x y z : ℝ) : Article169.TripleGrid74.F x y z = Article169.TripleGrid74.F x z y := by unfold Article169.TripleGrid74.F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.TripleGrid74.F x y z = Article169.TripleGrid74.F z x y := by
    unfold Article169.TripleGrid74.F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ K * Article169.TripleGrid74.axis N S (fun x ↦ Article169.TripleGrid74.axis N S (fun y ↦ Article169.TripleGrid74.quad 144 (Article169.TripleGrid74.F x y))) + C := by
      refine axstep hn hs b2 fun x hx ↦ ?_
      exact axstep hn hs b1 fun y hy ↦ axis_le hn hs hx hy
    _ ≤ K * (K * Article169.TripleGrid74.axis N S (fun x ↦ Article169.TripleGrid74.quad 144 (fun z ↦ Article169.TripleGrid74.quad 144 (Article169.TripleGrid74.F x z))) + C) + C := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine axstep hn hs b2 fun x hx ↦ ?_
      rw [Article169.TripleGrid74.exchange]
      refine qstep b1 fun z hz ↦ ?_
      simp_rw [show (fun y ↦ Article169.TripleGrid74.F x y z) = Article169.TripleGrid74.F x z from funext fun y ↦ flip x y z]
      exact axis_le hn hs hx hz
    _ ≤ K * (K * (K * Article169.TripleGrid74.quad 144 (fun z ↦ Article169.TripleGrid74.quad 144 (fun y ↦ Article169.TripleGrid74.quad 144 (Article169.TripleGrid74.F z y))) + C) + C) + C := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      rw [Article169.TripleGrid74.exchange N S 144 (fun x z ↦ Article169.TripleGrid74.quad 144 (Article169.TripleGrid74.F x z))]
      refine qstep b2 fun z hz ↦ ?_
      rw [Article169.TripleGrid74.exchange]
      refine qstep b1 fun y hy ↦ ?_
      rw [show (fun x ↦ Article169.TripleGrid74.F x z y) = Article169.TripleGrid74.F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hz hy
    _ = _ := by
      unfold Article169.TripleGrid74.valueQ Article169.TripleGrid74.quadQ Article169.TripleGrid74.quad Article169.TripleGrid74.F Article169.TripleGrid74.c ordinary Article169.TripleGrid74.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

#print axioms integrated

open private Article169.R66A10.cover000 Article169.R66A10.major
  Article169.R66A10.F Article169.R66A10.c Article169.R66A10.edge
  Article169.R66A10.width from R66A10
open A93N03 (w first_line lift_price moment)

theorem first_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, main N t) ≤
      0.00160891115834412610 * (T09.X N * Q11.density (small N ordinary)) := by
  let S := J12a.band N 0
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * 0.00160891891305821146 := by
    have hn' := (Rat.cast_le (K := ℝ)).mpr (Article169.TripleGrid74.numeric000 TripleGrid74.verifiedCost TripleGrid74.verifiedIndex Article169.TripleGrid74.rows)
    push_cast at hn'
    have hb := integrated hn (Article169.TripleGrid74.cover000 hn)
    refine le_trans (le_of_eq ?_) (hb.trans ?_)
    swap
    · unfold K C M B
      linarith only [hn']
    simp only [sum_product,Article169.TripleGrid74.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major,Article169.R66A10.F,Article169.R66A10.c,Article169.TripleGrid74.F,Article169.TripleGrid74.c]
    ring
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.18768216326 := by
    have h : (∑ i ∈ range 36, Article169.R66A10.width i) ≤ 0.18768216326 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    exact (Article169.A93N03.mass hn (Article169.R66A10.cover000 hn)).trans hu
  have ht : (∑ p ∈ S, w N p) ≤ 0.0179677981213 := by
    have h : Article169.R66A10.edge 36 - Article169.R66A10.edge 0 + (36:ℚ) / 10^12 ≤ 0.0179677981213 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    have hv := moment hn (Article169.R66A10.cover000 hn)
    push_cast at hv
    exact hv.trans hu
  refine (lift_price hn he (Article169.R66A10.cover000 hn).2.1 hi hm ht first_line
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

theorem first_actual (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.00160891115834412610 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
  have hu : (∑ t ∈ (J12a.band N 0).powersetCard 3, err N t) ≤ 4.902e-12 * H N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) (A92N11.error hn he)
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
  have hh : Base58.triples N ≤
      0.00160891115834412610 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [Base58.triples,BM17.anchor_eq]
    refine le_trans ?_ (add_le_add (first_bound hn he) hu)
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  exact hh

#print axioms first_bound
#print axioms first_actual
theorem pure_slack (hn : threshold ≤ N) (he : Even N) :
    15.5470187 * (0.000000103529919264538 * H N + 0.000000103534821264438 * (H N/log N)) ≤ A86N17.splitSaving N := by
  have hh := first_actual hn he
  have hp := P13.hpos (above hn)
  obtain ⟨hx,hy⟩ := Next75A17.pure_bounds hn he
  have hz : 0 ≤ Next75A17.pureErr N := (le_max_left _ _).trans hx
  unfold A86N17.splitSaving Next75A17.cap
  linarith only [hh,hy,hz,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]


open Angle Tables Pricing
open Rows94 (retained retained_nn)
open A95N09.Pool (uplift)
open A94N09 (scale)
open A100N03 (residual residual_nonneg slack_residual)
open A101N03 (refund_lower room room_nn)
theorem signed_room (hn : threshold ≤ N) (he : Even N) :
    66.841832020861608034 * H N + 66.841832021078508034 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N +
      5.8856815 * residual N + room N < Budget64.S N := by
  have h := A101N03.ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained A94N09.Pool.gain uplift scale
  linarith only [h,refund_lower hn he,slack_residual hn he,pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed_residual (hn : threshold ≤ N) (he : Even N) :
    66.841832020861608034 * H N + 66.841832021078508034 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N +
      5.8856815 * residual N < Budget64.S N := by
  linarith only [signed_room hn he,room_nn hn he]

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841832020861608034 * H N + 66.841832021078508034 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  linarith only [signed_room hn he,residual_nonneg hn he,room_nn hn he]

#print axioms signed_residual

theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.842128993791508034 * H N + 66.842128994008408034 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N +
      5.8856815 * residual N + room N < Budget64.S N := by
  have h := signed_room hn he
  have hd := A97N09.positive_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.842128993791508034 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,residual_nonneg hn he,room_nn hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528015015338283672 ∧
    Budget64.rowFee N < 1.528015015338283672 ∧
    66.842128993791508034 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528015015338283672 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows




#print axioms signed_room


open Fine66
open BQ16 (countAt)
open Pattern (freq)
variable {j : ℕ}

/-- Ordinary pair and triple charges have opposite signs. -/
def measured (N : ℕ) (k : List ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (if k.length = 2 then (1:ℝ) else -1) *
    (freq (V20.low N (N-p)) k : ℝ)

private theorem one (s : List ℕ) (j : ℕ) : freq s [j] = s.count j := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [freq,ih,List.count_cons]

private theorem ordered (s : List ℕ) (h : s.Pairwise (· ≤ ·)) (hij : i < j) :
    freq s [i,j] = s.count i * s.count j := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp h
    simp only [freq,one,ih hs,List.count_cons]
    by_cases hi : x = i
    · subst x
      simp [hij.ne,add_mul]
    by_cases hj : x = j
    · subst x
      have hh : xs.count i = 0 := List.count_eq_zero_of_not_mem fun h => hij.not_ge (hx i h)
      simp [hi,hh]
    simp [hi,hj]

private theorem counts (hp : p ∈ V20.survivors N) (hi : i < 16) :
    (V20.low N (N-p)).count i = countAt N p i := (BN01.band_card hp hi).symm

private theorem low_sorted (N p : ℕ) : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
  (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist

theorem cross_eq (N : ℕ) (hij : i < j) (hj : j < 16) :
    measured N [i,j] = BQ16.cross N i j := by
  refine sum_congr rfl fun p hp => ?_
  rw [ordered _ (low_sorted N p) hij,counts hp (hij.trans hj),counts hp hj,Nat.cast_mul]
  simp

theorem diag_eq (N : ℕ) (hi : i < 16) :
    measured N [i,i] = BQ16.diag N i := by
  refine sum_congr rfl fun p hp => ?_
  have h : freq (V20.low N (N-p)) [i,i] = ((V20.low N (N-p)).count i).choose 2 :=
    J02a.freq_replicate _ i 2
  rw [h,counts hp hi]
  simp

theorem cube_eq (N : ℕ) (hi : i < 16) :
    measured N [i,i,i] = -cube N i := by
  rw [cube,← sum_neg_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h : freq (V20.low N (N-p)) [i,i,i] = ((V20.low N (N-p)).count i).choose 3 :=
    J02a.freq_replicate _ i 3
  rw [h,counts hp hi]
  simp

private theorem abb (s : List ℕ) (hne : i ≠ j) :
    freq s [i,j,j] ≤ s.count i * (s.count j).choose 2 := by
  induction s with
  | nil => simp [freq]
  | cons x xs ih =>
    have h : freq xs [j,j] = (xs.count j).choose 2 := J02a.freq_replicate _ j 2
    simp only [freq,h,List.count_cons]
    by_cases ha : x = i
    · subst x
      simpa [hne,add_mul] using ih
    by_cases hb : x = j
    · subst x
      simp [ha,Nat.choose_succ_succ,mul_add]
      omega
    simpa [ha,hb] using ih

private theorem aab (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hij : i < j) :
    freq s [i,i,j] ≤ s.count j * (s.count i).choose 2 := by
  induction s with
  | nil => simp [freq]
  | cons x xs ih =>
    have ht := (List.pairwise_cons.mp hs).2
    specialize ih ht
    simp only [freq,ordered xs ht hij,List.count_cons]
    by_cases ha : x = i
    · subst x
      simp [hij.ne,Nat.choose_succ_succ,mul_add,mul_comm]
      omega
    by_cases hb : x = j
    · subst x
      simp [ha,add_mul]
      omega
    simpa [ha,hb] using ih

theorem triple_abb (N : ℕ) (hij : i < j) (hj : j < 16) :
    -tri N i j ≤ measured N [i,j,j] := by
  rw [tri,← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := abb (V20.low N (N-p)) hij.ne
  rw [counts hp (hij.trans hj),counts hp hj] at h
  simp only [List.length_cons,List.length_nil,show (0+1+1+1:ℕ) ≠ 2 by decide,
    ↓reduceIte,neg_one_mul,neg_le_neg_iff]
  exact_mod_cast h

theorem triple_aab (N : ℕ) (hij : i < j) (hj : j < 16) :
    -tri N j i ≤ measured N [i,i,j] := by
  rw [tri,← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := aab _ (low_sorted N p) hij
  rw [counts hp (hij.trans hj),counts hp hj] at h
  simp only [List.length_cons,List.length_nil,show (0+1+1+1:ℕ) ≠ 2 by decide,
    ↓reduceIte,neg_one_mul,neg_le_neg_iff]
  exact_mod_cast h

private theorem query_pair (s : List ℕ) (hi : i < 16) (j : ℕ) :
    (queries s).count [i,j] = freq (s.filter (· < 16)) [i,j] := by
  have hc : freq ((s.filter (· < 16)).map coarse) [i,j] = 0 := by
    rw [Pattern.freq_eq]
    apply List.count_eq_zero_of_not_mem
    intro h
    have hm := (List.mem_sublistsLen.mp h).1.subset (List.mem_cons_self (a:=i))
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
    unfold coarse at hx
    omega
  have hsw : (if 0 ∈ s then [[2001]] else []).count [i,j] = 0 := by split <;> simp
  have hu (t : List ℕ) : (t.map fun x ↦ [x]).count [i,j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [← Pattern.fast_eq]
  simp [Pattern.fast,hsw,hu,hc]

private theorem query_three (s : List ℕ) (i j k : ℕ) :
    (queries s).count [i,j,k] = freq (s.filter (· < 16)) [i,j,k] := by
  have hsw : (if 0 ∈ s then [[2001]] else []).count [i,j,k] = 0 := by split <;> simp
  have hu (t : List ℕ) : (t.map fun x ↦ [x]).count [i,j,k] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [← Pattern.fast_eq]
  simp [Pattern.fast,hsw,hu]

private theorem two_shape (k : List ℕ) (h : k.length = 2) : ∃ i j, k = [i,j] := by
  match k with
  | [i,j] => exact ⟨i,j,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

private theorem three_shape (k : List ℕ) (h : k.length = 3) : ∃ i j k', k = [i,j,k'] := by
  match k with
  | [i,j,k'] => exact ⟨i,j,k',rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem observed (N : ℕ) (r : Row) (hr : r ∈ rows)
    (hk : (r.key.length = 2 ∧ r.key.headD 0 < 16) ∨ r.key.length = 3) :
    Book52.obs N r = measured N r.key := by
  have h3 : ∀ t ∈ rows, t.key.length = 3 → t.sign = -1 := by decide +kernel
  rw [Book52.obs,row_pool,measured,V20.survivors,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold Tables.term
  split
  · rcases hk with ⟨hl,hb⟩|hl
    · have hp := J02a.pair_sign r hr hl
      obtain ⟨i,j,h⟩ := two_shape _ hl
      rw [h] at hb
      simp only [List.headD_cons] at hb
      simp [incidence,h,hp,query_pair _ hb,V20.low]
    · have hp := h3 r hr hl
      obtain ⟨i,j,k,h⟩ := three_shape _ hl
      simp [incidence,h,hp,query_three,V20.low]
  · rfl
#print axioms observed

open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

private theorem normalized (hn : threshold ≤ N) (he : Even N) :
    1.00000001025 * H N ≤ Article169.Next75A17.base N := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N :=
    A93N16.base_two hn he
  unfold BE11.base at hb
  linarith only [hb,Article169.Next75A17.base_id N,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem zero_diag (hn : threshold ≤ N) (he : Even N) :
    0.213 * H N ≤ measured N [0,0] := by
  rw [diag_eq N (by decide : 0 < 16)]
  have h : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ A94N09.diagonal N, A94N09.old N t := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold A94N09.old Ideal53.price; ring
  have hb := A93N16.base_two hn he
  unfold BE11.base at hb
  have hp := P13.hpos (above hn)
  have hd := A97N09.diag_lift hn he
  unfold scale at hd
  linarith only [hd,h,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private theorem upper (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.902338932367023 * H N := by
  have h := A100N13.scale hn he
  unfold BE11.base at h
  linarith only [h,P13.hpos (above hn)]

private theorem entry_0_0 (hn : threshold ≤ N) (he : Even N) :
    (0.213:ℝ) * H N ≤ measured N [0,0] := by
  exact zero_diag hn he

private theorem entry_0_4 (hn : threshold ≤ N) (he : Even N) :
    (0.1193352606329018:ℝ) * H N ≤ measured N [0,4] := by
  rw [cross_eq N (by decide : 0 < 4) (by decide)]
  linarith only [A97N03.shifted04 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_5 (hn : threshold ≤ N) (he : Even N) :
    (0.1717385311798961:ℝ) * H N ≤ measured N [0,5] := by
  rw [cross_eq N (by decide : 0 < 5) (by decide)]
  linarith only [A97N03.shifted05 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_6 (hn : threshold ≤ N) (he : Even N) :
    (0.1550571873003068:ℝ) * H N ≤ measured N [0,6] := by
  rw [cross_eq N (by decide : 0 < 6) (by decide)]
  linarith only [A97N03.shifted06 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_7 (hn : threshold ≤ N) (he : Even N) :
    (0.0812669364341057:ℝ) * H N ≤ measured N [0,7] := by
  rw [cross_eq N (by decide : 0 < 7) (by decide)]
  linarith only [A97N03.shifted07 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_4 (hn : threshold ≤ N) (he : Even N) :
    (0.0745430821138810:ℝ) * H N ≤ measured N [1,4] := by
  rw [cross_eq N (by decide : 1 < 4) (by decide)]
  linarith only [A97N03.shifted14 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_5 (hn : threshold ≤ N) (he : Even N) :
    (0.1035138387002522:ℝ) * H N ≤ measured N [1,5] := by
  rw [cross_eq N (by decide : 1 < 5) (by decide)]
  linarith only [A97N03.shifted15 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_6 (hn : threshold ≤ N) (he : Even N) :
    (0.0861451138740177:ℝ) * H N ≤ measured N [1,6] := by
  rw [cross_eq N (by decide : 1 < 6) (by decide)]
  linarith only [A97N03.shifted16 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_2_4 (hn : threshold ≤ N) (he : Even N) :
    (0.0596173165714372:ℝ) * H N ≤ measured N [2,4] := by
  rw [cross_eq N (by decide : 2 < 4) (by decide)]
  linarith only [A97N03.shifted24 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_2_5 (hn : threshold ≤ N) (he : Even N) :
    (0.0781037879159374:ℝ) * H N ≤ measured N [2,5] := by
  rw [cross_eq N (by decide : 2 < 5) (by decide)]
  linarith only [A97N03.shifted25 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_7 (hn : threshold ≤ N) (he : Even N) :
    (0.0387942761623592:ℝ) * H N ≤ measured N [1,7] := by
  rw [cross_eq N (by decide : 1 < 7) (by decide)]
  linarith only [A97N03.shifted17 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_2_6 (hn : threshold ≤ N) (he : Even N) :
    (0.0554265106320586:ℝ) * H N ≤ measured N [2,6] := by
  rw [cross_eq N (by decide : 2 < 6) (by decide)]
  linarith only [A97N03.shifted26 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_8 (hn : threshold ≤ N) (he : Even N) :
    (0.0174168806533104:ℝ) * H N ≤ measured N [0,8] := by
  rw [cross_eq N (by decide : 0 < 8) (by decide)]
  linarith only [A97N03.shifted08 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_8 (hn : threshold ≤ N) (he : Even N) :
    (0.0071325435549941:ℝ) * H N ≤ measured N [1,8] := by
  rw [cross_eq N (by decide : 1 < 8) (by decide)]
  linarith only [A97N03.shifted18 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_3 (hn : threshold ≤ N) (he : Even N) :
    (0.0768396006789631:ℝ) * H N ≤ measured N [1,3] := by
  rw [cross_eq N (by decide : 1 < 3) (by decide)]
  linarith only [A97N03.shifted13 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_2_3 (hn : threshold ≤ N) (he : Even N) :
    (0.0631746564493090:ℝ) * H N ≤ measured N [2,3] := by
  rw [cross_eq N (by decide : 2 < 3) (by decide)]
  linarith only [A97N03.shifted23 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_9 (hn : threshold ≤ N) (he : Even N) :
    (0.0176958780582915:ℝ) * H N ≤ measured N [0,9] := by
  rw [cross_eq N (by decide : 0 < 9) (by decide)]
  linarith only [A97N03.shifted09 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_9 (hn : threshold ≤ N) (he : Even N) :
    (0.0065397684592156:ℝ) * H N ≤ measured N [1,9] := by
  rw [cross_eq N (by decide : 1 < 9) (by decide)]
  linarith only [A97N03.shifted19 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_10 (hn : threshold ≤ N) (he : Even N) :
    (0.0666677762958990:ℝ) * H N ≤ measured N [0,10] := by
  rw [cross_eq N (by decide : 0 < 10) (by decide)]
  linarith only [A97N03.shifted010 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_1 (hn : threshold ≤ N) (he : Even N) :
    (0.2846441979691963:ℝ) * H N ≤ measured N [0,1] := by
  rw [cross_eq N (by decide : 0 < 1) (by decide)]
  linarith only [A97N03.shifted01 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_2 (hn : threshold ≤ N) (he : Even N) :
    (0.2500690129412603:ℝ) * H N ≤ measured N [0,2] := by
  rw [cross_eq N (by decide : 0 < 2) (by decide)]
  linarith only [A97N03.shifted02 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_1 (hn : threshold ≤ N) (he : Even N) :
    (0.0938222358460267:ℝ) * H N ≤ measured N [1,1] := by
  rw [diag_eq N (by decide : 1 < 16)]
  linarith only [A97N03.shifted11 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_1_2 (hn : threshold ≤ N) (he : Even N) :
    (0.1620831955420564:ℝ) * H N ≤ measured N [1,2] := by
  rw [cross_eq N (by decide : 1 < 2) (by decide)]
  linarith only [A97N03.shifted12 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_2_2 (hn : threshold ≤ N) (he : Even N) :
    (0.0684171682055813:ℝ) * H N ≤ measured N [2,2] := by
  rw [diag_eq N (by decide : 2 < 16)]
  linarith only [A97N03.shifted22 hn he,normalized hn he,A94N09.scale_ge hn,P13.hpos (above hn)]

private theorem entry_0_0_0 (hn : threshold ≤ N) (he : Even N) :
    (-0.0207587170819252:ℝ) * H N ≤ measured N [0,0,0] := by
  rw [cube_eq N (by decide : 0 < 16)]
  change _ ≤ -Base58.triples N
  linarith only [first_actual hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_0_1_1 (hn : threshold ≤ N) (he : Even N) :
    (-0.0349657934060318:ℝ) * H N ≤ measured N [0,1,1] := by
  refine le_trans ?_ (triple_abb N (by decide : 0 < 1) (by decide))
  linarith only [A101N03.tri01_local hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_0_0_1 (hn : threshold ≤ N) (he : Even N) :
    (-0.0465019265700929:ℝ) * H N ≤ measured N [0,0,1] := by
  refine le_trans ?_ (triple_aab N (by decide : 0 < 1) (by decide))
  linarith only [A101N03.tri10_local hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_1_1_1 (hn : threshold ≤ N) (he : Even N) :
    (-0.0088367502407350:ℝ) * H N ≤ measured N [1,1,1] := by
  rw [cube_eq N (by decide : 1 < 16)]
  linarith only [A101N03.cube1_local hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_1_2_2 (hn : threshold ≤ N) (he : Even N) :
    (-0.0270587449675684:ℝ) * H N ≤ measured N [1,2,2] := by
  refine le_trans ?_ (triple_abb N (by decide : 1 < 2) (by decide))
  linarith only [A101N03.tri12_local hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_0_0_2 (hn : threshold ≤ N) (he : Even N) :
    (-0.0459800048933719:ℝ) * H N ≤ measured N [0,0,2] := by
  refine le_trans ?_ (triple_aab N (by decide : 0 < 2) (by decide))
  linarith only [A101N03.tri20_local hn he,upper hn he,P13.hpos (above hn)]

private theorem entry_1_1_2 (hn : threshold ≤ N) (he : Even N) :
    (-0.0266488495459489:ℝ) * H N ≤ measured N [1,1,2] := by
  refine le_trans ?_ (triple_aab N (by decide : 1 < 2) (by decide))
  linarith only [A101N03.tri21_local hn he,upper hn he,P13.hpos (above hn)]

/-- Unweighted lower coefficients for each selected original row. -/
def schedule : List (List ℕ × ℚ) :=
  [([0,0],0.213),
   ([0,4],0.1193352606329018),
   ([0,5],0.1717385311798961),
   ([0,6],0.1550571873003068),
   ([0,7],0.0812669364341057),
   ([1,4],0.0745430821138810),
   ([1,5],0.1035138387002522),
   ([1,6],0.0861451138740177),
   ([2,4],0.0596173165714372),
   ([2,5],0.0781037879159374),
   ([1,7],0.0387942761623592),
   ([2,6],0.0554265106320586),
   ([0,8],0.0174168806533104),
   ([1,8],0.0071325435549941),
   ([1,3],0.0768396006789631),
   ([2,3],0.0631746564493090),
   ([0,9],0.0176958780582915),
   ([1,9],0.0065397684592156),
   ([0,10],0.0666677762958990),
   ([0,1],0.2846441979691963),
   ([0,2],0.2500690129412603),
   ([1,1],0.0938222358460267),
   ([1,2],0.1620831955420564),
   ([2,2],0.0684171682055813),
   ([0,0,0],-0.0207587170819252),
   ([0,1,1],-0.0349657934060318),
   ([0,0,1],-0.0465019265700929),
   ([1,1,1],-0.0088367502407350),
   ([1,2,2],-0.0270587449675684),
   ([0,0,2],-0.0459800048933719),
   ([1,1,2],-0.0266488495459489)]

theorem rates (hn : threshold ≤ N) (he : Even N) :
    ∀ t ∈ schedule, (t.2:ℝ) * H N ≤ measured N t.1 := by
  intro t ht
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_0 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_4 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_5 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_6 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_7 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_4 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_5 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_6 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_2_4 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_2_5 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_7 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_2_6 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_8 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_8 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_3 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_2_3 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_9 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_9 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_10 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_1 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_2 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_1 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_2 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_2_2 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_0_0 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_1_1 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_0_1 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_1_1 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_2_2 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_0_0_2 hn he
  · simpa only [Rat.cast_neg,Rat.cast_ofScientific] using entry_1_1_2 hn he

#print axioms rates

/-- Rows selected from the original non-root list, retaining their amplitudes. -/
def selected : List Row :=
  rows.tail.filter fun r => (schedule.map Prod.fst).contains r.key

def quoteAt (r : Row) : ℚ :=
  ((schedule.find? fun t => t.1 == r.key).getD ([],0)).2

def allowance (r : Row) : ℚ :=
  (r.price : ℚ) / 70000000000000000 - quoteAt r

theorem selected_cert :
    selected.length = 31 ∧
    (∀ r ∈ selected, (r.key,quoteAt r) ∈ schedule ∧
      ((r.key.length = 2 ∧ r.key.headD 0 < 16) ∨ r.key.length = 3) ∧
      0 ≤ allowance r ∧ allowance r < 0.127516) ∧
    (selected.map fun r => (r.amp:ℚ) * allowance r).sum =
      63045897.1802029023509375 := by decide +kernel

theorem per_row (hn : threshold ≤ N) (he : Even N) (r : Row) (hr : r ∈ selected) :
    A101N03.debit N r ≤ (allowance r:ℝ) * H N ∧
    ((r.price:ℝ) / Budget.den - ((allowance r:ℝ) + 1/10^100)) * H N ≤ rowSum N r := by
  have hm : r ∈ rows := List.mem_of_mem_tail (List.mem_filter.mp hr).1
  obtain ⟨hk,hk',_⟩ := selected_cert.2.1 r hr
  have h := rates hn he (r.key,quoteAt r) hk
  change (quoteAt r:ℝ) * H N ≤ measured N r.key at h
  rw [← observed N r hm hk'] at h
  have herr := (abs_le.mp (Sift.row_error hn r hm)).1
  change -(H N / 10^100) ≤ rowSum N r - Book52.obs N r at herr
  have ha : (allowance r:ℝ) = (r.price:ℝ) / Budget.den - (quoteAt r:ℝ) := by
    unfold allowance Budget.den
    push_cast
    ring
  rw [ha,A101N03.debit]
  constructor <;> linarith only [h,herr]

/-- Even if no negative debit offsets any positive one, these 31 rows
have a finite total charge at their original amplitudes. -/
theorem separate (hn : threshold ≤ N) (he : Even N) :
    Book52.total (fun r => max 0 (A101N03.debit N r)) selected / 10^7 ≤
      6.30458971802029023509375 * H N := by
  have aux (xs : List Row) (hs : ∀ r ∈ xs, r ∈ selected) :
      Book52.total (fun r => max 0 (A101N03.debit N r)) xs ≤
        (((xs.map fun r => (r.amp:ℚ) * allowance r).sum : ℚ):ℝ) * H N := by
    induction xs with
    | nil => simp [Book52.total]
    | cons r xs ih =>
      have hr := hs r List.mem_cons_self
      have h := max_le (mul_nonneg (Rat.cast_nonneg.mpr (selected_cert.2.1 r hr).2.2.1)
        (P13.hpos (above hn)).le) (per_row hn he r hr).1
      specialize ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      rw [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ih
  have h := aux selected fun _ hr => hr
  rw [selected_cert.2.2] at h
  push_cast at h
  linarith only [h]

#print axioms selected_cert
#print axioms per_row
#print axioms separate


/-- Keep all R101 credits and use the new strict constant for the actual fees. -/
theorem fee_net (hn : threshold ≤ N) (he : Even N) :
    Budget64.rowFee N < 1.528015015338283672 - A101N03.credits N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : 66.842128993791508034 + A101N03.credits N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    unfold A101N03.credits
    linarith only [shifted_full hn he,div_nonneg hp.le (log_natCast_nonneg N)]
  unfold Budget64.rowFee R
  linarith only [h]

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.528015015338283672 - A101N03.credits N / H N / 18) :=
  (Budget64.exact_rows hn _).mpr (fee_net hn he).le

theorem charged190 (hn : threshold ≤ N) (he : Even N) :
    A101N03.debit190 N + A101N03.credits N <
      18 * (Book52.sift N ordinary - Budget.mainPrice * H N) +
        (R - 66.842128993791508034) * H N := by
  unfold A101N03.credits
  linarith only [(A101N03.actual_rows N).2,shifted_full hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms fee_net
#print axioms pooled
#print axioms charged190

end Article169.A102N03
