import Rows97

/-! Integrate the secant error on 100 nested interiors of each of the 95
third moment tiles. The three-axis quadrature follows A95N03, with
a new lower bound for its parabolic remainder. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.A99N03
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
private def depth (k : ℕ) : ℝ := k * 0.00000233
private def val (k : ℕ) : ℝ := depth k * (0.000466 - depth k)
private def wt (k : ℕ) : ℝ := 0.99 * (1 - depth k * (1000000 / 233))
private def inc (k : ℕ) := val (k+1) - val k
private theorem depth_le {k : ℕ} (hk : k ≤ 100) : depth k ≤ 0.000233 := by
  have h : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  unfold depth
  linarith
private theorem inc_nn {k : ℕ} (hk : k < 100) : 0 ≤ inc k := by
  have h := depth_le (Nat.succ_le_of_lt hk)
  have g : depth k ≤ depth (k+1) := by unfold depth; push_cast; linarith
  unfold inc val
  linarith only [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 0.000466-depth k-depth (k+1) by linarith)]
private theorem grid (hi : i < 95) :
    0.99 * (wd i:ℝ) * node (i+1) + 1/10^11 ≤ node (i+1) - node i := by
  have h : ∀ j ∈ range 95, 0.99 * wd j * Article169.R66A10.edge (j+1) + 1/10^11 ≤
      Article169.R66A10.edge (j+1)-Article169.R66A10.edge j := by decide +kernel
  have g := (Rat.cast_le (K:=ℝ)).mpr (h i (mem_range.mpr hi))
  push_cast at g
  exact g

private def inner (N i : ℕ) (t : ℝ) :=
  (primes (Cut.z N (Article169.R66A10.node (i+1)-t)) \ primes (Cut.z N (Article169.R66A10.node i+t))).filter (fun p ↦ ¬ p ∣ N)

private theorem inner_sub {t : ℝ} (ht : 0 ≤ t) (hn : threshold ≤ N) :
    inner N i t ⊆ Article169.R66A10.tile N i := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have sub {a b : ℝ} (h : a ≤ b) : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub (sub_le_self _ ht) h1,
    fun h => h2 (sub (le_add_of_nonneg_right ht) h)⟩,hp'⟩


private theorem interior (hn : threshold ≤ N) (hi : i < 95) {k : ℕ} (hk : k ≤ 100) :
    wt k * (wd i:ℝ) ≤ ∑ p ∈ inner N i (depth k), Z13.a p := by
  obtain ⟨ha,hs,_⟩ := Article169.A95N03.geometry hi
  have hb := (Article169.R66A10.weights hi).2.2.2.2
  have h0 : 0 ≤ depth k := by unfold depth; positivity
  have hu := depth_le hk
  have h1 : 0.01 ≤ node i + depth k := by linarith
  have h2 : node i+depth k ≤ node (i+1)-depth k := by linarith
  have h3 : node (i+1)-depth k ≤ 1 := by linarith
  have h4 : 0 < node i+depth k := by linarith
  have h5 := h4.trans_le h2
  have hw : 0 ≤ (wd i:ℝ) := (Article169.R66A10.moments_bound hn hi).1.trans (Article169.R66A10.moments_bound hn hi).2.1
  have ht : 0 ≤ 1-depth k* (1000000 / 233) := by linarith
  have hw' : 0 ≤ wt k := by unfold wt; positivity
  have hh := mul_nonneg (mul_nonneg hw' hw) h0
  refine le_trans ?_ (BD11.interval_lower hn h1 h2 h3)
  refine le_trans ?_ (sub_le_sub (Real.one_sub_inv_le_log_of_pos (div_pos h5 h4)) le_rfl)
  rw [inv_div,le_sub_iff_add_le,le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ h5]
  unfold wt at hh ⊢
  linarith only [hh,hb,h0,mul_le_mul_of_nonneg_right (grid hi) ht,
    mul_le_mul_of_nonneg_right hs h0]

private def area (N i p : ℕ) := (V04.size N p - Article169.R66A10.node i) * (Article169.R66A10.node (i+1)-V04.size N p)

private theorem area_sum_aux (hn : threshold ≤ N) (hi : i < 95) (hp : p ∈ tile N i)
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
          (show 0 ≤ node (i+1)-node i-0.000466 by linarith only [(Article169.A95N03.geometry hi).2.1])]
    · rw [add_zero]
      have g := inc_nn (show k < 100 by omega)
      unfold inc at g
      exact ⟨h1.trans (by linarith only [g]),h2⟩

private theorem numeric : 3.5561e-8 ≤ ∑ k ∈ range 100, inc k * wt (k+1) := by
  let f (k : ℕ) : ℚ := k * 0.00000233
  let g (k : ℕ) : ℚ := f k * (0.000466-f k)
  have h : (3.5561e-8:ℚ) ≤ ∑ k ∈ range 100, (g (k+1)-g k)*(0.99*(1-f (k+1)* (1000000 / 233))) := by
    unfold g f
    decide +kernel
  have q := (Rat.cast_le (K:=ℝ)).mpr h
  unfold g f at q
  push_cast at q
  unfold inc val wt depth
  push_cast
  exact q

private theorem area_sum (hn : threshold ≤ N) (hi : i < 95) :
    3.5561e-8 * (wd i:ℝ) ≤ ∑ p ∈ tile N i, area N i p * Z13.a p := by
  have hw := (Article169.R66A10.moments_bound hn hi).1.trans (Article169.R66A10.moments_bound hn hi).2.1
  refine (mul_le_mul_of_nonneg_right numeric hw).trans ?_
  rw [sum_mul]
  refine le_trans (b := ∑ k ∈ range 100, ∑ p ∈ tile N i,
    (if p ∈ inner N i (depth (k+1)) then inc k else 0) * Z13.a p) ?_ ?_
  · refine sum_le_sum fun k hk => ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (interior hn hi (Nat.succ_le_of_lt (mem_range.mp hk)))
      (inc_nn (mem_range.mp hk))).trans_eq ?_
    simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
    rw [show (tile N i).filter (fun p => p ∈ inner N i (depth (k+1))) = inner N i (depth (k+1)) by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun h => inner_sub (by unfold depth; positivity) hn h))]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (area_sum_aux hn hi hp 100 le_rfl).2 (Article169.R66A10.tile_nonneg hp)

#print axioms area_sum
private def K : ℝ := 0.999999378
private lemma kp : 0 ≤ K := by norm_num [K]
private def Good (x : ℝ) := 0.087 ≤ x ∧ x ≤ 0.1345
private theorem on_grid (hi : i < 95) : Good (Article169.R66A10.node i) ∧ Good (Article169.R66A10.node (i+1)) := by
  obtain ⟨l,h,_⟩ := Article169.A95N03.geometry hi
  obtain ⟨_,_,_,u,v⟩ := Article169.R66A10.weights hi
  exact ⟨⟨l,u⟩,⟨by linarith only [l,h],v⟩⟩
private theorem on_prime (hn : threshold ≤ N) (hp : p ∈ early N) : Good (V04.size N p) := by
  obtain ⟨l,u⟩ := Article169.BP17.size_bounds hn hp
  exact ⟨(by norm_num [ordinary] : (0.087:ℝ) ≤ ordinary).trans l,u⟩

private theorem window (hn : threshold ≤ N) (hi : i < 95) {x y : ℝ}
    (hx : Good x) (hy : Good y) :
    Article169.R66A10.axis N (Article169.R66A10.tile N i) (Article169.R66A10.F x y) ≤ K *
      ((Article169.R66A10.loWt i : ℝ) * Article169.R66A10.F x y (Article169.R66A10.node i) + (Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y (Article169.R66A10.node (i+1))) := by
  obtain ⟨hs,_,_,ha,hb⟩ := Article169.R66A10.weights hi
  have sp : (Article169.R66A10.spanQ i : ℝ) = Article169.R66A10.node (i+1) - Article169.R66A10.node i := by simp only [Article169.R66A10.spanQ,Article169.R66A10.node,Rat.cast_sub]
  let a := Article169.R66A10.node i
  let b := Article169.R66A10.node (i+1)
  let d := 0.499899 - (x+y)
  have hab : a ≤ b := sub_nonneg.mp (sp ▸ hs.le)
  have db : 0 < d-b := by unfold d b; linarith only [hx.2,hy.2,hb]
  have da : 0 < d-a := by linarith only [hab,db]
  have du : d-a ≤ 0.238899 := by unfold d a; linarith only [hx.1,hy.1,(Article169.A95N03.geometry hi).1]
  have hc : 0 < Article169.R66A10.c := by norm_num [Article169.R66A10.c,ordinary]
  let m := Article169.R66A10.c / ((d-a)*(d-b))
  have hm : 0 ≤ m := by unfold m; positivity
  have hm1 : 1 ≤ m := by
    unfold m
    rw [le_div_iff₀ (by positivity)]
    have h0 : (0.24:ℝ) * 0.24 ≤ Article169.R66A10.c := by norm_num [Article169.R66A10.c,ordinary]
    rw [one_mul]
    exact (mul_le_mul (by linarith only [du]) (by linarith only [du,hab]) db.le (by norm_num)).trans h0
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
  have hmax : Article169.R66A10.F x y b ≤ 0.239 * m := by
    have hh : Article169.R66A10.F x y b = m * (d-a) + 1/10^12 := by
      unfold Article169.R66A10.F
      rw [← sub_sub _ _ b]
      change Article169.R66A10.c / (d-b) + _ = _
      unfold m
      field_simp
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_left du hm,hm1]
  have pt (p : ℕ) (hp : p ∈ Article169.R66A10.tile N i) :
      Article169.R66A10.F x y (V04.size N p) + m / 0.239 * area N i p ≤
        Article169.R66A10.F x y a + m * (V04.size N p-a) := by
    obtain ⟨hl,hu⟩ := Article169.R66A10.gap_bounds hn hp
    rw [sp] at hu
    change 0 ≤ V04.size N p - a at hl
    change V04.size N p - a ≤ b-a at hu
    have hz : V04.size N p ≤ b := by linarith only [hu]
    rw [add_comm,← le_sub_iff_add_le,he _ hz]
    change m / 0.239 * ((V04.size N p-a)*(b-V04.size N p)) ≤ _
    rw [div_mul_eq_mul_div,← mul_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hm hl) (sub_nonneg.mpr hz))
      (by linarith only [hz,db]) (by linarith only [du,hl])
  have hfit : Article169.R66A10.axis N (Article169.R66A10.tile N i) (Article169.R66A10.F x y) + m / 0.239 *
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
  have upper : Article169.R66A10.axis N (Article169.R66A10.tile N i) (Article169.R66A10.F x y) ≤ 0.239 * m * (Article169.R66A10.width i:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
    unfold Article169.R66A10.axis Article169.R66A10.zero
    rw [mul_sum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (Article169.R66A10.tile_nonneg hp)
    have hz := (Article169.R66A10.gap_bounds hn hp).2
    rw [sp] at hz
    change V04.size N p - a ≤ b-a at hz
    have hl := (Article169.R66A10.gap_bounds hn hp).1
    have hpos : 0 ≤ area N i p := mul_nonneg hl (sub_nonneg.mpr (show V04.size N p ≤ b by linarith only [hz]))
    linarith only [pt p hp,heq,hmax,mul_le_mul_of_nonneg_left hz hm,
      mul_nonneg (div_nonneg hm (by norm_num : (0:ℝ) ≤ 0.239)) hpos]
  change _ ≤ K * ((Article169.R66A10.loWt i : ℝ) * Article169.R66A10.F x y a + (Article169.R66A10.hiWt i : ℝ) * Article169.R66A10.F x y b)
  have hred := mul_le_mul_of_nonneg_left (area_sum hn hi) (div_nonneg hm (by norm_num : (0:ℝ) ≤ 0.239))
  rw [← mul_assoc,show m / 0.239 * 3.5561e-8 = (35561/239000000000) * m by ring] at hred
  unfold K
  linarith only [upper,hfit,top,hred,
    mul_nonneg hm ((Article169.R66A10.moments_bound hn hi).1.trans h0)]
#print axioms window

private theorem axis_le (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S n)
    {x y : ℝ} (hx : Good x) (hy : Good y) :
    Article169.R66A10.axis N S (Article169.R66A10.F x y) ≤ K * Article169.R66A10.quad n (Article169.R66A10.F x y) := by
  let g (p : ℕ) := Article169.R66A10.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.R66A10.f_nonneg hx.2 hy.2 (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ Article169.R66A10.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm,Article169.R66A10.quad,mul_sum]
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

private theorem axis_mono (hs : Article169.R66A10.Cover N S n) (hn : threshold ≤ N) {f g : ℝ → ℝ}
    (h : ∀ x, Good x → f x ≤ g x) : Article169.R66A10.axis N S f ≤ Article169.R66A10.axis N S g :=
  sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
    (h _ (on_prime hn (hs.2.1 hp))) (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hn : n ≤ 95) {f g : ℝ → ℝ}
    (h : ∀ x, Good x → f x ≤ g x) : Article169.R66A10.quad n f ≤ Article169.R66A10.quad n g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hu,_,_⟩ := Article169.R66A10.weights ((mem_range.mp hi).trans_le hn)
  obtain ⟨ha,hb⟩ := on_grid ((mem_range.mp hi).trans_le hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
    (mul_le_mul_of_nonneg_left (h _ hb) hu)

private theorem axis_mul (f : ℝ → ℝ) : K * Article169.R66A10.axis N S f = Article169.R66A10.axis N S (fun x ↦ K * f x) := by
  simp only [Article169.R66A10.axis,mul_sum,mul_assoc]
private theorem quad_mul (f : ℝ → ℝ) : K * Article169.R66A10.quad n f = Article169.R66A10.quad n (fun x ↦ K * f x) := by
  unfold Article169.R66A10.quad
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem integrated (hn : threshold ≤ N) (hs : Article169.R66A10.Cover N S n) :
    Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N S (fun y ↦ Article169.R66A10.axis N S (Article169.R66A10.F x y))) ≤ K * (K * (K * (Article169.R66A10.valueQ n : ℝ))) := by
  have flip (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F x z y := by unfold Article169.R66A10.F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F z x y := by
    unfold Article169.R66A10.F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ K * Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N S (fun y ↦ Article169.R66A10.quad n (Article169.R66A10.F x y))) := by
      rw [axis_mul]
      refine axis_mono hs hn fun x hx ↦ ?_
      rw [axis_mul]
      exact axis_mono hs hn fun y hy ↦ axis_le hn hs hx hy
    _ ≤ K * (K * Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.quad n (fun z ↦ Article169.R66A10.quad n (Article169.R66A10.F x z)))) := by
      apply mul_le_mul_of_nonneg_left _ kp
      rw [axis_mul]
      refine axis_mono hs hn fun x hx ↦ ?_
      rw [Article169.R66A10.exchange,quad_mul]
      refine quad_mono hs.1 fun z hz ↦ ?_
      simp_rw [show (fun y ↦ Article169.R66A10.F x y z) = Article169.R66A10.F x z from funext fun y ↦ flip x y z]
      exact axis_le hn hs hx hz
    _ ≤ K * (K * (K * Article169.R66A10.quad n (fun z ↦ Article169.R66A10.quad n (fun y ↦ Article169.R66A10.quad n (Article169.R66A10.F z y))))) := by
      apply mul_le_mul_of_nonneg_left _ kp
      apply mul_le_mul_of_nonneg_left _ kp
      rw [quad_mul]
      rw [Article169.R66A10.exchange N S n (fun x z ↦ Article169.R66A10.quad n (Article169.R66A10.F x z))]
      refine quad_mono hs.1 fun z hz ↦ ?_
      rw [Article169.R66A10.exchange,quad_mul]
      refine quad_mono hs.1 fun y hy ↦ ?_
      rw [show (fun x ↦ Article169.R66A10.F x z y) = Article169.R66A10.F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hz hy
    _ = _ := by
      unfold Article169.R66A10.valueQ Article169.R66A10.quadQ Article169.R66A10.quad Article169.R66A10.F Article169.R66A10.c ordinary Article169.R66A10.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

#print axioms integrated

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      0.025163889853636 * (T09.X N * Q11.density (small N ordinary)) := by
  let S := early N
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * 0.025164043241214 := by
    have hn' := (Rat.cast_le (K := ℝ)).mpr Article169.R71A11.numeric_refined
    push_cast at hn'
    refine le_trans (le_of_eq ?_) ((integrated hn
      (Article169.R66A10.coverAll hn)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn' kp) kp) kp).trans
          (by norm_num [K])))
    simp only [sum_product,Article169.R66A10.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major]
    ring
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.43528601247 := by
    have h : (∑ i ∈ range 95, Article169.R66A10.width i) ≤ 0.43528601247 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    exact (Article169.A93N03.mass hn (Article169.R66A10.coverAll hn)).trans hu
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

theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.00000258489792 * H N + 0.00000258490282 * (H N/log N) ≤ A78N06.tripleSlack N := by
  have hh : (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025163889853636 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [BG17.moments_eq hn]
    refine le_trans ?_ (add_le_add (main_bound hn he) (A92N11.error hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold A78N06.tripleSlack
  linarith only [hh,ht,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms main_bound

#print axioms slack

open Angle Tables Pricing
open Rows94 (retained retained_nn)
open A94N09 (scale)
open A95N09.Pool (uplift)
theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.8418199660699 * H N + 66.8418199662868 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  have h := A97N03.ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained A94N09.Pool.gain uplift scale
  linarith only [h,slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.8421169389998 * H N + 66.8421169392167 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N < Budget64.S N := by
  have h := signed_full hn he
  have hd := A97N09.positive_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.8421169389998 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.52801568504894 ∧
    Budget64.rowFee N < 1.52801568504894 ∧
    66.8421169389998 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.52801568504894 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows

end Article169.A99N03
