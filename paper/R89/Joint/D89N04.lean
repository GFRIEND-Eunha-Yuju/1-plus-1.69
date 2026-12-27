import C89N04

/-! R89. A quartic upper bound for the inner prime sum, integrated
    before the one-dimensional integer quadrature in the outer variable. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.D89N04
open Finset Real
open V04 (size)
open C86N05 (strip W)
open C89N04 (S mem_S)
open A88N05 (region abovePrimes partners)
open A88N10 (eps W_nn)
open private Article169.C89N04.strip_mass_low Article169.C89N04.ys
  Article169.C89N04.count Article169.C89N04.row Article169.C89N04.row_nonneg
  Article169.C89N04.per_product from C89N04
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

variable {N r s i : ℕ} {a b x y : ℝ}

/- A step of 1/114900 makes both endpoints exact. The price is in
   units of 10^(-12). Its comparison with the integral is proved below. -/
private def X (i : ℕ) := 10000 + i
private def node (i : ℕ) : ℝ := (X i : ℝ) / 114900
private def price (i : ℕ) :=
  let R := 38300 - X i
  let V := 114900 - X i
  let E := 76600 - X i
  1000021000000 * R * (60*114900*E*V^2 + 20*114900*E*R^2 + 9*R^4)
    / (30 * X i * V^4 * E) + 1

set_option maxHeartbeats 60000000 in
private theorem price_sum : A88N15.accumulate price 28300 = 574109394762 := by
  decide +kernel

#print axioms price_sum

/- Keep the lower endpoint 100/1149, without rounding it down. -/
private lemma reduction (N : ℕ) :
    ((region (S N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      ∑ r ∈ strip N (100/1149) (1/3), Article169.C89N04.row N r := by
  have heq : (region (S N) (abovePrimes N (1/3)) N).card =
      ∑ m ∈ S N, (partners (abovePrimes N (1/3)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  let T := (strip N (100/1149) (1/3)).sigma (Article169.C89N04.ys N)
  have hsub : S N ⊆ T.image C86N05.mulPair := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,hb,hc,hd,_,rfl⟩ := mem_S.mp hm
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hr,ha,hb.le⟩
    · exact mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hd]⟩
  change (∑ m ∈ S N, Article169.C89N04.count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := Article169.C89N04.count N)
    (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold T
  rw [sum_sigma]
  exact le_rfl

private def T (a : ℝ) := (1-a)/2
private def d (a : ℝ) := (2/3-a)/3
private def den (a : ℝ) := a * (T a)^4 * d a
private def Q (a y : ℝ) := (T a)^2 * d a + d a * (T a-y)^2 + (T a-y)^4
private def area (a : ℝ) :=
  (T a)^2 * d a * (T a-1/3) + d a * (T a-1/3)^3/3 + (T a-1/3)^5/5

private lemma d_lower (hu : a ≤ 1/3) : 1/9 ≤ d a := by
  unfold d; linarith only [hu]

private lemma Q_nn (hu : a ≤ 1/3) (z : ℝ) : 0 ≤ Q a z := by
  have hd : 0 < d a := lt_of_lt_of_le (by norm_num) (d_lower hu)
  unfold Q
  positivity

private lemma den_pos (ha : 0.087 ≤ a) (hu : a ≤ 1/3) : 0 < den a := by
  have hd : 0 < d a := lt_of_lt_of_le (by norm_num) (d_lower hu)
  have ht : 0 < T a := by unfold T; linarith only [hu]
  have h : 0 < a := by linarith only [ha]
  unfold den
  positivity

/- For p = t^2 - z^2 ≥ d, the slack in the quartic bound is
   exactly (p-d)*z^4. -/
private lemma quartic {p t z u : ℝ} (he : p = t^2 - z^2) (hu : u ≤ p) :
    t^4*u ≤ p*(t^2*u + u*z^2 + z^4) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z^4 by positivity)
  rw [he] at h ⊢
  linarith only [h]

private lemma kernel_bound (ha : 0.087 ≤ a) (hl : a ≤ x) (hu : x ≤ 1/3)
    (hy : 1/3 ≤ y) (ht : y ≤ (1-x)/2) :
    den a ≤ x*y*(1-x-y)*Q a y := by
  have h0 : 0 ≤ a := by linarith only [ha]
  have hp : d a ≤ y*(1-a-y) := by
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 2/3-a-y by linarith only [ht,hu,hl])]
  have hq : (T a)^4*d a ≤ y*(1-a-y)*Q a y :=
    quartic (show y*(1-a-y) = (T a)^2 - (T a-y)^2 by unfold T; ring) hp
  have hx : a*(y*(1-a-y)) ≤ x*y*(1-x-y) := by
    linarith only [mul_nonneg (show 0 ≤ y by linarith only [hy])
      (mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-x-y-a by linarith only [ht,hu,hl]))]
  rw [den,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hq h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Q_nn (hl.trans hu) _)

private lemma pointwise (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hu : b ≤ 1/3)
    (hr : r ∈ strip N a b) (hs : s ∈ Article169.C89N04.ys N r) :
    den a * Article169.C89N04.count N (r*s) ≤
      (1.00002 * (N:ℝ) / log N) * (W N r * (W N s * Q a (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := kernel_bound ha hl (hb.trans hu) hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ Article169.C89N04.count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 := (den_pos ha (hl.trans (hb.trans hu))).le.trans hd
  refine (mul_le_mul_of_nonneg_left (Article169.C89N04.per_product hn pr ps hz) hd0).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp

#print axioms reduction
#print axioms kernel_bound
#print axioms pointwise


/- The upper Riemann estimate for a decreasing integrand in A88N10.fall
   only needs a lower bound for its primitive's increments. -/
private def F (a y : ℝ) :=
  (T a)^2*d a*y - d a*(T a-y)^3/3 - (T a-y)^5/5

private lemma fifth (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    5*w*z^4 ≤ (z+w)^5 - z^5 := by
  have h : 0 ≤ w^5 + 5*w^4*z + 10*w^3*z^2 + 10*w^2*z^3 := by positivity
  linarith only [h]

private lemma increment (hu : a ≤ 1/3) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ T a) :
    Q a v ≤ Q a u ∧ (v-u)*Q a v ≤ F a v-F a u := by
  have hd : 0 ≤ d a := le_trans (by norm_num) (d_lower hu)
  have hz := sub_nonneg.mpr hv
  have hle := sub_le_sub_left huv (T a)
  constructor
  · unfold Q
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz hle 2) hd)) (pow_le_pow_left₀ hz hle 4)
  have h3 : 3*(v-u)*(T a-v)^2 ≤ (T a-u)^3 - (T a-v)^3 := by
    linarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ 3*T a-u-2*v by linarith only [huv,hv])]
  have h5 := fifth (T a-v) (v-u) hz (sub_nonneg.mpr huv)
  rw [show T a-v+(v-u) = T a-u by ring] at h5
  unfold Q F
  linarith only [mul_le_mul_of_nonneg_left h3 hd,h5]

private lemma Q_small (ha : 0.087 ≤ a) (hu : a ≤ 1/3) : Q a (1/3) ≤ 1 := by
  have ht : 1/3 ≤ T a := by unfold T; linarith only [hu]
  have htop : T a ≤ 1/2 := by unfold T; linarith only [ha]
  have h0 : 0 ≤ T a := by linarith only [ht]
  have hd : d a ≤ 1 := by unfold d; linarith only [ha]
  have hd0 : 0 ≤ d a := le_trans (by norm_num) (d_lower hu)
  have hw : T a-1/3 ≤ 1/2 := by linarith only [htop]
  have hw0 := sub_nonneg.mpr ht
  unfold Q
  linarith only [mul_le_mul (pow_le_pow_left₀ h0 htop 2) hd hd0 (by norm_num),
    mul_le_mul hd (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _) (by norm_num),
    pow_le_pow_left₀ hw0 hw 4]

private lemma inner (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hu : a ≤ 1/3)
    (hl : a ≤ size N r) :
    (∑ s ∈ Article169.C89N04.ys N r, W N s * Q a (size N s)) ≤ area a + eps := by
  have ht : 1/3 ≤ T a := by unfold T; linarith only [hu]
  have sub : Article169.C89N04.ys N r ⊆ strip N (1/3) (T a) := by
    intro s hs
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,h1,by unfold T; linarith only [h2,hl]⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ =>
    mul_nonneg (W_nn N s) (Q_nn hu _))).trans ?_
  have h := A88N10.fall hn (by norm_num : (0.10:ℝ) ≤ 1/3) ht (Q a) (F a) (Q_nn hu _)
    (fun _ _ _ huv hv => increment hu huv hv)
  have he : F a (T a)-F a (1/3) = area a := by unfold F area; ring
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num [eps]) (Q_small ha hu)))

private lemma area_lower (hu : a ≤ 1/3) : (T a-1/3)/81 ≤ area a := by
  have ht : 1/3 ≤ T a := by unfold T; linarith only [hu]
  have hw := sub_nonneg.mpr ht
  have hd := d_lower hu
  have hd0 : 0 ≤ d a := le_trans (by norm_num) hd
  have hc := mul_le_mul (pow_le_pow_left₀ (by norm_num) ht 2) hd (by norm_num) (sq_nonneg _)
  unfold area
  linarith only [mul_le_mul_of_nonneg_right hc hw,
    mul_nonneg hd0 (pow_nonneg hw 3),pow_nonneg hw 5]

private lemma strip_bound (hn : threshold ≤ N) (ha : 0.087 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 1/3) :
    den a * (∑ r ∈ strip N a b, Article169.C89N04.row N r) ≤
      (1.00002 * (N:ℝ) / log N) * ((b-a+eps)*(area a+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have ht : 1/3 ≤ T a := by unfold T; linarith only [hab,hu]
  have hs : 0 ≤ area a + eps := by
    linarith only [area_lower (hab.trans hu),ht,show 0 ≤ eps by norm_num [eps]]
  unfold Article169.C89N04.row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Article169.C89N04.strip_mass_low hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := Article169.C89N04.ys N r) fun s h => pointwise hn ha hu hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inner hn ha (hab.trans hu) (mem_filter.mp hr).2.1) (W_nn _ _)) hp

#print axioms inner
#print axioms strip_bound


private lemma grid_cover (N : ℕ) :
    ∑ r ∈ strip N (100/1149) (1/3), Article169.C89N04.row N r ≤
      ∑ i ∈ range 28300, ∑ r ∈ strip N (node i) (node (i+1)), Article169.C89N04.row N r := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.C89N04.row_nonneg N)
    node (strip N) hsub 28300 (by decide)
  rw [show node 0 = 100/1149 by norm_num [node,X],
      show node 28300 = 1/3 by norm_num [node,X]] at h
  exact h

private lemma node_bounds (hi : i < 28300) :
    0.087 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ 1/3 := by
  have h : (i:ℝ) ≤ 28299 := by exact_mod_cast (show i ≤ 28299 by omega)
  unfold node X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

/- At the last left endpoint the width T(a)-1/3 is still half
   a mesh step. This pays both endpoint corrections uniformly. -/
private lemma corrections (hi : i < 28300) :
    1.00002 * ((node (i+1)-node i+eps) * (area (node i)+eps)) ≤
      1.000021 * (1/114900) * area (node i) := by
  obtain ⟨_,hab,hu⟩ := node_bounds hi
  have step : node (i+1)-node i = 1/114900 := by unfold node X; push_cast; ring
  have h := area_lower (hab.trans hu)
  unfold T at h
  rw [step,eps]
  linarith only [h,step,hu]

private lemma rounded (hi : i < 28300) :
    1.000021 * (1/114900) * area (node i) ≤ den (node i) * ((price i:ℝ) / 10^12) := by
  have hx : X i < 38300 := by unfold X; omega
  have hr : X i ≤ 38300 := hx.le
  have hv : X i ≤ 114900 := by omega
  have he : X i ≤ 76600 := by omega
  have hp : 0 < X i := by unfold X; omega
  have hd : 0 < 30 * X i * (114900-X i)^4 * (76600-X i) := by
    have hv' : 0 < 114900-X i := by omega
    have he' : 0 < 76600-X i := by omega
    positivity
  have hq : 1000021000000 * (38300-X i) *
      (60*114900*(76600-X i)*(114900-X i)^2 + 20*114900*(76600-X i)*(38300-X i)^2 +
       9*(38300-X i)^4) ≤ 30*X i*(114900-X i)^4*(76600-X i)*price i :=
    (Nat.lt_mul_div_succ _ hd).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hr,Nat.cast_sub hv,
    Nat.cast_sub he,Nat.cast_ofNat] at h
  unfold area den d T node
  linarith only [h]

private lemma cell_bound (hn : threshold ≤ N) (hi : i < 28300) :
    ∑ r ∈ strip N (node i) (node (i+1)), Article169.C89N04.row N r ≤
      ((price i:ℝ) / 10^12) * ((N:ℝ) / log N) := by
  obtain ⟨ha,hab,hu⟩ := node_bounds hi
  apply le_of_mul_le_mul_left _ (den_pos ha (hab.trans hu))
  refine (strip_bound hn ha hab hu).trans ?_
  have h := mul_le_mul_of_nonneg_right ((corrections hi).trans (rounded hi))
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

#print axioms corrections
#print axioms rounded
#print axioms cell_bound

/-- Quartic inner integral and certified outer sum on the exact C89N04 support. -/
theorem region_count_grid (hn : threshold ≤ N) :
    ((region (S N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      0.574109394762 * (N:ℝ) / log N := by
  refine ((reduction N).trans (grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 28300) fun i hi => cell_bound hn (mem_range.mp hi)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc,price_sum] at h
  refine h.trans_eq ?_
  norm_num
  ring

/-- The requested switching bound. The proof is independent of parity. -/
theorem region_count (hn : threshold ≤ N) (_he : Even N) :
    ((region (S N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      0.575 * (N:ℝ) / log N :=
  (region_count_grid hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (log_natCast_nonneg _))

#print axioms region_count_grid
#print axioms region_count
end Article169.D89N04

