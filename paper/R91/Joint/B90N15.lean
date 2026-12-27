import Ledger90
/-! Bandwise switching. Refine the outer abscissae of A90N15 and
pay the strip-endpoint errors separately from the kernel rounding. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B90N15
open Real Finset
open V04 (size)
open C86N05 (strip)
open C89N08 (label edges triples linearLoss)
open A88N05 (region)
open A90N15 (Key cents pay cost support lastBand outerKeys outerPrice outer_bound
  label_mem below_edge filter_le)
open A90N15.Low (count)
open A90N15.Out (ys row row_nn)
open A88N10 (eps)
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

open A88N10 (W_nn)
open C86N05 (W)
open A90N15.Low (per_product)
variable {N i r s : ℕ} {a b x y l u : ℝ}

/- Put z = T-y, p = T²-z² and let d be a lower bound for p.
Multiplying the polynomial by p leaves precisely (p-d)z⁶ as slack.
Use the seventh power primitive before rounding the outer sum. -/
private def T (a : ℝ) := (1-a)/2
private def d (a l : ℝ) := l*(1-a-l)
private def den (a l : ℝ) := a * (T a)^6 * d a l
private def Q (a l y : ℝ) := (T a)^4 * d a l + (T a)^2 * d a l * (T a-y)^2 + d a l * (T a-y)^4 + (T a-y)^6
private def area (a l u : ℝ) :=
  (T a)^4 * d a l * (u-l) + (T a)^2 * d a l * ((T a-l)^3-(T a-u)^3)/3 +
    d a l * ((T a-l)^5-(T a-u)^5)/5 + ((T a-l)^7-(T a-u)^7)/7

private lemma d_lower (hu : a ≤ 1/3) (hc : 0.21 ≤ l) (hl : l ≤ T a) : 0.07 ≤ d a l := by
  unfold T at hl
  exact (show (0.07:ℝ) ≤ 0.21*(1/3) by norm_num).trans
    (mul_le_mul hc (by linarith only [hu,hl] : 1/3 ≤ 1-a-l) (by norm_num) (by linarith))

private lemma Q_nn (hd : 0.07 ≤ d a l) (z : ℝ) : 0 ≤ Q a l z := by
  have h : 0 < d a l := by linarith
  unfold Q
  positivity

private lemma den_lower (ha : 0.10 ≤ a) (hu : a ≤ 1/3) (hd : 0.07 ≤ d a l) :
    0.000009 ≤ den a l := by
  have ht : 1/3 ≤ T a := by unfold T; linarith
  have h := mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by norm_num) ht 6)
    (by norm_num) (by linarith)) hd (by norm_num)
    (mul_nonneg (by linarith : 0 ≤ a) (by positivity))
  exact le_trans (by norm_num) h

private lemma sextic {p t z u : ℝ} (he : p = t^2 - z^2) (hu : u ≤ p) :
    t^6*u ≤ p*(t^4*u + t^2*u*z^2 + u*z^4 + z^6) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z^6 by positivity)
  rw [he] at h ⊢
  linarith only [h]


private lemma kernel_bound (ha : 0.10 ≤ a) (hl : a ≤ x) (hu : x ≤ 1/3)
    (hc : 0.21 ≤ l) (hy : l ≤ y) (ht : y ≤ (1-x)/2) :
    den a l ≤ x*y*(1-x-y)*Q a l y := by
  have h0 : 0 ≤ a := by linarith only [ha]
  have hp : d a l ≤ y*(1-a-y) := by
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 1-l-a-y by linarith only [ht,hy,hl])]
  have hq : (T a)^6*d a l ≤ y*(1-a-y)*Q a l y :=
    sextic (show y*(1-a-y) = (T a)^2 - (T a-y)^2 by unfold T; ring) hp
  have hx : a*(y*(1-a-y)) ≤ x*y*(1-x-y) := by
    linarith only [mul_nonneg (show 0 ≤ y by linarith only [hy,hc])
      (mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-x-y-a by linarith only [ht,hu,hl]))]
  rw [den,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hq h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Q_nn (d_lower (hl.trans hu) hc
    (by unfold T; linarith only [hl,hy,ht])) _)

variable {c e : ℝ}

private lemma pointwise (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hu : b ≤ 1/3)
    (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r c e) :
    den a l * count N (r*s) ≤
      (1.00002 * (N:ℝ) / log N) * (W N r * (W N s * Q a l (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy',ht'⟩ := mem_filter.mp hs
  have hy := hlo.trans ((max_le_max hl le_rfl).trans hy')
  have ht := ht'.trans (min_le_left _ _)
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := kernel_bound ha hl (hb.trans hu) hc hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 : 0 ≤ den a l := le_trans (by norm_num) (den_lower ha (hl.trans (hb.trans hu))
    (d_lower (hl.trans (hb.trans hu)) hc (by unfold T; linarith only [hy,ht,hl])))
  refine (mul_le_mul_of_nonneg_left (per_product hn pr ps hz) (hd0.trans hd)).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp



/- The upper Riemann estimate for a decreasing integrand in A88N10.fall
   only needs a lower bound for its primitive's increments. -/
private def F (a l y : ℝ) :=
  (T a)^4*d a l*y - (T a)^2*d a l*(T a-y)^3/3 - d a l*(T a-y)^5/5 - (T a-y)^7/7

private lemma fifth (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    5*w*z^4 ≤ (z+w)^5 - z^5 := by
  have h : 0 ≤ w^5 + 5*w^4*z + 10*w^3*z^2 + 10*w^2*z^3 := by positivity
  linarith only [h]

private lemma seventh (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    7*w*z^6 ≤ (z+w)^7 - z^7 := by
  have h : 0 ≤ w^7 + 7*w^6*z + 21*w^5*z^2 + 35*w^4*z^3 + 35*w^3*z^4 + 21*w^2*z^5 := by positivity
  linarith only [h]

private lemma increment (hd0 : 0.07 ≤ d a l) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ T a) :
    Q a l v ≤ Q a l u ∧ (v-u)*Q a l v ≤ F a l v-F a l u := by
  have hd : 0 ≤ d a l := by linarith only [hd0]
  have hz := sub_nonneg.mpr hv
  have hle := sub_le_sub_left huv (T a)
  constructor
  · unfold Q
    exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz hle 2) (mul_nonneg (sq_nonneg _) hd)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hle 4) hd))
      (pow_le_pow_left₀ hz hle 6)
  have h3 : 3*(v-u)*(T a-v)^2 ≤ (T a-u)^3 - (T a-v)^3 := by
    linarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ 3*T a-u-2*v by linarith only [huv,hv])]
  have h5 := fifth (T a-v) (v-u) hz (sub_nonneg.mpr huv)
  have h7 := seventh (T a-v) (v-u) hz (sub_nonneg.mpr huv)
  rw [show T a-v+(v-u) = T a-u by ring] at h5 h7
  unfold Q F
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg (T a)) hd),mul_le_mul_of_nonneg_left h5 hd,h7]


private lemma Q_small (ha : 0.10 ≤ a) (hc : 0.21 ≤ l) (hl : l ≤ T a)
    (hd0 : 0.07 ≤ d a l) : Q a l l ≤ 1 := by
  have htop : T a ≤ 1/2 := by unfold T; linarith only [ha]
  have h0 : 0 ≤ T a := by linarith only [hl,hc]
  have hd : d a l ≤ 1 := by
    unfold d
    nlinarith only [ha,hc,hl,htop]
  have hd' : 0 ≤ d a l := by linarith only [hd0]
  have hw : T a-l ≤ 1/2 := by linarith only [htop,hc]
  have hw0 := sub_nonneg.mpr hl
  unfold Q
  have h2 := mul_le_mul (pow_le_pow_left₀ h0 htop 2) hd hd' (by norm_num)
  linarith only [mul_le_mul (pow_le_pow_left₀ h0 htop 4) hd hd' (by norm_num),
    mul_le_mul h2 (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _) (by norm_num),
    mul_le_mul hd (pow_le_pow_left₀ hw0 hw 4) (by positivity) (by norm_num),
    pow_le_pow_left₀ hw0 hw 6]

private lemma inner (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hu : a ≤ 1/3)
    (hc : 0.21 ≤ l) (hlo : l ≤ max a c) (hlu : l ≤ u) (hut : u ≤ T a)
    (hm : min (T a) e ≤ u) (hl : a ≤ size N r) :
    (∑ s ∈ ys N r c e, W N s * Q a l (size N s)) ≤ area a l u + eps := by
  have hd := d_lower hu hc (hlu.trans hut)
  have sub : ys N r c e ⊆ strip N l u := by
    intro s hs
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,hlo.trans ((max_le_max hl le_rfl).trans h1),
      h2.trans ((min_le_min (show (1-size N r)/2 ≤ T a by unfold T; linarith) le_rfl).trans hm)⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ =>
    mul_nonneg (W_nn N s) (Q_nn hd _))).trans ?_
  have h := A88N10.fall hn (by linarith only [hc] : 0.10 ≤ l) hlu (Q a l) (F a l)
    (Q_nn hd _) (fun _ _ _ huv hv => increment hd huv (hv.trans hut))
  have he : F a l u-F a l l = area a l u := by unfold F area; ring
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num [eps])
    (Q_small ha hc (hlu.trans hut) hd)))

private lemma area_nn (hd : 0.07 ≤ d a l) (hlu : l ≤ u) (hut : u ≤ T a) :
    0 ≤ area a l u := by
  have h1 := sub_nonneg.mpr hlu
  have h2 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hut)
    (sub_le_sub_left hlu (T a)) 3)
  have h3 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hut)
    (sub_le_sub_left hlu (T a)) 5)
  have h7 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hut)
    (sub_le_sub_left hlu (T a)) 7)
  have h4 : 0 ≤ d a l := by linarith only [hd]
  unfold area
  positivity

private lemma strip_bound (hn : threshold ≤ N) (ha : 0.10 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 1/3) (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hlu : l ≤ u) (hut : u ≤ T a) (hm : min (T a) e ≤ u) :
    den a l * (∑ r ∈ strip N a b, row N c e r) ≤
      (1.00002 * (N:ℝ) / log N) * ((b-a+eps)*(area a l u+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have hs : 0 ≤ area a l u + eps := add_nonneg
    (area_nn (d_lower (hab.trans hu) hc (hlu.trans hut)) hlu hut) (by norm_num [eps])
  unfold row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (C86N05.strip_mass hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r c e) fun s h => pointwise hn ha hu hc hlo hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inner hn ha (hab.trans hu) hc hlo hlu hut hm (mem_filter.mp hr).2.1) (W_nn _ _)) hp

def node (i : ℕ) : ℝ := (i:ℝ)/336000
def V (i : ℕ) := 336000 - i
def L (i c : ℕ) := min (V i) (max (2*i) (2*c))
def U (i c e : ℕ) := min (V i) (max (L i c) (2*e))
def bill (i l u : ℕ) :=
  let v := V i
  let d := l*(2*v-l)
  let z := v-l
  let w := v-u
  1000020010000 * 672000 *
    (105*(u-l)*v^4*d + 35*d*v^2*(z^3-w^3) + 21*d*(z^5-w^5) + 15*(z^7-w^7)) /
    (105*i*v^6*d) + 2
def charge (c e i : ℕ) := bill i (L i c) (U i c e)

private lemma rounded {j k : ℕ} (hl : 33600 ≤ i) (hi : i < 112000)
    (hj : 141120 ≤ j) (hjk : j ≤ k) (hk : k ≤ V i) :
    1.000020010000 * (1/336000) * area (node i) (j/672000) (k/672000) ≤
      den (node i) (j/672000) * (((bill i j k:ℝ)-1) / 10^12) := by
  have hv : i ≤ 336000 := by omega
  have hv' : 0 < V i := by unfold V; omega
  have hjv := hjk.trans hk
  have hj2 : j ≤ 2*V i := by omega
  have hp : 0 < 105*i*(V i)^6*(j*(2*V i-j)) := by
    have : 0 < i := by omega
    have : 0 < j := by omega
    have : 0 < 2*V i-j := by omega
    positivity
  have hq : 1000020010000 * 672000 *
      (105*(k-j)*(V i)^4*(j*(2*V i-j)) +
        35*(j*(2*V i-j))*(V i)^2*((V i-j)^3-(V i-k)^3) +
        21*(j*(2*V i-j))*((V i-j)^5-(V i-k)^5) +
        15*((V i-j)^7-(V i-k)^7)) ≤
      105*i*(V i)^6*(j*(2*V i-j))*(bill i j k-1) := by
    dsimp only [bill]
    rw [Nat.add_sub_assoc (by decide : 1 ≤ 2)]
    exact (Nat.lt_mul_div_succ _ hp).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  have h100 : 1 ≤ bill i j k := by exact le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  have h3 : (V i-k)^3 ≤ (V i-j)^3 := Nat.pow_le_pow_left (by omega) _
  have h5 : (V i-k)^5 ≤ (V i-j)^5 := Nat.pow_le_pow_left (by omega) _
  have h7 : (V i-k)^7 ≤ (V i-j)^7 := Nat.pow_le_pow_left (by omega) _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub h7,Nat.cast_sub h3,Nat.cast_sub h5,
    Nat.cast_sub hjv,Nat.cast_sub hk,Nat.cast_sub hjk,Nat.cast_sub hj2,Nat.cast_sub h100,
    Nat.cast_one,Nat.cast_ofNat] at h
  rw [show (V i:ℝ) = 336000-(i:ℝ) by unfold V; rw [Nat.cast_sub hv]; norm_num] at h
  unfold area den d T node
  linarith only [h]

private lemma cell (hn : threshold ≤ N) {C E : ℕ}
    (hC : 70560 ≤ C) (hl : 33600 ≤ i) (hi : i < 112000) :
    ∑ r ∈ strip N (node i) (node (i+1)), row N (node C) (node E) r ≤
      ((charge C E i:ℝ) / 10^12) * ((N:ℝ) / log N) := by
  have h1 : 141120 ≤ L i C := by unfold L V; omega
  have h2 : L i C ≤ U i C E := by unfold U L; omega
  have h3 : U i C E ≤ V i := min_le_left _ _
  have h4 : L i C ≤ max (2*i) (2*C) := min_le_right _ _
  have h5 : min (V i) (2*E) ≤ U i C E := min_le_min le_rfl (le_max_right _ _)
  have hV : (V i:ℝ) = 336000-i := by
    unfold V; rw [Nat.cast_sub (show i ≤ 336000 by omega)]; norm_num
  have hx : (33600:ℝ) ≤ i := by exact_mod_cast hl
  have hy : (i:ℝ) ≤ 111999 := by exact_mod_cast (show i ≤ 111999 by omega)
  have ha : 0.10 ≤ node i := by unfold node; linarith
  have hab : node i ≤ node (i+1) := by unfold node; push_cast; linarith
  have hb : node (i+1) ≤ 1/3 := by unfold node; push_cast; linarith
  have hc : (0.21:ℝ) ≤ (L i C:ℝ)/672000 := by
    linarith only [show (141120:ℝ) ≤ L i C by exact_mod_cast h1]
  have hlu : (L i C:ℝ)/672000 ≤ (U i C E:ℝ)/672000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (by norm_num)
  have hut : (U i C E:ℝ)/672000 ≤ T (node i) := by
    unfold T node
    linarith only [hV,Nat.cast_le (α:=ℝ) |>.mpr h3]
  have hlo : (L i C:ℝ)/672000 ≤ max (node i) (node C) := by
    unfold node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h4
    push_cast at h
    rcases max_choice (2*(i:ℝ)) (2*C) with h'|h'
    · rw [h'] at h
      exact le_max_of_le_left (by linarith only [h])
    rw [h'] at h
    exact le_max_of_le_right (by linarith only [h])
  have hm : min (T (node i)) (node E) ≤ (U i C E:ℝ)/672000 := by
    unfold T node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h5
    push_cast at h
    rcases min_choice (V i:ℝ) (2*E) with h'|h'
    · rw [h'] at h
      exact min_le_of_left_le (by linarith only [h,hV])
    rw [h'] at h
    exact min_le_of_right_le (by linarith only [h])
  have hd := d_lower (hab.trans hb) hc (hlu.trans hut)
  have hd' := den_lower ha (hab.trans hb) hd
  have hA := area_nn hd hlu hut
  have step : node (i+1)-node i = 1/336000 := by unfold node; push_cast; ring
  have hmain := rounded hl hi h1 h2 h3
  have hcorr : 1.00002 * ((node (i+1)-node i+eps) *
      (area (node i) ((L i C:ℝ)/672000) ((U i C E:ℝ)/672000)+eps)) ≤
      den (node i) ((L i C:ℝ)/672000) * ((charge C E i:ℝ) / 10^12) := by
    rw [step,eps,charge]
    linarith only [hmain,hA,hd']
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) hd')
  refine (strip_bound hn ha hab hb hc hlo hlu hut hm).trans ?_
  have h := mul_le_mul_of_nonneg_right hcorr
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

def points (C E l n : ℕ) := A88N15.accumulate (fun i => charge C E (l+i)) n
theorem grid (hn : threshold ≤ N) {C E : ℕ} (hC : 70560 ≤ C) (l n : ℕ)
    (hl : 33600 ≤ l) (hu : l+n ≤ 112000) (hn' : 0 < n) :
    ∑ r ∈ strip N (node l) (node (l+n)), row N (node C) (node E) r ≤
      ((points C E l n : ℝ) / 10^12) * ((N:ℝ)/log N) := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  refine (Article169.A88N15.cover (row_nn N (node C) (node E))
    (fun i => node (l+i)) (strip N) hsub n hn').trans ?_
  have hh := sum_le_sum (s := range n) fun i hi =>
    cell hn (E:=E) hC (i:=l+i) (by omega) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at hh
  exact hh

def edge (i : ℕ) : ℕ :=
  [43,58,78,100,125,150,180,210,240,270,300,320,334,1000].getD i 0
def start (i : ℕ) := 336 * edge i
def stop (i : ℕ) := min 112000 (start (i+1))
def areaUnits (a : Key) :=
  points (start a.2) (start (a.2+1)) (start a.1) (stop a.1 - start a.1)


/-- Certificates are checked separately to bound the kernel's working set. -/
private def verifiedKeys : List Key := [(3,10),(3,11),(3,12),(4,9),(4,10),(4,11),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,7),(7,8),(7,9),(7,10),(7,11),(7,12),(8,8),(8,9),(8,10),(8,11),(8,12),(9,9),(9,10),(9,11),(9,12),(10,10),(10,11),(10,12),(11,11),(11,12)]
private def quoted : Key → ℕ
  | (3,10) => 24920143290
  | (3,11) => 17035945234
  | (3,12) => 127111778837
  | (4,9) => 33241023797
  | (4,10) => 21285245115
  | (4,11) => 14571145730
  | (4,12) => 97081511840
  | (5,8) => 36998358626
  | (5,9) => 34899790796
  | (5,10) => 22398343397
  | (5,11) => 15358706966
  | (5,12) => 88623988822
  | (6,7) => 35472233683
  | (6,8) => 32990252201
  | (6,9) => 31213038676
  | (6,10) => 20087723960
  | (6,11) => 13802371651
  | (6,12) => 65883683064
  | (7,7) => 16202097138
  | (7,8) => 30227942641
  | (7,9) => 28695964350
  | (7,10) => 18525321920
  | (7,11) => 12758171315
  | (7,12) => 47928908086
  | (8,8) => 14149773967
  | (8,9) => 26964700918
  | (8,10) => 17469084377
  | (8,11) => 12062370602
  | (8,12) => 32830025479
  | (9,9) => 12904206474
  | (9,10) => 16785755267
  | (9,11) => 11625605158
  | (9,12) => 19420767387
  | (10,10) => 5480922879
  | (10,11) => 7612790596
  | (10,12) => 5969801767
  | (11,11) => 2632223340
  | (11,12) => 972949899
  | _ => 0

set_option maxHeartbeats 80000000 in
private theorem part0 : areaUnits (3,10) = quoted (3,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part1 : areaUnits (3,11) = quoted (3,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part2 : areaUnits (3,12) = quoted (3,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part3 : areaUnits (4,9) = quoted (4,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part4 : areaUnits (4,10) = quoted (4,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part5 : areaUnits (4,11) = quoted (4,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part6 : areaUnits (4,12) = quoted (4,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part7 : areaUnits (5,8) = quoted (5,8) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part8 : areaUnits (5,9) = quoted (5,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part9 : areaUnits (5,10) = quoted (5,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part10 : areaUnits (5,11) = quoted (5,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part11 : areaUnits (5,12) = quoted (5,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part12 : areaUnits (6,7) = quoted (6,7) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part13 : areaUnits (6,8) = quoted (6,8) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part14 : areaUnits (6,9) = quoted (6,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part15 : areaUnits (6,10) = quoted (6,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part16 : areaUnits (6,11) = quoted (6,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part17 : areaUnits (6,12) = quoted (6,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part18 : areaUnits (7,7) = quoted (7,7) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part19 : areaUnits (7,8) = quoted (7,8) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part20 : areaUnits (7,9) = quoted (7,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part21 : areaUnits (7,10) = quoted (7,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part22 : areaUnits (7,11) = quoted (7,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part23 : areaUnits (7,12) = quoted (7,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part24 : areaUnits (8,8) = quoted (8,8) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part25 : areaUnits (8,9) = quoted (8,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part26 : areaUnits (8,10) = quoted (8,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part27 : areaUnits (8,11) = quoted (8,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part28 : areaUnits (8,12) = quoted (8,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part29 : areaUnits (9,9) = quoted (9,9) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part30 : areaUnits (9,10) = quoted (9,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part31 : areaUnits (9,11) = quoted (9,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part32 : areaUnits (9,12) = quoted (9,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part33 : areaUnits (10,10) = quoted (10,10) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part34 : areaUnits (10,11) = quoted (10,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part35 : areaUnits (10,12) = quoted (10,12) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part36 : areaUnits (11,11) = quoted (11,11) := by decide +kernel
set_option maxHeartbeats 80000000 in
private theorem part37 : areaUnits (11,12) = quoted (11,12) := by decide +kernel

private theorem correct : ∀ a ∈ verifiedKeys, areaUnits a = quoted a := by
  simp only [verifiedKeys,List.forall_mem_cons]
  exact ⟨part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25,part26,part27,part28,part29,part30,part31,part32,part33,part34,part35,part36,part37,by simp⟩

theorem evaluation :
    (∑ a ∈ outerKeys, cents a.1 a.2 * areaUnits a) = 335466274538768020196 ∧
    (∑ a ∈ outerKeys, cents a.1 a.2) = 12721166237 ∧ outerKeys.card = 38 := by
  have hs : ∀ a ∈ outerKeys, a ∈ verifiedKeys := by decide +kernel
  have hh : (∑ a ∈ outerKeys, cents a.1 a.2 * areaUnits a) =
      ∑ a ∈ outerKeys, cents a.1 a.2 * quoted a := by
    exact sum_congr rfl (fun a ha => congrArg (cents a.1 a.2 * ·) (correct a (hs a ha)))
  rw [hh]
  decide +kernel

lemma node_start (i : ℕ) : node (start i) = (edge i:ℝ)/1000 := by
  unfold node start
  push_cast
  ring

lemma band_mem (hi : 3 ≤ i) (heq : label N r = i) (hx : size N r ≤ 1) :
    node (start i) ≤ size N r ∧ size N r ≤ node (start (i+1)) := by
  have hu := mem_range.mp (label_mem N r)
  rw [heq] at hu
  rw [node_start,node_start]
  constructor
  · by_contra! h
    have hl := below_edge (b:=edge i) (N:=N) (r:=r) (by linarith only [h])
    rw [heq] at hl
    interval_cases i <;> norm_num [edge,edges,List.getD] at hl
  by_contra! h
  have h1 : (edge (i+1):ℝ) ≤ 1000*size N r := by linarith only [h]
  have h2 : min 12 (((edges : List ℝ).filter fun a : ℝ => a ≤ (edge (i+1):ℝ)).length) ≤ i := by
    rw [← heq] at h1 ⊢
    refine min_le_min le_rfl (filter_le _ _ ?_ (edges : List ℝ))
    intro a ha
    simp only [decide_eq_true_eq] at ha ⊢
    exact ha.trans h1
  interval_cases i <;> norm_num [edge,edges,List.getD] at h2
  norm_num [edge,List.getD] at h
  exact (not_lt_of_ge hx) h

lemma ends : (∀ i ∈ range 12, 3 ≤ i → 33600 ≤ start i ∧ start i < stop i ∧ stop i ≤ 112000) ∧
    (∀ j ∈ range 13, 7 ≤ j → 70560 ≤ start j) := by decide +kernel

theorem volume (hn : threshold ≤ N) {z : Key} (hz : z ∈ outerKeys) :
    ((region (support N z) (lastBand N) N).card : ℝ) ≤
      ((areaUnits z:ℝ) / 10^12) * ((N:ℝ)/log N) := by
  obtain ⟨hk,hi,hu⟩ := mem_filter.mp hz
  obtain ⟨hr,_,hj,_⟩ := mem_filter.mp hk
  obtain ⟨ha,hb,hc⟩ := ends.1 z.1 (mem_range.mpr (by omega)) hi
  have hd := ends.2 z.2 (mem_product.mp hr).2 hj
  have hg := grid hn (E:=start (z.2+1)) hd (start z.1) (stop z.1-start z.1) ha
    (by omega) (by omega)
  rw [Nat.add_sub_of_le hb.le] at hg
  refine le_trans ?_ hg
  let F (r : ℕ) := ys N r (node (start z.2)) (node (start (z.2+1)))
  let D := (strip N (node (start z.1)) (node (stop z.1))).sigma F
  have hs : support N z ⊆ D.image C86N05.mulPair := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,h1,h2,hlow,h3,h4⟩ := mem_filter.mp h
    change 0.043 ≤ size N r at hlow
    change size N r ≤ size N s at h3
    change size N r + 2 * size N s ≤ 1 at h4
    have hx := band_mem (N:=N) (r:=r) hi h1 (by linarith only [hlow,h3,h4])
    have hy := band_mem (N:=N) (r:=s) (show 3 ≤ z.2 by omega) h2 (by linarith only [hlow,h3,h4])
    have hh : size N r ≤ node (stop z.1) := by
      unfold stop
      rcases min_choice 112000 (start (z.1+1)) with h5|h5
      · rw [h5]; unfold node; push_cast; linarith only [hlow,h3,h4]
      rw [h5]; exact hx.2
    exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,hx.1,hh⟩,
      mem_filter.mpr ⟨(mem_product.mp hp).2,max_le h3 hy.1,
        le_min (by linarith only [h4]) hy.2⟩⟩,rfl⟩
  have heq : (region (support N z) (lastBand N) N).card =
      ∑ m ∈ support N z, (A88N05.partners (lastBand N) N m).card := by
    unfold region A88N05.partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ support N z, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold D
  rw [sum_sigma]
  exact le_rfl

theorem outer_total (hn : threshold ≤ N) :
    outerPrice N ≤ 2.684272820390 * H N := by
  let g (a : Key) := cents a.1 a.2
  have h (a : Key) (ha : a ∈ outerKeys) : cost N a ≤
      ((↑(g a * areaUnits a) : ℝ) * (8.001617522 / 10^21) + (g a:ℝ) / 10^108) * H N := by
    refine (mul_le_mul_of_nonneg_left (A90N15.Low.price_bound (volume hn ha))
      (show 0 ≤ pay a.1 a.2 by unfold pay; positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    unfold g pay
    ring
  have hs := sum_le_sum h
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_div,← Nat.cast_sum,← Nat.cast_sum] at hs
  unfold g at hs
  rw [evaluation.1,evaluation.2.1] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)


theorem triples_bound (hn : threshold ≤ N) (he : Even N) :
    triples N ≤ 3.291285003446 * H N := by
  linarith only [outer_bound hn he,outer_total hn,A90N15.Low.tiny_bound hn he]

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    C89N08.switchLoss N ≤ -0.000008328046 * H N := by
  unfold C89N08.switchLoss C89N08.switchRate
  linarith only [triples_bound hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    1.014141592608 * H N + A90N07.credit N ≤
      (D b170 N:ℝ) + B b170 N + linearLoss N := by
  linarith only [A90N07.b170_balance N,loss_bound hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.300785990433387674 * H N ≤ (D b170 N:ℝ) + Ledger90.cost N := by
  have h := balance hn he
  unfold linearLoss at h
  unfold Ledger90.cost
  linarith only [h,Ledger90.wave hn he,A90N02.linear_lower hn he]

#print axioms evaluation
#print axioms outer_total
#print axioms triples_bound
#print axioms loss_bound
#print axioms balance
#print axioms signed
end Article169.B90N15
