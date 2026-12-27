import A76N11

/-! The two charges on [25/128,27/125). Adapt the exact-radius argument
of A76N11 to a cut across three labels. Both coordinates have four
linear pieces for the quadratic remainder. The Boolean selects the
ordered supplement (true) or the rank-four base payment (false). -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.B76N08
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.A76N11.anchorMean from A76N11
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {b : Bool}

def sides (N : ℕ) := (G19.late N).filter fun q =>
  0.1953125 ≤ V04.size N q ∧ V04.size N q < 0.216
def rect (N : ℕ) := J12a.band N 0 ×ˢ sides N
def strip (N : ℕ) := (panel N).filter fun z =>
  0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.216
def charge (b : Bool) (N : ℕ) (z : ℕ × ℕ) :=
  if b then residue N z else R70A04.price N z
def amount (N : ℕ) (b : Bool) :=
  ∑ z ∈ strip N, charge b N z * Anchor57.actual N z
def missed (N : ℕ) :=
  ∑ z ∈ strip N, residue N z * (Anchor57.actual N z - BP03.orderedActual N z)
def localError (N : ℕ) (b : Bool) :=
  ∑ z ∈ strip N, charge b N z * Article169.BM15.discrepancy N {z.1,z.2}

private def A (b : Bool) : ℝ := if b then 0.3639365176 else 0.5278897542
private def B (b : Bool) : ℝ := if b then 5.9111238344 else 0.6116534435
private def C (b : Bool) : ℝ := if b then 7.791211967 else 2.6814537439
private def Dm (b : Bool) : ℝ := if b then 53.4850817672 else 18.4076332866
private def L (b : Bool) : ℝ := if b then 13 else 9
private def M (b : Bool) : ℝ := if b then 35 else 12
private def num (b : Bool) (u v : ℝ) := if b then u+v-161/750 else 0.2945/3
private def diff (b : Bool) (x y : ℝ) :=
  (A b + B b*x + C b*y + Dm b*x*y) * (0.265032+x) * (0.2175545-x-y) -
    0.310059879 * num b (0.087032+x) (0.1953125+y)
private def bend (a w v : ℝ) :=
  max 0 (v-(a+w)) + max 0 (v-(a+2*w)) + max 0 (v-(a+3*w))
private def Q (b : Bool) (x y u v : ℝ) :=
  A b + (B b-3*0.004492*L b)*x + (C b-3*0.005171875*M b)*y + Dm b*x*y +
    2*0.004492*L b*bend 0.087032 0.004492 u +
    2*0.005171875*M b*bend 0.1953125 0.005171875 v

private theorem curve {a w v : ℝ} (hw : 0 ≤ w) (ha : a ≤ v) (hv : v ≤ a+4*w) :
    3*w*(v-a) - 2*w*bend a w v ≤ (v-a)*(a+4*w-v) := by
  unfold bend
  have h (i : ℝ) := mul_le_mul_of_nonneg_left (le_max_left (0:ℝ) (v-(a+i*w))) hw
  have k (i : ℝ) := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (v-(a+i*w))) hw
  have h1 := h 1
  have k1 := k 1
  rw [one_mul] at h1 k1
  rcases le_total v (a+w) with i|i
  · linarith only [h1,h 2,h 3,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr i)]
  rcases le_total v (a+2*w) with j|j
  · linarith only [k1,h 2,h 3,mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j)]
  rcases le_total v (a+3*w) with k'|k'
  · linarith only [k1,k 2,h 3,mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr k')]
  · linarith only [k1,k 2,k 3,mul_nonneg (sub_nonneg.mpr k') (sub_nonneg.mpr hv)]

private theorem along_x {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.017968) (hy : 0 ≤ y)
    (hl : 0 ≤ diff b 0 y) (hr : 0 ≤ diff b 0.017968 y) :
    L b * (x*(0.017968-x)) * (0.265032+x) * (0.2175545-x-y) ≤ diff b x y := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl) (mul_nonneg hx hr)
  have p : L b*(0.265032+x)*(0.2175545-x-y) ≤ A b + C b*y +
      (B b + Dm b*y)*(0.0654455+y+x) := by
    cases b <;> norm_num [L,A,B,C,Dm] <;> nlinarith only [hx,hy,sq_nonneg x,sq_nonneg y,mul_nonneg hx hy]
  have hh := mul_le_mul_of_nonneg_left p (mul_nonneg hx (sub_nonneg.mpr hu))
  cases b <;> simp only [diff,num,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    linarith only [h,hh]

private theorem major {u v : ℝ} (b : Bool) (hl : 0.087032 ≤ u) (hu : u ≤ 0.105)
    (ha : 0.1953125 ≤ v) (hv : v ≤ 0.216) :
    num b u v/(0.178+u) * (0.310059879/(0.499899-(u+v))) ≤
      Q b (u-0.087032) (v-0.1953125) u v := by
  have hc : 0 ≤ diff b 0 0 ∧ 0 ≤ diff b 0.017968 0 ∧
      0 ≤ diff b 0 0.0206875 ∧ 0 ≤ diff b 0.017968 0.0206875 := by
    cases b <;> norm_num [diff,A,B,C,Dm,num]
  obtain ⟨h1,h2,h3,h4⟩ := hc
  have hx := sub_nonneg.mpr hl
  have hu' : u-0.087032 ≤ 0.017968 := by linarith only [hu]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (along_x hx hu' le_rfl h1 h2) (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left (along_x hx hu' (by norm_num) h3 h4) (sub_nonneg.mpr ha))
  have hp : 0 ≤ (0.178+u)*(0.499899-(u+v)) :=
    mul_nonneg (by linarith only [hl]) (by linarith only [hu,hv])
  have hL : 0 ≤ L b := by cases b <;> norm_num [L]
  have hM : 0 ≤ M b := by cases b <;> norm_num [M]
  have cx := mul_le_mul_of_nonneg_right (curve (by norm_num : (0:ℝ) ≤ 0.004492)
    hl (by linarith only [hu])) (mul_nonneg hL hp)
  have cy := mul_le_mul_of_nonneg_right (curve (by norm_num : (0:ℝ) ≤ 0.005171875)
    ha (by linarith only [hv])) (mul_nonneg hM hp)
  have hh : M b*(0.499899-(u+v)) ≤ C b + Dm b*(u-0.087032) := by
    cases b <;> norm_num [M,C,Dm] <;> linarith only [hl,ha]
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv))
    (by linarith only [hl] : 0 ≤ 0.178+u))
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (by linarith only [hl]) (by linarith only [hu,hv]))]
  cases b <;> simp only [diff,num,Q,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    linarith only [h,cx,cy,he]

private theorem label (hn : threshold ≤ N) (hz : z ∈ strip N) :
    ∃ i, i < 16 ∧ z ∈ pairs N i := by
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  by_cases h : V04.size N z.2 < 0.19825
  · refine ⟨8,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [hl,h]
  by_cases k : V04.size N z.2 < 0.2015
  · refine ⟨9,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h,k]
  refine ⟨10,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [k,hu]

theorem strip_sub (hn : threshold ≤ N) : strip N ⊆ rect N := by
  intro z hz
  obtain ⟨i,hi,hm⟩ := label hn hz
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hm).1
  exact mem_product.mpr ⟨hr,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hz).2⟩⟩

private theorem qpos (hn : threshold ≤ N) (h : q ∈ sides N) :
    0 ≤ Z13.a q := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp h).1).1.one_le))

private def dx (N r : ℕ) := max 0 (V04.size N r - 0.087032)
private def dy (N q : ℕ) := max 0 (V04.size N q - 0.1953125)
private def term (N : ℕ) (b : Bool) (z : ℕ × ℕ) :=
  Q b (dx N z.1) (dy N z.2) (V04.size N z.1) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

private def supFee (b : Bool) : ℝ := if b then 319/849 else 0.370396

private theorem range_r (h : r ∈ J12a.band N 0) :
    0.087032 ≤ V04.size N r ∧ V04.size N r < 0.105 := by
  obtain ⟨hl,hu⟩ := BM19.band_size h
  unfold ordinary at hl
  exact ⟨by linarith only [hl],hu⟩

private theorem payment (b : Bool) (hz : z ∈ rect N) :
    charge b N z = num b (V04.size N z.1) (V04.size N z.2) / (0.178 + V04.size N z.1) ∧
    0 < charge b N z ∧ charge b N z ≤ supFee b := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hl]
  have hnq : V04.size N z.2 ≤ 0.2945 := by linarith only [hv]
  have hp : R70A04.price N z = (0.2945/3)/(0.178+V04.size N z.1) := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hnq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),sub_zero]
  have eq : charge b N z = num b (V04.size N z.1) (V04.size N z.2) / (0.178 + V04.size N z.1) := by
    cases b
    · exact hp
    change max 0 (R70A01.fee N z - R70A04.price N z) = _
    rw [R70A01.fee,hp,← sub_div]
    unfold BN11.price Base57.pay Base57.y
    rw [max_eq_right (sub_nonneg.mpr hnq),max_eq_right
      (div_nonneg (by linarith only [hl,ha]) hd.le)]
    simp only [num,ite_true]
    ring
  refine ⟨eq,?_⟩
  rw [eq,div_le_iff₀ hd]
  refine ⟨div_pos ?_ hd,?_⟩ <;> cases b <;> norm_num [num,supFee] <;> linarith only [hl,hu,ha,hv]

private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ sides N) :
    BN15.actual N r q ≤ 0.310059879 / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  obtain ⟨hc,hd⟩ := (mem_filter.mp hq).2
  unfold ordinary at ha
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd]
  have hu1 : u*11.49 ≤ 3 := by unfold u; linarith only [ha,hc]
  have hm : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (Real.log r/Real.log N + Real.log q/Real.log N) by rfl,
      Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_def_of_pos h0 (Real.log r/Real.log N),
      Real.rpow_def_of_pos h0 (Real.log q/Real.log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',Real.exp_log hr0,Real.exp_log hq0]
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,
    buchstabF_on_zero_three _ (by positivity) hu1]
  change _ ≤ 0.310059879 / u
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < u*11.49),sub_mul,
    ← mul_assoc,div_mul_cancel₀ _ hu0.ne']
  linarith only [BD07.constant_upper,hu1]

private theorem point (b : Bool) (hz : z ∈ rect N) :
    charge b N z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) ≤
      Q b (dx N z.1) (dy N z.2) (V04.size N z.1) (V04.size N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  rw [(payment b hz).1,dx,dy,max_eq_right (sub_nonneg.mpr hl),max_eq_right (sub_nonneg.mpr ha)]
  exact major b hl hu.le ha hv.le
private theorem sieve (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    amount N b ≤ BE11.base N * (∑ z ∈ rect N, term N b z) + localError N b := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold amount
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N, term N b z) + localError N b)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn) ?_) hb) le_rfl)
  · rw [localError,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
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
      (payment b hm).2.1.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (factor hn hr hq) (payment b hm).2.1.le).trans (point b hm)) (Article169.BN15.local_pos hn hr))
      (qpos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr)) (qpos hn hq)
    refine le_trans (mul_nonneg (payment b hz).2.1.le (div_nonneg (by norm_num) ?_)) (point b hz)
    linarith only [(range_r hr).2,(mem_filter.mp hq).2.2]

def error (N : ℕ) := ∑ z ∈ strip N, Article169.BM15.discrepancy N {z.1,z.2}

theorem shared_error (hn : threshold ≤ N) (he : Even N) :
    error N ≤ 3 * totalErr N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑(strip N) := by
    intro x hx y hy eq
    have first : ∀ x ∈ strip N, ∀ y ∈ strip N, f x = f y → x.1 = y.1 := by
      intro z hz w hw e
      have h : z.1 ∈ f w := e ▸ (show z.1 ∈ f z by simp [f])
      rcases mem_insert.mp h with h|h
      · exact h
      have ha := (range_r (mem_product.mp (strip_sub hn hz)).1).2
      rw [mem_singleton.mp h] at ha
      linarith only [ha,(mem_filter.mp hw).2.1]
    refine Prod.ext (first x hx y hy eq) ?_
    have h : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    rcases mem_insert.mp h with h|h
    · have ha := (range_r (mem_product.mp (strip_sub hn hy)).1).2
      rw [← h] at ha
      linarith only [ha,(mem_filter.mp (show x ∈ strip N from hx)).2.1]
    exact mem_singleton.mp h
  have hb : ∀ t ∈ (strip N).image f, ∃ i, i < 16 ∧ t ∈ bag N i := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,h⟩ := label hn hx
    exact ⟨i,hi,mem_image.mpr ⟨x,h,rfl⟩⟩
  have hh : (∑ t ∈ (strip N).image f, Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact ⟨[0,i],BM06.eligible hn hi h⟩
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact BM15.support hn hi h
  rw [sum_image hi,show (1:ℝ)+2 = 3 by norm_num] at hh
  exact hh

private def W (N : ℕ) := ∑ r ∈ J12a.band N 0, Z13.a r
private def X (N : ℕ) := ∑ r ∈ J12a.band N 0, dx N r * Z13.a r
private def V (N : ℕ) := ∑ q ∈ sides N, Z13.a q
private def Y (N : ℕ) := ∑ q ∈ sides N, dy N q * Z13.a q
private def U (N : ℕ) := ∑ r ∈ J12a.band N 0, bend 0.087032 0.004492 (V04.size N r) * Z13.a r
private def Z (N : ℕ) := ∑ q ∈ sides N, bend 0.1953125 0.005171875 (V04.size N q) * Z13.a q

private theorem integrate (N : ℕ) (b : Bool) :
    (∑ z ∈ rect N, term N b z) =
      A b * (W N * V N) + (B b-3*0.004492*L b) * (X N * V N) +
      (C b-3*0.005171875*M b) * (W N * Y N) + Dm b * (X N * Y N) +
      2*0.004492*L b * (U N * V N) + 2*0.005171875*M b * (W N * Z N) := by
  unfold rect W X V Y U Z
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term Q
  ring

private theorem sideWidth (hn : threshold ≤ N) : V N ≤ 0.1006775678 := by
  have hs : sides N ⊆ G19.late N := filter_subset _ _
  refine le_trans (BE08.reciprocal hn (by norm_num : (0:ℝ) < 0.1953125)
    (by norm_num : (0.1953125:ℝ) ≤ 0.216) hs ?_) ?_
  · intro q hq
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hn'
    have hr' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (hs hq)).1.pos
    obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
    rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
      ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _),Real.log_rpow h0,Real.log_rpow h0]
    exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha,(div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
  · rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]

private theorem sideMean (hn : threshold ≤ N) : Y N ≤ 0.0010239126 := by
  have hl : 0.10067756775 ≤ Real.log (0.216/0.1953125) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have h := Article169.Side75A04.mean hn (by norm_num : (0.01:ℝ) ≤ 0.1953125)
    (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) (S := sides N)
    (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)
  exact h.trans (by linarith only [hl])

private theorem bendR (hn : threshold ≤ N) : U N ≤ 0.001397631 := by
  have l : 0.13735911718 ≤ Real.log (0.105/0.091524) ∧
      0.08944550591 ≤ Real.log (0.105/0.096016) ∧
      0.04372302383 ≤ Real.log (0.105/0.100508) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  have h {a : ℝ} (ha : 0.01 ≤ a) (hb : a ≤ 0.105) :=
    Article169.Side75A04.mean hn ha hb (by norm_num) (S := J12a.band N 0)
      (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(range_r hq).2⟩)
  simp only [U,bend,add_mul,sum_add_distrib]
  unfold Side75A04.ramp at h
  linarith only [h (by norm_num : (0.01:ℝ) ≤ 0.091524) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.096016) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.100508) (by norm_num),l.1,l.2.1,l.2.2]


private theorem bendS (hn : threshold ≤ N) : Z N ≤ 0.0008852378 := by
  have l : 0.07454209414 ≤ Real.log (0.216/0.200484375) ∧
      0.04907232202 ≤ Real.log (0.216/0.20565625) ∧
      0.02423517961 ≤ Real.log (0.216/0.210828125) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  have h {a : ℝ} (ha : 0.01 ≤ a) (hb : a ≤ 0.216) :=
    Article169.Side75A04.mean hn ha hb (by norm_num) (S := sides N)
      (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)
  simp only [Z,bend,add_mul,sum_add_distrib]
  unfold Side75A04.ramp at h
  linarith only [h (by norm_num : (0.01:ℝ) ≤ 0.200484375) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.20565625) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.210828125) (by norm_num),l.1,l.2.1,l.2.2]

def coeff (b : Bool) : ℝ := if b then 0.00937891933 else 0.01059762362

private theorem estimate (hn : threshold ≤ N) (b : Bool) :
    (∑ z ∈ rect N, term N b z) ≤ coeff b := by
  rw [integrate]
  have hw : W N ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  have hx : X N ≤ 0.001633444077 := Article169.A76N11.anchorMean hn true
  have hv : 0 ≤ V N := sum_nonneg fun _ hq ↦ qpos hn hq
  have hy : 0 ≤ Y N := sum_nonneg fun _ hq ↦ mul_nonneg (le_max_left _ _) (qpos hn hq)
  have hz : 0 ≤ Z N := sum_nonneg fun _ hq ↦ mul_nonneg
    (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (qpos hn hq)
  have a := mul_le_mul hw (sideWidth hn) hv (by norm_num)
  have c := mul_le_mul hx (sideWidth hn) hv (by norm_num)
  have d := mul_le_mul hw (sideMean hn) hy (by norm_num)
  have e := mul_le_mul hx (sideMean hn) hy (by norm_num)
  have f := mul_le_mul (bendR hn) (sideWidth hn) hv (by norm_num)
  have g := mul_le_mul hw (bendS hn) hz (by norm_num)
  cases b <;> norm_num [coeff,A,B,C,Dm,L,M] <;> linarith only [a,c,d,e,f,g]

theorem exact_price (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    amount N b ≤ coeff b * BE11.base N + localError N b := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [mul_comm (coeff b)]
  exact (sieve hn he b).trans (add_le_add
    (mul_le_mul_of_nonneg_left (estimate hn b) hb) le_rfl)

private theorem local_le (hn : threshold ≤ N) (b : Bool) :
    localError N b ≤ supFee b * error N := by
  rw [error,mul_sum]
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (payment b (strip_sub hn hz)).2.2
    (abs_nonneg _)

theorem base_upper (hn : threshold ≤ N) (he : Even N) :
    amount N false ≤ 0.136734281 * H N + 1.111188 * totalErr N := by
  have h := exact_price hn he false
  have k := local_le hn false
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  norm_num [coeff,supFee] at h k
  linarith only [h,k,hb,shared_error hn he,P13.hpos (above hn)]

theorem missed_nonneg (N : ℕ) : 0 ≤ missed N :=
  sum_nonneg fun z _ ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))

theorem split_tail (N : ℕ) :
    Next75A18.tailFrom N 0.1953125 + missed N =
      amount N true + Next75A18.tailFrom N 0.216 := by
  have h : Next75A18.tailFrom N 0.1953125 =
      (∑ z ∈ strip N, residue N z * BP03.orderedActual N z) + Next75A18.tailFrom N 0.216 := by
    unfold Next75A18.tailFrom strip
    rw [← sum_filter_add_sum_filter_not _ (fun z ↦ V04.size N z.2 < 0.216),
      filter_filter,filter_filter]
    congr 1
    · refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext z
      simp only [mem_filter,not_lt]
    · refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext z
      simp only [mem_filter,not_lt]
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,by linarith only [h.2],h.2⟩⟩
  rw [h,add_right_comm,missed,← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun z _ ↦ ?_)
  simp only [charge,ite_true]
  ring

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.1953125 + missed N ≤
      0.121010128 * H N + 319/283 * totalErr N + Next75A18.tailFrom N 0.216 := by
  rw [split_tail]
  refine add_le_add ?_ le_rfl
  have h := exact_price hn he true
  have k := local_le hn true
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  norm_num [coeff,supFee] at h k
  linarith only [h,k,hb,shared_error hn he,P13.hpos (above hn)]

#print axioms base_upper
#print axioms tail_upper

/-- Keep all of the original base bill outside the priced strip. -/
def outside (N : ℕ) := ∑ z ∈ R66A12.panel N (R70A04.price N) \ strip N,
  R70A04.price N z * Anchor57.actual N z

theorem split_bill (hn : threshold ≤ N) :
    R66A12.bill N (R70A04.price N) = outside N + amount N false := by
  have h : strip N ⊆ R66A12.panel N (R70A04.price N) := by
    intro z hz
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hz
    obtain ⟨hprod,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    obtain ⟨hp',hd,hl,_⟩ := V04.mem_band.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨hp',hd,hl,by linarith only [hu]⟩⟩,hne⟩,(payment false (strip_sub hn hz)).2.1⟩
  rw [outside,sum_sdiff_eq_sub h]
  exact (sub_add_cancel _ _).symm

/-- An ordered quotient pays the full fee. All other quotients retain
only the base price, including the non-prime quotient case. -/
theorem two_cases (hn : threshold ≤ N) :
    amount N false + amount N true - missed N =
      ∑ z ∈ strip N, (R70A01.fee N z * BP03.orderedActual N z +
        R70A04.price N z * (Anchor57.actual N z - BP03.orderedActual N z)) := by
  rw [amount,amount,missed,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  have hp : 0 < residue N z := (payment true (strip_sub hn hz)).2.1
  have h : residue N z = R70A01.fee N z - R70A04.price N z :=
    (max_choice _ _).resolve_left hp.ne'
  simp only [charge,ite_true,Bool.false_eq_true,ite_false,h]
  ring

/-- Maximize the sum on the same pair before charging its discrepancy. -/
theorem joint_shared (hn : threshold ≤ N) (he : Even N) :
    amount N false + amount N true ≤ 0.01997654295 * BE11.base N + 409/566 * error N := by
  have h : localError N false + localError N true ≤ 409/566 * error N := by
    rw [localError,localError,← sum_add_distrib,error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn hz
    obtain ⟨hl,hu⟩ := range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(payment false hm).1,(payment true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [num]
    linarith only [hu,hv]
  have h1 := exact_price hn he false
  have h2 := exact_price hn he true
  norm_num [coeff] at h1 h2
  linarith only [h1,h2,h]

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + Next75A18.tailFrom N 0.1953125 + missed N ≤
    outside N + 0.257744409 * H N + 1227/566 * totalErr N + Next75A18.tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [joint_shared hn he,shared_error hn he,split_bill hn,split_tail N,hb,
    P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Next75A18.tailFrom N 0.1953125 + missed N <
      0.121010128 * H N + Next75A18.tailFrom N 0.216 ∧
    R66A12.bill N (R70A04.price N) + Next75A18.tailFrom N 0.1953125 + missed N <
      outside N + 0.257744409 * H N + Next75A18.tailFrom N 0.216 := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  constructor
  · have h1 := exact_price hn he true
    have k := local_le hn true
    norm_num [coeff,supFee] at h1 k
    linarith only [h1,k,hb,shared_error hn he,P13.hpos (above hn),h,split_tail N]
  · linarith only [joint_shared hn he,shared_error hn he,split_bill hn,split_tail N,hb,
      P13.hpos (above hn),h]

#print axioms two_cases
#print axioms joint_upper
#print axioms eventual

/-- Part of the base price falling on nonordered or nonprime quotients. -/
def otherBase (N : ℕ) := ∑ z ∈ strip N,
  R70A04.price N z * (Anchor57.actual N z - BP03.orderedActual N z)

theorem refund (hn : threshold ≤ N) : 0.689417 * otherBase N ≤ missed N := by
  rw [otherBase,mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))
  change 0.689417 * charge false N z ≤ charge true N z
  have hm := strip_sub hn hz
  have hl := (range_r (mem_product.mp hm).1).1
  have hs := (mem_filter.mp hz).2.1
  rw [(payment false hm).1,(payment true hm).1,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [hl])
  norm_num [num]
  linarith only [hl,hs]

theorem panel_upper (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N +
      0.689417 * otherBase N ≤
    outside N + (∑ z ∈ panel N with V04.size N z.2 < 0.1953125,
      residue N z * BP03.orderedActual N z) + 0.257744409 * H N +
      1227/566 * totalErr N + Next75A18.tailFrom N 0.216 := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun z ↦ V04.size N z.2 < 0.1953125)] at h
  have ht := joint_upper hn he
  unfold Next75A18.tailFrom at ht ⊢
  linarith only [h,ht,refund hn]

#print axioms panel_upper
end Article169.B76N08
