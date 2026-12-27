import Middle76
import Next75A08

/-! Direct payment to the right of 0.216. The exact-radius calculation
builds on B76N08. Here the two curvature corrections vary with the other
coordinate. In the second interpolation we explicitly debit the loss
from the first correction. The right endpoint can move up to 0.22808. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.A77N08
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.A76N11.anchorMean from A76N11
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {b : Bool} {t : ℝ}

def Valid (t : ℝ) : Prop := 0.216 ≤ t ∧ t ≤ 0.22808

def sides (N : ℕ) (t : ℝ) := (G19.late N).filter fun q =>
  0.216 ≤ V04.size N q ∧ V04.size N q < t
def rect (N : ℕ) (t : ℝ) := J12a.band N 0 ×ˢ sides N t
def strip (N : ℕ) (t : ℝ) := (panel N).filter fun z =>
  0.216 ≤ V04.size N z.2 ∧ V04.size N z.2 < t
def charge (b : Bool) (N : ℕ) (z : ℕ × ℕ) :=
  if b then residue N z else R70A04.price N z
def amount (N : ℕ) (t : ℝ) (b : Bool) :=
  ∑ z ∈ strip N t, charge b N z * Anchor57.actual N z
def missed (N : ℕ) (t : ℝ) :=
  ∑ z ∈ strip N t, residue N z * (Anchor57.actual N z - BP03.orderedActual N z)
def localError (N : ℕ) (t : ℝ) (b : Bool) :=
  ∑ z ∈ strip N t, charge b N z * Article169.BM15.discrepancy N {z.1,z.2}

private def A (b : Bool) : ℝ := if b then 0.52511721509 else 0.58336232853
private def B (b : Bool) : ℝ := if b then 7.0175964634 else 0.99246135708
private def C (b : Bool) : ℝ := if b then 9.17279475216 else 3.15694463638
private def Dm (b : Bool) : ℝ := if b then 72.27284096718 else 24.87370139762
private def L (b : Bool) : ℝ := if b then 21.649 else 12.819
private def M (b : Bool) : ℝ := if b then 46.593 else 16.035
private def K (b : Bool) : ℝ := if b then 539.57 else 185.69
private def T (b : Bool) : ℝ := if b then 554.54 else 190.85
private def num (b : Bool) (u v : ℝ) := if b then u+v-161/750 else 0.2945/3
private def diff (b : Bool) (x y : ℝ) :=
  (A b + B b*x + C b*y + Dm b*x*y) * (0.265032+x) * (0.196867-x-y) -
    0.310059879 * num b (0.087032+x) (0.216+y)
private def bend (a w v : ℝ) :=
  max 0 (v-(a+w)) + max 0 (v-(a+2*w)) + max 0 (v-(a+3*w))
private def Q (b : Bool) (x y u v : ℝ) :=
  A b + (B b-3*0.004492*L b)*x + (C b-3*0.00302*M b)*y +
    (Dm b-3*0.004492*K b-3*0.00302*T b)*x*y +
    2*0.004492*L b*bend 0.087032 0.004492 u +
    2*0.00302*M b*bend 0.216 0.00302 v +
    2*0.004492*K b*bend 0.087032 0.004492 u*y +
    2*0.00302*T b*x*bend 0.216 0.00302 v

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
    (L b+K b*y) * (x*(0.017968-x)) * (0.265032+x) * (0.196867-x-y) ≤ diff b x y := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl) (mul_nonneg hx hr)
  have p : (L b+K b*y)*(0.265032+x)*(0.196867-x-y) ≤ A b + C b*y +
      (B b + Dm b*y)*(0.086133+y+x) := by
    cases b <;> norm_num [L,K,A,B,C,Dm] <;>
      linarith only [hx,hy,sq_nonneg x,sq_nonneg y,mul_nonneg hx hy,
        mul_nonneg (sq_nonneg x) hy,mul_nonneg hx (sq_nonneg y)]
  have hh := mul_le_mul_of_nonneg_left p (mul_nonneg hx (sub_nonneg.mpr hu))
  cases b <;> simp only [diff,num,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    linarith only [h,hh]

private theorem major {u v : ℝ} (b : Bool) (hl : 0.087032 ≤ u) (hu : u ≤ 0.105)
    (ha : 0.216 ≤ v) (hv : v ≤ 0.22808) :
    num b u v/(0.178+u) * (0.310059879/(0.499899-(u+v))) ≤
      Q b (u-0.087032) (v-0.216) u v := by
  have hc : 0 ≤ diff b 0 0 ∧ 0 ≤ diff b 0.017968 0 ∧
      0 ≤ diff b 0 0.01208 ∧ 0 ≤ diff b 0.017968 0.01208 := by
    cases b <;> norm_num [diff,A,B,C,Dm,num]
  obtain ⟨h1,h2,h3,h4⟩ := hc
  have hx := sub_nonneg.mpr hl
  have hu' : u-0.087032 ≤ 0.017968 := by linarith only [hu]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (along_x hx hu' le_rfl h1 h2) (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left (along_x hx hu' (by norm_num) h3 h4) (sub_nonneg.mpr ha))
  have hp : 0 ≤ (0.178+u)*(0.499899-(u+v)) :=
    mul_nonneg (by linarith only [hl]) (by linarith only [hu,hv])
  have hL : 0 ≤ L b+K b*(v-0.216) := by cases b <;> norm_num [L,K] <;> linarith only [ha]
  have hM : 0 ≤ M b+T b*(u-0.087032) := by cases b <;> norm_num [M,T] <;> linarith only [hl]
  have cx := mul_le_mul_of_nonneg_right (curve (by norm_num : (0:ℝ) ≤ 0.004492)
    hl (by linarith only [hu])) (mul_nonneg hL hp)
  have cy := mul_le_mul_of_nonneg_right (curve (by norm_num : (0:ℝ) ≤ 0.00302)
    ha (by linarith only [hv])) (mul_nonneg hM hp)
  have hh : (M b+T b*(u-0.087032))*(0.499899-(u+v)) +
      K b*(u-0.087032)*(0.105-u) ≤ C b + Dm b*(u-0.087032) := by
    cases b <;> norm_num [M,T,K,C,Dm] <;>
      linarith only [hl,ha,sq_nonneg (u-0.087032),mul_nonneg hx (sub_nonneg.mpr ha)]
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv))
    (by linarith only [hl] : 0 ≤ 0.178+u))
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (by linarith only [hl]) (by linarith only [hu,hv]))]
  cases b <;> simp only [diff,num,Q,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    linarith only [h,cx,cy,he]

private theorem label (hn : threshold ≤ N) (ht : Valid t) (hz : z ∈ strip N t) :
    ∃ i, i < 16 ∧ z ∈ pairs N i := by
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  by_cases h : V04.size N z.2 < 0.21975
  · refine ⟨10,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [hl,h]
  refine ⟨11,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h,hu,ht.2]

theorem strip_sub (hn : threshold ≤ N) (ht : Valid t) : strip N t ⊆ rect N t := by
  intro z hz
  obtain ⟨i,hi,hm⟩ := label hn ht hz
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hm).1
  exact mem_product.mpr ⟨hr,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hz).2⟩⟩

private theorem qpos (hn : threshold ≤ N) (h : q ∈ sides N t) :
    0 ≤ Z13.a q := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp h).1).1.one_le))

private def dx (N r : ℕ) := max 0 (V04.size N r - 0.087032)
private def dy (N q : ℕ) := max 0 (V04.size N q - 0.216)
private def term (N : ℕ) (b : Bool) (z : ℕ × ℕ) :=
  Q b (dx N z.1) (dy N z.2) (V04.size N z.1) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

private def supFee (b : Bool) : ℝ := if b then 0.418422 else 0.370396

private theorem range_r (h : r ∈ J12a.band N 0) :
    0.087032 ≤ V04.size N r ∧ V04.size N r < 0.105 := by
  obtain ⟨hl,hu⟩ := BM19.band_size h
  unfold ordinary at hl
  exact ⟨by linarith only [hl],hu⟩

private theorem payment (ht : Valid t) (b : Bool) (hz : z ∈ rect N t) :
    charge b N z = num b (V04.size N z.1) (V04.size N z.2) / (0.178 + V04.size N z.1) ∧
    0 < charge b N z ∧ charge b N z ≤ supFee b := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hl]
  have hnq : V04.size N z.2 ≤ 0.2945 := by linarith only [hv,ht.2]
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
  refine ⟨div_pos ?_ hd,?_⟩ <;> cases b <;> norm_num [num,supFee] <;> linarith only [hl,hu,ha,hv,ht.2]

private theorem factor (hn : threshold ≤ N) (ht : Valid t) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ sides N t) :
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
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd,ht.2]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd,ht.2]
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

private theorem point (ht : Valid t) (b : Bool) (hz : z ∈ rect N t) :
    charge b N z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) ≤
      Q b (dx N z.1) (dy N z.2) (V04.size N z.1) (V04.size N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  rw [(payment ht b hz).1,dx,dy,max_eq_right (sub_nonneg.mpr hl),max_eq_right (sub_nonneg.mpr ha)]
  exact major b hl hu.le ha (hv.le.trans ht.2)

private theorem sieve (hn : threshold ≤ N) (ht : Valid t) (he : Even N) (b : Bool) :
    amount N t b ≤ BE11.base N * (∑ z ∈ rect N t, term N b z) + localError N t b := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold amount
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N t, term N b z) + localError N t b)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn ht) ?_) hb) le_rfl)
  · rw [localError,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    have hm := strip_sub hn ht hz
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
      (payment ht b hm).2.1.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (factor hn ht hr hq) (payment ht b hm).2.1.le).trans (point ht b hm)) (Article169.BN15.local_pos hn hr))
      (qpos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr)) (qpos hn hq)
    refine le_trans (mul_nonneg (payment ht b hz).2.1.le (div_nonneg (by norm_num) ?_)) (point ht b hz)
    linarith only [(range_r hr).2,(mem_filter.mp hq).2.2,ht.2]

def error (N : ℕ) (t : ℝ) := ∑ z ∈ strip N t, Article169.BM15.discrepancy N {z.1,z.2}


open private Article169.B76N08.label from B76N08

/-- One discrepancy budget for the two adjacent, disjoint strips. -/
theorem shared_error (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    B76N08.error N + error N t ≤ 1.000000000001 * totalErr N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  let S := B76N08.strip N ∪ strip N t
  have hd : Disjoint (B76N08.strip N) (strip N t) := by
    exact disjoint_left.mpr fun x hx hy ↦
      (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  have size_bounds (z) (hz : z ∈ S) :
      V04.size N z.1 < 0.105 ∧ 0.1953125 ≤ V04.size N z.2 := by
    rcases mem_union.mp hz with h|h
    · exact ⟨(range_r (mem_product.mp (B76N08.strip_sub hn h)).1).2,(mem_filter.mp h).2.1⟩
    · exact ⟨(range_r (mem_product.mp (strip_sub hn ht h)).1).2,
        le_trans (by norm_num) (mem_filter.mp h).2.1⟩
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have h₁ : x.1 ∈ f y := eq ▸ (show x.1 ∈ f x by simp [f])
    have h₂ : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    refine Prod.ext ?_ ?_
    · rcases mem_insert.mp h₁ with h|h
      · exact h
      have ha := (size_bounds x hx).1
      rw [mem_singleton.mp h] at ha
      linarith only [ha,(size_bounds y hy).2]
    rcases mem_insert.mp h₂ with h|h
    · have ha := (size_bounds y hy).1
      rw [← h] at ha
      linarith only [ha,(size_bounds x hx).2]
    exact mem_singleton.mp h
  have hb : ∀ d ∈ S.image f, ∃ i, i < 16 ∧ d ∈ bag N i := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h' : ∃ i, i < 16 ∧ x ∈ pairs N i :=
      (mem_union.mp hx).elim (Article169.B76N08.label hn) (label hn ht)
    obtain ⟨i,hi,hp⟩ := h'
    exact ⟨i,hi,mem_image.mpr ⟨x,hp,rfl⟩⟩
  have hb0 (D : ℝ) : |T04.beta true N ordinary D| ≤ 1/10^12 := by
    refine (BL04.beta_small hn he le_rfl D).trans ?_
    have hpow : (10:ℝ)^13 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  have hh : (∑ d ∈ S.image f, Article169.BM15.discrepancy N d) ≤
      (1+1/10^12) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ hb0 _)
    · intro d h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact ⟨[0,i],BM06.eligible hn hi h'⟩
    · intro d h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact BM15.support hn hi h'
  rw [sum_image hi,show (1:ℝ)+1/10^12 = 1.000000000001 by norm_num] at hh
  unfold S at hh
  rw [sum_union hd] at hh
  exact hh

theorem error_upper (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    error N t ≤ 1.000000000001 * totalErr N :=
  (le_add_of_nonneg_left (show 0 ≤ B76N08.error N from sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
    (shared_error hn he ht)

private def W (N : ℕ) := ∑ r ∈ J12a.band N 0, Z13.a r
private def X (N : ℕ) := ∑ r ∈ J12a.band N 0, dx N r * Z13.a r
private def V (N : ℕ) (t : ℝ) := ∑ q ∈ sides N t, Z13.a q
private def Y (N : ℕ) (t : ℝ) := ∑ q ∈ sides N t, dy N q * Z13.a q
private def U (N : ℕ) := ∑ r ∈ J12a.band N 0, bend 0.087032 0.004492 (V04.size N r) * Z13.a r
private def Z (N : ℕ) (t : ℝ) := ∑ q ∈ sides N t, bend 0.216 0.00302 (V04.size N q) * Z13.a q

private theorem integrate (N : ℕ) (t : ℝ) (b : Bool) :
    (∑ z ∈ rect N t, term N b z) =
      A b * (W N * V N t) + (B b-3*0.004492*L b) * (X N * V N t) +
      (C b-3*0.00302*M b) * (W N * Y N t) + (Dm b-3*0.004492*K b-3*0.00302*T b) * (X N * Y N t) +
      2*0.004492*L b * (U N * V N t) + 2*0.00302*M b * (W N * Z N t) +
      2*0.004492*K b * (U N * Y N t) + 2*0.00302*T b * (X N * Z N t) := by
  unfold rect W X V Y U Z
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term Q
  ring

def width (t : ℝ) := Real.log (t / 0.216) + 1/10^12

def moment (t a : ℝ) :=
  if a ≤ t then t-a+1/10^12 - a*(Real.log (t/a)-2/10^12) else 0

def hinges (t : ℝ) := moment t 0.21902 + moment t 0.22204 + moment t 0.22506

def coefficient (t : ℝ) (b : Bool) :=
  if b then 0.10981327425 * width t + 1.74708805692 * moment t 0.216 + 0.05828893029 * hinges t
  else 0.11098661820 * width t + 0.60128581083 * moment t 0.216 + 0.02006020687 * hinges t

private theorem sideWidth (hn : threshold ≤ N) (ht : Valid t) : V N t ≤ width t := by
  have hs : sides N t ⊆ G19.late N := filter_subset _ _
  refine BE08.reciprocal hn (by norm_num : (0:ℝ) < 0.216)
    ht.1 hs ?_
  · intro q hq
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hn'
    have hr' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (hs hq)).1.pos
    obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
    rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
      ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _),Real.log_rpow h0,Real.log_rpow h0]
    exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha,(div_lt_iff₀ (Real.log_pos hn')).mp hb⟩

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


private theorem ramp_le (hn : threshold ≤ N) (ht : Valid t) {a : ℝ} (ha : 0.01 ≤ a) :
    (∑ q ∈ sides N t, max 0 (V04.size N q - a) * Z13.a q) ≤ moment t a := by
  unfold moment
  split_ifs with h
  · exact Article169.Side75A04.mean hn ha h (by linarith only [ht.2]) (S := sides N t)
      (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)
  · refine le_of_eq (sum_eq_zero fun q hq ↦ ?_)
    rw [max_eq_left (by linarith only [h,(mem_filter.mp hq).2.2] :
      V04.size N q - a ≤ 0),zero_mul]

private theorem bendS (hn : threshold ≤ N) (ht : Valid t) : Z N t ≤ hinges t := by
  simp only [Z,bend,add_mul,sum_add_distrib,hinges]
  rw [show (0.216:ℝ)+0.00302 = 0.21902 by norm_num,
      show (0.216:ℝ)+2*0.00302 = 0.22204 by norm_num,
      show (0.216:ℝ)+3*0.00302 = 0.22506 by norm_num]
  exact add_le_add (add_le_add (ramp_le hn ht (by norm_num)) (ramp_le hn ht (by norm_num)))
    (ramp_le hn ht (by norm_num))

private theorem estimate (hn : threshold ≤ N) (ht : Valid t) (b : Bool) :
    (∑ z ∈ rect N t, term N b z) ≤ coefficient t b := by
  rw [integrate]
  have hw : W N ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  have hx : X N ≤ 0.001633444077 := Article169.A76N11.anchorMean hn true
  have hv : 0 ≤ V N t := sum_nonneg fun _ hq ↦ qpos hn hq
  have hy : 0 ≤ Y N t := sum_nonneg fun _ hq ↦ mul_nonneg (le_max_left _ _) (qpos hn hq)
  have hz : 0 ≤ Z N t := sum_nonneg fun _ hq ↦ mul_nonneg
    (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (qpos hn hq)
  have v := sideWidth hn ht
  have y : Y N t ≤ moment t 0.216 := ramp_le hn ht (by norm_num)
  have z := bendS hn ht
  have h1 := mul_le_mul hw v hv (by norm_num)
  have h2 := mul_le_mul hx v hv (by norm_num)
  have h3 := mul_le_mul hw y hy (by norm_num)
  have h4 := mul_le_mul hx y hy (by norm_num)
  have h5 := mul_le_mul (bendR hn) v hv (by norm_num)
  have h6 := mul_le_mul hw z hz (by norm_num)
  have h7 := mul_le_mul (bendR hn) y hy (by norm_num)
  have h8 := mul_le_mul hx z hz (by norm_num)
  cases b <;> norm_num [coefficient,A,B,C,Dm,L,M,K,T] <;>
    linarith only [h1,h2,h3,h4,h5,h6,h7,h8,hv.trans v,hy.trans y,hz.trans z]

theorem exact_price (hn : threshold ≤ N) (he : Even N) (ht : Valid t) (b : Bool) :
    amount N t b ≤ coefficient t b * BE11.base N + localError N t b := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [mul_comm (coefficient t b)]
  exact (sieve hn ht he b).trans (add_le_add
    (mul_le_mul_of_nonneg_left (estimate hn ht b) hb) le_rfl)

theorem component (hn : threshold ≤ N) (he : Even N) (ht : Valid t) (b : Bool) :
    amount N t b ≤ coefficient t b * BE11.base N +
       (if b then 0.418422000001 else 0.370396000001) * totalErr N := by
  refine (exact_price hn he ht b).trans (add_le_add le_rfl ?_)
  have h : localError N t b ≤ supFee b * error N t := by
    rw [error,mul_sum]
    exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (payment ht b (strip_sub hn ht hz)).2.2
      (abs_nonneg _)
  cases b <;> norm_num [supFee] at h ⊢ <;> linarith only [h,error_upper hn he ht,Band55.total_nonneg N]

def jointFee (t : ℝ) := (t - 0.0115) / 0.283

theorem joint_shared (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    amount N t false + amount N t true ≤
      (coefficient t false + coefficient t true) * BE11.base N + jointFee t * error N t := by
  have h : localError N t false + localError N t true ≤ jointFee t * error N t := by
    rw [localError,localError,← sum_add_distrib,error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn ht hz
    obtain ⟨hl,hu⟩ := range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(payment ht false hm).1,(payment ht true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [num,jointFee]
    have h' := mul_nonneg (sub_nonneg.mpr hu.le)
      (by linarith only [ht.2] : 0 ≤ 0.2945 - t)
    linarith only [hu,hv,h']
  linarith only [exact_price hn he ht false,exact_price hn he ht true,h]

#print axioms joint_shared

/-- Price in the H normalization. The coefficient of log(t / 0.216)
after collecting terms is negative for each charge, so lower logarithm
certificates alone suffice. -/
def rate (t : ℝ) (b : Bool) : ℝ := 12.902353 * coefficient t b
def cost (t : ℝ) := rate t false + rate t true

private theorem rate_nonneg (hn : threshold ≤ N) (ht : Valid t) (b : Bool) :
    0 ≤ coefficient t b := by
  have hv := (show 0 ≤ V N t from sum_nonneg fun _ h ↦ qpos hn h).trans (sideWidth hn ht)
  have hy := (show 0 ≤ Y N t from sum_nonneg fun _ h ↦
    mul_nonneg (le_max_left _ _) (qpos hn h)).trans (ramp_le hn ht (by norm_num : (0.01:ℝ) ≤ 0.216))
  have hz := (show 0 ≤ Z N t from sum_nonneg fun _ h ↦ mul_nonneg
    (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (qpos hn h)).trans (bendS hn ht)
  cases b <;> norm_num [coefficient] <;> linarith only [hv,hy,hz]

theorem component_upper (hn : threshold ≤ N) (he : Even N) (ht : Valid t) (b : Bool) :
    amount N t b ≤ rate t b * H N + (if b then 0.418422000001 else 0.370396000001) * totalErr N := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  refine (component hn he ht b).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left hb (rate_nonneg hn ht b)).trans_eq (by unfold rate; ring)

theorem joint_local (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    amount N t false + amount N t true ≤ cost t * H N + jointFee t * error N t := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  refine (joint_shared hn he ht).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left hb
    (add_nonneg (rate_nonneg hn ht false) (rate_nonneg hn ht true))).trans_eq
    (by unfold cost rate; ring)

theorem joint_upper (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    amount N t false + amount N t true ≤ cost t * H N + (1.000000000001*jointFee t) * totalErr N := by
  refine (joint_local hn he ht).trans (add_le_add le_rfl ?_)
  rw [mul_comm 1.000000000001, mul_assoc]
  exact mul_le_mul_of_nonneg_left (error_upper hn he ht) (div_nonneg (by linarith only [ht.1]) (by norm_num : (0:ℝ) ≤ 0.283))

theorem rates_22 :
    rate 0.22 false ≤ 0.0265601565 ∧ rate 0.22 true ≤ 0.0268243205 := by
  have h : 0.01834913866 ≤ Real.log (0.22/0.216) ∧
      0.00446449650 ≤ Real.log (0.22/0.21902) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  norm_num [rate,coefficient,width,hinges,moment] at h ⊢
  constructor <;> linarith only [h]

theorem rates_222 :
    rate 0.222 false ≤ 0.0398749887 ∧ rate 0.222 true ≤ 0.0406797211 := by
  have h : 0.02739897418 ≤ Real.log (0.222/0.216) ∧
      0.01351433202 ≤ Real.log (0.222/0.21902) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  norm_num [rate,coefficient,width,hinges,moment] at h ⊢
  constructor <;> linarith only [h]

theorem rates_225 :
    rate 0.225 false ≤ 0.0598978833 ∧ rate 0.225 true ≤ 0.0620263235 := by
  have h : 0.04082199452 ≤ Real.log (0.225/0.216) ∧
      0.02693735235 ≤ Real.log (0.225/0.21902) ∧
      0.01324285638 ≤ Real.log (0.225/0.22204) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  norm_num [rate,coefficient,width,hinges,moment] at h ⊢
  constructor <;> linarith only [h]

theorem rates_228 :
    rate 0.228 false ≤ 0.0799893360 ∧ rate 0.228 true ≤ 0.0840599812 := by
  have h : 0.05406722127 ≤ Real.log (0.228/0.216) ∧
      0.04018257910 ≤ Real.log (0.228/0.21902) ∧
      0.02648808313 ≤ Real.log (0.228/0.22204) ∧
      0.01297859563 ≤ Real.log (0.228/0.22506) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  norm_num [rate,coefficient,width,hinges,moment] at h ⊢
  constructor <;> linarith only [h]

theorem rates_22808 :
    rate 0.22808 false ≤ 0.0805261028 ∧ rate 0.22808 true ≤ 0.0846569947 := by
  have h : 0.05441803692 ≤ Real.log (0.22808/0.216) ∧
      0.04053339475 ≤ Real.log (0.22808/0.21902) ∧
      0.02683889878 ≤ Real.log (0.22808/0.22204) ∧
      0.01332941128 ≤ Real.log (0.22808/0.22506) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  norm_num [rate,coefficient,width,hinges,moment] at h ⊢
  constructor <;> linarith only [h]

/-- The two actual charges from the new strip. -/
def base (N : ℕ) (t : ℝ) := ∑ z ∈ strip N t, R70A04.price N z * Anchor57.actual N z
def ordered (N : ℕ) (t : ℝ) := ∑ z ∈ strip N t, residue N z * BP03.orderedActual N z

theorem missed_nonneg (N : ℕ) (t : ℝ) : 0 ≤ missed N t :=
  sum_nonneg fun z _ ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))

theorem ordered_eq (N : ℕ) (t : ℝ) : ordered N t + missed N t = amount N t true := by
  unfold ordered missed amount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by simp only [charge,ite_true]; ring

theorem two_cases (hn : threshold ≤ N) (ht : Valid t) :
    base N t + ordered N t =
      ∑ z ∈ strip N t, (R70A01.fee N z * BP03.orderedActual N z +
        R70A04.price N z * (Anchor57.actual N z - BP03.orderedActual N z)) := by
  rw [base,ordered,← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  have hp : 0 < residue N z := (payment ht true (strip_sub hn ht hz)).2.1
  have h : residue N z = R70A01.fee N z - R70A04.price N z :=
    (max_choice _ _).resolve_left hp.ne'
  rw [h]
  ring

theorem price (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    base N t + ordered N t + missed N t ≤
      cost t * H N + (1.000000000001*jointFee t) * totalErr N := by
  rw [add_assoc,ordered_eq]
  exact joint_upper hn he ht

/-- Base keys remaining after removing the old strip and this one. -/
def outside (N : ℕ) (t : ℝ) :=
  ∑ z ∈ (R66A12.panel N (R70A04.price N) \ B76N08.strip N) \ strip N t,
    R70A04.price N z * Anchor57.actual N z

def region (N : ℕ) (t : ℝ) := (panel N).filter fun z ↦
  ¬ V04.size N z.2 < t ∧ R70A01.level N z < 0.55249

/-- The old credits stay in place. The last deduction is local to [0.216,t). -/
def remaining (N : ℕ) (t : ℝ) :=
  outside N t + (∑ z ∈ region N t, residue N z * BP03.orderedActual N z) -
    Rank75.credit N - 0.10597 * Next75A15.singlePairs N - Next75A01.missed N 0.1345 -
    A76N11.missed N true - B76N03.missed N - B76N08.missed N - missed N t

theorem split_base (hn : threshold ≤ N) (ht : Valid t) :
    B76N08.outside N = outside N t + base N t := by
  have h : strip N t ⊆ R66A12.panel N (R70A04.price N) \ B76N08.strip N := by
    intro z hz
    obtain ⟨hp,hl',hu⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨?_,fun h ↦ (mem_filter.mp h).2.2.not_ge hl'⟩
    obtain ⟨hprod,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    obtain ⟨hp',hd,hl,_⟩ := V04.mem_band.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨hp',hd,hl,by linarith only [hu,ht.2]⟩⟩,hne⟩,(payment ht false (strip_sub hn ht hz)).2.1⟩
  rw [outside,sum_sdiff_eq_sub h]
  exact (sub_add_cancel _ _).symm

theorem split_ordered (ht : Valid t) (N : ℕ) :
    (∑ z ∈ Middle76.region N, residue N z * BP03.orderedActual N z) =
      ordered N t + ∑ z ∈ region N t, residue N z * BP03.orderedActual N z := by
  rw [← sum_filter_add_sum_filter_not _ (fun z ↦ V04.size N z.2 < t)]
  have h : (Middle76.region N).filter (fun z ↦ V04.size N z.2 < t) = strip N t := by
    ext z
    simp only [strip,Middle76.region,mem_filter,not_lt]
    refine ⟨fun h ↦ ⟨h.1.1,h.1.2.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1,?_⟩,h.2.2⟩⟩
    have hr := (range_r (mem_product.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1).2
    unfold R70A01.level
    linarith only [hr,h.2.2,ht.2]
  have k : (Middle76.region N).filter (fun z ↦ ¬ V04.size N z.2 < t) = region N t := by
    ext z
    simp only [region,Middle76.region,mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1.1,h.2,h.1.2.2⟩,fun h ↦
      ⟨⟨h.1,ht.1.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
  rw [h,k]
  rfl

theorem split_middle (hn : threshold ≤ N) (ht : Valid t) :
    Middle76.charge N = remaining N t + (base N t + ordered N t + missed N t) := by
  unfold Middle76.charge remaining
  rw [split_base hn ht,split_ordered ht N]
  ring

theorem middle_upper (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    Middle76.charge N ≤ remaining N t + cost t * H N + (1.000000000001*jointFee t) * totalErr N := by
  rw [split_middle hn ht,add_assoc (remaining N t) (cost t * H N)]
  exact add_le_add le_rfl (price hn he ht)

#print axioms rates_22808
#print axioms split_middle
#print axioms middle_upper

theorem components_22808 (hn : threshold ≤ N) (he : Even N) :
    base N 0.22808 ≤ 0.0805261028 * H N + 0.370396000001 * totalErr N ∧
    ordered N 0.22808 + missed N 0.22808 ≤
      0.0846569947 * H N + 0.418422000001 * totalErr N := by
  have ht : Valid 0.22808 := by norm_num [Valid]
  have hp := (P13.hpos (above hn)).le
  rw [ordered_eq]
  exact ⟨(component_upper hn he ht false).trans
    (add_le_add (mul_le_mul_of_nonneg_right rates_22808.1 hp) le_rfl),
    (component_upper hn he ht true).trans
    (add_le_add (mul_le_mul_of_nonneg_right rates_22808.2 hp) le_rfl)⟩

theorem cost_bounds :
    cost 0.22 ≤ 0.0533844770 ∧ cost 0.222 ≤ 0.0805547098 ∧
    cost 0.225 ≤ 0.1219242068 ∧ cost 0.228 ≤ 0.1640493172 ∧ cost 0.22808 ≤ 0.1651830975 := by
  unfold cost
  exact ⟨(add_le_add rates_22.1 rates_22.2).trans (by norm_num),
    (add_le_add rates_222.1 rates_222.2).trans (by norm_num),
    (add_le_add rates_225.1 rates_225.2).trans (by norm_num),
    (add_le_add rates_228.1 rates_228.2).trans (by norm_num),
    (add_le_add rates_22808.1 rates_22808.2).trans (by norm_num)⟩

theorem middle_22808 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N ≤ remaining N 0.22808 + 0.1651830975 * H N +
      0.765300353358 * totalErr N := by
  refine (middle_upper hn he (show Valid 0.22808 by norm_num [Valid])).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost_bounds.2.2.2.2
    (P13.hpos (above hn)).le)) (mul_le_mul_of_nonneg_right
    (by norm_num [jointFee]) (Band55.total_nonneg N))

/-- Keep the already verified B76N08 estimate local when using Middle76.reduce.
This is the same decomposition as Middle76, with no new charge on its left. -/
private theorem before (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Middle76.charge N + 0.463447185916951 * H N +
      (104/283 + 4111/4528) * totalErr N + 409/566 * B76N08.error N := by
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
      (∑ x ∈ Middle76.region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom Middle76.region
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
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  linarith only [h,hx,Next75A01.joint_saved hn he,B76N03.combined_upper hn he,
    B76N08.split_bill hn,B76N08.split_tail N,B76N08.joint_shared hn he,
    B76N05.corner hn he,hb,P13.hpos (above hn)]

/-- Both adjacent strips use the same discrepancy sum. -/
theorem shared_middle (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    Middle76.charge N + 409/566 * B76N08.error N ≤ remaining N t + cost t * H N +
      (1.000000000001 * jointFee t) * totalErr N := by
  have h0 : 409/566 ≤ jointFee t := by
    rw [jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := mul_le_mul_of_nonneg_left (shared_error hn he ht)
    ((by norm_num : (0:ℝ) ≤ 409/566).trans h0)
  rw [split_middle hn ht,add_assoc (base N t),ordered_eq]
  change remaining N t + (amount N t false + amount N t true) + _ ≤ _
  linarith only [joint_local hn he ht,h,mul_le_mul_of_nonneg_right h0 hp]

def errCoeff (t : ℝ) : ℝ := 3592432402273/119878800000 + 9 + 104/283 + 4111/4528 + 1.000000000001*jointFee t

theorem count (hn : threshold ≤ N) (he : Even N) (ht : Valid t) {c : ℝ}
    (hc : Band59.index ≤ c) :
    (0.16531632485424810 - cost t) * H N + 0.6362587925065194 * (H N / Real.log N) -
      errCoeff t * totalErr N - remaining N t < (D c N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hc))
  unfold errCoeff
  linarith only [Fusion76.short hn he,before hn he,shared_middle hn he ht]

theorem count_22808 (hn : threshold ≤ N) (he : Even N) :
    0.00013322735424810 * H N + 0.6362587925065194 * (H N / Real.log N) -
      41.007901442 * totalErr N - remaining N 0.22808 < (D b170 N:ℝ) := by
  have hc : Band59.index ≤ b170 := by norm_num [Band59.index,b170]
  have h := count hn he (by norm_num [Valid] : Valid 0.22808) hc
  have hE : errCoeff 0.22808 ≤ 41.007901442 := by norm_num [errCoeff,jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N),
    mul_le_mul_of_nonneg_right cost_bounds.2.2.2.2 (P13.hpos (above hn)).le]

#print axioms components_22808
#print axioms cost_bounds
#print axioms middle_22808
#print axioms shared_middle
#print axioms count_22808

/-! A direct link to the ordered rank-four projection. Following
Next75A08.alternate, localize the unique hit before summing. Subtracting
two upper bounds for initial segments would lose the lower endpoint. -/
section Four
open Side75A20 Next75A08
def window (N : ℕ) (a : ℝ) := (cells N).filter fun x ↦
    0.216 ≤ V04.size N x.2.1 ∧ V04.size N x.2.1 < a

def four (N : ℕ) (a : ℝ) :=
  ∑ x ∈ window N a, toll N x * ((hits N x).card:ℝ)

def bonus (N p : ℕ) (a : ℝ) :=
  ∑ x ∈ window N a, if p ∈ hits N x then
    (if 0 < toll N x then Base57.pay N x.2.2 / (0.178 + V04.size N x.1) else 0) else 0

def saved (N : ℕ) (a : ℝ) := ∑ p ∈ Exceptions.clean N, bonus N p a
def bill4 (N : ℕ) (a : ℝ) :=
  ∑ y ∈ strip N a, R70A01.fee N y * ((twoPrimes N y).card:ℝ)
def bill3 (N : ℕ) (a : ℝ) :=
  ∑ y ∈ strip N a, R70A01.fee N y * BP03.orderedActual N y

theorem saved_nonneg (N : ℕ) (a : ℝ) : 0 ≤ saved N a := by
  refine sum_nonneg fun p _ ↦ sum_nonneg fun x hx ↦ ?_
  have h := (range_r (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  exact ite_nonneg (ite_nonneg (div_nonneg (le_max_left _ _) (by linarith only [h]))
    le_rfl) le_rfl

theorem four_eq (N : ℕ) (ht : Valid t) :
    Next75A08.mass N t = Next75A08.mass N 0.216 + four N t := by
  unfold Next75A08.mass four front window
  rw [← sum_filter_add_sum_filter_not _ (fun x ↦ V04.size N x.2.1 < 0.216),
    filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,h.2.trans_le ht.1,h.2⟩⟩
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [mem_filter,not_lt]
    tauto

theorem four_transfer (hn : threshold ≤ N) (a : ℝ) :
    four N a + saved N a ≤ bill4 N a + H N / 10^107 := by
  let F := fun p ↦ ∑ x ∈ window N a, if p ∈ hits N x then toll N x else 0
  let B := fun p ↦ ∑ y ∈ strip N a, if p ∈ twoPrimes N y then R70A01.fee N y else 0
  have eq : four N a = ∑ p ∈ primes N, F p := by
    unfold four F
    rw [sum_comm (s := primes N)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact congrArg (fun z : Finset ℕ ↦ (z.card:ℝ)*toll N x) (by
      ext p
      rw [mem_filter]
      exact ⟨fun h ↦ ⟨(mem_filter.mp h).1,h⟩,fun h ↦ h.2⟩)
  have hb : (∑ p ∈ Exceptions.clean N, B p) ≤ bill4 N a := by
    unfold B bill4
    rw [sum_comm]
    refine sum_le_sum fun y hy ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (fun p hp ↦ (mem_filter.mp hp).2))) (R70A01.fee_bounds (mem_filter.mp hy).1).1
  have hc : (∑ p ∈ Exceptions.clean N, F p) + saved N a ≤ bill4 N a := by
    rw [saved,← sum_add_distrib]
    refine le_trans (sum_le_sum fun p hp ↦ ?_) hb
    have hn' (y) (hy : y ∈ strip N a) :
        0 ≤ if p ∈ twoPrimes N y then R70A01.fee N y else 0 :=
      ite_nonneg (R70A01.fee_bounds (mem_filter.mp hy).1).1 le_rfl
    by_cases h : ∃ x ∈ window N a, p ∈ hits N x
    · obtain ⟨⟨r,s,t⟩,hx,hh⟩ := h
      have ee : bonus N p a = if 0 < toll N (r,s,t) then
          Base57.pay N t / (0.178 + V04.size N r) else 0 := by
        unfold bonus
        rw [sum_eq_single_of_mem _ hx,ite_eq_left hh]
        · exact fun y hy he ↦ ite_eq_right fun hk ↦
            he (Next75A08.unique (mem_filter.mp hy).1 hk (mem_filter.mp hx).1 hh)
      unfold F
      rw [ee,sum_eq_single_of_mem _ hx,ite_eq_left hh]
      · by_cases ht : 0 < toll N (r,s,t)
        · have ha := (Next75A08.recover hn (mem_filter.mp hx).1 hh hp).2.2 ht
          have hv := (mem_inter.mp (mem_filter.mp
            (mem_filter.mp (R64A06.active_positive ha)).1).1).1
          have hs0 := (mem_filter.mp hx).2
          have hf : (r,s,t) ∈ front N a := mem_filter.mpr ⟨(mem_filter.mp hx).1,hs0.2⟩
          obtain ⟨hy0,hp',hu⟩ := select_side hf hh hv
          have hy : (r,s) ∈ strip N a := mem_filter.mpr ⟨(mem_filter.mp hy0).1,hs0⟩
          have hs := single_le_sum (s := strip N a)
            (f := fun y ↦ if p ∈ twoPrimes N y then R70A01.fee N y else 0) hn' hy
          rw [ite_eq_left hp'] at hs
          rw [ite_eq_left ht]
          refine le_trans (le_of_eq ?_) hs
          have hpos := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
          rw [toll,max_eq_right hpos.le]
          dsimp only [R70A01.fee]
          rw [← add_div,sub_add_cancel]
        rw [ite_eq_right ht,add_zero]
        exact (le_of_not_gt ht).trans (sum_nonneg hn')
      · exact fun y hy he ↦ ite_eq_right fun hk ↦
          he (Next75A08.unique (mem_filter.mp hy).1 hk (mem_filter.mp hx).1 hh)
    · unfold F bonus
      rw [sum_eq_zero fun x hx ↦ ite_eq_right fun hp ↦ h ⟨x,hx,hp⟩,
        sum_eq_zero fun x hx ↦ ite_eq_right fun hp ↦ h ⟨x,hx,hp⟩,zero_add]
      exact sum_nonneg hn'
  have ho : (∑ p ∈ primes N \ Exceptions.clean N, F p) ≤ H N / 10^107 := by
    have h : ∀ p, F p ≤ Next75A08.row N p := fun p ↦
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ ↦ ite_nonneg (le_max_left _ _) le_rfl)
    have he := Next75A08.upper hn
    rw [exact_gap hn] at he
    exact (sum_le_sum fun p _ ↦ h p).trans (le_of_add_le_add_left he)
  rw [eq,← sum_sdiff (show Exceptions.clean N ⊆ primes N from sdiff_subset),add_comm]
  linarith only [hc,ho]

private theorem fee_eq (ht : Valid t) (hz : z ∈ rect N t) :
    R70A01.fee N z = charge false N z + charge true N z := by
  have hp : 0 < residue N z := (payment ht true hz).2.1
  have h : residue N z = R70A01.fee N z - R70A04.price N z :=
    (max_choice _ _).resolve_left hp.ne'
  change _ = R70A04.price N z + residue N z
  linarith only [h]

theorem paid_four (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    four N t + saved N t + bill3 N t ≤
      cost t * H N + (1.000000000001*jointFee t) * totalErr N + H N / 10^107 := by
  have h : bill4 N t + bill3 N t ≤ amount N t false + amount N t true := by
    unfold bill4 bill3 amount
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← mul_add,← add_mul,← fee_eq ht (strip_sub hn ht hz)]
    exact mul_le_mul_of_nonneg_left (disjoint_count N z)
      (R70A01.fee_bounds (mem_filter.mp hz).1).1
  linarith only [h,four_transfer hn t,joint_upper hn he ht]

theorem refund (hn : threshold ≤ N) (ht : Valid t) :
    0.4737274 * bill4 N t ≤ missed N t := by
  rw [bill4,mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have hm := strip_sub hn ht hz
  have hl := (range_r (mem_product.mp hm).1).1
  have hs := (mem_filter.mp hz).2.1
  have hf : 0.4737274 * R70A01.fee N z ≤ charge true N z := by
    rw [fee_eq ht hm,(payment ht false hm).1,(payment ht true hm).1,← add_div,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hl])
    norm_num [num]
    linarith only [hl,hs]
  rw [← mul_assoc]
  exact mul_le_mul hf (le_sub_iff_add_le.mpr (disjoint_count N z))
    (Nat.cast_nonneg _) (payment ht true hm).2.1.le

theorem four_refund (hn : threshold ≤ N) (ht : Valid t) :
    0.4737274 * (four N t + saved N t) ≤ missed N t + H N / 10^107 := by
  linarith only [refund hn ht,four_transfer hn t,P13.hpos (above hn)]

#print axioms four_eq
#print axioms paid_four
#print axioms four_refund
end Four

/-- The combined numerical form includes the old strip's local error on
the left. This permits combining with the earlier part of the count. -/
theorem shared_22808 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N 0.22808 + 0.1651830975 * H N + 0.765300353358 * totalErr N := by
  refine (shared_middle hn he (show Valid 0.22808 by norm_num [Valid])).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost_bounds.2.2.2.2
    (P13.hpos (above hn)).le)) (mul_le_mul_of_nonneg_right
    (by norm_num [jointFee]) (Band55.total_nonneg N))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ t : ℝ, Valid t →
    (0.16531632485424809 - cost t) * H N - remaining N t < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he t ht
  have hp := P13.hpos (above hn)
  have h := count hn he ht (show Band59.index ≤ b170 by norm_num [Band59.index,b170])
  have hE : errCoeff t ≤ 41.007901442 := by
    norm_num [errCoeff,jointFee]
    linarith only [ht.2]
  linarith only [hp,h,mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N),
    Band55.small_error hn hb,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms two_cases
#print axioms shared_22808
#print axioms eventual
end Article169.A77N08
