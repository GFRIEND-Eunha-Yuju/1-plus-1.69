import Next75A18
import Next75A11

/-! The exact-radius charge on label 6 alone. The switch full = false
selects true anchors below 0.09, as in Next75A11. The complete first
band is also priced separately. On this rectangle the upper Buchstab
factor is on its first branch. Interpolate the product of the fee and
that factor, with the mixed moment intact. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A76N11
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Next75A18.limits from Next75A18
open private Article169.Next75A11.width from Next75A11
open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.R64A03.price_pair from R64A03
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {b : Bool}

def roots (N : ℕ) (full : Bool) :=
  if full then J12a.band N 0 else Next75A11.anchors N
def rect (N : ℕ) (full : Bool) := roots N full ×ˢ J12a.band N 6
def strip (N : ℕ) (full : Bool) := (panel N).filter fun z =>
  (full = true ∨ V04.size N z.1 < 0.09) ∧
  0.16675 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.18375
def mass (N : ℕ) (full : Bool) :=
  ∑ z ∈ strip N full, residue N z * BP03.orderedActual N z
def missed (N : ℕ) (full : Bool) :=
  ∑ z ∈ strip N full, residue N z * (Anchor57.actual N z - BP03.orderedActual N z)

private def stop (b : Bool) : ℝ := if b then 0.105 else 0.09
private def supFee (b : Bool) : ℝ := if b then 889/3396 else 709/3216
private def B (b : Bool) : ℝ := if b then 4.90841567107 else 4.82059025061
private def Dm (b : Bool) : ℝ := if b then 31.69386404608 else 28.18021226002
private def P (b : Bool) (x y : ℝ) :=
  0.18593137553 + B b * x + 5.91762018665 * y + Dm b * x * y
private def diff (b : Bool) (x y : ℝ) :=
  P b x y * (0.265032+x) * (0.246117-x-y) -
    0.310059879 * (0.087032+x+ (0.16675+y) - 161/750)

private theorem along_x {x X y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X)
    (hX : 0 < X) (hy : 0 ≤ y) (hl : 0 ≤ diff b 0 y) (hr : 0 ≤ diff b X y) :
    0 ≤ diff b x y := by
  have hb : 0 < B b := by cases b <;> norm_num [B]
  have hd : 0 < Dm b := by cases b <;> norm_num [Dm]
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hx) hl) (mul_nonneg h0 hr)
  have hp : 0 ≤ X * x * (X-x) * (0.18593137553 + 5.91762018665*y +
      (B b + Dm b*y) * (0.018915+y+X+x)) := by
    have hh := sub_nonneg.mpr hx
    positivity
  apply nonneg_of_mul_nonneg_right _ hX
  unfold diff P at h ⊢
  linarith only [h,hp]

private theorem along_y {x y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ 0.017)
    (hl : 0 ≤ diff b x 0) (hr : 0 ≤ diff b x 0.017) :
    y * (0.017-y) * (0.265032+x) * (5.91762018665 + Dm b*x) ≤ diff b x y := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hy) hl) (mul_nonneg h0 hr)
  unfold diff P at h ⊢
  linarith only [h]

private theorem corners (b : Bool) :
    0 ≤ diff b 0 0 ∧ 0 ≤ diff b (stop b - 0.087032) 0 ∧
    0 ≤ diff b 0 0.017 ∧ 0 ≤ diff b (stop b - 0.087032) 0.017 := by
  cases b <;> norm_num [stop,diff,P,B,Dm]

/-- The four equal side cells retain a piecewise linear lower bound for
the quadratic interpolation remainder. All three hinges have positive cost. -/
private def bend (v : ℝ) :=
  max 0 (v-0.171) + max 0 (v-0.17525) + max 0 (v-0.1795)

private theorem curve {v : ℝ} (ha : 0.16675 ≤ v) (hv : v ≤ 0.18375) :
    0.306*(v-0.16675) - 0.204*bend v ≤ 24*((v-0.16675)*(0.18375-v)) := by
  unfold bend
  have a := le_max_left (0:ℝ) (v-0.171)
  have b := le_max_left (0:ℝ) (v-0.17525)
  have c := le_max_left (0:ℝ) (v-0.1795)
  have d := le_max_right (0:ℝ) (v-0.171)
  have e := le_max_right (0:ℝ) (v-0.17525)
  have f := le_max_right (0:ℝ) (v-0.1795)
  rcases le_total v 0.171 with h|h
  · linarith only [a,b,c,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  rcases le_total v 0.17525 with j|j
  · linarith only [d,b,c,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)]
  rcases le_total v 0.1795 with k|k
  · linarith only [d,e,c,mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr k)]
  · linarith only [d,e,f,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hv)]

private def Q (b : Bool) (x y v : ℝ) :=
  0.18593137553 + B b * x + 5.61162018665 * y + Dm b * x * y + 0.204 * bend v

private theorem major {u v : ℝ} (hl : 0.087032 ≤ u) (hu : u ≤ stop b)
    (ha : 0.16675 ≤ v) (hv : v ≤ 0.18375) :
    (u+v-161/750)/(0.178+u) * (0.310059879/(0.499899-(u+v))) ≤
      Q b (u-0.087032) (v-0.16675) v := by
  have hU : stop b ≤ 0.105 := by cases b <;> norm_num [stop]
  have hx := sub_nonneg.mpr hl
  have hle : u - 0.087032 ≤ stop b - 0.087032 := by linarith only [hu]
  have hpos : 0 < stop b - 0.087032 := by cases b <;> norm_num [stop]
  obtain ⟨h1,h2,h3,h4⟩ := corners b
  have h := along_y (sub_nonneg.mpr ha) (by linarith only [hv])
    (along_x hx hle hpos le_rfl h1 h2) (along_x hx hle hpos (by norm_num) h3 h4)
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (by linarith only [hl])
    (by linarith only [hu,hU,hv]))]
  have hd : 0 ≤ 0.178 + u := by linarith only [hl]
  have hm : 0 ≤ 0.499899-(u+v) := by linarith only [hu,hU,hv]
  have hc := mul_le_mul_of_nonneg_right (curve ha hv) (mul_nonneg hd hm)
  have hh : 24*(0.499899-(u+v)) ≤ 5.91762018665 + Dm b*(u-0.087032) := by
    have hn : 0 ≤ Dm b := by cases b <;> norm_num [Dm]
    linarith only [hl,ha,mul_nonneg hn hx]
  have he := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)) hd)
  unfold diff P at h
  unfold Q
  linarith only [h,hc,he]

private theorem roots_sub (N : ℕ) (b : Bool) : roots N b ⊆ J12a.band N 0 := by
  cases b
  · exact filter_subset _ _
  · exact Subset.refl _

private theorem range_r (hr : r ∈ roots N b) :
    0.087032 ≤ V04.size N r ∧ V04.size N r < stop b := by
  obtain ⟨hl,hu⟩ := BM19.band_size (roots_sub N b hr)
  unfold ordinary at hl
  refine ⟨by linarith only [hl],?_⟩
  cases b
  · exact (mem_filter.mp hr).2
  · exact hu

private theorem range_s (hn : threshold ≤ N) (hq : q ∈ J12a.band N 6) :
    0.16675 ≤ V04.size N q ∧ V04.size N q < 0.18375 := by
  have h := Article169.Next75A18.limits hn (by decide : 6 < 16) hq
  norm_num [Range52.edge,Tables.edges,List.getD] at h ⊢
  exact h

private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 6) :
    BN15.actual N r q ≤ 0.310059879 / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  obtain ⟨hc,hd⟩ := range_s hn hq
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

private theorem rect_sub (N : ℕ) (b : Bool) : rect N b ⊆ pairs N 6 := by
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 6)]
  exact product_subset_product (roots_sub N b) (Subset.refl _)

theorem strip_sub (hn : threshold ≤ N) : strip N b ⊆ rect N b := by
  intro z hz
  obtain ⟨hp,hr,h1,h2⟩ := mem_filter.mp hz
  have hh := Article169.Side75A18.pair hn hp (by decide : 6 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD] at h1 ⊢; exact h1)
    (by norm_num [Range52.edge,Tables.edges,List.getD] at h2 ⊢; exact h2)
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hh).1
  refine mem_product.mpr ⟨?_,hb⟩
  cases b
  · exact mem_filter.mpr ⟨ha,hr.resolve_left (by decide)⟩
  · exact ha

private def dx (N r : ℕ) := max 0 (V04.size N r - 0.087032)
private def dy (N q : ℕ) := max 0 (V04.size N q - 0.16675)
private def term (N : ℕ) (b : Bool) (z : ℕ × ℕ) :=
  Q b (dx N z.1) (dy N z.2) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

private theorem point (hn : threshold ≤ N) (hz : z ∈ rect N b) :
    residue N z ≤ supFee b ∧ residue N z * BN15.actual N z.1 z.2 ≤
      Q b (dx N z.1) (dy N z.2) (V04.size N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := range_r hr
  obtain ⟨ha,hv⟩ := range_s hn hq
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hl]
  have hnq : V04.size N z.2 ≤ 0.2945 := by linarith only [hv]
  have h : residue N z ≤ (V04.size N z.1 + V04.size N z.2 - 161/750) /
      (0.178 + V04.size N z.1) := by
    refine max_le (div_nonneg (by linarith only [hl,ha]) hd.le) ?_
    rw [R70A01.fee,R70A04.price,← sub_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hnq),max_eq_right (sub_nonneg.mpr hnq),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    exact le_of_eq (by ring)
  constructor
  · refine h.trans ((div_le_iff₀ hd).mpr ?_)
    cases b <;> norm_num [stop,supFee] at hu ⊢ <;> linarith only [hu,hv]
  · have hm := roots_sub N b hr
    rw [dx,dy,max_eq_right (sub_nonneg.mpr hl),max_eq_right (sub_nonneg.mpr ha)]
    exact (mul_le_mul h (factor hn hm hq) (BN15.factor hn (by decide : 6 < 16) hm hq).1
      (div_nonneg (by linarith only [hl,ha]) hd.le)).trans (major hl hu.le ha hv.le)

theorem missed_nonneg (N : ℕ) (b : Bool) : 0 ≤ missed N b :=
  sum_nonneg fun z _ ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))

theorem actual_eq (N : ℕ) (b : Bool) :
    mass N b + missed N b = ∑ z ∈ strip N b, residue N z * Anchor57.actual N z := by
  rw [mass,missed,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Weighted discrepancy on the actual keys, available before aggregation. -/
def localError (N : ℕ) (b : Bool) :=
  ∑ z ∈ strip N b, residue N z * Article169.BM15.discrepancy N {z.1,z.2}

private theorem sieve (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    mass N b + missed N b ≤ BE11.base N * (∑ z ∈ rect N b, term N b z) + localError N b := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [actual_eq]
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N b, term N b z) + localError N b)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn) ?_) hb) le_rfl)
  · rw [localError,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z hz ↦ ?_
    have hm := strip_sub hn hz
    have hx := rect_sub N b hm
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
      (show 0 ≤ residue N z from le_max_left _ _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (point hn hm).2 (Article169.BN15.local_pos hn hr))
      (Article169.BN15.local_pos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp (rect_sub N b hz)).1
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr))
      (Article169.BN15.local_pos hn hq)
    exact (mul_nonneg (le_max_left _ _) (BN15.factor hn (by decide : 6 < 16) hr hq).1).trans
      (point hn hz).2

def bandError (N : ℕ) := ∑ t ∈ bag N 6, Article169.BM15.discrepancy N t

theorem band_error (hn : threshold ≤ N) (he : Even N) :
    bandError N ≤ 3 * totalErr N := by
  rw [show (3:ℝ) = 1+2 by norm_num]
  exact BM17.mixed_abs_sum (D := BE07.radius N) hn
    (fun _ ht ↦ ⟨[0,6],BM06.eligible hn (by decide : 6 < 16) ht⟩)
    (fun _ ht ↦ BM15.support hn (by decide : 6 < 16) ht) true (by norm_num)
    (fun _ _ ↦ BL04.beta hn he _)

private theorem local_le (hn : threshold ≤ N) (b : Bool) :
    localError N b ≤ supFee b * bandError N := by
  rw [bandError,bag,sum_image (pair_inj (by decide : 6 ≠ 0)),mul_sum]
  have h : 0 ≤ supFee b := by cases b <;> norm_num [supFee]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    ((strip_sub hn).trans (rect_sub N b)) (fun _ _ _ ↦ mul_nonneg h (abs_nonneg _)))
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (point hn (strip_sub hn hz)).1
    (abs_nonneg _)

private def W (N : ℕ) (b : Bool) := ∑ r ∈ roots N b, Z13.a r
private def X (N : ℕ) (b : Bool) := ∑ r ∈ roots N b, dx N r * Z13.a r
private def V (N : ℕ) := ∑ q ∈ J12a.band N 6, Z13.a q
private def Y (N : ℕ) := ∑ q ∈ J12a.band N 6, dy N q * Z13.a q
private def Z (N : ℕ) := ∑ q ∈ J12a.band N 6, bend (V04.size N q) * Z13.a q
private def widthR (b : Bool) : ℝ := if b then 0.187682164 else 0.03353148321
private def momentR (b : Bool) : ℝ := if b then 0.001633444077 else 0.000049486042

private theorem integrate (N : ℕ) (b : Bool) :
    (∑ z ∈ rect N b, term N b z) =
      0.18593137553 * (W N b * V N) + B b * (X N b * V N) +
      5.61162018665 * (W N b * Y N) + Dm b * (X N b * Y N) + 0.204 * (W N b * Z N) := by
  unfold rect W X V Y Z
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term Q
  ring

private theorem widthR_le (hn : threshold ≤ N) (b : Bool) : W N b ≤ widthR b := by
  cases b
  · exact Article169.Next75A11.width hn
  · have h : (BL09.width 0:ℝ) = 0.187682164 := by norm_num [BL09.width,List.getD]
    exact (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq h

private theorem sideWidth (hn : threshold ≤ N) : V N ≤ 0.097080454 := by
  have h : (BL09.width 6:ℝ) = 0.097080454 := by norm_num [BL09.width,List.getD]
  exact (BL09.band_numeric hn (by decide : 6 < 16)).trans_eq h

private theorem logLo :
    0.0335338032 ≤ Real.log (0.09/0.087032) ∧
    0.1876844830 ≤ Real.log (0.105/0.087032) ∧
    0.0970804532 ≤ Real.log (0.18375/0.16675) := by
  split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem anchorMean (hn : threshold ≤ N) (b : Bool) :
    X N b ≤ momentR b := by
  have h := Article169.Side75A04.mean hn (by norm_num : (0.01:ℝ) ≤ 0.087032)
    (by cases b <;> norm_num [stop] : 0.087032 ≤ stop b)
    (by cases b <;> norm_num [stop]) (S := roots N b)
    (fun _ hr ↦ ⟨(mem_filter.mp (roots_sub N b hr)).1,(range_r hr).2⟩)
  refine h.trans ?_
  cases b <;> norm_num [stop,momentR]
  · linarith only [logLo.1]
  · linarith only [logLo.2.1]

private theorem sideMean (hn : threshold ≤ N) : Y N ≤ 0.000811834431 := by
  have h := Article169.Side75A04.mean hn (by norm_num : (0.01:ℝ) ≤ 0.16675)
    (by norm_num : (0.16675:ℝ) ≤ 0.18375) (by norm_num) (S := J12a.band N 6)
    (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(range_s hn hq).2⟩)
  refine h.trans ?_
  linarith only [logLo.2.2]

private theorem bendMean (hn : threshold ≤ N) : Z N ≤ 0.000702183845 := by
  have l : 0.0719125815 ≤ Real.log (0.18375/0.171) ∧
      0.0473626121 ≤ Real.log (0.18375/0.17525) ∧
      0.0234009301 ≤ Real.log (0.18375/0.1795) := by
    split_ands <;> rw [Real.le_log_iff_exp_le (by norm_num)] <;>
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_ <;>
      norm_num [sum_range_succ,Nat.factorial]
  have h {a : ℝ} (ha : 0.01 ≤ a) (hb : a ≤ 0.18375) :=
    Article169.Side75A04.mean hn ha hb (by norm_num) (S := J12a.band N 6)
      (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(range_s hn hq).2⟩)
  simp only [Z,bend,add_mul,sum_add_distrib]
  unfold Side75A04.ramp at h
  linarith only [h (by norm_num : (0.01:ℝ) ≤ 0.171) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.17525) (by norm_num),
    h (by norm_num : (0.01:ℝ) ≤ 0.1795) (by norm_num),l.1,l.2.1,l.2.2]

def coeff (b : Bool) : ℝ := if b then 0.00509001250972 else 0.00078710709478
private theorem estimate (hn : threshold ≤ N) (b : Bool) :
    (∑ z ∈ rect N b, term N b z) ≤ coeff b := by
  rw [integrate]
  have hv : 0 ≤ V N := sum_nonneg fun _ hq ↦ Article169.BN15.local_pos hn hq
  have hy : 0 ≤ Y N := sum_nonneg fun _ hq ↦ mul_nonneg (le_max_left _ _)
    (Article169.BN15.local_pos hn hq)
  have hw : 0 ≤ widthR b := by cases b <;> norm_num [widthR]
  have hx : 0 ≤ momentR b := by cases b <;> norm_num [momentR]
  have a := mul_le_mul (widthR_le hn b) (sideWidth hn) hv hw
  have c := mul_le_mul (anchorMean hn b) (sideWidth hn) hv hx
  have d := mul_le_mul (widthR_le hn b) (sideMean hn) hy hw
  have e := mul_le_mul (anchorMean hn b) (sideMean hn) hy hx
  have hz : 0 ≤ Z N := sum_nonneg fun _ hq ↦ mul_nonneg
    (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (Article169.BN15.local_pos hn hq)
  have f := mul_le_mul (widthR_le hn b) (bendMean hn) hz hw
  cases b <;> norm_num [coeff,B,Dm,widthR,momentR] at a c d e f ⊢ <;>
    linarith only [a,c,d,e,f]

theorem exact_price (hn : threshold ≤ N) (he : Even N) (full : Bool) :
    mass N full + missed N full ≤ coeff full * BE11.base N + localError N full := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [mul_comm (coeff full)]
  exact (sieve hn he full).trans (add_le_add
    (mul_le_mul_of_nonneg_left (estimate hn full) hb) le_rfl)

theorem small_shared (hn : threshold ≤ N) (he : Even N) :
    mass N false + missed N false ≤
      0.00078710709478 * BE11.base N + (709/3216) * bandError N :=
  (exact_price hn he false).trans (add_le_add le_rfl (local_le hn false))

theorem full_shared (hn : threshold ≤ N) (he : Even N) :
    mass N true + missed N true ≤
      0.00509001250972 * BE11.base N + (889/3396) * bandError N :=
  (exact_price hn he true).trans (add_le_add le_rfl (local_le hn true))

theorem small_analytic (hn : threshold ≤ N) (he : Even N) :
    mass N false + missed N false ≤ 0.010155533586 * H N + (709/1072) * totalErr N := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [small_shared hn he,band_error hn he,hb,P13.hpos (above hn)]

theorem full_analytic (hn : threshold ≤ N) (he : Even N) :
    mass N true + missed N true ≤ 0.065673138175 * H N + (889/1132) * totalErr N := by
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [full_shared hn he,band_error hn he,hb,P13.hpos (above hn)]

#print axioms exact_price
#print axioms small_analytic
#print axioms full_analytic

/-- The two bounds cover nested sets. The high-anchor rows are kept
exactly only when taking the small-anchor alternative. -/
def highAnchor (N : ℕ) := ∑ z ∈ strip N true with ¬ V04.size N z.1 < 0.09,
  residue N z * BP03.orderedActual N z

theorem split_anchor (N : ℕ) : mass N true = mass N false + highAnchor N := by
  rw [mass,← sum_filter_add_sum_filter_not (strip N true) (fun z ↦ V04.size N z.1 < 0.09)]
  have h : (strip N true).filter (fun z ↦ V04.size N z.1 < 0.09) = strip N false := by
    ext z
    simp only [strip,mem_filter,Bool.false_eq_true,false_or,true_or,true_and]
    tauto
  rw [h]
  rfl

theorem split_tail (N : ℕ) :
    Next75A18.tailFrom N 0.16675 = mass N true + Next75A18.tailFrom N 0.18375 := by
  unfold Next75A18.tailFrom mass strip
  rw [← sum_filter_add_sum_filter_not _ (fun z ↦ V04.size N z.2 < 0.18375),
    filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext z
    simp only [mem_filter,not_lt,true_or,true_and]
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext z
    simp only [mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,by linarith only [h.2],h.2⟩⟩

/-- Keep both the local losses and the saving from the prime-quotient and
strict-order conditions. The two alternatives must not be added. -/
theorem tail_shared (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.16675 ≤
      min (0.00078710709478 * BE11.base N + localError N false - missed N false +
        highAnchor N)
        (0.00509001250972 * BE11.base N + localError N true - missed N true) +
      Next75A18.tailFrom N 0.18375 := by
  rw [split_tail]
  refine add_le_add (le_min ?_ ?_) le_rfl
  · rw [split_anchor]
    exact add_le_add (le_sub_iff_add_le.mpr (exact_price hn he false)) le_rfl
  · exact le_sub_iff_add_le.mpr (exact_price hn he true)

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.16675 + missed N true ≤
      0.065673138175 * H N + (889/1132) * totalErr N + Next75A18.tailFrom N 0.18375 := by
  linarith only [split_tail N,full_analytic hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    mass N false + missed N false < 0.010155533586 * H N ∧
    mass N true + missed N true < 0.065673138175 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  constructor
  · linarith only [small_shared hn he,band_error hn he,h,hb,P13.hpos (above hn)]
  · linarith only [full_shared hn he,band_error hn he,h,hb,P13.hpos (above hn)]

#print axioms actual_eq
#print axioms band_error
#print axioms tail_shared
#print axioms tail_upper
#print axioms eventual
end Article169.A76N11
