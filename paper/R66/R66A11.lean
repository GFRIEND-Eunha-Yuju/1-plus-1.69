import Finish64

/-! Normalize each first-band incidence by its own maximum positive weight.
The partner in band zero costs one whole incidence. Other partners cost
their original payment divided by the anchor's maximum. The two groups of
Q15 columns are bounded separately using the Route60.Q15 interpolation
and lower nodes of R64A03. The transposition follows Route57.M01. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.R66A11
open Finset Filter Sift Anchor57 BM19 Base59
open private Article169.BQ15.e Article169.BQ15.w Article169.BQ15.len Article169.BQ15.cell Article169.BQ15.label Article169.BQ15.amount Article169.BQ15.rows Article169.BQ15.row
  Article169.BQ15.column Article169.BQ15.value Article169.BQ15.location Article169.BQ15.parent Article169.BQ15.t Article169.BQ15.blend Article169.BQ15.interpolate
  Article169.BQ15.bounds Article169.BQ15.F Article169.BQ15.atSize Article169.BQ15.fee Article169.BQ15.special Article169.BQ15.partition
  Article169.BQ15.split3 Article169.BQ15.moments from Route60.Q15
open private Article169.BN15.local_pos from Route58.N15
open private Article169.R64A03.price_pair from R64A03
open private Article169.BM15.discrepancy from Route57.M15
attribute [local irreducible] Mertens52.eps
variable {N i j r q p : ℕ}

/-- Row sums at the four knots. The first three columns are exactly the
three pieces of band zero. The other nineteen columns retain their fees. -/
private def inner (j : ℕ) : ℚ :=
  ([0.11008664892, 0.11207896599, 0.11422503218, 0.11653781829] : List ℚ).getD j 0
private def outer (j : ℕ) : ℚ :=
  ([0.14471759009, 0.14800781982, 0.15160432483, 0.15550700752] : List ℚ).getD j 0

private theorem knots : ∀ j ∈ range 4,
    (∑ i ∈ range 3, Article169.BQ15.amount true j i) ≤ inner j ∧
    Article169.BQ15.row true j - (∑ i ∈ range 3, Article169.BQ15.amount true j i) ≤ outer j := by
  decide +kernel

private theorem tail (hj : j < 4) :
    (∑ i ∈ range 19, Article169.BQ15.amount true j (3+i)) ≤ outer j := by
  have h := Article169.BQ15.rows true (by simp) j (mem_range.mpr hj)
  rw [show 22 = 3+19 by decide,sum_range_add] at h
  linarith only [h,(knots j (mem_range.mpr hj)).2]

private def slope (b : Bool) (j : ℕ) : ℚ :=
  ((if b then [0.2424348871,0.2790607881,0.3213775394]
    else [0.0195307909,0.1922858664,0.3644490570]) : List ℚ).getD j 0
private def intercept (b : Bool) (j : ℕ) : ℚ :=
  ((if b then [0.1756480135,0.1722418047,0.1680524464]
    else [0.5443386093,0.5282781170,0.5112394166]) : List ℚ).getD j 0
private def offset (b : Bool) : ℚ := if b then 0.4725 else 0.178
private def line (b : Bool) (j : ℕ) (x : ℝ) :=
  (intercept b j : ℝ) + (slope b j : ℝ)*x

private theorem cert : ∀ b ∈ [true,false], ∀ j ∈ range 3,
    let l := Article169.BQ15.e j
    let u := Article169.BQ15.e (j+1)
    let m := slope b j
    let c := intercept b j
    let a := offset b
    0 ≤ c ∧ 0 ≤ m ∧ 0 < a+l ∧
    (if b then
      inner j / (a+l) ≤ c+m*l ∧ inner (j+1) / (a+u) ≤ c+m*u
    else
      outer j ≤ (a+l)*(c+m*l)-m*(u-l)^2/4 ∧
      outer (j+1) ≤ (a+u)*(c+m*u)-m*(u-l)^2/4) := by
  decide +kernel

/-- The gap between the quadratic and its chord costs at most m (u-l)^2/4. -/
private theorem ratio {l u a c m y z x t : ℝ}
    (hm : 0 ≤ m) (hd : 0 < a+x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : t*l + (1-t)*u = x)
    (hy : y ≤ (a+l)*(c+m*l)-m*(u-l)^2/4)
    (hz : z ≤ (a+u)*(c+m*u)-m*(u-l)^2/4) :
    (t*y+(1-t)*z)/(a+x) ≤ c+m*x := by
  rw [div_le_iff₀ hd,← he]
  linarith only [mul_le_mul_of_nonneg_left hy ht,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht'),
    mul_nonneg hm (sq_nonneg ((t-1/2)*(u-l)))]

private theorem ratio_bound (hj : j < 3) {x : ℝ}
    (hl : (Article169.BQ15.e j:ℝ) ≤ x) (hu : x ≤ (Article169.BQ15.e (j+1):ℝ)) :
    (Article169.BQ15.t j x * (outer j:ℝ)+(1-Article169.BQ15.t j x)*(outer (j+1):ℝ))/(0.178+x) ≤
      line false j x := by
  have hc := cert false (by simp) j (mem_range.mpr hj)
  simp only [offset,Bool.false_eq_true,ite_false] at hc
  obtain ⟨_,hm,ha,hy,hz⟩ := hc
  obtain ⟨ht,ht',he⟩ := Article169.BQ15.blend hj hl hu
  have ha' := (Rat.cast_lt (K := ℝ)).mpr ha
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  have hz' := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at ha' hy' hz'
  exact ratio (by exact_mod_cast hm) (by linarith only [ha',hl]) ht ht' he hy' hz'

/-- The unit fee is constant, so the inner columns can be divided at
their vertices. They incur no loss from the quadratic chord bound. -/
private theorem inner_bound (hj : j < 3) {x : ℝ}
    (hl : (Article169.BQ15.e j:ℝ) ≤ x) (hu : x ≤ (Article169.BQ15.e (j+1):ℝ)) :
    Article169.BQ15.t j x * ((inner j:ℝ)/(0.4725+Article169.BQ15.e j)) +
      (1-Article169.BQ15.t j x)*((inner (j+1):ℝ)/(0.4725+Article169.BQ15.e (j+1))) ≤ line true j x := by
  have hc := cert true (by simp) j (mem_range.mpr hj)
  simp only [offset,ite_true] at hc
  obtain ⟨_,_,_,hy,hz⟩ := hc
  obtain ⟨ht,ht',he⟩ := Article169.BQ15.blend hj hl hu
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  have hz' := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hy' hz'
  refine (add_le_add (mul_le_mul_of_nonneg_left hy' ht)
    (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr ht'))).trans_eq ?_
  unfold line
  linarith only [congrArg (fun y : ℝ => (slope true j:ℝ)*y) he]

private def divisor (j i : ℕ) (x : ℝ) : ℝ :=
  if i < 3 then 0.4725+(Article169.BQ15.e j:ℝ) else 0.178+x

private theorem edge_pos (hj : j < 4) : 0 < 0.4725+(Article169.BQ15.e j:ℝ) := by
  linarith only [(Article169.BQ15.bounds (show j < 22 by omega)).1]

private theorem divisor_pos (hj : j < 4) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < divisor j i x := by
  unfold divisor
  split
  · exact edge_pos hj
  · positivity

private theorem rows (hj : j < 4) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ range 22, (Article169.BQ15.amount true j i:ℝ) / divisor j i x) ≤
      (inner j:ℝ)/(0.4725+Article169.BQ15.e j) + (outer j:ℝ)/(0.178+x) := by
  rw [show 22 = 3+19 by decide,sum_range_add]
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (knots j (mem_range.mpr hj)).1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr (tail hj)
  rw [Rat.cast_sum] at h₁ h₂
  refine add_le_add (le_trans ?_ (div_le_div_of_nonneg_right h₁ (edge_pos hj).le))
    (le_trans ?_ (div_le_div_of_nonneg_right h₂ (by positivity)))
  · rw [sum_div]
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [divisor,ite_eq_left hi']
  · rw [sum_div]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [divisor,ite_eq_right (by omega)]

/-- A pair of distinct first-band anchors costs one unit, in each orientation. -/
def fee (N i r q : ℕ) : ℝ :=
  if i = 0 then 1 else Base57.pay N q / (0.178+V04.size N r)

private theorem fee_bounds (i q : ℕ) (hr : r ∈ J12a.band N 0) :
    0 ≤ fee N i r q ∧ fee N i r q ≤ 2 := by
  have hl := (band_size hr).1
  unfold ordinary at hl
  have hd : 0 < 0.178+V04.size N r := by linarith only [hl]
  have hs : 0 ≤ V04.size N q :=
    div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  unfold fee
  split
  · norm_num
  refine ⟨div_nonneg (BG01.pay_nonneg _ _) hd.le,(div_le_iff₀ hd).mpr ?_⟩
  unfold Base57.pay Base57.y
  exact max_le (by linarith only [hd]) (by linarith only [hl,hs])

private def cost (N i r q : ℕ) := fee N i r q * BN15.actual N r q * Z13.a q
private def part (j i : ℕ) (x : ℝ) := (Article169.BQ15.amount true j i:ℝ) / divisor j i x

private theorem column (hn : threshold ≤ N) (hj : j < 3) (hi : i < 22)
    (hr : r ∈ J12a.band N 0) (hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r)
    (hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ)) :
    (∑ q ∈ Article169.BQ15.cell N i, cost N (Article169.BQ15.label i) r q) ≤
      Article169.BQ15.t j (V04.size N r) * part j i (V04.size N r) +
      (1-Article169.BQ15.t j (V04.size N r)) * part (j+1) i (V04.size N r) := by
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hr0 : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size hr).1
  have h0 := div_le_div_of_nonneg_right (Article169.BQ15.column true hn (show j < 4 by omega) hi)
    (divisor_pos (show j < 4 by omega) i hr0).le
  have h1 := div_le_div_of_nonneg_right (Article169.BQ15.column true hn (show j+1 < 4 by omega) hi)
    (divisor_pos (show j+1 < 4 by omega) i hr0).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 ht)
    (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv)))
  rw [sum_div,sum_div,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := Article169.BQ15.parent hn hi hq
  have hx := (Article169.BQ15.location hn hq).2.trans (Article169.BQ15.bounds hi).2.2.1
  have hq0 := Article169.BN15.local_pos hn hq'
  have eq : Article169.BQ15.label i = 0 ↔ i < 3 := by unfold Article169.BQ15.label; split <;> omega
  by_cases h : i < 3
  · have huq := (Article169.BQ15.location hn hq).2.trans ((Article169.BQ15.bounds hi).2.2.2 h)
    have hp : 0 < 0.2945 - V04.size N q := by linarith only [huq]
    have hs := Article169.BQ15.interpolate false hj hi hl hu hx
    simp only [Article169.BQ15.value,Article169.BQ15.fee,Article169.BQ15.special,Bool.false_and,Bool.false_eq_true,ite_false] at hs
    rw [mul_left_comm (Article169.BQ15.t _ _) (0.2945 - _),mul_left_comm (1-Article169.BQ15.t _ _) (0.2945 - _),
      ← mul_add] at hs
    have hb := mul_le_mul_of_nonneg_right
      ((Article169.BQ15.atSize hn hr hq').trans (le_of_mul_le_mul_left hs hp)) hq0
    have hvtx (k : ℕ) (hk : k < 4) :
        Article169.BQ15.value true k i (V04.size N q) * Z13.a q / divisor k i (V04.size N r) =
          (Article169.BQ15.F (Article169.BQ15.e k) (V04.size N q) + 1/10^10) * Z13.a q := by
      simp only [Article169.BQ15.value,Article169.BQ15.fee,Article169.BQ15.special,h,decide_true,Bool.true_and,ite_true,divisor]
      rw [mul_assoc,mul_div_cancel_left₀ _ (edge_pos hk).ne']
    rw [cost,fee,ite_eq_left (eq.mpr h),one_mul,hvtx j (by omega),hvtx (j+1) (by omega)]
    exact hb.trans_eq (by ring)
  · have hne := mt eq.mp h
    have hp := BG01.pay_nonneg N q
    have hf := mul_le_mul_of_nonneg_left (Article169.BQ15.atSize hn hr hq') hp
    have he : Base57.pay N q = Article169.BQ15.fee true i (V04.size N r) (V04.size N q) := by
      simp [Article169.BQ15.fee,Article169.BQ15.special,h,BG01.pay_eq hn (mem_filter.mp hq').1,Base57.y]
    conv_rhs at hf => rw [he]
    have hs := mul_le_mul_of_nonneg_right (hf.trans (Article169.BQ15.interpolate true hj hi hl hu hx)) hq0
    rw [cost,fee,ite_eq_right hne,divisor,divisor,ite_eq_right h,ite_eq_right h]
    simp only [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hs
      (by positivity : 0 ≤ 0.178 + V04.size N r)).trans_eq (by ring)

private theorem perAnchor (hn : threshold ≤ N) (hj : j < 3) (hr : r ∈ Article169.BQ15.cell N j) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, cost N i r q) ≤
      line true j (V04.size N r) + line false j (V04.size N r) := by
  have h0 : r ∈ J12a.band N 0 := by
    have h := Article169.BQ15.parent hn (show j < 22 by omega) hr
    rwa [Article169.BQ15.label,ite_eq_left (by omega),Nat.div_eq_of_lt hj] at h
  obtain ⟨hl,hu⟩ := Article169.BQ15.location hn hr
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hx : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size h0).1
  rw [Article169.BQ15.partition hn (fun i q => cost N i r q)]
  refine le_trans (sum_le_sum fun i hi => column hn hj (mem_range.mp hi) h0 hl hu) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h := add_le_add (mul_le_mul_of_nonneg_left (rows (show j < 4 by omega) hx) ht)
    (mul_le_mul_of_nonneg_left (rows (show j+1 < 4 by omega) hx) (sub_nonneg.mpr hv))
  refine h.trans (le_trans (le_of_eq ?_) (add_le_add (inner_bound hj hl hu)
    (ratio_bound hj hl hu)))
  ring

private def model (N i : ℕ) (x : ℕ × ℕ) := Z13.a x.1 * cost N i x.1 x.2

private def total : ℚ := ∑ j ∈ range 3,
  ((intercept true j + intercept false j) * Article169.BQ15.w j +
    (slope true j + slope false j) * (Article169.BQ15.len j + 1/10^12))

private theorem total_le : total ≤ 0.14002348076 := by decide +kernel

private theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ x ∈ pairs N i, model N i x) ≤ 0.14002348076 := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 16, ∑ q ∈ J12a.band N i, cost N i r q
  have hh : (∑ i ∈ range 16, ∑ x ∈ pairs N i, model N i x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ pairs N i, model N i x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N i, model N i x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (fee_bounds i x.2 hr).1
          (BN15.factor hn (mem_range.mp hi) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hs : (∑ r ∈ J12a.band N 0, G r) = ∑ j ∈ range 3, ∑ r ∈ Article169.BQ15.cell N j, G r := by
    rw [Article169.BQ15.split3 hn (by decide : 0 < 3)]
    simp [sum_range_succ]
  rw [hs] at hh
  have hb := (Rat.cast_le (K := ℝ)).mpr total_le
  rw [Rat.cast_ofScientific,total,Rat.cast_sum] at hb
  refine hh.trans (le_trans (sum_le_sum fun j hj => ?_) hb)
  have hj' := mem_range.mp hj
  have hj'' : j < 22 := by omega
  obtain ⟨hw,_,hu⟩ := Article169.BQ15.moments hn hj''
  obtain ⟨hb₀,hg₀,_⟩ := cert true (by simp) j hj
  obtain ⟨hb₁,hg₁,_⟩ := cert false (by simp) j hj
  have hc : 0 ≤ (intercept true j:ℝ) + intercept false j := by exact_mod_cast add_nonneg hb₀ hb₁
  have hm : 0 ≤ (slope true j:ℝ) + slope false j := by exact_mod_cast add_nonneg hg₀ hg₁
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw hc)
    (mul_le_mul_of_nonneg_left hu hm))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (perAnchor hn hj' hr)
    (Article169.BN15.local_pos hn (Article169.BQ15.parent hn hj'' hr))).trans_eq (by unfold line; ring)

/-- Total on the actual ordered pairs, before replacing counts by their sieve bounds. -/
def debit (N i : ℕ) := ∑ x ∈ pairs N i, fee N i x.1 x.2 * actual N x

private theorem compare (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    debit N i ≤ BE11.base N * (∑ x ∈ pairs N i, model N i x) + 12 * Charge55.totalErr N := by
  rw [show 12 * Charge55.totalErr N = 2 * (6 * Charge55.totalErr N) by ring]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (BM15.error hn he hi) (by norm_num : (0:ℝ) ≤ 2)))
  rw [debit,mul_sum,mul_sum,← sum_add_distrib]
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
  have hc := Article169.R64A03.price_pair he pr pq hne hlev
  have ha : actual N x ≤
      Ideal53.price true N (modulus T) ordinary (BE07.radius N T) (T09.X N) +
      Article169.BM15.discrepancy N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨hf,ht⟩ := fee_bounds i x.2 hr
  refine (mul_le_mul_of_nonneg_left ha hf).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hc hf).trans_eq (by unfold model cost Z13.a; ring)

theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, debit N i) ≤
      BE11.base N * 0.14002348076 + 192 * Charge55.totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi => compare hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (integrated hn) hb) ?_
  norm_num
  exact le_of_eq (by ring)

open private Article169.BQ15.low Article169.BQ15.slice from Route60.Q15
open private Article169.R64A03.n0 Article169.R64A03.n1 Article169.R64A03.n2
  Article169.R64A03.n3 from R64A03
open private Article169.BN05.edge Article169.BN05.width from Route58.N05
open private Article169.BE11.band_error from Route56.E11

/-- Integrate the unweighted lower kernel using the refined R64A03 nodes. -/
private theorem lowerSum (hn : threshold ≤ N) :
    0.18683857724363935 ≤ ∑ r ∈ J12a.band N 0, Article169.BQ15.low N r := by
  have h₀ := Article169.BQ15.slice hn (by decide : 0 < 3)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e 0:ℝ) = 100/1149)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e (0+1):ℝ) = 0.093)
    Article169.R64A03.n0 Article169.R64A03.n1 (by norm_num) (by norm_num)
  have h₁ := Article169.BQ15.slice hn (by decide : 1 < 3)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e 1:ℝ) = 0.093)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e (1+1):ℝ) = 0.099)
    Article169.R64A03.n1 Article169.R64A03.n2 (by norm_num) (by norm_num)
  have h₂ := Article169.BQ15.slice hn (by decide : 2 < 3)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e 2:ℝ) = 0.099)
    (by norm_num [Article169.BQ15.e,Article169.BN05.edge,List.getD] : (Article169.BQ15.e (2+1):ℝ) = 0.105)
    Article169.R64A03.n2 Article169.R64A03.n3 (by norm_num) (by norm_num)
  rw [Article169.BQ15.split3 hn (by decide : 0 < 3)]
  refine le_trans ?_ (add_le_add (add_le_add h₀ h₁) h₂)
  norm_num [Article169.BQ15.w,Article169.BN05.width,List.getD]

theorem anchors (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.18683857724363935 - 3 * Charge55.totalErr N ≤ J12a.bandCount N 0 := by
  let err (r : ℕ) := |Kernel53.test false N r ordinary (BL18.radius N r) (Kernel53.realAP N) -
    Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := err) hs
    (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he _ (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (lowerSum hn) hp) herr).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have h : BE11.base N * Article169.BQ15.low N r = Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,BE11.base,Article169.BQ15.low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _


/- Count the same incidences by survivor. The condition r ≠ q is essential
for a singleton; it leaves the full off-diagonal payment for a multiple hit. -/
private def spent (N p r : ℕ) := ∑ i ∈ range 16, ∑ q ∈ J12a.band N i,
  if r ≠ q ∧ q ∣ N-p then fee N i r q else 0

def net (N p : ℕ) := ∑ r ∈ start N p, (1 - spent N p r)

private theorem exchange (N i : ℕ) :
    debit N i = ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then fee N i r q else 0 := by
  have row (x : ℕ × ℕ) (hx : x ∈ pairs N i) :
      fee N i x.1 x.2 * actual N x = ∑ p ∈ V20.survivors N,
        if x.1 ∣ N-p ∧ x.2 ∣ N-p then fee N i x.1 x.2 else 0 := by
    rw [BM01.actual_eq hx, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [debit, sum_congr rfl row, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [pairs, sum_filter, sum_product, start, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∣ N-p <;> simp [hr, ite_and]

theorem identity (N : ℕ) :
    (∑ p ∈ V20.survivors N, net N p) = J12a.bandCount N 0 - ∑ i ∈ range 16, debit N i := by
  have h₀ : (∑ p ∈ V20.survivors N, ∑ _r ∈ start N p, (1:ℝ)) = J12a.bandCount N 0 := by
    have h := BM01.start_sum N
    simp only [sum_const,nsmul_eq_mul,← sum_mul] at h ⊢
    linarith only [h]
  simp only [net,sum_sub_distrib,h₀]
  congr 1
  simp only [spent,exchange]
  rw [sum_comm (s := range 16)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s := range 16)]

private theorem term_nonneg (hr : r ∈ start N p) (i q : ℕ) :
    0 ≤ (if r ≠ q ∧ q ∣ N-p then fee N i r q else 0) := by
  split
  · exact (fee_bounds i q (mem_filter.mp hr).1).1
  · exact le_rfl

private theorem spent_nonneg (hr : r ∈ start N p) : 0 ≤ spent N p r :=
  sum_nonneg fun i _ => sum_nonneg fun q _ => term_nonneg hr i q

/-- A second anchor makes the entire row nonpositive, with no squarefree condition. -/
theorem multiple (hk : 2 ≤ (start N p).card) : net N p ≤ 0 := by
  refine sum_nonpos fun r hr => sub_nonpos.mpr ?_
  obtain ⟨q,hq,hne⟩ : ∃ q ∈ start N p, r ≠ q := by
    by_contra! h
    have hs : start N p ⊆ {r} := fun q hq => mem_singleton.mpr (h q hq).symm
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  obtain ⟨hb,hd⟩ := mem_filter.mp hq
  have row (i : ℕ) : 0 ≤ ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then fee N i r q else 0 :=
    sum_nonneg fun q _ => term_nonneg hr i q
  unfold spent
  refine le_trans ?_ (single_le_sum (fun i _ => row i) (by decide : 0 ∈ range 16))
  refine le_trans ?_ (single_le_sum (fun q _ => term_nonneg hr 0 q) hb)
  rw [ite_eq_left ⟨hne,hd⟩,fee,ite_eq_left rfl]

theorem net_le_one (N p : ℕ) : net N p ≤ 1 := by
  by_cases hk : 2 ≤ (start N p).card
  · exact (multiple hk).trans zero_le_one
  have h : ((start N p).card : ℝ) ≤ 1 := by exact_mod_cast (show (start N p).card ≤ 1 by omega)
  refine le_trans (sum_le_sum (s := start N p) (fun r hr =>
    sub_le_self (1:ℝ) (spent_nonneg hr))) ?_
  simpa using h

/-- For a singleton the exact remaining weight has the same sign as boosted. -/
theorem singleton (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hs : start N p = {r}) :
    net N p = boosted N p / (0.178 + V04.size N r) := by
  have hr : r ∈ start N p := by simp [hs]
  have hd : 0 < 0.178 + V04.size N r := by
    have h := (start_size hr).1
    unfold ordinary at h
    linarith only [h]
  have hlt : p < N := by
    have h := (mem_filter.mp hp).2.1
    omega
  have he : spent N p r = side N p r / (0.178 + V04.size N r) := by
    rw [BM01.side_eq hn hp,spent,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun q hq => ?_
    by_cases h : r ≠ q ∧ q ∣ N-p
    · have hi : i ≠ 0 := by
        rintro rfl
        have hq' : q ∈ start N p := mem_filter.mpr ⟨hq,h.2⟩
        rw [hs,mem_singleton] at hq'
        exact h.1 hq'.symm
      rw [ite_eq_left h,ite_eq_left h,fee,ite_eq_right hi]
    · rw [ite_eq_right h,ite_eq_right h,zero_div]
  rw [net,boosted_eq hlt,hs,sum_singleton,sum_singleton,he,sub_div,div_self hd.ne']

private theorem nonpositive (hn : threshold ≤ N) (hp : p ∈ Base57.clean N)
    (h : p ∉ BQ19.positive N) : net N p ≤ 0 := by
  by_cases hk : 2 ≤ (start N p).card
  · exact multiple hk
  by_cases h0 : (start N p).card = 0
  · rw [net,card_eq_zero.mp h0,sum_empty]
  have h1 : (start N p).card = 1 := by omega
  have hf : boosted N p ≤ 0 := le_of_not_gt fun ht =>
    h (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,h1⟩,ht⟩)
  obtain ⟨r,hr⟩ := card_eq_one.mp h1
  have hl := (start_size (show r ∈ start N p by simp [hr])).1
  unfold ordinary at hl
  rw [singleton hn (mem_inter.mp hp).1 hr]
  exact div_nonpos_of_nonpos_of_nonneg hf (by linarith only [hl])

/-- Retain the full deficit on clean survivors, including negative rows. -/
def slack (N p : ℕ) : ℝ := (if p ∈ BQ19.positive N then 1 else 0) - net N p

theorem slack_nonneg (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) : 0 ≤ slack N p := by
  rw [slack,sub_nonneg]
  split
  · exact net_le_one N p
  · next h => exact nonpositive hn hp h

theorem accounting (N : ℕ) :
    (∑ p ∈ Base57.clean N, net N p) + (∑ p ∈ Base57.clean N, slack N p) =
      ((BQ19.positive N).card:ℝ) := by
  have hs : BQ19.positive N ⊆ Base57.clean N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have hf : (Base57.clean N).filter (fun p => p ∈ BQ19.positive N) = BQ19.positive N := by
    ext p
    exact mem_filter.trans ⟨fun hp => hp.2,fun hp => ⟨hs hp,hp⟩⟩
  rw [← sum_add_distrib]
  simp only [slack,add_sub_cancel,← sum_filter,hf,sum_const,nsmul_eq_mul,mul_one]

/-- Keep the common density until after taking the difference. -/
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04681509648363935 * BE11.base N - 195 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => net_le_one N p
  rw [sum_sdiff_eq_sub hsub,identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

theorem retained (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.604024235911908 * H N + (∑ p ∈ Base57.clean N, slack N p) <
      ((BQ19.positive N).card:ℝ) := by
  linarith only [clean_lower hn he,accounting N,AnchorPrice57.scale hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem candidates (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.604024235911908 * H N < ((BQ19.positive N).card:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ hp => slack_nonneg hn hp))
    (retained hn he hb)

/-- The local cap depends only on the unique first-band prime on a positive candidate. -/
def cap (N p : ℕ) : ℝ := 0.178 + ∑ r ∈ start N p, V04.size N r

theorem normalized (hn : threshold ≤ N) (hp : p ∈ BQ19.positive N) :
    net N p = boosted N p / cap N p ∧
    slack N p = (∑ q ∈ rest N p, Base57.pay N q) / cap N p := by
  obtain ⟨hc,hk⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hv := (mem_inter.mp hc).1
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  have hl := (start_size hm).1
  unfold ordinary at hl
  have hpos : 0 < 0.178 + V04.size N r := by linarith only [hl]
  have hlt : p < N := by
    have h := (mem_filter.mp hv).2.1
    omega
  rw [slack,ite_eq_left hp,singleton hn hv hr,cap,hr,sum_singleton]
  refine ⟨rfl,?_⟩
  rw [boosted_eq hlt,rest,sum_sdiff_eq_sub (start_subset hlt),hr,sum_singleton,
    sum_singleton,BM19.side_eq hlt hm,sub_div,div_self hpos.ne',Base57.cost]
  ring

/-- A weighted lower bound on the positive set itself, before dropping any
of its normalized side payments. -/
theorem positive_weight (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.604024235911908 * H N <
      ∑ p ∈ BQ19.positive N, boosted N p / cap N p := by
  have hs : BQ19.positive N ⊆ Base57.clean N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have h : (∑ p ∈ Base57.clean N \ BQ19.positive N, net N p) ≤ 0 :=
    sum_nonpos fun _ hp => nonpositive hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  rw [sum_sdiff_eq_sub hs] at h
  rw [← sum_congr (s₁ := BQ19.positive N) rfl (fun p hp => (normalized hn hp).1)]
  linarith only [h,accounting N,retained hn he hb]

theorem side_credit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.604024235911908 * H N +
      (∑ p ∈ BQ19.positive N, (∑ q ∈ rest N p, Base57.pay N q) / cap N p) <
      ((BQ19.positive N).card:ℝ) := by
  have hs : BQ19.positive N ⊆ Base57.clean N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (retained hn he hb)
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => (normalized hn hp).2.symm)) ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun _ hp _ => slack_nonneg hn hp

/-- The actual normalized weight left on one rank. -/
def rankWeight (N j : ℕ) := ∑ p ∈ active N j, boosted N p / cap N p

private theorem active_slack (hn : threshold ≤ N) (j : ℕ) :
    (∑ p ∈ active N j, slack N p) = ((active N j).card:ℝ) - rankWeight N j := by
  have h : ∀ p ∈ active N j, slack N p = 1 - boosted N p / cap N p := by
    intro p hp
    have ha := R64A06.active_positive hp
    rw [slack,ite_eq_left ha,(normalized hn ha).1]
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,rankWeight]

theorem rankWeight_le_card (hn : threshold ≤ N) (j : ℕ) :
    rankWeight N j ≤ ((active N j).card:ℝ) := by
  apply sub_nonneg.mp
  rw [← active_slack hn]
  exact sum_nonneg fun p hp => slack_nonneg hn
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1

/-- This lower estimate keeps the actual normalized weights of ranks three
and four. It need not be positive after those two terms are subtracted. -/
theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.604024235911908 * H N - rankWeight N 3 - rankWeight N 4 < (D b170 N:ℝ) := by
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  have h : (∑ p ∈ active N 3 ∪ active N 4, slack N p) ≤
      ∑ p ∈ Base57.clean N, slack N p :=
    sum_le_sum_of_subset_of_nonneg (union_subset (hs 3) (hs 4)) fun _ hp _ => slack_nonneg hn hp
  rw [sum_union hd,active_slack hn,active_slack hn] at h
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [h,retained hn he hb,BQ19.support_card hn]

theorem count_of_weight (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : rankWeight N 3 + rankWeight N 4 ≤ 0.604020796653908 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,residual hn he hb]

/-- This corollary still requires a rank bound. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : ((active N 3).card:ℝ) + ((active N 4).card:ℝ) ≤ 0.604020796653908 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact count_of_weight hn he hb ((add_le_add (rankWeight_le_card hn 3)
    (rankWeight_le_card hn 4)).trans h)

/-- No analytic premise for sufficiently large even inputs. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.604024235911908 * H N < ((BQ19.positive N).card:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact candidates hn he hb

theorem eventual_weight : ∀ᶠ N : ℕ in atTop, Even N →
    0.604024235911908 * H N <
      ∑ p ∈ BQ19.positive N, boosted N p / cap N p := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact positive_weight hn he hb

theorem eventual_residual : ∀ᶠ N : ℕ in atTop, Even N →
    0.604024235911908 * H N - rankWeight N 3 - rankWeight N 4 < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact residual hn he hb

#print axioms pair_bound
#print axioms clean_lower
#print axioms retained
#print axioms side_credit
#print axioms count_of_weight
#print axioms count
#print axioms eventual_residual
#print axioms eventual_weight
#print axioms main
end Article169.R66A11
