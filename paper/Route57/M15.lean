import Route57.Anchor57
import Route56.E11
import Route57.G03
import Route57.M06
import Route57.M07
import Route57.M08
import Route57.M01

/-! Price an oriented marked pair at its actual product level. Only the
anchor is replaced by its upper endpoint. For the partner, integrate a
secant of the sieve factor against the decreasing logarithmic payment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.BM15
open Finset Real Sift Tables GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
attribute [local irreducible] Mertens52.eps

variable {N i : ℕ} {a b s y : ℝ}

-- Use the midpoint tangent argument of BE15 at the shifted endpoints.
private def J (x : ℝ) := ∫ t in (2:ℝ)..x, log (t - 1) / t

private theorem integrable (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => log (t - 1) / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_
  · intro t ht
    show t - 1 ≠ 0
    linarith only [ha,ht.1]
  · intro t ht
    show t ≠ 0
    linarith only [ha,ht.1]

/-- A tangent bound for the logarithm gives an affine majorant after division by t. -/
private theorem line {m t : ℝ} (hm : 1 < m) (ht : 1 < t)
    (hl : log (m - 1) ≤ y) (hy : y*(m-1) ≤ m) :
    log (t - 1) / t ≤ y/m + (((m-1)⁻¹ - y/m)/m) * (t-m) := by
  have hm' : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  have h2 : 0 < t - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne', show (t-1)/(m-1)-1 = (m-1)⁻¹*(t-m) by field_simp; ring] at h
  have hk : 0 ≤ ((m-1)⁻¹ - y/m)/m := by
    apply div_nonneg _ hm'.le
    rw [sub_nonneg, ← one_div]
    exact (div_le_div_iff₀ hm' h1).mpr (by rwa [one_mul])
  rw [div_le_iff₀ (by linarith : 0 < t)]
  calc
    _ ≤ y + (m-1)⁻¹*(t-m) := by linarith only [hl,h]
    _ ≤ _ + (((m-1)⁻¹ - y/m)/m)*(t-m)^2 :=
      le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))
    _ = _ := by field_simp; ring

private theorem panel (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : log ((a+b)/2 - 1) ≤ y) (hy : y*((a+b)/2-1) ≤ (a+b)/2) :
    J b ≤ J a + (b-a)*(y/((a+b)/2)) := by
  let m := (a+b)/2
  let k := ((m-1)⁻¹ - y/m)/m
  have hi : IntervalIntegrable (fun t : ℝ => k*(t-m)) volume a b :=
    (intervalIntegrable_id.sub intervalIntegrable_const).const_mul k
  have h := integral_mono_on hab (integrable ha hab)
    ((intervalIntegrable_const (c := y/m)).add hi)
    (fun t ht => line (by unfold m; linarith : 1 < m) (by linarith [ht.1]) hl hy)
  unfold J
  rw [← integral_add_adjacent_intervals (integrable le_rfl ha) (integrable ha hab)]
  refine add_le_add le_rfl (h.trans_eq ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  unfold m
  ring

-- Right endpoint, upper logarithm at the midpoint, cumulative integral bound.
private def row (j : ℕ) : ℕ × ℕ × ℕ :=
  ([(2000000000,0,0),
    (2040000000,198029,392137),
    (2080000000,582692,1523578),
    (2120000000,953104,3339015),
    (2160000000,1310285,5788146),
    (2164334510,1502868,6089427),
    (2204334510,1691813,9187512),
    (2244334510,2023977,12827211),
    (2284334510,2345462,16970525),
    (2324334510,2656932,21582585),
    (2330939510,2834009,22386776),
    (2370939510,3008005,27504739),
    (2410939510,3299797,33025242),
    (2450939510,3583315,38921424),
    (2490939510,3859016,45168467),
    (2530939510,4127319,51743407),
    (2537389510,4279862,52832725)] : List (ℕ × ℕ × ℕ)).getD j (0,0,0)

private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^7 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^9 : ℚ)

private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 16,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧
    height (j+1)*((point j + point (j+1))/2-1) ≤ (point j + point (j+1))/2 ∧
    (point j + point (j+1))/2 - 1 ≤ poly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 16) : J (point j) ≤ (area j : ℝ) := by
  induction j with
  | zero =>
    rw [show point 0 = 2 by decide +kernel, show area 0 = 0 by decide +kernel]
    simp [J]
  | succ j ih =>
    obtain ⟨ha,hb,hy,hz,hl,hp⟩ := panels_valid j (mem_range.mpr hj)
    have ha' : (2:ℝ) ≤ point j := by exact_mod_cast ha
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    have hy' : (0:ℝ) ≤ height (j+1) := by exact_mod_cast hy
    have hz' := (Rat.cast_le (K := ℝ)).mpr hz
    have hl' := (Rat.cast_le (K := ℝ)).mpr hl
    have hp' := (Rat.cast_le (K := ℝ)).mpr hp
    unfold poly at hl'
    push_cast at hl' hp' hz'
    have ht := (log_le_iff_le_exp (by linarith only [ha',hb'] :
      (0:ℝ) < ((point j : ℝ) + point (j+1))/2-1)).mpr
        (hl'.trans (sum_le_exp_of_nonneg hy' 10))
    exact (panel ha' hb' ht hz').trans
      ((add_le_add (ih (by omega)) le_rfl).trans hp')

private def edgeQ (i : ℕ) : ℚ := edges.getD i 0
private def anchor (i : ℕ) := (0.394899 - edgeQ i) * 1149 / 100
private def idx (i : ℕ) := ([16, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0

/-- Certified endpoint values including the finite sieve error. -/
def cap (i : ℕ) : ℚ :=
  (([1060334, 1093490, 1132714, 1190712, 1229671, 1275186, 1359025, 1468443, 1553513,
     1576719, 1603215, 1770265, 1877457, 2017977, 2228260, 2346292, 3088278] : List ℕ).getD i 0 : ℚ) / 10^6

private def panelBound (i : ℕ) := 3.562588 / anchor i * (1 + area (idx i))

private theorem data_valid : ∀ i ∈ range 17,
    1 ≤ anchor i ∧ anchor i ≤ 5 ∧ idx i ≤ 16 ∧ 0 ≤ area (idx i) ∧
    (3 < anchor i → point (idx i) = anchor i - 1) ∧
    panelBound i + 1/10^6 ≤ cap i ∧ 0 ≤ cap i := by
  decide +kernel

private theorem upper (hi : i < 17) :
    buchstabF cBuchstab (anchor i) ≤ (panelBound i : ℝ) := by
  obtain ⟨ha,hb,hj,hn,he,_⟩ := data_valid i (mem_range.mpr hi)
  have ha' : (1:ℝ) ≤ anchor i := by exact_mod_cast ha
  have hp : (0:ℝ) < anchor i := by linarith only [ha']
  have hy : (0:ℝ) ≤ area (idx i) := by exact_mod_cast hn
  unfold panelBound
  push_cast
  by_cases h : anchor i ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right BD07.constant_upper hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := integral_cap (idx i) hj
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BD07.constant_upper hp.le)
          (by positivity))

def slope (i : ℕ) := (cap (i+1) - cap i) / (edgeQ (i+1) - edgeQ i)
def offset (i : ℕ) := cap i - slope i * edgeQ i
private def chordBase (i : ℕ) := offset i + slope i * 0.394899 - 1/10^6
private def grad (i : ℕ) := slope i * (100/1149)

private theorem lines : ∀ i ∈ range 16, 0 ≤ slope i ∧
    0 ≤ grad i ∧ panelBound (i+1) ≤ chordBase i - grad i * anchor (i+1) ∧
    panelBound i ≤ chordBase i - grad i * anchor i := by
  decide +kernel

-- Below three the upper function is a reciprocal, also on intervals
-- which extend to the left of the range of the delay inequality.
private theorem chord {u v : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (hcase : 2 ≤ a ∨ b ≤ 3) (hl : a ≤ s) (hr : s ≤ b)
    (ha' : buchstabF cBuchstab a ≤ v-u*a)
    (hb' : buchstabF cBuchstab b ≤ v-u*b) :
    buchstabF cBuchstab s ≤ v-u*s := by
  rcases hcase with h | h
  · exact BE15.secant hu h hl hr ha' hb'
  have hs := ha.trans_le hl
  rw [buchstabF_on_zero_three _ ha (hl.trans (hr.trans h)),div_le_iff₀ ha] at ha'
  rw [buchstabF_on_zero_three _ (hs.trans_le hr) h,div_le_iff₀ (hs.trans_le hr)] at hb'
  rw [buchstabF_on_zero_three _ hs (hr.trans h),div_le_iff₀ hs]
  rcases le_total (u*(s+a)) v with hl' | hl'
  · linarith only [ha',mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl')]
  · have hh : v ≤ u*(s+b) := by linarith only [hl',mul_le_mul_of_nonneg_left (hl.trans hr) hu]
    linarith only [hb',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hh)]

private theorem intervals : ∀ j ∈ range 16, 2 ≤ anchor (j+1) ∨ anchor j ≤ 3 := by
  decide +kernel

private theorem linear (hi : i < 16) (hl : (anchor (i+1):ℝ) ≤ s)
    (hr : s ≤ (anchor i:ℝ)) :
    buchstabF cBuchstab s ≤ (chordBase i:ℝ) - (grad i:ℝ) * s := by
  obtain ⟨_,hu,hl',hr'⟩ := lines i (mem_range.mpr hi)
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl'
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hr'
  push_cast at h₁ h₂
  have ha : (1:ℝ) ≤ anchor (i+1) := by
    exact_mod_cast (data_valid (i+1) (mem_range.mpr (by omega))).1
  exact chord (by exact_mod_cast hu) (zero_lt_one.trans_le ha)
    (by exact_mod_cast intervals i (mem_range.mpr hi)) hl hr
    ((upper (by omega)).trans h₁) ((upper (by omega)).trans h₂)


private def x (N q : ℕ) := log q / log N

def partner (N q : ℕ) : ℝ := (N:ℝ)^(0.394899:ℝ) / q

/-- The chord applies to any radius at least as large as the partner level. -/
theorem factor (hn : threshold ≤ N) (hi : i < 16) {q : ℕ} (hq : q ∈ J12a.band N i)
    {D : ℝ} (hD : partner N q ≤ D) :
    Kernel53.factor true N ordinary D ≤
      (offset i:ℝ) + (slope i:ℝ) * (log q / log N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hp' : (0:ℝ) < q := by exact_mod_cast hp.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (BL09.band_subset hn hi hq)
  have hq0 : Cut.z N (Range52.edge i) ≤ q := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
  have hlo : Range52.edge i ≤ x N q := by
    rw [x,le_div_iff₀ hl, ← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq0)
  have hhi : x N q ≤ Range52.edge (i+1) := by
    rw [x,div_le_iff₀ hl, ← log_rpow h0]
    exact log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le
  let t := (0.394899 - x N q)*1149/100
  have h₁ : (anchor (i+1):ℝ) ≤ t := by
    unfold anchor edgeQ t
    push_cast
    unfold Range52.edge at hhi
    linarith only [hhi]
  have h₂ : t ≤ (anchor i:ℝ) := by
    unfold anchor edgeQ t
    push_cast
    unfold Range52.edge at hlo
    linarith only [hlo]
  have ht : 0 < t := lt_of_lt_of_le (by
    have h : (1:ℝ) ≤ anchor (i+1) := by
      exact_mod_cast (data_valid (i+1) (mem_range.mpr (by omega))).1
    linarith only [h]) h₁
  have hd : (N:ℝ)^(0.394899 - x N q) ≤ partner N q := by
    rw [partner, rpow_sub h0, show (N:ℝ) ^ x N q = q by
      rw [rpow_def_of_pos h0,x,mul_div_cancel₀ _ hl.ne',exp_log hp']]
  refine (BL07.ordinary_le hn (hd.trans hD) ht (by unfold t ordinary; exact le_of_eq (by ring))
    (linear hi h₁ h₂)).trans_eq ?_
  unfold chordBase grad t x
  push_cast
  ring

open Base57 (pay)
open Anchor57 (bag pairs actual paid)
open BE07 (radius)
variable {q r : ℕ} {t : Finset ℕ}

-- A secant bound on the sieve factor becomes a concave quadratic after payment.
private def spanQ (i : ℕ) : ℚ := edges.getD (i+1) 0 - edges.getD i 0

-- The tangent is centered at the ratio of nominal first and zeroth moments.
private def center (i : ℕ) : ℚ := spanQ i / BL09.width i
private def intercept (i : ℕ) : ℚ := 0.2945 * offset i + slope i * center i ^ 2
private def decay (i : ℕ) : ℚ := offset i + slope i * (2 * center i - 0.2945)
private def low (i : ℕ) : ℚ := spanQ i - 1/10^10

/-- Price of the whole band, including the lower first-moment allowance. -/
def budget (i : ℕ) : ℚ := intercept i * BL09.width i - decay i * low i

private theorem signs : ∀ i ∈ range 16,
    0 ≤ slope i ∧ 0 ≤ intercept i ∧ 0 ≤ decay i := by
  decide +kernel

theorem numeric : (∑ i ∈ range 16, budget i) ≤ (0.195959328 : ℚ) := by
  decide +kernel

private theorem payment (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    pay N q = 0.2945 - log q / log N ∧ pay N q ≤ 0.207468 := by
  obtain ⟨hl,hu⟩ := I17.late_range hn (mem_filter.mp hq).1
  unfold pay Base57.y V04.size
  rw [max_eq_right (sub_nonneg.mpr hu.le)]
  unfold ordinary at hl
  exact ⟨rfl, by linarith only [hl]⟩

/-- The slack in the tangent is the slope times a square. -/
private theorem tangent (hi : i < 16) (x : ℝ) :
    (0.2945 - x) * ((offset i:ℝ) + (slope i:ℝ) * x) ≤
      (intercept i:ℝ) - (decay i:ℝ) * x := by
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (signs i (mem_range.mpr hi)).1
  unfold intercept decay
  push_cast
  rw [← sub_nonneg]
  exact (mul_nonneg hs (sq_nonneg (x - (center i:ℝ)))).trans_eq (by ring)

private def lineValue (N i q : ℕ) :=
  (offset i:ℝ) + (slope i:ℝ) * (log q/log N)

private theorem line_nonneg (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    0 ≤ lineValue N i q := by
  have hpos : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hq0 : Cut.z N (Range52.edge i) ≤ q := le_of_not_gt fun h =>
    (mem_sdiff.mp (BL09.band_subset hn hi hq)).2 (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
  have hx : (edgeQ i:ℝ) ≤ log q/log N := by
    rw [le_div_iff₀ (log_pos hpos), ← log_rpow (zero_lt_one.trans hpos)]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq0)
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (signs i (mem_range.mpr hi)).1
  have hc : (0:ℝ) ≤ cap i := by
    exact_mod_cast (data_valid i (mem_range.mpr (by omega))).2.2.2.2.2.2
  unfold lineValue offset
  push_cast
  linarith only [hc, mul_le_mul_of_nonneg_left hx hs]

private theorem line_sum (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, pay N q * (lineValue N i q / ((q:ℝ)-1))) ≤ (budget i:ℝ) := by
  have hl : (low i:ℝ) ≤ ∑ q ∈ J12a.band N i, (log q/log N) / ((q:ℝ)-1) := by
    unfold low spanQ
    push_cast
    exact BG03.lower hn hi
  obtain ⟨_,ha,hb⟩ := signs i (mem_range.mpr hi)
  refine le_trans (b := ∑ q ∈ J12a.band N i, ((intercept i:ℝ) * (1 / ((q:ℝ)-1)) -
        (decay i:ℝ) * ((log q / log N) / ((q:ℝ)-1)))) (sum_le_sum fun q hq => ?_) ?_
  · have hq' := (mem_filter.mp hq).1
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Prime55.facts hn hq').1.one_le
    rw [(payment hn hq').1, ← mul_div_assoc, mul_one_div, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (tangent hi _) (sub_nonneg.mpr hq1)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,budget]
  push_cast
  exact sub_le_sub (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left hl (by exact_mod_cast hb))

/-- Any choice of levels above the partner threshold gives the same integrated cap. -/
theorem integrated (hn : threshold ≤ N) (hi : i < 16) {D : ℕ → ℝ}
    (hD : ∀ q ∈ J12a.band N i, partner N q ≤ D q) :
    (∑ q ∈ J12a.band N i, pay N q *
      (Kernel53.factor true N ordinary (D q) / ((q:ℝ)-1))) ≤ (budget i:ℝ) := by
  refine le_trans (sum_le_sum fun q hq => ?_) (line_sum hn hi)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (factor hn hi hq (hD q hq))
    (sub_nonneg.mpr hq1)) (BG01.pay_nonneg _ _)

theorem budget_sum : (∑ i ∈ range 16, (budget i:ℝ)) ≤ 0.195959328 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  exact h.trans (by norm_num)


/-- The full product level dominates the one obtained by fixing the anchor
at the upper endpoint of label zero. -/
theorem partner_le (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0) (hne : r ≠ q) :
    partner N q ≤ radius N {r,q} := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have h : r < Cut.z N (Range52.edge (0+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn (by decide : 0 < 16) hr)).1).1
  have h' := Nat.lt_ceil.mp h
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]] at h'
  rw [partner, BE07.radius, modulus, prod_pair hne, Nat.cast_mul, ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ hr0).mpr ?_) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h'.le (by positivity : 0 ≤ (N:ℝ)^(0.394899:ℝ))).trans_eq ?_
  rw [← rpow_add hN]
  norm_num

/-- The additional support condition follows from the ordinary cutoff already
checked at the smaller constant band level. -/
theorem support (hn : threshold ≤ N) (hi : i < 16) (ht : t ∈ bag N i) :
    (modulus t:ℝ) * Kernel53.level N ordinary (radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hp : 0 < (modulus t:ℝ) := by exact_mod_cast T02.modulus_pos (BM06.eligible hn hi ht)
  rw [mul_comm, ← le_div_iff₀ hp]
  refine max_le ?_ le_rfl
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le).trans (BM07.size hn hi ht)

private def discrepancy (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)|

private theorem weighted (N i : ℕ) (w : Finset ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ x ∈ pairs N i, w {x.1,x.2}) ≤ 2 * ∑ t ∈ bag N i, w t := by
  let g (x : ℕ × ℕ) : Finset ℕ := {x.1,x.2}
  have hm : ∀ x ∈ pairs N i, g x ∈ bag N i := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hcard : (((pairs N i).filter (fun x => g x = t)).card : ℝ) ≤ 2 := by
    exact_mod_cast BM08.fiber_card ht
  calc
    _ = ∑ _x ∈ (pairs N i).filter (fun x => g x = t), w t :=
      sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (hw t)

theorem error (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    (∑ z ∈ pairs N i, discrepancy N {z.1,z.2}) ≤ 6 * Charge55.totalErr N := by
  have h : (∑ t ∈ bag N i, discrepancy N t) ≤ (1 + 2) * Charge55.totalErr N :=
    BL17.marks_abs_sum (D := radius N) hn (BM06.eligible hn hi) (fun _ ht => support hn hi ht)
      true (by norm_num) (fun _ _ => BL04.beta hn he _)
  exact (weighted N i (discrepancy N) (fun _ => abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- Factor the reciprocal totient before applying the common scalar estimate. -/
private theorem price_pair {N p q : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {D f : ℝ}
    (hf : Kernel53.factor true N ordinary D ≤ f) (hf0 : 0 ≤ f) :
    Ideal53.price true N (modulus {p,q}) ordinary D (T09.X N) ≤
      12.902353 * H N * f * (1 / ((p:ℝ)-1)) * (1 / ((q:ℝ)-1)) := by
  have hr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
    intro r h
    rcases mem_insert.mp h with rfl | h
    · exact hp
    · exact (mem_singleton.mp h).symm ▸ hq
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    rw [← Z13.rho_eq hr, Y05.rho, prod_pair hne]
  have h := mul_le_mul_of_nonneg_right (Reprice56.scalar_cap hn he hf hf0)
    (by positivity : (0:ℝ) ≤ 1 / ((modulus {p,q}).totient : ℝ))
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · unfold Ideal53.price Charge55.scalar
    ring
  · rw [hv, ← mul_assoc]
    rfl

private def debit (N i : ℕ) (z : ℕ × ℕ) :=
  12.902353 * H N * (1/((z.1:ℝ)-1)) * (pay N z.2 * (lineValue N i z.2 / ((z.2:ℝ)-1)))

private theorem point_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 16)
    {z : ℕ × ℕ} (hz : z ∈ pairs N i) :
    pay N z.2 * actual N z ≤ debit N i z + discrepancy N {z.1,z.2} := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pp := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hf : Kernel53.factor true N ordinary (radius N {z.1,z.2}) ≤ lineValue N i z.2 :=
    factor hn hi hq (partner_le hn hr hne)
  have ht := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {z.1,z.2}) (radius N {z.1,z.2})).2
  have ha : actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (radius N {z.1,z.2}) (T09.X N) +
        discrepancy N {z.1,z.2} := by
    refine ht.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := BG01.pay_nonneg N z.2
  have hu : pay N z.2 ≤ 1 :=
    (payment hn (mem_filter.mp hq).1).2.trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left ha hp).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) hu)
  exact (mul_le_mul_of_nonneg_left (price_pair hn he pp pq hne hf (line_nonneg hn hi hq))
    hp).trans_eq (by unfold debit; ring)


private theorem debit_sum (hn : threshold ≤ N) (hi : i < 16) :
    (∑ z ∈ pairs N i, debit N i z) ≤
      12.902353 * H N * (BL09.width 0:ℝ) * (budget i:ℝ) := by
  have hh := (P13.hpos (above hn)).le
  have h0 (r : ℕ) (hr : r ∈ J12a.band N 0) : 0 ≤ 1/((r:ℝ)-1) := by
    have h := (Prime55.facts hn (mem_filter.mp hr).1).1.one_le
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h))
  have h1 (q : ℕ) (hq : q ∈ J12a.band N i) :
      0 ≤ pay N q * (lineValue N i q / ((q:ℝ)-1)) := by
    have h := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    exact mul_nonneg (BG01.pay_nonneg _ _) (div_nonneg (line_nonneg hn hi hq)
      (sub_nonneg.mpr (by exact_mod_cast h)))
  refine le_trans (b := ∑ z ∈ J12a.band N 0 ×ˢ J12a.band N i, debit N i z)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ 12.902353 * H N) (h0 _ hr)) (h1 _ hq)
  have hl := BL09.band_numeric hn (by decide : 0 < 16)
  have hu := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 12.902353 * H N)
  refine le_trans ?_ (mul_le_mul hu (line_sum hn hi) (sum_nonneg h1)
    (mul_nonneg (by positivity) ((sum_nonneg h0).trans hl)))
  rw [sum_product, mul_sum (s := J12a.band N 0), sum_mul]
  exact le_of_eq (sum_congr rfl fun _ _ => by simp only [debit, mul_sum])

/-- The price for each label with its full ordered discrepancy. -/
theorem paid_le (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    Anchor57.paid N i ≤ 12.902353 * H N * (BL09.width 0:ℝ) * (budget i:ℝ) +
      6 * Charge55.totalErr N := by
  refine le_trans ?_ (add_le_add (debit_sum hn hi) (error hn he hi))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hz => point_upper hn he hi hz

theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Anchor57.paid N i) ≤
      0.474523652 * H N + 96 * Charge55.totalErr N := by
  refine (sum_le_sum fun i hi => paid_le hn he (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hh := (P13.hpos (above hn)).le
  rw [show (BL09.width 0:ℝ) = 0.187682164 by norm_num [BL09.width, List.getD]]
  refine add_le_add ?_ (le_of_eq (by norm_num; ring))
  exact (mul_le_mul_of_nonneg_left budget_sum (by positivity :
    0 ≤ 12.902353 * H N * 0.187682164)).trans (by linarith only [hh])

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ i ∈ range 16, Anchor57.paid N i) < 0.474523653 * H N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- The only count left in the lower estimate is the anchor credit. -/
theorem mass (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.265 * J12a.bandCount N 0 - 0.474523653 * H N < Anchor57.mass N := by
  rw [BM01.mass hn]
  exact sub_lt_sub_left (bound hn he hb) _


theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.161322647 * H N < Anchor57.mass N := by
  linarith only [mass hn he hb, BE11.level0_numeric hn he hb]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → 0.161322647 * H N < Anchor57.mass N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BM15
