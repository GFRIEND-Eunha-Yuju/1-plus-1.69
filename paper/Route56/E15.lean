import Route55.Positive55
import Route55.D11

/-! Integrated upper sieve charges without subdividing any prime band.
We refine the midpoint integration of BD15 at all seventeen edges and
integrate a secant majorant using the first logarithmic prime moment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.BE15
open Finset Real Sift Tables GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
attribute [local irreducible] Mertens52.eps

variable {N i : ℕ} {a b s y : ℝ}

-- Use the midpoint tangent argument of BD15 with a common finer mesh.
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
    (2020000000,99506,99011),
    (2040000000,295591,390234),
    (2060000000,487904,866238),
    (2080000000,676589,1519948),
    (2100000000,861779,2344617),
    (2104012010,971324,2530010),
    (2124012010,1079682,3551464),
    (2144012010,1257620,4730108),
    (2164012010,1432448,6060136),
    (2184012010,1604272,7536000),
    (2204012010,1773193,9152394),
    (2218912010,1918282,10444861),
    (2238912010,2061295,12294459),
    (2258912010,2222730,14271175),
    (2278912010,2381601,16370509),
    (2298912010,2537987,18588146),
    (2318912010,2691965,20919950),
    (2338912010,2843608,23361956),
    (2358912010,2992986,25910358),
    (2378912010,3140165,28561504),
    (2398912010,3285210,31311886),
    (2418912010,3428180,34158134),
    (2428604510,3533003,35570966),
    (2448604510,3636738,38553605),
    (2465947010,3765690,41211284),
    (2485947010,3893001,44355941),
    (2499698885,4006692,46566268),
    (2519698885,4119105,49848818),
    (2539698885,4250712,53209465),
    (2559698885,4380609,56645643),
    (2579698885,4508841,60154880),
    (2599698885,4635449,63734794),
    (2619698885,4760474,67383088),
    (2632552010,4862004,69762714),
    (2652552010,4962514,73518564),
    (2672552010,5083540,77337112),
    (2692552010,5203119,81216343),
    (2712552010,5321286,85154315),
    (2732552010,5438072,89149150),
    (2752552010,5553510,93199035),
    (2772552010,5667630,97302220),
    (2792552010,5780463,101457013),
    (2812552010,5892037,105661779),
    (2827882010,5989560,108917556),
    (2847882010,6086141,113206770),
    (2867882010,6194374,117541711),
    (2887882010,6301448,121920938),
    (2907882010,6407388,126343056),
    (2927882010,6512217,130806717),
    (2947882010,6615959,135310615),
    (2967882010,6718635,139853484),
    (2987882010,6820268,144434101),
    (3000232010,6901715,147280947),
    (3020232010,6982504,151920127),
    (3040232010,7081503,156594029),
    (3060232010,7179532,161301561),
    (3080232010,7276609,166041665),
    (3100232010,7372753,170813316),
    (3103642010,7428596,171629952),
    (3123642010,7484128,176437267),
    (3143642010,7578306,181274008),
    (3163642010,7671606,186139244),
    (3183642010,7764044,191032074),
    (3198434510,7843758,194668157),
    (3218434510,7922841,199606916),
    (3238434510,8012996,204570930),
    (3258434510,8102345,209559392),
    (3278434510,8190902,214571518),
    (3298434510,8278682,219606548),
    (3318434510,8365698,224663743),
    (3338434510,8451964,229742386),
    (3358434510,8537492,234841780),
    (3370784510,8606131,238000712),
    (3390784510,8674303,243132245),
    (3410784510,8757958,248282797),
    (3430784510,8840919,253451740),
    (3450784510,8923198,258638463),
    (3470784510,9004805,263842373),
    (3490784510,9085751,269062893),
    (3510784510,9166047,274299461),
    (3530784510,9245704,279551532),
    (3537389510,9298337,281289337),
    (3557389510,9350694,286561211),
    (3577389510,9428899,291847373),
    (3597389510,9506497,297147326),
    (3617389510,9583498,302460586),
    (3637389510,9659910,307786681),
    (3657389510,9735743,313125153),
    (3677389510,9811005,318475556),
    (3697389510,9885705,323837455),
    (3717389510,9959851,329210428),
    (3737389510,10033452,334594063),
    (3743839510,10081824,336332488)] : List (ℕ × ℕ × ℕ)).getD j (0,0,0)

private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^7 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^9 : ℚ)

private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 93,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧
    height (j+1)*((point j + point (j+1))/2-1) ≤ (point j + point (j+1))/2 ∧
    (point j + point (j+1))/2 - 1 ≤ poly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 93) : J (point j) ≤ (area j : ℝ) := by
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
private def anchor (i : ℕ) := (0.499899 - edgeQ i) * 1149 / 100
private def idx (i : ℕ) := ([93, 82, 73, 64, 59, 53, 44, 34, 27, 25, 23, 12, 6, 0, 0, 0, 0] : List ℕ).getD i 0

/-- Certified endpoint values including the finite sieve error. -/
def cap (i : ℕ) : ℚ :=
  (([1003577, 1006022, 1009085, 1013739, 1017155, 1021765, 1032065, 1049160,
     1065374, 1070245, 1076041, 1118329, 1150642, 1198768, 1269963, 1307449, 1509551] : List ℕ).getD i 0 : ℚ) / 10^6

private def panelBound (i : ℕ) := 3.562588 / anchor i * (1 + area (idx i))

private theorem data_valid : ∀ i ∈ range 17,
    2 ≤ anchor i ∧ anchor i ≤ 5 ∧ idx i ≤ 93 ∧ 0 ≤ area (idx i) ∧
    (3 < anchor i → point (idx i) = anchor i - 1) ∧
    panelBound i + 1/10^6 ≤ cap i ∧ 0 ≤ cap i := by
  decide +kernel

private theorem upper (hi : i < 17) :
    buchstabF cBuchstab (anchor i) ≤ (panelBound i : ℝ) := by
  obtain ⟨ha,hb,hj,hn,he,_⟩ := data_valid i (mem_range.mpr hi)
  have ha' : (2:ℝ) ≤ anchor i := by exact_mod_cast ha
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
private def intercept (i : ℕ) := offset i + slope i * 0.499899 - 1/10^6
private def grad (i : ℕ) := slope i * (100/1149)

private theorem lines : ∀ i ∈ range 16, 0 ≤ slope i ∧ 0 ≤ offset i + 1 ∧
    0 ≤ grad i ∧ panelBound (i+1) ≤ intercept i - grad i * anchor (i+1) ∧
    panelBound i ≤ intercept i - grad i * anchor i := by
  decide +kernel

/-- The two delay inequalities at the same interior point control the secant.
After multiplying by the argument the affine majorant becomes concave. -/
theorem secant {u v : ℝ} (hu : 0 ≤ u) (ha : 2 ≤ a) (hl : a ≤ s) (hr : s ≤ b)
    (h₁ : buchstabF cBuchstab a ≤ v - u*a)
    (h₂ : buchstabF cBuchstab b ≤ v - u*b) :
    buchstabF cBuchstab s ≤ v - u*s := by
  have ha0 : 0 < a := by linarith
  have hs := ha0.trans_le hl
  apply le_of_mul_le_mul_left _ hs
  rcases le_total (buchstabf cBuchstab (s-1)) (v-u*(s+a)) with h | h
  · linarith only [(buchstabF_sandwich cBuchstab_pos ha hl).2,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl), mul_le_mul_of_nonneg_left h₁ ha0.le]
  · have h' : v-u*(s+b) ≤ buchstabf cBuchstab (s-1) := by
      linarith only [h,mul_le_mul_of_nonneg_left (hl.trans hr) hu]
    linarith only [(buchstabF_sandwich cBuchstab_pos (ha.trans hl) hr).1,
      mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left h₂ (hs.le.trans hr)]

private theorem linear (hi : i < 16) (hl : (anchor (i+1):ℝ) ≤ s)
    (hr : s ≤ (anchor i:ℝ)) :
    buchstabF cBuchstab s ≤ (intercept i:ℝ) - (grad i:ℝ) * s := by
  obtain ⟨_,_,hu,hl',hr'⟩ := lines i (mem_range.mpr hi)
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl'
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hr'
  push_cast at h₁ h₂
  exact secant (by exact_mod_cast hu)
    (by exact_mod_cast (data_valid (i+1) (mem_range.mpr (by omega))).1) hl hr
    ((upper (by omega)).trans h₁) ((upper (by omega)).trans h₂)


private def x (N q : ℕ) := log q / log N

/-- Each prime uses its own full level, with one affine charge on the whole label. -/
theorem factor (hn : threshold ≤ N) (hi : i < 16) {q : ℕ} (hq : q ∈ J12a.band N i) :
    Kernel53.factor true N ordinary (BL18.radius N q) ≤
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
  let t := (0.499899 - x N q)*1149/100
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
    have h : (2:ℝ) ≤ anchor (i+1) := by
      exact_mod_cast (data_valid (i+1) (mem_range.mpr (by omega))).1
    linarith only [h]) h₁
  have hd : (N:ℝ)^(0.499899 - x N q) ≤ BL18.radius N q := by
    rw [BL18.radius, rpow_sub h0, show (N:ℝ) ^ x N q = q by
      rw [rpow_def_of_pos h0,x,mul_div_cancel₀ _ hl.ne',exp_log hp']]
  refine (BL07.ordinary_le hn hd ht (by unfold t ordinary; exact le_of_eq (by ring))
    (linear hi h₁ h₂)).trans_eq ?_
  unfold intercept grad t x
  push_cast
  ring

/-- The first logarithmic moment has the length of the band as its main term. -/
theorem moment (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, (log q / log N) / ((q:ℝ)-1)) ≤
      Range52.edge (i+1) - Range52.edge i + 1/10^12 := by
  let a := Range52.edge i
  let b := Range52.edge (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab⟩ := BL09.endpoints hi
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : J12a.band N i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact BL09.band_subset hn hi
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ J12a.band N i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

def budget (i : ℕ) : ℚ := offset i * BL09.width i +
  slope i * (edgeQ (i+1) - edgeQ i + 1/10^12) + 2/10^9

/-- A signed intercept is allowed by the two-sided reciprocal estimates. -/
theorem band_mass (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, Kernel53.factor true N ordinary (BL18.radius N q) / ((q:ℝ)-1))
      ≤ (budget i : ℝ) := by
  obtain ⟨hm,hc,_⟩ := lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ slope i := by exact_mod_cast hm
  have hc' : 0 ≤ (offset i:ℝ)+1 := by exact_mod_cast hc
  refine le_trans (b := ∑ q ∈ J12a.band N i,
    ((offset i:ℝ) * (1/((q:ℝ)-1)) + (slope i:ℝ) * ((log q/log N)/((q:ℝ)-1)))) ?_ ?_
  · refine sum_le_sum fun q hq => ?_
    have hp := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    exact (div_le_div_of_nonneg_right (factor hn hi hq)
      (sub_nonneg.mpr (by exact_mod_cast hp) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold budget
  push_cast
  have h := moment hn hi
  change _ ≤ (edgeQ (i+1):ℝ) - (edgeQ i:ℝ) + 1/10^12 at h
  linarith only [mul_le_mul_of_nonneg_left h hm', BD11.band_numeric hn hi,
    mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) hc']

/-- Rational certificate for the sixteen integrated charges. -/
theorem numeric :
    (∑ i ∈ range 16, BD15.rate i * (budget i : ℝ)) ≤ 13.6821527 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * budget i) ≤
      136821527/10000000 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)


open BD15 (rate)
open BD19 (multiplier)

/-- The true level varies with the prime throughout each of the sixteen labels. -/
theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i *
      ∑ q ∈ J12a.band N i, multiplier N q / ((q:ℝ)-1)) ≤ 13.6821527 := by
  refine le_trans (sum_le_sum fun i hi => ?_) numeric
  exact mul_le_mul_of_nonneg_left (band_mass hn (mem_range.mp hi)) (BD19.rate_nonneg i)

private theorem level_lt {q : ℕ} (hn : threshold ≤ N) (hq : q ∈ G19.late N) : level N q < 16 :=
  (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2

private theorem by_level (hn : threshold ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, f q) =
      ∑ q ∈ G19.late N, rate (level N q) * f q := by
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by simp [level_lt hn hq]

theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate (level N q) * (multiplier N q / ((q:ℝ)-1))) ≤ 13.6821527 :=
  (by_level hn (fun q => multiplier N q / ((q:ℝ)-1))).symm.le.trans (integrated hn)

/-- The density factor is common to all sixteen levels. -/
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (Charge55.scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      13.6821527 * (T09.X N * Q11.density (small N ordinary)) := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_mass hn) hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ => le_of_eq ?_
  unfold Charge55.scalar multiplier
  ring

private theorem rate_upper (j : ℕ) : rate j ≤ 14.8301887 := by
  simpa only [BD15.rate,Duo55.fee,Int.cast_natCast,V20.debit] using (V20.debit_bounds j).2

/-- The actual singleton loss uses just one progression error budget. -/
theorem singles_upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.6821527 * (T09.X N * Q11.density (small N ordinary)) +
      44.4905661 * Charge55.totalErr N := by
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) ≤ _
  rw [by_level hn (S14.count N)]
  have herr : (∑ q ∈ G19.late N, rate (level N q) * Charge55.excess N (BL18.radius N) q) ≤
      44.4905661 * Charge55.totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
      (by norm_num : (0:ℝ) ≤ 14.8301887)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (rate_upper _) (abs_nonneg _)
  refine le_trans ?_ (add_le_add (main_upper hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (BD19.rate_nonneg _)

/-- The density parameter is independent of the distribution error. -/
theorem singles_of_density (hn : threshold ≤ N) (he : Even N) {d : ℝ} (hd : 0 ≤ d)
    (hc : Q11.density (small N ordinary) ≤ d * CN N / log N) :
    Duo55.singles N ≤ (13.6821527 * 1.000001 * d) * H N +
      44.4905661 * Charge55.totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left hc (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (singles_upper hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13.6821527)).trans_eq ?_
  unfold H
  ring

theorem singles (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Duo55.singles N < 176.531963 * H N := by
  linarith only [singles_of_density hn he (by norm_num) (BD10.density hn he),
    Band55.small_error hn hb,P13.hpos (above hn)]

/-- Insert the integrated singleton estimate in the original signed ledger. -/
theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    36.4080062 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => Positive55.point hp)
  linarith only [Positive55.ordinary_lower hn he hb,
    singles_of_density hn he (by norm_num) (BD10.density hn he),Double55.bound hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    36.4080062 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BE15
