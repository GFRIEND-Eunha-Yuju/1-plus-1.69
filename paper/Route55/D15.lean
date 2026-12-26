import Route55.Duo55
import Route55.Band55
import Route55.D07
import Route55.L10

/-! Upper sieve costs at the sixteen distinct right edges.
The integral of the first Buchstab recursion is bounded on adjacent panels.
All tabulated bounds are rational inequalities checked by the kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.BD15
open Finset Real Sift Tables GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
attribute [local irreducible] Mertens52.eps

variable {N i : ℕ} {a b s y : ℝ}

-- Use the midpoint tangent argument of BL07 with a common finer mesh.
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
    (hl : log (m - 1) ≤ y) (hy : y ≤ 1) :
    log (t - 1) / t ≤ y/m + (((m-1)⁻¹ - y/m)/m) * (t-m) := by
  have hm' : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  have h2 : 0 < t - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne', show (t-1)/(m-1)-1 = (m-1)⁻¹*(t-m) by field_simp; ring] at h
  have hk : 0 ≤ ((m-1)⁻¹ - y/m)/m := by
    apply div_nonneg _ hm'.le
    rw [sub_nonneg, ← one_div]
    exact (div_le_div_of_nonneg_right hy hm'.le).trans
      (one_div_le_one_div_of_le h1 (by linarith))
  rw [div_le_iff₀ (by linarith : 0 < t)]
  calc
    _ ≤ y + (m-1)⁻¹*(t-m) := by linarith only [hl,h]
    _ ≤ _ + (((m-1)⁻¹ - y/m)/m)*(t-m)^2 :=
      le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))
    _ = _ := by field_simp; ring

private theorem panel (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : log ((a+b)/2 - 1) ≤ y) (hy : y ≤ 1) :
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
    (2050000000,246929,609702),
    (2100000000,723209,2352375),
    (2104012010,971324,2537768),
    (2154012010,1213432,5387522),
    (2204012010,1646771,9166233),
    (2218912010,1918282,10458700),
    (2268912010,2182615,15322115),
    (2318912010,2576704,20938512),
    (2368912010,2955850,27243890),
    (2418912010,3321144,34180536),
    (2428604510,3533003,35593368),
    (2465947010,3696833,41234293),
    (2499698885,3939479,46589682),
    (2549698885,4217972,54943098),
    (2599698885,4540643,63760912),
    (2632552010,4800318,69789119),
    (2682552010,5053421,79296781),
    (2732552010,5350610,89177681),
    (2782552010,5639222,99402733),
    (2827882010,5906811,108947654),
    (2877882010,6167425,119756768),
    (2927882010,6433698,130838338),
    (2977882010,6693065,142171445),
    (3000232010,6876609,147313275),
    (3050232010,7056845,158976588),
    (3100232010,7300732,170846802),
    (3103642010,7428596,171663438),
    (3153642010,7554845,183737119),
    (3198434510,7775062,194702493),
    (3248434510,7990533,207096933),
    (3298434510,8212919,219641738),
    (3348434510,8430467,232325104),
    (3370784510,8584964,238036302),
    (3420784510,8737110,250900944),
    (3470784510,8943662,263878631),
    (3520784510,9146034,276960150),
    (3537389510,9278586,281325895)] : List (ℕ × ℕ × ℕ)).getD j (0,0,0)

private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^7 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^9 : ℚ)

private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 37,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧ height (j+1) ≤ 1 ∧
    (point j + point (j+1))/2 - 1 ≤ poly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 37) : J (point j) ≤ (area j : ℝ) := by
  induction j with
  | zero =>
    rw [show point 0 = 2 by decide +kernel, show area 0 = 0 by decide +kernel]
    simp [J]
  | succ j ih =>
    obtain ⟨ha,hb,hy,hz,hl,hp⟩ := panels_valid j (mem_range.mpr hj)
    have ha' : (2:ℝ) ≤ point j := by exact_mod_cast ha
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    have hy' : (0:ℝ) ≤ height (j+1) := by exact_mod_cast hy
    have hz' : (height (j+1):ℝ) ≤ 1 := by exact_mod_cast hz
    have hl' := (Rat.cast_le (K := ℝ)).mpr hl
    have hp' := (Rat.cast_le (K := ℝ)).mpr hp
    unfold poly at hl'
    push_cast at hl' hp'
    have ht := (log_le_iff_le_exp (by linarith only [ha',hb'] :
      (0:ℝ) < ((point j : ℝ) + point (j+1))/2-1)).mpr
        (hl'.trans (sum_le_exp_of_nonneg hy' 10))
    exact (panel ha' hb' ht hz').trans
      ((add_le_add (ih (by omega)) le_rfl).trans hp')

/-- The full exponent available at the upper edge of the label. -/
def power (i : ℕ) : ℝ := 0.499899 - Range52.edge (i+1)

private def anchor (i : ℕ) := (0.499899 - edges.getD (i+1) 0) * 1149 / 100
private def idx (i : ℕ) := ([37, 33, 29, 27, 24, 20, 16, 13, 12, 11, 6, 3, 0, 0, 0, 0] : List ℕ).getD i 0

/-- Upper factor including the finite sieve allowance, in millionths. -/
def cap (i : ℕ) : ℚ :=
  (([1006051, 1009114, 1013768, 1017184, 1021793, 1032093, 1049186, 1065398,
     1070269, 1076064, 1118345, 1150651, 1198768, 1269963, 1307449, 1509551] : List ℕ).getD i 0 : ℚ) / 10^6

private def panelBound (i : ℕ) := 3.562588 / anchor i * (1 + area (idx i))

private theorem data_valid : ∀ i ∈ range 16,
    1 ≤ anchor i ∧ anchor i ≤ 5 ∧ idx i ≤ 37 ∧ 0 ≤ area (idx i) ∧
    (3 < anchor i → point (idx i) = anchor i - 1) ∧
    panelBound i + 1/10^6 ≤ cap i ∧ 0 ≤ cap i := by
  decide +kernel

private theorem upper (hi : i < 16) :
    buchstabF cBuchstab (anchor i) ≤ (panelBound i : ℝ) := by
  obtain ⟨ha,hb,hj,hn,he,_⟩ := data_valid i (mem_range.mpr hi)
  have ha' : (1:ℝ) ≤ anchor i := by exact_mod_cast ha
  have hp := zero_lt_one.trans_le ha'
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

theorem factor (hn : threshold ≤ N) (hi : i < 16) {D : ℝ} (hd : (N:ℝ)^(power i) ≤ D) :
    Kernel53.factor true N ordinary D ≤ (cap i : ℝ) := by
  obtain ⟨ha,_,_,_,_,hc,_⟩ := data_valid i (mem_range.mpr hi)
  have ha' : (1:ℝ) ≤ anchor i := by exact_mod_cast ha
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  refine (BL07.ordinary_le hn hd (zero_lt_one.trans_le ha') ?_ (upper hi)).trans hc'
  unfold anchor ordinary power Range52.edge
  push_cast
  exact le_of_eq (by ring)


/-- The endpoint choice is admissible on the entire half-open band. -/
theorem support (hn : threshold ≤ N) (hi : i < 16) {q : ℕ} (hq : q ∈ J12a.band N i) :
    (q:ℝ) * Kernel53.level N ordinary ((N:ℝ)^(power i)) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hq' : q < Cut.z N (Range52.edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hq)).1).1
  have hu : (q : ℝ) < (N : ℝ)^(Range52.edge (i+1)) := Nat.lt_ceil.mp hq'
  have ha : ordinary ≤ power i := by
    have h : (1 : ℝ) ≤ anchor i := by exact_mod_cast (data_valid i (mem_range.mpr hi)).1
    unfold anchor at h
    push_cast at h
    unfold power Range52.edge ordinary
    linarith only [h]
  rw [Kernel53.level, Core53.z, max_eq_right (rpow_le_rpow_of_exponent_le hN.le ha)]
  refine (mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ (N:ℝ)^(power i))).trans ?_
  rw [← rpow_add h0, power, add_sub_cancel]

def rate (i : ℕ) := (Duo55.fee i : ℝ) / 10^7

/-- Exact cost against the certified reciprocal widths. -/
theorem numeric_exact :
    (∑ i ∈ range 16, rate i * ((cap i : ℝ) * (BL09.width i : ℝ))) =
      13.8025170470689194056161 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * (cap i * BL09.width i)) =
      138025170470689194056161 / 10^22 := by decide +kernel
  have ht := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at ht
  exact ht.trans (by norm_num)

private theorem rate_bounds (i : ℕ) : 0 ≤ rate i ∧ rate i ≤ 14.8301887 := by
  simpa only [rate,Duo55.fee,Int.cast_natCast,V20.debit] using V20.debit_bounds i

private theorem tag (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ G19.late N) : level N q < 16 :=
  (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2

private def radius (N q : ℕ) := (N : ℝ) ^ power (level N q)

private theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, Charge55.excess N (radius N) q) ≤
      44.4905661 * Charge55.totalErr N := by
  have hu : Prime55.admissible N (radius N) := fun _ hq =>
    support hn (tag hn hq) (mem_filter.mpr ⟨hq,rfl⟩)
  have h := mul_le_mul_of_nonneg_left (Charge55.error hn he hu)
    (by norm_num : (0:ℝ) ≤ 14.8301887)
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  rw [mul_sum] at h
  refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, ite_eq_left (tag hn hq)]
  exact mul_le_mul_of_nonneg_right (rate_bounds _).2 (abs_nonneg _)

/-- All labels share one distribution error. No distribution hypothesis enters here. -/
theorem singles_upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.8025170470689194056161 * (T09.X N * Q11.density (small N ordinary)) +
      44.4905661 * Charge55.totalErr N := by
  let M := T09.X N * Q11.density (small N ordinary)
  have hm : 0 ≤ M := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add le_rfl (errors hn he))
  rw [← numeric_exact, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [mul_assoc, ← mul_add, Band55.count_band]
  apply mul_le_mul_of_nonneg_left _ (rate_bounds _).1
  have hc : (0:ℝ) ≤ cap i := by exact_mod_cast (data_valid i hi).2.2.2.2.2.2
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi') hc) hm
  refine le_trans ?_ (add_le_add hh le_rfl)
  rw [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  refine (Charge55.pointwise hn he (mem_filter.mp hq).1 (radius N)).trans (add_le_add ?_ le_rfl)
  have hf : Kernel53.factor true N ordinary (radius N q) ≤ (cap i : ℝ) := by
    rw [radius,(mem_filter.mp hq).2]
    exact factor hn hi' le_rfl
  have hq0 : 0 ≤ (q:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
  rw [Charge55.scalar, ← mul_assoc]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf hm) hq0) ?_
  unfold M
  exact le_of_eq (by ring)

theorem singles_of_density (hn : threshold ≤ N) (he : Even N) {d : ℝ} (hd : 0 ≤ d)
    (hc : Q11.density (small N ordinary) ≤ d * CN N / log N) :
    Duo55.singles N ≤ (13.8025170470689194056161 * 1.000001 * d) * H N +
      44.4905661 * Charge55.totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left hc (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (singles_upper hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13.8025170470689194056161)).trans_eq ?_
  unfold H
  ring

theorem singles_bl10 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Duo55.singles N < 184.592978 * H N := by
  linarith only [singles_of_density hn he (by norm_num) (BL10.density_sharp hn he),
    Band55.small_error hn hb, P13.hpos (above hn)]

/-- Sharper ordinary density with the same distribution hypothesis. -/
theorem singles (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Duo55.singles N < 178.328699 * H N := by
  linarith only [singles_of_density hn he (by norm_num) (BL02.density_1292 hn he),
    Band55.small_error hn hb, P13.hpos (above hn)]


/-- Numerical main term with the full distribution error still explicit. -/
theorem bound (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 178.32869858 * H N + 44.4905661 * Charge55.totalErr N := by
  linarith only [singles_of_density hn he (by norm_num) (BL02.density_1292 hn he),
    P13.hpos (above hn)]

end Article169.BD15
