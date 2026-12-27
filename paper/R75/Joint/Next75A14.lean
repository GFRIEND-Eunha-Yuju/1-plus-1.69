import Side75A14

/-! Refine the last eleven partner columns, including a short interval
above s = 3. Bound the Buchstab upper function by C/s. Its product with the decreasing
partner payment is concave. Use eight logarithmic-mean tangents per
column and re-evaluate the 48 anchor tangents of Side75A14. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.Next75A14
open Finset Filter Real Sift Anchor57 BM19 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BD11.inside from Route55.D11
open private Article169.BQ15.e Article169.BQ15.blend Article169.BQ15.t
  Article169.BQ15.amount Article169.BQ15.cell Article169.BQ15.value
  Article169.BQ15.F Article169.BQ15.fee Article169.BQ15.special Article169.BQ15.label
  Article169.BQ15.column Article169.BQ15.interpolate Article169.BQ15.location
  Article169.BQ15.bounds Article169.BQ15.atSize Article169.BQ15.parent from Route60.Q15
open private Article169.R66A11.outer Article169.R66A11.tail
  Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.R70A13.partition_tail Article169.R70A13.model_zero
  Article169.R70A13.shared_error Article169.R70A13.compare_unit from R70A13
open private Article169.Side75A14.tile Article169.Side75A14.tile_band
  Article169.Side75A14.edge Article169.Side75A14.gap_bounds Article169.Side75A14.gap
  Article169.Side75A14.moment Article169.Side75A14.tile_upper Article169.Side75A14.mid
  Article169.Side75A14.covers Article169.Side75A14.tangent Article169.Side75A14.width
  Article169.Side75A14.spanQ from Side75A14
attribute [local irreducible] Mertens52.eps
variable {N i j p k : ℕ}

private def knot (i k : ℕ) : ℚ :=
  Article169.BQ15.e i + k * (Article169.BQ15.e (i+1) - Article169.BQ15.e i) / 8
private def block (N i k : ℕ) :=
  (primes (Cut.z N (knot i (k+1))) \ primes (Cut.z N (knot i k))).filter (fun p => ¬p ∣ N)
private def wt (i k : ℕ) : ℚ :=
  (([122801379477,121311637342,119857607464,118438020889,117051668082,115697395486,114374102319,113080737594,
    126631114858,125047602234,123503204401,121996489742,120526095667,119090724493,117689139633,116320162036,
    78348733248,77739649848,77139963476,76549458329,75967925159,75395161030,74830969081,74275158299,
    18782350129,18747138587,18712058821,18677110092,18642291669,18607602823,18573042833,18538610981,
    20470836229,20429016310,20387366910,20345886989,20304575515,20263431464,20222453819,20181641574,
    112577332079,111324062396,110098389875,108899412894,107726268685,106578131260,105454209475,104353745213,
    56721649536,56401728774,56085396608,55772592993,55463259217,55157337865,54854772778,54555509027,
    62373083580,61986453709,61604587503,61227397461,60854798212,60486706452,60123040877,59763722131,
    74848716980,74292643499,73744771595,73204921148,72672917271,72148590128,71631774747,71122310849,
    34154705085,34038447658,33922978993,33808291089,33694376053,33581226100,33468833549,33357190818,
    149917226729,147702865472,145552967912,143464759423,141435622359,139463085112,137544812065,135678594367] : List ℕ).getD ((i-11)*8+k) 0 : ℚ) / 10^13

private def span (i k : ℕ) := knot i (k+1) - knot i k
private def center (i k : ℕ) := span i k / wt i k
private def lev (j : ℕ) := 0.499899 - Article169.BQ15.e j
private def cap : ℚ := 3.56214525 / 11.49
private def slope (j i k : ℕ) := cap * (lev j - 0.2945) / (lev j - center i k)^2
private def intercept (j i k : ℕ) := cap - slope j i k * (lev j - 2 * center i k)
private def budget (j i k : ℕ) :=
  (intercept j i k + 1/10^10) * wt i k - slope j i k * (span i k - 1/10^12)
private def price (j i : ℕ) :=
  if 11 ≤ i then ∑ k ∈ range 8, budget j i k else Article169.BQ15.amount true j i
private def outer (j : ℕ) : ℚ :=
  ([0.14453601076524,0.14781188042672,0.15139206696084,0.15527619143181] : List ℚ).getD j 0

private theorem data : ∀ i ∈ range 22, 11 ≤ i → ∀ k ∈ range 8,
    0.15175 ≤ knot i k ∧ knot i k ≤ knot i (k+1) ∧ knot i (k+1) ≤ 0.2945 ∧
    0 ≤ wt i k - 1/10^12 ∧
    knot i (k+1) / knot i k ≤ ∑ n ∈ range 10, (wt i k - 1/10^12)^n / (n.factorial:ℚ) := by
  decide +kernel

private theorem signs : ∀ j ∈ range 4, ∀ i ∈ range 22, 11 ≤ i → ∀ k ∈ range 8,
    0 ≤ intercept j i k ∧ 0 ≤ slope j i k ∧
    slope j i k * (lev j - center i k)^2 = cap * (lev j - 0.2945) := by
  decide +kernel

private theorem savings : ∀ j ∈ range 4,
    Article169.R66A11.outer j + (∑ i ∈ range 11, ∑ k ∈ range 8, budget j (3+(8+i)) k)
      ≤ outer j + ∑ i ∈ range 11, Article169.BQ15.amount true j (3+(8+i)) := by
  decide +kernel

private theorem row (hj : j < 4) :
    (∑ i ∈ range 19, price j (3+i)) ≤ outer j := by
  have ht := Article169.R66A11.tail hj
  rw [show 19 = 8+11 by decide,sum_range_add] at ht ⊢
  have h₁ : (∑ i ∈ range 8, price j (3+i)) =
      ∑ i ∈ range 8, Article169.BQ15.amount true j (3+i) :=
    sum_congr rfl fun i hi => by have := mem_range.mp hi; rw [price,ite_eq_right (by omega)]
  rw [h₁]
  simp only [price,show ∀ i : ℕ, 11 ≤ 3+(8+i) by intro i; omega,ite_true]
  linarith only [ht,savings j (mem_range.mpr hj)]

private theorem limits (hi : i < 22) (hi' : 11 ≤ i) (hk : k < 8) :
    0.15175 ≤ (knot i k : ℝ) ∧ (knot i k:ℝ) ≤ knot i (k+1) ∧ (knot i (k+1):ℝ) ≤ 0.2945 := by
  obtain ⟨a,b,c,_⟩ := data i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have t := And.intro ((Rat.cast_le (K:=ℝ)).mpr a) ((Rat.cast_le (K:=ℝ)).mpr c)
  push_cast at t
  exact ⟨t.1,by exact_mod_cast b,t.2⟩

private theorem partition (hn : threshold ≤ N) (hi : i < 22) (hi' : 11 ≤ i)
    (f : ℕ → ℝ) :
    (∑ p ∈ Article169.BQ15.cell N i, f p) = ∑ k ∈ range 8, ∑ p ∈ block N i k, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  let S (x : ℝ) := primes (Cut.z N x)
  have sub {x y : ℝ} (h : x ≤ y) : S x ⊆ S y := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),hp⟩
  let T := fun k ↦ ∑ p ∈ S (knot i k), if ¬p ∣ N then f p else 0
  have eq (k : ℕ) (hk : k ∈ range 8) :
      (∑ p ∈ block N i k, f p) = T (k+1) - T k := by
    rw [block,sum_filter]
    exact sum_sdiff_eq_sub (sub (limits hi hi' (mem_range.mp hk)).2.1)
  rw [sum_congr rfl eq,sum_range_sub,Article169.BQ15.cell,sum_filter]
  unfold T
  rw [show knot i 0 = Article169.BQ15.e i by unfold knot; push_cast; ring,
      show knot i 8 = Article169.BQ15.e (i+1) by unfold knot; push_cast; ring]
  exact sum_sdiff_eq_sub (sub (Article169.BQ15.bounds hi).2.1.le)

private theorem moments (hn : threshold ≤ N) (hi : i < 22) (hi' : 11 ≤ i) (hk : k < 8) :
    (∑ q ∈ block N i k, Z13.a q) ≤ (wt i k : ℝ) ∧
    (span i k:ℝ) - 1/10^12 ≤ (∑ q ∈ block N i k, V04.size N q * Z13.a q) := by
  obtain ⟨ha,hb,_⟩ := limits hi hi' hk
  have ha' : 0.01 ≤ (knot i k:ℝ) := by linarith
  have ha0 : 0 < (knot i k:ℝ) := by linarith
  obtain ⟨_,_,_,hx,hy⟩ := data i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  push_cast at hx' hy'
  constructor
  · refine le_trans ?_ ((BL09.interval_sharp hn ha' hb).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
      have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
    exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)
  · have h := BG03.interval_lower hn ha' hb
    simp only [Z13.a,mul_one_div,V04.size,span,Rat.cast_sub]
    simp_rw [div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ (show (0:ℝ) < log N by linarith only [K15.huge hn])]
    unfold block
    linarith only [h,K15.huge hn]

open private Article169.BQ15.s Article169.BQ15.cap Article169.BQ15.vertex from Route60.Q15

/-- At the left corner, s is slightly greater than three. The certified
upper knot and a horizontal supporting line bound the entire numerator. -/
private theorem upper {s : ℝ} (hp : 0 < s) (hs : s ≤ 3.00023201) :
    buchstabF cBuchstab s ≤ 3.56214525 / s := by
  by_cases h : s ≤ 3
  · rw [buchstabF_on_zero_three _ hp h]
    exact div_le_div_of_nonneg_right (by linarith only [BP15.constant_upper]) hp.le
  have hq : Article169.BQ15.s 0 11 = 3.00023201 ∧
      Article169.BQ15.s 0 11 * Article169.BQ15.cap 0 11 ≤ 3.56214525 := by decide +kernel
  have he := congrArg (fun z : ℚ => (z : ℝ)) hq.1
  have hv := (Rat.cast_le (K:=ℝ)).mpr hq.2
  push_cast at he hv
  have hu : s ≤ (Article169.BQ15.s 0 11:ℝ) := hs.trans_eq he.symm
  have ht := (mul_le_mul_of_nonneg_left
    (Article169.BQ15.vertex (by decide : 0 < 4) (by decide : 11 < 23))
    (hp.trans_le hu).le).trans hv
  have hl : (3:ℝ) * buchstabF cBuchstab 3 ≤ 3.56214525 := by
    rw [buchstabF_on_zero_three _ (by norm_num) le_rfl]
    linarith only [BP15.constant_upper]
  have hn := BQ15.numerator (A:=3.56214525) (B:=0) (by norm_num : (0:ℝ) < 3)
    (le_of_not_ge h) hu (Or.inl (by norm_num)) (by simpa using hl) (by simpa using ht)
  rw [le_div_iff₀ hp,mul_comm]
  simpa using hn

private theorem tangent_bound {x : ℝ} (hj : j < 4) (hi : i < 22)
    (hi' : 11 ≤ i) (hk : k < 8) (hl : 0.15175 ≤ x) (hu : x ≤ 0.2945) :
    Article169.BQ15.value true j i x ≤
      ((intercept j i k:ℝ) + 1/10^10) - (slope j i k:ℝ)*x := by
  obtain ⟨_,hm,he⟩ := signs j (mem_range.mpr hj) i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have hm' : 0 ≤ (slope j i k:ℝ) := by exact_mod_cast hm
  have he' := congrArg (fun z : ℚ => (z:ℝ)) he
  push_cast at he'
  have hlv : 0.394899 ≤ (lev j:ℝ) ∧ (lev j:ℝ) ≤ 0.499899 - 100/1149 := by
    have h : ∀ n ∈ range 4, 0.394899 ≤ lev n ∧ lev n ≤ 0.499899 - 100/1149 := by decide +kernel
    obtain ⟨a,b⟩ := h j (mem_range.mpr hj)
    have a' := (Rat.cast_le (K:=ℝ)).mpr a
    have b' := (Rat.cast_le (K:=ℝ)).mpr b
    push_cast at a' b'
    exact ⟨a',b'⟩
  have hp : 0 < (lev j:ℝ)-x := by linarith
  have hF : Article169.BQ15.F (Article169.BQ15.e j) x ≤ (cap:ℝ)/((lev j:ℝ)-x) := by
    rw [Article169.BQ15.F,← show (lev j:ℝ) = 0.499899 - (Article169.BQ15.e j:ℝ) by
        unfold lev; push_cast; rfl]
    have ht := upper (show 0 < ((lev j:ℝ)-x)*11.49 by positivity)
      (by linarith only [hlv.2,hl])
    unfold cap
    push_cast
    exact ht.trans_eq (by field_simp)
  have main : (0.2945-x)*Article169.BQ15.F (Article169.BQ15.e j) x ≤
      (intercept j i k:ℝ) - (slope j i k:ℝ)*x := by
    refine (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hu)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    unfold intercept
    push_cast
    linarith only [he',mul_nonneg hm' (sq_nonneg (x-(center i k:ℝ)))]
  simp only [Article169.BQ15.value,Article169.BQ15.fee,Article169.BQ15.special,
    show ¬ i < 3 by omega,decide_false,Bool.true_and,Bool.false_eq_true,ite_false]
  linarith only [main,hl]

private theorem repriced (hn : threshold ≤ N) (hj : j < 4) (hi : i < 22) :
    (∑ q ∈ Article169.BQ15.cell N i, Article169.BQ15.value true j i (V04.size N q) * Z13.a q) ≤
      (price j i:ℝ) := by
  unfold price
  split
  · rename_i hi'
    rw [partition hn hi hi',Rat.cast_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hw,hm⟩ := moments hn hi hi' (mem_range.mp hk)
    obtain ⟨ha,hd,_⟩ := signs j (mem_range.mpr hj) i (mem_range.mpr hi) hi' k hk
    have ha' : 0 ≤ (intercept j i k:ℝ) := by exact_mod_cast ha
    have hd' : 0 ≤ (slope j i k:ℝ) := by exact_mod_cast hd
    unfold budget
    push_cast
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hw (by positivity))
      (mul_le_mul_of_nonneg_left hm hd'))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun q hq => ?_
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    obtain ⟨hp,hl,hu⟩ := Article169.BD11.inside (N:=N)
      (a:=(knot i k:ℝ)) (b:=(knot i (k+1):ℝ)) (mem_filter.mp hq).1
    have loc : (knot i k:ℝ) ≤ V04.size N q ∧ V04.size N q ≤ knot i (k+1) := by
      rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),
        ← log_rpow (zero_lt_one.trans hN),← log_rpow (zero_lt_one.trans hN)]
      exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
        log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp hu).le⟩
    obtain ⟨a,_,b⟩ := limits hi hi' (mem_range.mp hk)
    have hq0 : 0 ≤ Z13.a q :=
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (tangent_bound hj hi hi' (mem_range.mp hk)
      (a.trans loc.1) (loc.2.trans b)) hq0
  · exact Article169.BQ15.column true hn hj hi

private def part (j i : ℕ) (x : ℝ) := (price j i:ℝ)/(0.178+x)

private theorem row_tail (hj : j < 4) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ range 19, part j (3+i) x) ≤ (outer j:ℝ)/(0.178+x) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (row hj)
  rw [Rat.cast_sum] at h
  simpa only [part,sum_div] using div_le_div_of_nonneg_right h
    (show 0 ≤ 0.178+x by positivity)

variable {r : ℕ}
private theorem column (hn : threshold ≤ N) (hj : j < 3) (hi : i < 22) (h : ¬ i < 3)
    (hr : r ∈ J12a.band N 0) (hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r)
    (hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ)) :
    (∑ q ∈ Article169.BQ15.cell N i, Article169.R66A11.cost N (Article169.BQ15.label i) r q) ≤
      Article169.BQ15.t j (V04.size N r) * part j i (V04.size N r) +
      (1-Article169.BQ15.t j (V04.size N r)) * part (j+1) i (V04.size N r) := by
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hr0 : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size hr).1
  have h0 := div_le_div_of_nonneg_right (repriced hn (show j < 4 by omega) hi)
    (show 0 ≤ 0.178 + V04.size N r by positivity)
  have h1 := div_le_div_of_nonneg_right (repriced hn (show j+1 < 4 by omega) hi)
    (show 0 ≤ 0.178 + V04.size N r by positivity)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 ht)
    (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv)))
  rw [sum_div,sum_div,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := Article169.BQ15.parent hn hi hq
  have hx := (Article169.BQ15.location hn hq).2.trans (Article169.BQ15.bounds hi).2.2.1
  have hq0 := Article169.BN15.local_pos hn hq'
  have eq : Article169.BQ15.label i = 0 ↔ i < 3 := by unfold Article169.BQ15.label; split <;> omega
  have hne := mt eq.mp h
  have hp := BG01.pay_nonneg N q
  have hf := mul_le_mul_of_nonneg_left (Article169.BQ15.atSize hn hr hq') hp
  have he : Base57.pay N q = Article169.BQ15.fee true i (V04.size N r) (V04.size N q) := by
    simp [Article169.BQ15.fee,Article169.BQ15.special,h,BG01.pay_eq hn (mem_filter.mp hq').1,Base57.y]
  conv_rhs at hf => rw [he]
  have hs := mul_le_mul_of_nonneg_right (hf.trans (Article169.BQ15.interpolate true hj hi hl hu hx)) hq0
  rw [Article169.R66A11.cost,R66A11.fee,ite_eq_right hne]
  simp only [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hs
    (by positivity : 0 ≤ 0.178 + V04.size N r)).trans_eq (by ring)

-- On row j the fractional majorant equals b - d / (0.178+x).
-- The tangent at v leaves the explicit nonnegative remainder m*(x-v)^2
-- after the positive denominator has been cleared.
private def grad (j : ℕ) :=
  (outer (j+1) - outer j) /
    (Article169.BQ15.e (j+1) - Article169.BQ15.e j)
private def m (i : ℕ) : ℚ :=
  let j := i / 16
  (grad j * (0.178 + Article169.BQ15.e j) - outer j) /
    (0.178 + Article169.Side75A14.mid i)^2
private def c (i : ℕ) : ℚ := grad (i/16) - m i * (0.178 + 2 * Article169.Side75A14.mid i)
private def tangentNum (i k : ℕ) :=
  let x := Article169.BQ15.e k
  (0.178 + x) * (c i + m i*x) - m i*(x-Article169.Side75A14.mid i)^2

private theorem mesh : ∀ i ∈ range 48,
    Article169.BQ15.e (i/16) ≤ Article169.Side75A14.edge i ∧ Article169.Side75A14.edge (i+1) ≤ Article169.BQ15.e (i/16+1) ∧
    0 ≤ c i ∧ 0 ≤ m i ∧
    outer (i/16) = tangentNum i (i/16) ∧
    outer (i/16+1) = tangentNum i (i/16+1) := by
  decide +kernel

private def costQ (i : ℕ) : ℚ := c i * Article169.Side75A14.width i + m i * (Article169.Side75A14.spanQ i + 1/10^12)

private theorem tail_numeric : (∑ i ∈ range 48, costQ i) ≤ 0.102527768243014 := by
  decide +kernel

private theorem partner (hn : threshold ≤ N) (hi : i < 48) {r : ℕ}
    (hr : r ∈ Article169.Side75A14.tile N i) :
    (∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (c i:ℝ) + (m i:ℝ) * V04.size N r := by
  let j := i / 16
  have hj : j < 3 := by unfold j; omega
  have h0 := Article169.Side75A14.tile_band hn hi hr
  obtain ⟨l,u,_,hm,hy,hz⟩ := mesh i (mem_range.mpr hi)
  obtain ⟨l',u'⟩ := Article169.Side75A14.gap_bounds hn hi hr
  unfold Article169.Side75A14.gap at l' u'
  unfold Article169.Side75A14.spanQ at u'
  rw [Rat.cast_sub] at u'
  have hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r :=
    ((Rat.cast_le (K := ℝ)).mpr l).trans (sub_nonneg.mp l')
  have hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ) :=
    (sub_le_sub_iff_right _ |>.mp u').trans ((Rat.cast_le (K := ℝ)).mpr u)
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hx : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size h0).1
  rw [Article169.R70A13.partition_tail hn (fun i q => Article169.R66A11.cost N i r q)]
  refine le_trans (sum_le_sum fun i hi => column hn hj
    (show 3+i < 22 by have := mem_range.mp hi; omega) (by omega) h0 hl hu) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (row_tail (show j < 4 by omega) hx) ht)
    (mul_le_mul_of_nonneg_left (row_tail (show j+1 < 4 by omega) hx) (sub_nonneg.mpr hv))).trans ?_
  simp only [← mul_div_assoc,← add_div]
  have h₁ := congrArg (fun z : ℚ => (z : ℝ)) hy
  have h₂ := congrArg (fun z : ℚ => (z : ℝ)) hz
  simp only [tangentNum] at h₁ h₂
  push_cast at h₁ h₂
  exact Article169.Side75A14.tangent ((Rat.cast_le (K := ℝ)).mpr hm) (by positivity)
    (Article169.BQ15.blend hj hl hu).2.2 h₁ h₂

private theorem tile_price (hn : threshold ≤ N) (hi : i < 48) :
    (∑ r ∈ Article169.Side75A14.tile N i, Z13.a r *
      ∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (costQ i : ℝ) := by
  obtain ⟨_,_,hc,hm,_⟩ := mesh i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ c i := by exact_mod_cast hc
  have hm' : (0:ℝ) ≤ m i := by exact_mod_cast hm
  have h1 : (∑ r ∈ Article169.Side75A14.tile N i, V04.size N r * Z13.a r) ≤ (Article169.Side75A14.spanQ i:ℝ) + 1/10^12 := by
    simpa only [V04.size,Z13.a,mul_one_div,Article169.Side75A14.spanQ,Rat.cast_sub] using Article169.Side75A14.moment hn hi
  unfold costQ
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Article169.Side75A14.tile_upper hn hi) hc')
    (mul_le_mul_of_nonneg_left h1 hm'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  refine (mul_le_mul_of_nonneg_left (partner hn hi hr)
    (Article169.BN15.local_pos hn (Article169.Side75A14.tile_band hn hi hr))).trans_eq ?_
  unfold Z13.a
  ring

private theorem model_tail (hn : threshold ≤ N) :
    (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤ 0.102527768243014 := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), Article169.R66A11.cost N (1+i) r q
  have hh : (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N (1+i), Article169.R66A11.model N (1+i) x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) x.2 hr).1
          (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hg (r : ℕ) (hr : r ∈ J12a.band N 0) : 0 ≤ G r := by
    refine mul_nonneg (Article169.BN15.local_pos hn hr) (sum_nonneg fun i hi =>
      sum_nonneg fun q hq => ?_)
    exact mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) q hr).1
      (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1)
      (Article169.BN15.local_pos hn hq)
  have hb := (Rat.cast_le (K := ℝ)).mpr tail_numeric
  rw [Rat.cast_ofScientific,Rat.cast_sum] at hb
  refine hh.trans (le_trans (b := ∑ i ∈ range 48, ∑ r ∈ Article169.Side75A14.tile N i, G r) ?_
    ((sum_le_sum fun _ hi => tile_price hn (mem_range.mp hi)).trans hb))
  have e (i : ℕ) (hi : i ∈ range 48) :
      ∑ p ∈ Article169.Side75A14.tile N i, G p =
        ∑ p ∈ J12a.band N 0, if p ∈ Article169.Side75A14.tile N i then G p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ Article169.Side75A14.tile N i) =
        Article169.Side75A14.tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ Article169.Side75A14.tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := Article169.Side75A14.covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ Article169.Side75A14.tile N i then G p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private theorem combined_model (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.R66A11.model N i z) ≤ 0.139875933648524 := by
  rw [show 16 = 1+15 by decide,sum_range_add,sum_range_one]
  exact (add_le_add (Article169.R70A13.model_zero hn) (model_tail hn)).trans (by norm_num)

theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139875933648524 + 6 * totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.R70A13.compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (combined_model hn) hb) (Article169.R70A13.shared_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04696468242433051 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R70A14.anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.605954250458366 * H N + 0.605954250457760 * (H N / log N) -
      9 * totalErr N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.605954250458366 * H N + 0.605954250457760 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.605954250458366 * H N + 0.605954250457760 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    0.603332843668034 * H N + 0.605954250457760 * (H N / Real.log N) +
      3 * Base58.triples N - 25.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card:ℝ) := by
  unfold Rank70.debit
  linarith only [short_raw hn he, Spill70.mixed hn, R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he, P13.hpos (above hn)]

theorem rank_floor (hn : threshold ≤ N) (he : Even N) :
    0.625832415404204 * H N + 0.628453822193705 * (H N / Real.log N) -
      34.7307399 * totalErr N - Rank70.debit N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks hn he, R71A13.triples_with_log_finer hn he, hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.620392395900917 * H N + 0.628453822193705 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [rank_floor hn he, Reduction74.price hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.660169450850147 * H N + 0.605954250457760 * (H N / Real.log N) -
      (16.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks hn he,hs,Reduction74.price hn he]

end Article169.Next75A14
