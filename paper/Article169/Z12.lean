import Article169.V12

/-! A periodic factorial inequality with five corrections at smaller arguments. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Z12
open Sift Real Chebyshev Finset Moment Joint
open ArithmeticFunction hiding log id

private def T (x : ℝ) : ℝ := ∑ i ∈ Ioc 0 ⌊x⌋₊, log i

/-- Count multiples in the divisor expansion of the logarithm. -/
private theorem triangular {m N : ℕ} (hm : m ≤ N) :
    (∑ i ∈ Ioc 0 m, log i) = ∑ d ∈ Ioc 0 N, ((m / d : ℕ) : ℝ) * Λ d := by
  calc
    _ = ∑ i ∈ range m, log ((i : ℝ) + 1) := by
      rw [sum_log_eq_log_factorial, sum_log_add_one_eq_log_factorial]
    _ = ∑ i ∈ range m, ∑ d ∈ Ioc 0 N, if d ∣ i + 1 then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have he : (Ioc 0 N).filter (fun d => d ∣ i + 1) = (i+1).divisors := by
        ext d
        simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
        refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨?_, ?_⟩, h.1⟩⟩
        · exact Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _)
        · exact (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans
            ((Nat.succ_le_of_lt (mem_range.mp hi)).trans hm)
      rw [← sum_filter, he, vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

private theorem scaled (x : ℝ) (k : ℕ) :
    T (x / k) = ∑ d ∈ Ioc 0 ⌊x⌋₊, ((⌊x⌋₊ / d / k : ℕ) : ℝ) * Λ d := by
  rw [T, Nat.floor_div_natCast, triangular (Nat.div_le_self _ k)]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d]

private def hit (q k : ℕ) : ℕ := if k ≤ q then 1 else 0

private theorem cut (x : ℝ) (k : ℕ) (hk : 0 < k) :
    psi (x / k) = ∑ d ∈ Ioc 0 ⌊x⌋₊, (hit (⌊x⌋₊ / d) k : ℝ) * Λ d := by
  rw [psi, Nat.floor_div_natCast]
  have e : Ioc 0 (⌊x⌋₊ / k) = (Ioc 0 ⌊x⌋₊).filter (fun d => k ≤ ⌊x⌋₊ / d) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    by_cases hd : 0 < d
    · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm k d, ← Nat.le_div_iff_mul_le hk]
      exact ⟨fun h => ⟨⟨hd, h.2.trans (Nat.div_le_self _ _)⟩, h.2⟩, fun h => ⟨hd, h.2⟩⟩
    · simp [hd]
  rw [e, sum_filter]
  simp [hit, ite_mul]

private def posPart (q : ℕ) := 2*q + 2*(q/6) + q/21 + q/210
private def negPart (q : ℕ) := 2*(q/2) + 2*(q/3) + 2*(q/5) + 2*(q/7) + q/42 + q/105

/-- Check one period, keeping the initial jumps of the correction. -/
private theorem table : ∀ q : Fin 210,
    posPart q + (2 * hit q 14 + hit q 20) ≤
      negPart q + (2 + 2 * hit q 13 + 2 * hit q 19 + hit q 67) := by
  decide +kernel

private theorem weight (q : ℕ) :
    posPart q + (2 * hit q 14 + hit q 20) ≤
      negPart q + (2 + 2 * hit q 13 + 2 * hit q 19 + hit q 67) := by
  by_cases h : q < 210
  · exact table ⟨q,h⟩
  have e : ∀ n : ℕ, posPart n ≤ negPart n + 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 210
      · have ht := table ⟨n, hn⟩
        simp only [hit] at ht
        split_ifs at ht <;> omega
      · have hi := ih (n-210) (by omega)
        have hp : posPart n = posPart (n-210) + 501 := by unfold posPart; omega
        have hm : negPart n = negPart (n-210) + 501 := by unfold negPart; omega
        omega
  have hq := e q
  simp only [hit, ite_eq_left (show 14 ≤ q by omega), ite_eq_left (show 20 ≤ q by omega),
    ite_eq_left (show 13 ≤ q by omega), ite_eq_left (show 19 ≤ q by omega), ite_eq_left (show 67 ≤ q by omega)]
  omega

/-- The periodic inequality summed against the nonnegative Mangoldt function. -/
private theorem corrected (x : ℝ) :
    2*T x + 2*T (x/6) + T (x/21) + T (x/210) + (2*psi (x/14) + psi (x/20)) ≤
      2*T (x/2) + 2*T (x/3) + 2*T (x/5) + 2*T (x/7) + T (x/42) + T (x/105) +
        (2*psi x + 2*psi (x/13) + 2*psi (x/19) + psi (x/67)) := by
  have a := scaled x 1
  have b := scaled x 2
  have c := scaled x 3
  have d := scaled x 5
  have e := scaled x 6
  have f := scaled x 7
  have g := scaled x 21
  have j := scaled x 42
  have l := scaled x 105
  have m := scaled x 210
  have r := cut x 14 (by decide)
  have s := cut x 20 (by decide)
  have t := cut x 13 (by decide)
  have u := cut x 19 (by decide)
  have v := cut x 67 (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, Nat.div_one] at a b c d e f g j l m r s t u v
  rw [a,b,c,d,e,f,g,j,l,m,r,s,t,u,v,psi]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw := Nat.cast_le (α := ℝ) |>.mpr (weight (⌊x⌋₊ / i))
  simpa only [posPart, negPart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hw (vonMangoldt_nonneg (n := i))

/-- The five-term weight covers the first five quotients and quotients seven to nine. -/
private theorem cover (x : ℝ) :
    psi x + T (x/2) + T (x/3) + T (x/5) + psi (x/7) ≤
      T x + T (x/30) + psi (x/6) + psi (x/10) := by
  have a := scaled x 1
  have b := scaled x 2
  have c := scaled x 3
  have d := scaled x 5
  have e := scaled x 30
  have f := cut x 6 (by decide)
  have g := cut x 7 (by decide)
  have j := cut x 10 (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, Nat.div_one] at a b c d e f g j
  rw [a,b,c,d,e,f,g,j,psi]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hq := (Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1).mpr
    (show 1*i ≤ ⌊x⌋₊ by simpa using (mem_Ioc.mp hi).2)
  have hw (q : ℕ) (hq : 1 ≤ q) :
      1 + q/2 + q/3 + q/5 + hit q 7 ≤ q + q/30 + hit q 6 + hit q 10 := by
    unfold hit
    split_ifs <;> omega
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hw _ hq)) (vonMangoldt_nonneg (n := i))

/-- Bounds for a factorial sum on a smaller scale, with a common error. -/
private theorem factorial_bounds {x k : ℝ} (hk : 1 ≤ k) (hx : k ≤ x) :
    x/k * (log x - log k) - x/k - log x ≤ T (x/k) ∧
      T (x/k) ≤ x/k * (log x - log k) - x/k + log x + 1 := by
  have hk' : 0 < k := by linarith
  have hx' : 0 < x := hk'.trans_le hx
  have h : 1 ≤ x/k := (one_le_div hk').mpr hx
  have hl := log_le_log (div_pos hx' hk') (div_le_self hx'.le hk)
  rw [← log_div hx'.ne' hk'.ne']
  unfold T
  constructor <;> linarith only [hl, le_sum_log h, sum_log_le h]

private theorem constants :
    (14 * log 2 + 9 * log 3 + 5 * log 5) / 30 ≤ 9214/10000 ∧
    19908/10000 ≤ (144 * log 2 + 66 * log 3 + 85 * log 5 + 56 * log 7) / 210 := by
  have a := log_le_sub_one_of_pos (show (0:ℝ) < (3:ℝ)^12 / (2:ℝ)^19 by positivity)
  have b := log_le_sub_one_of_pos (show (0:ℝ) < (5:ℝ)^28 / (2:ℝ)^65 by positivity)
  have c := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)^19 / (3:ℝ)^12 by positivity)
  have d := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)^65 / (5:ℝ)^28 by positivity)
  have e := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)^14 / (7:ℝ)^5 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at a b c d e
  norm_num at a b c d e
  constructor
  · linarith only [a,b,log_two_lt_d9]
  · linarith only [c,d,e,log_two_gt_d9]

private theorem lower_real {x : ℝ} (hx : 30 ≤ x) :
    92129/100000 * x - 5*log x - 2 ≤ psi x := by
  have h : 30 ≤ ⌊x⌋₊ := (Nat.le_floor (by exact_mod_cast hx))
  have hh : (30 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
  have hl := log_le_log (show (0:ℝ) < ⌊x⌋₊ by linarith only [hh])
    (Nat.floor_le (show 0 ≤ x by linarith only [hx]))
  rw [psi_eq_psi_coe_floor x]
  linarith only [V12.psi_lower h, Nat.lt_floor_add_one x, hl, hh]

private theorem upper_step {x : ℝ} (hx : 210 ≤ x) :
    psi x ≤ (9214/10000 - 92129/100000/7)*x + psi (x/6) + psi (x/10) +
      10*log x + 4 := by
  have a := (factorial_bounds (k := 1) le_rfl (show 1 ≤ x by linarith)).2
  simp only [log_one, div_one, sub_zero] at a
  have b := (factorial_bounds (k := 30) (by norm_num) (show 30 ≤ x by linarith)).2
  have c := (factorial_bounds (k := 2) (by norm_num) (show 2 ≤ x by linarith)).1
  have d := (factorial_bounds (k := 3) (by norm_num) (show 3 ≤ x by linarith)).1
  have e := (factorial_bounds (k := 5) (by norm_num) (show 5 ≤ x by linarith)).1
  have ht : log 30 = log 2 + log 3 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [ht] at b
  have h₀ : 0 ≤ x := by linarith only [hx]
  have f := lower_real (show 30 ≤ x/7 by linarith only [hx])
  have g := log_le_log (show 0 < x/7 by linarith only [hx]) (show x/7 ≤ x by linarith only [hx])
  linarith only [a,b,c,d,e,f,g,cover x,mul_le_mul_of_nonneg_right constants.1 h₀]

private theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  linarith only [h]

/-- The second covered interval improves the upper coefficient. -/
theorem psi_upper {x : ℝ} (hx : 0 ≤ x) :
    psi x ≤ 1077/1000 * x + 200 * √x := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ n → psi y ≤ 1077/1000 * y + 200 * √y from
    this ⌈x⌉₊ x hx (Nat.le_ceil x)
  intro n
  induction n with
  | zero =>
    intro y hy hle
    rw [show y = 0 by simpa using le_antisymm hle hy]
    simp
  | succ n ih =>
    intro y hy hle
    push_cast at hle
    by_cases h : 210 ≤ y
    · have ha := ih (y/6) (by positivity) (by linarith only [h,hle])
      have hb := ih (y/10) (by positivity) (by linarith only [h,hle])
      have h₆ : √(y/6) ≤ √y/2 := by
        rw [sqrt_div hy]
        exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by norm_num)
          (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      have h₁₀ : √(y/10) ≤ √y/3 := by
        rw [sqrt_div hy]
        exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by norm_num)
          (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      have h₁ : 1 ≤ √y := by rw [le_sqrt (by norm_num) hy]; linarith only [h]
      linarith only [ha,hb,h₆,h₁₀,h₁,upper_step h,hy,
        log_sqrt_bound (show 0 < y by linarith only [h])]
    · have ht : √y ≤ 15 := by rw [sqrt_le_iff]; constructor <;> linarith only [h]
      have he := mul_le_mul_of_nonneg_right ht (sqrt_nonneg y)
      rw [mul_self_sqrt hy] at he
      have hl : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
        norm_num
        linarith only [log_two_lt_d9]
      linarith only [psi_le_const_mul_self hy, mul_le_mul_of_nonneg_right hl hy,
        he, sqrt_nonneg y, hy]

/-- Cancel the terms in x log x. The remaining logarithms have coefficients
144, 66, 85 and 56 after multiplication by 210. -/
private theorem main_step {x : ℝ} (hx : 210 ≤ x) :
    19908/10000*x + 2*psi (x/14) + psi (x/20) ≤ 2*psi x +
      1077/1000*(2/13 + 2/19 + 1/67)*x + 1050*√x := by
  have hp : 0 < x := by linarith only [hx]
  have a := (factorial_bounds (k := 1) le_rfl (show 1 ≤ x by linarith only [hx])).1
  simp only [log_one, div_one, sub_zero] at a
  have b := (factorial_bounds (k := 6) (by norm_num) (show 6 ≤ x by linarith only [hx])).1
  have c := (factorial_bounds (k := 21) (by norm_num) (show 21 ≤ x by linarith only [hx])).1
  have d := (factorial_bounds (k := 210) (by norm_num) hx).1
  have e := (factorial_bounds (k := 2) (by norm_num) (show 2 ≤ x by linarith only [hx])).2
  have f := (factorial_bounds (k := 3) (by norm_num) (show 3 ≤ x by linarith only [hx])).2
  have g := (factorial_bounds (k := 5) (by norm_num) (show 5 ≤ x by linarith only [hx])).2
  have j := (factorial_bounds (k := 7) (by norm_num) (show 7 ≤ x by linarith only [hx])).2
  have l := (factorial_bounds (k := 42) (by norm_num) (show 42 ≤ x by linarith only [hx])).2
  have m := (factorial_bounds (k := 105) (by norm_num) (show 105 ≤ x by linarith only [hx])).2
  have h₆ : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h₂₁ : log 21 = log 3 + log 7 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h₄₂ : log 42 = log 2 + log 21 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h₁₀₅ : log 105 = log 5 + log 21 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h₂₁₀ : log 210 = log 2 + log 105 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h₆] at b
  rw [h₂₁] at c
  rw [h₂₁₀,h₁₀₅,h₂₁] at d
  rw [h₄₂,h₂₁] at l
  rw [h₁₀₅,h₂₁] at m
  have hu (k : ℝ) (hk : 1 ≤ k) : psi (x/k) ≤ 1077/1000*(x/k) + 200*√x := by
    have hk' : 0 < k := by linarith only [hk]
    exact (psi_upper (div_nonneg hp.le hk'.le)).trans (by
      gcongr
      exact div_le_self hp.le hk)
  have h₁ : 1 ≤ √x := by rw [le_sqrt (by norm_num) hp.le]; linarith only [hx]
  linarith only [a,b,c,d,e,f,g,j,l,m,corrected x,mul_le_mul_of_nonneg_right constants.2 hp.le,
    hu 13 (by norm_num),hu 19 (by norm_num),hu 67 (by norm_num),log_sqrt_bound hp,h₁]

/-- Close the two positive corrections by induction, including small arguments. -/
theorem psi_lower {x : ℝ} (hx : 0 ≤ x) :
    93831/100000 * x - 1000 * √x ≤ psi x := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ n → 93831/100000 * y - 1000 * √y ≤ psi y from
    this ⌈x⌉₊ x hx (Nat.le_ceil x)
  intro n
  induction n with
  | zero =>
    intro y hy hle
    rw [show y = 0 by simpa using le_antisymm hle hy]
    simp
  | succ n ih =>
    intro y hy hle
    push_cast at hle
    by_cases h : 210 ≤ y
    · have ha := ih (y/14) (by positivity) (by linarith only [h,hle])
      have hb := ih (y/20) (by positivity) (by linarith only [h,hle])
      have h₁₄ : √(y/14) ≤ √y/3 := by
        rw [sqrt_div hy]
        exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by norm_num)
          (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      have h₂₀ : √(y/20) ≤ √y/4 := by
        rw [sqrt_div hy]
        exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by norm_num)
          (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      linarith only [ha,hb,h₁₄,h₂₀,main_step h,hy,sqrt_nonneg y]
    · have ht : √y ≤ 15 := by rw [sqrt_le_iff]; constructor <;> linarith only [h]
      have he := mul_le_mul_of_nonneg_right ht (sqrt_nonneg y)
      rw [mul_self_sqrt hy] at he
      linarith only [psi_nonneg y,he,sqrt_nonneg y,hy]

/-- A constant error suffices after a small increase in the upper coefficient. -/
theorem theta_upper {x : ℝ} (hx : 0 ≤ x) :
    theta x ≤ 108/100*x + 10^7/3 := by
  have hs := sq_nonneg (3*√x - 100000)
  rw [sub_sq, mul_pow, sq_sqrt hx] at hs
  linarith only [theta_le_psi x, psi_upper hx, hs]

/-- An unconditional lower bound for the unsifted pool, without a parity condition. -/
theorem pool_lower {N : ℕ} (hn : threshold ≤ N) :
    (9383 : ℝ) / 10000 * N / log N < ((pool N).card : ℝ) := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hl)
  have he := pow_div_factorial_le_exp (log N / 2) (by positivity) 3
  rw [← log_sqrt hp.le, exp_log (sqrt_pos.mpr hp)] at he
  norm_num [Nat.factorial, log_sqrt hp.le] at he
  have hs : 10^10 + 3 * (log N)^2 ≤ √(N : ℝ) := by
    linarith only [he, mul_le_mul_of_nonneg_right ht (sq_nonneg (log N)),
      sq_nonneg (log N - 1),ht]
  have hm := mul_le_mul_of_nonneg_right
    (show (10:ℝ)^10 ≤ √(N : ℝ) by linarith only [hs,sq_nonneg (log N)]) (sqrt_nonneg (N : ℝ))
  rw [mul_self_sqrt hp.le] at hm
  have hc := (U05.count_le hn).trans (add_le_add_right (min_le_right _ _) _)
  rw [div_lt_iff₀ hl]
  linarith only [psi_lower hp.le, psi_le_primeCounting_mul_log N,
    mul_le_mul_of_nonneg_right hc hl.le,hm,hs,ht,sq_nonneg (log N - 1)]

/-- Combine the new pool coefficient with the sharp density bound. -/
theorem principal_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (1559904 : ℝ) / 10000 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h₁ := mul_le_mul_of_nonneg_left (sharp_density hn he)
    (show 0 ≤ (9383 : ℝ) / 10000 * N / log N by positivity)
  have h₂ := mul_lt_mul_of_pos_right (pool_lower hn) (positive_density he ordinary)
  have hid : (9383 : ℝ) / 10000 * N / log N * (9236/1000 * CN N / log N) =
      9383/10000 * (9236/1000 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁, h₂, hid, P13.hpos (above hn)]

/-- A sufficient signed deficit bound for the pooled sieve. -/
theorem pooled_of_deficit {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : deficit N ≤ (61644/1000 + 18*er) * H N) : Pooled N er := by
  apply (criterion N er).mpr
  have hr : R < (943464 : ℝ) / 10000 := by norm_num [R]
  linarith only [h, principal_lower hn he, mul_lt_mul_of_pos_right hr (P13.hpos (above hn))]

end Article169.Z12
