import Route60.Pool60

/-! Keep the exponential of Euler's constant paired with the shifted Euler product
through the upper sieve. At the tower cutoff the two normalization factors cancel
before any decimal bound is taken. Retain both charges from Route60.Q06. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.R64A08
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BL02.gamma_le Article169.BL02.tilt Article169.BL02.prod_pos'
  Article169.BL02.mass_bound Article169.BL02.shifted_product Article169.BL02.prodM
  Article169.BL02.fac from Route55.L02
open private Article169.BL10.odd_spec Article169.BL10.c_nonneg Article169.BL10.c_le
  Article169.BL10.correction_bound Article169.BL10.correction from Route55.L10
open private Article169.BD10.cutoff from Route55.D10
open private Article169.BE13.front Article169.BE13.front_mem from Route56.E13
attribute [local irreducible] Article169.BE13.front Mertens52.start Mertens52.eps
variable {N n q r d : ℕ} {t : ℝ}

/-- Use the tilt at a much smaller shift, retaining exp γ on the left.
The proof uses the shifted product of BL02 without evaluating γ. -/
private theorem paired_mertens (hn : 1 ≤ n) (hl : 10^44 ≤ log n) :
    cBuchstab * log n ≤ 2.000000000000000001 * ∏ p ∈ primes n, X02.factor p := by
  let a : ℝ := 1 / 10^22
  have ha : 0 < a := by unfold a; norm_num
  have hp := Article169.BL02.prod_pos' ha.le n
  have hm := Article169.BL02.prod_pos' (le_refl (0:ℝ)) n
  have hL : 0 < log n := by linarith only [hl]
  have hscale := mul_le_mul_of_nonneg_left (Article169.BL02.mass_bound n) ha.le
  have hlog := log_le_log (mul_pos ha hL) hscale
  have hg := Article169.BL02.gamma_le ((mul_pos ha hL).trans_le hscale)
  have h : eulerMascheroniConstant + (-11*a) + log (a * log n) +
      log (Article169.BL02.prodM 0 n) ≤ log (Article169.BL02.prodM a n) := by
    linear_combination hlog + hg + Article169.BL02.tilt ha n
  rw [← exp_le_exp, exp_add, exp_add, exp_add, exp_log (mul_pos ha hL),
    exp_log hm, exp_log hp] at h
  have ht : (n:ℝ)^(-a) ≤ 1 / 10^22 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg]
    have hu : 10^22 ≤ log n * a := by unfold a; linarith only [hl]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlo := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_one_le_exp (-11*a)) (exp_pos eulerMascheroniConstant).le)
      (mul_pos ha hL).le) hm.le).trans h
  have hhi := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (Article169.BL02.shifted_product ha hn)
  have hu := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1 - 1/10^22)).trans hhi
  have heq : Article169.BL02.prodM 0 n = (∏ p ∈ primes n, X02.factor p)⁻¹ := by
    rw [Article169.BL02.prodM, ← prod_inv_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Article169.BL02.fac, sub_zero, rpow_neg_one, X02.factor, inv_inv]
  have hprod : 0 < ∏ p ∈ primes n, X02.factor p :=
    prod_pos fun _ h => zero_lt_one.trans_le (X02.factor_ge (mem_filter.mp h).2)
  suffices cBuchstab * log n * Article169.BL02.prodM 0 n ≤ 2.000000000000000001 by
    rwa [heq, ← div_eq_mul_inv, div_le_iff₀ hprod] at this
  unfold a at hu
  unfold cBuchstab
  linarith only [hu]

/-- Compare a longer prime product to BE13's 10^18 prefix. -/
private theorem paired_euler (hn : 0 < N) (he : Even N) (hq : 10^18 ≤ q) :
    0.999999999999999999 * (Q11.density (q.primesLE.filter fun p => ¬p ∣ N) *
      (∏ p ∈ q.primesLE, X02.factor p)) ≤ 2 * CN N := by
  have sub : Article169.BE13.front ⊆ q.primesLE.erase 2 := by
    intro p hp
    obtain ⟨hl,hpr,ho⟩ := (Article169.BE13.front_mem p).mp hp
    exact mem_erase.mpr ⟨ho.ne', Nat.mem_primesLE.mpr ⟨hl.trans hq,hpr⟩⟩
  have ht : 0.999999999999999999 * (∏ p ∈ q.primesLE.erase 2, cFactor p) ≤ C2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod_of_subset_of_le_one₀ (f:=cFactor) sub
        (fun _ hp => Article169.BL10.c_nonneg (Article169.BL10.odd_spec hp))
        (fun p _ _ => Article169.BL10.c_le p)) (by norm_num)) ?_
    convert BE13.relative using 2
    norm_num
  rw [BL10.euler_identity he (le_trans (by decide) hq), mul_left_comm,
      ← mul_assoc (0.999999999999999999:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul ht (Article169.BL10.correction_bound hn q) ?_
    (le_trans (by norm_num) P13.c2.le)
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast Article169.BL10.odd_spec (mem_filter.mp hp).1
  exact div_nonneg (by linarith) (by linarith)

theorem paired_density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N 0.1249) * (cBuchstab * 0.1249) * log N ≤
      4.000000000000000007 * CN N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  let n := Cut.z N 0.1249
  have hz : 0.1249 * log N ≤ log n := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (Nat.le_ceil _)
  have hl : 10^44 ≤ log n := by linarith only [hz,K15.huge hn]
  have hbig : (1000000000000000001:ℝ) ≤ n := by
    linarith only [hl,log_le_self (Nat.cast_nonneg n)]
  have hq : 1000000000000000001 ≤ n := by exact_mod_cast hbig
  have heul := paired_euler hn' he (q:=n-1) (by omega)
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at heul
  change 0.999999999999999999 * (Q11.density ((primes n).filter fun p => ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at heul
  have hm := (mul_le_mul_of_nonneg_left hz cBuchstab_pos.le).trans
    (paired_mertens (by omega) hl)
  have h := mul_le_mul_of_nonneg_left hm (positive_density he 0.1249).le
  rw [Article169.BD10.cutoff hn (by norm_num : (0.1249:ℝ) ≤ 1)] at h ⊢
  unfold n at heul h
  linarith only [h,heul,Sector.cn N]


open BQ06
open private Article169.BQ06.bv Article169.BQ06.u Article169.BQ06.radius
  Article169.BQ06.lam Article169.BQ06.range_u Article169.BQ06.window
  Article169.BQ06.level Article169.BQ06.weight_pos Article169.BQ06.switch
  Article169.BQ06.price Article169.BQ06.active_price from Route60.Q06
open private Article169.BP06.span Article169.BP06.row_length from Route59.P06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.T17.start_gap from Route54.T17
open private Article169.BN06.short Article169.BN06.in_strip from Route58.N06
open private Article169.BE13.x Article169.BE13.w Article169.BE13.strip_mem
  Article169.BE13.poly Article169.BE13.majorant from Route56.E13

/- The row comparison below specializes the argument of Route60.Q06 to a
10^(-20) presieve and endpoint loss, and a 10^(-19) BV buffer. -/
private theorem pre (hn : threshold ≤ N) :
    T17.pre N 0.1249 ≤ (N:ℝ) ^ (0.00000000000000000001:ℝ) := by
  have hn0 := zero_lt_one.trans (Article169.BG06.large hn)
  have aux (k : ℕ) (hk : 11 ≤ k) : 100000000000 ≤ E 1 k := by
    rw [E_one]
    exact le_trans (by decide : 100000000000 ≤ 10^11) (Nat.pow_le_pow_right (by decide) hk)
  have hs : 100000000000 ≤ Mertens52.start := by
    unfold Mertens52.start
    exact (aux 10000 (by decide)).trans
      ((P20.steps 10000 (by decide)).monotone (by decide : 1 ≤ 2))
  have hlarge : (Mertens52.start:ℝ)^4 ≤ log N := by
    have hth : (1:ℝ) < threshold := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) tower_facts.2.1)
    refine le_trans ?_ (log_le_log (zero_lt_one.trans hth) (Nat.cast_le.mpr hn))
    rw [threshold, E_step 6, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    refine (show (Mertens52.start:ℝ)^4 ≤ E 6 14000 by
      exact_mod_cast Article169.T17.start_gap.le).trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [log_ten_eq]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have hs' : (100000000000:ℝ) ≤ Mertens52.start := by exact_mod_cast hs
  let P := (small N 0.1249).filter (fun p => p < Mertens52.start)
  have hp : ∀ p ∈ P, 0 < (p:ℝ) := fun p h =>
    Nat.cast_pos.mpr (is_prime N 0.1249 p (mem_filter.mp h).1).pos
  have hc : P.card ≤ Mertens52.start := by
    rw [← card_range Mertens52.start]
    exact card_le_card fun p h => mem_range.mpr (mem_filter.mp h).2
  unfold T17.pre
  apply (log_le_log_iff (prod_pos hp) (by positivity)).mp
  rw [log_prod (fun p h => (hp p h).ne'), log_rpow hn0]
  have hsum := sum_le_card_nsmul P (fun p => log p) (Mertens52.start:ℝ) fun p h =>
    (log_le_self (hp p h).le).trans (Nat.cast_le.mpr (mem_filter.mp h).2.le)
  rw [nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (Nat.cast_nonneg _)).trans ?_)
  linarith only [hlarge, sq_nonneg (Mertens52.start:ℝ), mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num) hs' 2) (sq_nonneg (Mertens52.start:ℝ))]

private theorem support (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t)
    (hd : d ∈ BG06.moduli N) (hw : Article169.BQ06.lam t N r d ≠ 0) :
    d ∈ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t + 0.0000000000000000001)⌋₊ := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩
  have h := (T17.coeff_bounds (D := Article169.BQ06.radius t N r) hn (by norm_num : (0:ℝ) < 0.1249) true hd).2 hw
  rw [Article169.BQ06.level hn hr ht, Article169.BQ06.radius] at h
  refine h.le.trans ((mul_le_mul_of_nonneg_right (pre hn) (by positivity)).trans ?_)
  refine le_trans ?_ (rpow_le_rpow (by positivity) (Article169.BP06.row_length hn hr)
    (by linarith only [ht] : 0 ≤ t + 0.0000000000000000001))
  rw [← rpow_add (zero_lt_one.trans (Article169.BG06.large hn)), ← rpow_mul (Nat.cast_nonneg _)]
  change _ ≤ (N:ℝ) ^ (Article169.BQ06.u N r * (t + 0.0000000000000000001))
  apply rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
  linarith only [(Article169.BQ06.range_u hn hr).1]

private theorem density (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) :
    wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) * (t * Article169.BQ06.u N r) ≤
      4.000000000000000008 * CN N / log N := by
  obtain ⟨hl,hu⟩ := Article169.BQ06.window hn hr ht
  have ht0 : 0 < t * Article169.BQ06.u N r := by linarith only [hl]
  have hL := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hs : log (Kernel53.level N 0.1249 (Article169.BQ06.radius t N r)) / log (Core53.z N 0.1249) =
      t * Article169.BQ06.u N r / 0.1249 := by
    rw [Article169.BQ06.level hn hr ht.1, Article169.BQ06.radius, Core53.z, log_rpow hp, log_rpow hp,
      mul_div_mul_right _ _ hL.ne']

  have hf : Kernel53.factor true N 0.1249 (Article169.BQ06.radius t N r) * (t * Article169.BQ06.u N r) ≤
      cBuchstab * 0.1249 + 1 / 10^22 := by
    have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^22)
      (pow_le_pow_right₀ (by norm_num) (by decide : 22 ≤ 9995))
    simp only [Kernel53.factor, ite_true, hs]
    rw [buchstabF_on_zero_three _ (div_pos ht0 (by norm_num)) (by
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [hu]), S12.preGen_error, add_mul,
      show cBuchstab / (t * Article169.BQ06.u N r / 0.1249) * (t * Article169.BQ06.u N r) =
        cBuchstab * 0.1249 by rw [div_div_eq_mul_div, div_mul_cancel₀ _ ht0.ne']]
    exact add_le_add le_rfl ((mul_le_mul heps hu ht0.le (by norm_num)).trans (by norm_num))
  have hd := BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.1249) (by norm_num)
  refine (mul_le_mul_of_nonneg_right
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.1249) (Article169.BQ06.radius t N r)).2 ht0.le).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (positive_density he _).le).trans ?_
  apply (le_div_iff₀ hL).mpr
  linarith only [paired_density hn he,hd,Sector.cn N]

private theorem residual (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (↑(N/r+1 : ℕ) : ℝ) / (1 + log (↑(N/r+1 : ℕ) : ℝ))^135 ≤
      ((N:ℝ)/r) * (0.0000000000000000001 * CN N / log N) := by
  have hl := log_pos (Article169.BG06.large hn)
  have ht := log_le_log (sqrt_pos.mpr (zero_lt_one.trans (Article169.BG06.large hn)))
    (Article169.BG06.scale hr)
  rw [log_sqrt (Nat.cast_nonneg _)] at ht
  have hu : (↑(N/r+1 : ℕ) : ℝ) ≤ 2 * ((N:ℝ) / r) := by
    have hv : 1 ≤ N/r := (row_prime hr).one_le.trans ((Nat.le_div_iff_mul_le
      (row_prime hr).pos).mpr (by simpa [sq] using (mem_filter.mp hr).2.le))
    have hx : (1:ℝ) ≤ (↑(N/r : ℕ) : ℝ) := by exact_mod_cast hv
    push_cast
    linarith only [hx, show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le]
  generalize (↑(N/r+1 : ℕ) : ℝ) = x at ht hu ⊢
  have hx : 1 ≤ 1 + log x := by linarith
  have h2 : 2 * log N ≤ (0.0000000000000000001 * CN N) * (1 + log x)^135 := by
    have hc : 0.000000000000000000065 ≤ 0.0000000000000000001 * CN N := by linarith only [Sector.cn N]
    have hlog : 10^22 ≤ 1 + log x := by linarith only [ht,K15.huge hn]
    refine le_trans ?_ (mul_le_mul hc (pow_le_pow_right₀ hx (by decide : 2 ≤ 135))
      (sq_nonneg _) (by linarith only [hc]))
    linarith only [mul_le_mul_of_nonneg_right hlog (zero_le_one.trans hx),ht,hl]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl]
  exact (mul_le_mul_of_nonneg_right hu hl.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (N:ℝ)/r)])

private theorem error (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t)
    (hb : uniform (t+0.0000000000000000001) (N/r+1)) :
    (∑ q ∈ Icc 1 (N/r), weight N r q) -
      ((N/r : ℕ):ℝ) * wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) ≤
        ((N:ℝ)/r) * (0.0000000000000000001 * CN N / log N) := by
  let x : ℝ := (N/r : ℕ)
  let e (d : ℕ) := F20.psiAP x d (BG06.residue N r d) - x / d.totient
  let A := (BG06.moduli N).filter fun d => Article169.BQ06.lam t N r d ≠ 0
  have hsub : A ⊆ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t+0.0000000000000000001)⌋₊ :=
    fun _ h => support hn hr ht (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  refine (sub_le_sub (Article169.BQ06.switch hn hr t) le_rfl).trans ?_
  calc
    _ = ∑ d ∈ BG06.moduli N, Article169.BQ06.lam t N r d * e d := by
      rw [wDensity, BG06.moduli, modulus, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
      unfold e x
      ring
    _ = ∑ d ∈ A, Article169.BQ06.lam t N r d * e d := (sum_filter_of_ne fun d _ h => left_ne_zero_of_mul h).symm
    _ ≤ ∑ d ∈ A, |e d| := by
      refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=Article169.BQ06.radius t N r) hn
        (by norm_num : (0:ℝ) < 0.1249) true (mem_filter.mp hd).1).1
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) (N/r) (Nat.le_succ _)).trans (residual hn hr))

private theorem mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.0000000000000000001) (N/r+1)) :
    (∑ q ∈ Icc 1 (N/r), weight N r q) * (t * Article169.BQ06.u N r) ≤
      4.0000000000000000081 * (((N:ℝ)/r) * (CN N / log N)) := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  obtain ⟨h1,h2⟩ := Article169.BQ06.window hn hr ht
  have hu := mul_le_mul_of_nonneg_right
    (show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le)
    (by positivity : 0 ≤ 4.000000000000000008 * CN N / log N)
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (error hn hr ht.1 hb))
    (show 0 ≤ t * Article169.BQ06.u N r by linarith only [h1])).trans ?_
  rw [add_mul, mul_assoc (↑(N/r : ℕ) : ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (show t * Article169.BQ06.u N r ≤ 1 by linarith only [h2]) (by positivity))
    ((mul_le_mul_of_nonneg_left (density hn he hr ht) (Nat.cast_nonneg _)).trans hu)).trans ?_
  exact le_of_eq (by ring)

private def y (N r : ℕ) : ℝ := (N:ℝ) ^ (0.99999999999999999999:ℝ) / r

private theorem logs (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log (y N r) = (Article169.BQ06.u N r - 0.00000000000000000001) * log N ∧
    log ((N:ℝ)/r) = Article169.BQ06.u N r * log N := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [y, log_div (by positivity) hpr.ne', log_rpow hp, log_div hp.ne' hpr.ne',
    Article169.BQ06.u, Article169.BP06.span, Article169.BE13.x, sub_add_cancel, sub_mul, sub_mul, one_mul,
    div_mul_cancel₀ _ (log_pos (Article169.BG06.large hn)).ne']
  exact ⟨by ring,rfl⟩

private theorem logbounds (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0.99999999999999999998 * Article169.BQ06.u N r * log N ≤ log (y N r) ∧ log (y N r) ≤ log ((N:ℝ)/r) := by
  rw [(logs hn hr).1, (logs hn hr).2]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (log_pos (Article169.BG06.large hn)).le <;>
    linarith only [(Article169.BQ06.range_u hn hr).1]

private theorem logpos (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0 < log (y N r) := by
  rw [(logs hn hr).1]
  exact mul_pos (by linarith only [(Article169.BQ06.range_u hn hr).1]) (log_pos (Article169.BG06.large hn))

/-- The two discarded intervals have a common power saving independent of the row. -/
private theorem ends (hn : threshold ≤ N) :
    (∑ r ∈ BE13.active N, 2 * y N r) ≤ H N / 10^100 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  let a := 0.00000000000000000001 * log N
  have hpow := pow_div_factorial_le_exp a (by unfold a; positivity) 3
  norm_num [Nat.factorial] at hpow
  have hg : 10^101 * log N ^ 2 ≤ exp a := by
    refine le_trans ?_ hpow
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) (sq_nonneg (log N)),sq_nonneg (log N)]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ht : (N:ℝ)^(0.99999999999999999999:ℝ) ≤ H N / 10^100 := by
    rw [rpow_def_of_pos hp,show log N * 0.99999999999999999999 = log N - a by unfold a; ring,
      exp_sub,exp_log hp,H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hg hcn.le,
      mul_le_mul_of_nonneg_right (Sector.cn N).le (sq_nonneg (log N)),sq_nonneg (log N)]
  have hs : BE13.active N ⊆ rows N := filter_subset _ _
  have hrec : ∑ r ∈ BE13.active N, 1 / (r:ℝ) ≤ 0.1942 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (BG06.reciprocal hn)
  calc
    _ = 2 * (N:ℝ) ^ (0.99999999999999999999:ℝ) * (∑ r ∈ BE13.active N, 1 / (r:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by unfold y; ring
    _ ≤ 2 * (N:ℝ) ^ (0.99999999999999999999:ℝ) * 0.1942 :=
      mul_le_mul_of_nonneg_left hrec (by positivity)
    _ ≤ _ := by linarith only [ht, P13.hpos (above hn)]

/-- Only pairs in Q need the small-coordinate exceptions. All remaining mass is kept. -/
private theorem compare (hn : threshold ≤ N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) + extra N r ≤
      (∑ q ∈ Icc 1 (N/r), weight N r q) / log (y N r) + 2 * y N r := by
  have hl := logpos hn hr
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hy : 0 < y N r := by unfold y; positivity
  have hz : (N:ℝ) ^ (0.1249:ℝ) < y N r := by
    rw [← log_lt_log_iff (by positivity) hy, log_rpow hp, (logs hn hr).1]
    exact mul_lt_mul_of_pos_right (by linarith only [(Article169.BQ06.range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have hpoint (q : ℕ) (hq : q ∈ Q16.Q N r) :
      (1:ℝ) ≤ weight N r q / log (y N r) + (if (q:ℝ) ≤ y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ y N r then 1 else 0) := by
    have hnq := div_nonneg (Article169.BQ06.weight_pos N r q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨hprime,_,_,hval,_⟩ := mem_filter.mp hq
    have hs : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      exact ((S10.small_lt_z hn h).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hval).mp hdiv))
    rw [add_zero,add_zero,one_le_div hl,BQ06.weight,hs,mul_one,
      vonMangoldt_apply_prime (mem_filter.mp hprime).2]
    exact (log_lt_log hy (lt_of_not_ge h1)).le
  have hq := Article169.BN06.short (s := Q16.Q N r) (f := fun q => q)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos) (fun _ _ _ _ h => h) hy.le
  have hv := Article169.BN06.short (s := Q16.Q N r) (f := fun q => N-r*q)
    (fun _ h => (mem_filter.mp h).2.2.2.1.pos) (by
      intro a ha b hb heq
      have ha' := (mem_filter.mp (show a ∈ Q16.Q N r from ha)).2.2.1
      have hb' := (mem_filter.mp (show b ∈ Q16.Q N r from hb)).2.2.1
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hsub : Q16.Q N r ⊆ Icc 1 (N/r) := by
    intro q h
    obtain ⟨hpr,_,hlt,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_filter.mp hpr).2.pos,
      (Nat.le_div_iff_mul_le (row_prime hr).pos).mpr ((Nat.mul_comm q r).le.trans hlt.le)⟩
  have hh := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, ← sum_div] at hh
  have hx : extra N r ≤ (∑ q ∈ Icc 1 (N/r) \ Q16.Q N r, weight N r q) / log (y N r) :=
    div_le_div_of_nonneg_left (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q) hl (logbounds hn hr).2
  rw [← sum_sdiff hsub, add_div]
  linarith only [hh,hx,hq,hv]

/-- Local estimate before summation. The row charge may be multiplied by
any nonnegative function of r without modifying the distribution input. -/
theorem row_charge (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.0000000000000000001) (N/r+1)) :
    (((Q16.Q N r).card:ℝ) + extra N r - 2 * ((N:ℝ)^ (0.99999999999999999999:ℝ) / r)) *
      (t * log ((N:ℝ)/r)^2) ≤ 4.000000000000000009 * (((N:ℝ)/r) * CN N) := by
  let D := (∑ q ∈ Icc 1 (N/r), weight N r q) / log (y N r)
  let A := ((N:ℝ)/r) * CN N
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have htu : 0 ≤ t * Article169.BQ06.u N r := by linarith only [(Article169.BQ06.window hn hr ht).1]
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := div_nonneg (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q) (logpos hn hr).le
  have h : D * (0.99999999999999999998 * Article169.BQ06.u N r * log N) * (t * Article169.BQ06.u N r) ≤
      4.0000000000000000081 * (((N:ℝ)/r) * (CN N / log N)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logbounds hn hr).1 hd) htu).trans ?_
    rw [show D * log (y N r) = (∑ q ∈ Icc 1 (N/r), weight N r q)
      from div_mul_cancel₀ _ (logpos hn hr).ne']
    exact mass hn he hr ht hb
  have hh := mul_le_mul_of_nonneg_right h hl.le
  rw [mul_assoc (4.0000000000000000081:ℝ),mul_assoc ((N:ℝ)/r), div_mul_cancel₀ _ hl.ne'] at hh
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (compare hn hr))
    (by positivity : 0 ≤ t * log ((N:ℝ)/r)^2)).trans ?_
  rw [(logs hn hr).2]
  change D * (t * (Article169.BQ06.u N r * log N)^2) ≤ 4.000000000000000009 * A
  change _ ≤ 4.0000000000000000081 * A at hh
  linarith only [hh,ha]



/-- Exact cost of the active rows before replacing their kernel by BE13.poly. -/
def rowCost (N r : ℕ) : ℝ := 1 / ((r:ℝ) * (1 - log r / log N)^2)

def unused (N : ℕ) : ℝ := 0.656679801085919 - ∑ r ∈ BE13.active N, rowCost N r

private theorem cost_eq (N r : ℕ) :
    rowCost N r = 1 / ((r:ℝ) * Article169.BQ06.u N r ^ 2) := by
  rw [rowCost, Article169.BQ06.u, Article169.BP06.span, Article169.BE13.x, sub_add_cancel]

theorem unused_nonneg (hn : threshold ≤ N) : 0 ≤ unused N := by
  apply sub_nonneg.mpr
  refine le_trans (sum_le_sum ?_) (Article169.BQ06.active_price hn)
  intro r hr
  have hh := (mem_filter.mp hr).1
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hh).pos
  have hu : 0 < Article169.BQ06.u N r := by linarith only [(Article169.BQ06.range_u hn hh).1]
  have hx := Article169.BE13.strip_mem hn (Article169.BN06.in_strip hh)
  have hw : Article169.BE13.w N r = (Article169.BE13.x N r + 0.41175) / r := by
    rw [Article169.BE13.w, Article169.BE13.x, sub_add_cancel]
    ring
  have hm : 1 ≤ (Article169.BE13.x N r + 0.41175) * Article169.BQ06.u N r ^ 2 *
      Article169.BE13.poly (Article169.BE13.x N r) := Article169.BE13.majorant hx
  rw [cost_eq, Article169.BQ06.price, hw, div_le_iff₀ (by positivity)]
  refine hm.trans_eq ?_
  field_simp

private theorem quote {k : ℝ} (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.0000000000000000001) (N/r+1))
    (hk : 4.000000000000000009 ≤ k * t) :
    ((Q16.Q N r).card:ℝ) + BQ06.extra N r ≤ k * H N * rowCost N r + 2 * y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp : 0 < log ((N:ℝ)/r) := (logpos hn hr).trans_le (logbounds hn hr).2
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hu : 0 < Article169.BQ06.u N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  apply sub_le_iff_le_add.mp
  apply le_of_mul_le_mul_right _ (show 0 < t * log ((N:ℝ)/r)^2 by positivity)
  refine (row_charge hn he hr ht hb).trans ?_
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ((N:ℝ)/r) * CN N)).trans_eq ?_
  rw [cost_eq, (logs hn hr).2, H]
  field_simp

/-- The unspent kernel bound receives a coefficient of at least eight throughout
the BV range. This form keeps the two original charges as well. -/
theorem charged (hn : threshold ≤ N) (he : Even N) (ht : 0.49 ≤ t ∧ t ≤ 0.5)
    (hb : ∀ r ∈ BE13.active N, uniform (t+0.0000000000000000001) (N/r+1)) :
    (OffDiagonal.count N : ℝ) + BQ06.credit N + (Q06.diagonal N).card + 8 * unused N * H N ≤
      (4.000000000000000009 / t * 0.656679801085919 + 3 / 10^100) * H N := by
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp := P13.hpos (above hn)
  let k : ℝ := 4.000000000000000009 / t
  have hk : 4.000000000000000009 ≤ k * t := (div_mul_cancel₀ _ ht0.ne').symm.le
  have hh := sum_le_sum (s := BE13.active N) fun r hr =>
    quote hn he (mem_filter.mp hr).1 ht (hb r hr) hk
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hh
  have hs := sum_filter_add_sum_filter_not (rows N)
    (fun r : ℕ => log r / log N ≤ 0.411764013840016) (fun r => ((Q16.Q N r).card:ℝ))
  change (∑ r ∈ BE13.smallRows N, ((Q16.Q N r).card:ℝ)) +
    (∑ r ∈ BE13.active N, ((Q16.Q N r).card:ℝ)) = _ at hs
  have hk8 : 8 ≤ k := (le_div_iff₀ ht0).mpr (by linarith only [ht.2])
  have hz := mul_le_mul_of_nonneg_right hk8 (mul_nonneg (unused_nonneg hn) hp.le)
  rw [count_eq, Nat.cast_sum, ← hs, BQ06.credit]
  unfold unused at hz ⊢
  unfold k at hh hz
  linarith only [hh,hz,ends hn,BE13.short_pairs hn,Q06.bound hn]

/-- At the original finite distribution level the same improvement applies. -/
theorem finite (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ BE13.active N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) + BQ06.credit N + (Q06.diagonal N).card + 8 * unused N * H N ≤
      5.254489306548661746 * H N := by
  have hu : ∀ r ∈ BE13.active N, uniform (0.4998999999999999999+0.0000000000000000001) (N/r+1) := by
    rw [show (0.4998999999999999999:ℝ)+0.0000000000000000001 = 0.4999 by norm_num]
    exact hb
  exact (charged hn he (t:=0.4998999999999999999) (by norm_num) hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Unconditional for all sufficiently large even N, using BV strictly below 1/2. -/
theorem eventual_charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + BQ06.credit N + (Q06.diagonal N).card + 8 * unused N * H N ≤
      5.253438408687352014 * H N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Article169.BQ06.bv (by norm_num : (0.4999999999999999998:ℝ)+0.0000000000000000001 < 0.5))
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop (m^2)] with N hn hN he
  have hu : ∀ r ∈ BE13.active N, uniform (0.4999999999999999998+0.0000000000000000001) (N/r+1) := by
    intro r hr
    have hs : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
    exact hm _ (Nat.cast_le.mp (hs.trans (Article169.BG06.scale (mem_filter.mp hr).1)))
  exact (charged hn he (t:=0.4999999999999999998) (by norm_num) hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.253438408687352014 * H N ∧
    (Sector.highB N : ℝ) ≤ 5.253438408687352014 * H N := by
  filter_upwards [eventually_ge_atTop threshold,eventual_charged] with N hn h he
  have hb : (Sector.highB N : ℝ) ≤ (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  have hu := mul_nonneg (unused_nonneg hn) (P13.hpos (above hn)).le
  constructor <;> linarith only [hb,h he,hu,BQ06.credit_nonneg hn,Nat.cast_nonneg (α:=ℝ) (Q06.diagonal N).card]

/-- The remaining sufficient balance for the first Pool60 branch. -/
theorem without_off : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 33.649514130102336252 * H N ≤ J07a.credit N + V17.saving N +
      5.3207547 * Third58.refund N + 18 * (BQ06.credit N + (Q06.diagonal N).card + 8 * unused N * H N) →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [eventually_ge_atTop threshold, Prefix54.eventual, eventual_charged]
    with N hn hb hc he h
  apply Pool60.count hn he hb
  unfold Sharp54.bill
  linarith only [h,hc he]

#print axioms paired_density
#print axioms unused_nonneg
#print axioms finite
#print axioms eventual_charged
#print axioms eventual
#print axioms without_off
end Article169.R64A08
