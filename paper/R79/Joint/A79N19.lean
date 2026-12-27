import Close78

/-! Relative Euler bound with the actual sieve cutoff, higher level,
and a signed progression error for the two sorted half-rows.
Uses the product method of R64A08, the finite telescope of A78N09
and the interval majorant of A77N09. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A79N19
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

attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N n q r d a b : ℕ} {t : ℝ}

/-- No fixed initial segment is needed for the Euler tail. -/
theorem telescope (k : ℕ) (hk : 2 ≤ k) (s : Finset ℕ) (hs : ∀ n ∈ s, k < n) :
    ((k:ℝ)-1) / k ≤ ∏ n ∈ s, cFactor n := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by linarith
  have h1 : 0 < (k:ℝ)-1 := by linarith
  have interval (m : ℕ) (hm : k ≤ m) :
      (∏ n ∈ Finset.Icc (k+1) m, cFactor n) = ((k:ℝ)-1)/k * ((m:ℝ)/(m-1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k),prod_empty]
      field_simp
    | succ m hm ih =>
      have hm' : (k:ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m:ℝ) := by linarith
      have hsub : 0 < (m:ℝ)-1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := k + s.sup id
  have hm : k ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc (k+1) m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    _ ≤ ∏ n ∈ Finset.Icc (k+1) m, cFactor n := by
      rw [interval m hm]
      have hm' : (k:ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by positivity)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (k:ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · exact fun p _ _ => Article169.BL10.c_le p

theorem relative (k : ℕ) (hk : 2 ≤ k) :
    ((k:ℝ)-1)/k * (∏ p ∈ k.primesLE.erase 2, cFactor p) ≤ C2 := by
  refine ge_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall ?_)
  intro s
  let u := s.image (fun p : OddPrime => p.val)
  have e : (∏ p ∈ u, cFactor p) = ∏ p ∈ s, cFactor p.val := by
    unfold u
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have hs : ∀ p ∈ u, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property

  have hi := telescope k hk (u.filter fun p => k < p) (fun _ h => (mem_filter.mp h).2)
  have lo : (∏ p ∈ k.primesLE.erase 2, cFactor p) ≤ ∏ p ∈ u with ¬k < p, cFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨(hs p hp).2.ne',Nat.mem_primesLE.mpr ⟨le_of_not_gt hl,(hs p hp).1⟩⟩
    · exact fun _ hp => Article169.BL10.c_nonneg (Article169.BL10.odd_spec hp)
    · exact fun p _ _ => Article169.BL10.c_le p
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [← e, ← prod_filter_mul_prod_filter_not u (fun p => k < p)]
  exact mul_le_mul hi lo (prod_nonneg fun _ hp =>
    Article169.BL10.c_nonneg (Article169.BL10.odd_spec hp))
    ((div_nonneg (by linarith : 0 ≤ (k:ℝ)-1) (Nat.cast_nonneg _)).trans hi)

/-- Use the tilt at a much smaller shift, retaining exp γ on the left.
The proof uses the shifted product of BL02 without evaluating γ. -/
private theorem paired_mertens (hn : 1 ≤ n) (hl : 10^100 ≤ log n) :
    cBuchstab * log n ≤ (2+1/10^47) * ∏ p ∈ primes n, X02.factor p := by
  let a : ℝ := 1 / 10^50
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
  have ht : (n:ℝ)^(-a) ≤ 1 / 10^50 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg]
    have hu : 10^50 ≤ log n * a := by unfold a; linarith only [hl]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlo := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_one_le_exp (-11*a)) (exp_pos eulerMascheroniConstant).le)
      (mul_pos ha hL).le) hm.le).trans h
  have hhi := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (Article169.BL02.shifted_product ha hn)
  have hu := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1 - 1/10^50)).trans hhi
  have heq : Article169.BL02.prodM 0 n = (∏ p ∈ primes n, X02.factor p)⁻¹ := by
    rw [Article169.BL02.prodM, ← prod_inv_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Article169.BL02.fac, sub_zero, rpow_neg_one, X02.factor, inv_inv]
  have hprod : 0 < ∏ p ∈ primes n, X02.factor p :=
    prod_pos fun _ h => zero_lt_one.trans_le (X02.factor_ge (mem_filter.mp h).2)
  suffices cBuchstab * log n * Article169.BL02.prodM 0 n ≤ (2+1/10^47) by
    rwa [heq, ← div_eq_mul_inv, div_le_iff₀ hprod] at this
  unfold a at hu
  unfold cBuchstab
  linarith only [hu]

private theorem paired_euler (hn : 0 < N) (he : Even N) (hq : 10^45 ≤ q) :
    (1-1/10^45) * (Q11.density (q.primesLE.filter fun p => ¬p ∣ N) *
      (∏ p ∈ q.primesLE, X02.factor p)) ≤ 2 * CN N := by

  have hq' : (10:ℝ)^45 ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  have ht : (1-1/10^45) * (∏ p ∈ q.primesLE.erase 2, cFactor p) ≤ C2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ h =>
      Article169.BL10.c_nonneg (Article169.BL10.odd_spec h))) (relative q (by omega))
    rw [le_div_iff₀ hp]
    linarith only [hq']
  rw [BL10.euler_identity he (le_trans (by decide) hq), mul_left_comm,
      ← mul_assoc ((1-1/10^45):ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul ht (Article169.BL10.correction_bound hn q) ?_
    (le_trans (by norm_num) P13.c2.le)
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast Article169.BL10.odd_spec (mem_filter.mp hp).1
  exact div_nonneg (by linarith) (by linarith)

theorem paired_density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N 0.1249) * (cBuchstab * 0.1249) * log N ≤
      (4+1/10^43) * CN N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  let n := Cut.z N 0.1249
  have hz : 0.1249 * log N ≤ log n := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (Nat.le_ceil _)
  have hl : 10^100 ≤ log n := by linarith only [hz,K15.huge hn]
  have hbig : (10^45+1:ℝ) ≤ n := by
    linarith only [hl,log_le_self (Nat.cast_nonneg n)]
  have hq : 10^45+1 ≤ n := by exact_mod_cast hbig
  have heul := paired_euler hn' he (q:=n-1) (by omega)
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at heul
  change (1-1/10^45) * (Q11.density ((primes n).filter fun p => ¬p ∣ N) *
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
private theorem pre (hn : threshold ≤ N) :
    T17.pre N 0.1249 ≤ (N:ℝ) ^ (1/10^37:ℝ) := by
  have hn0 := zero_lt_one.trans (Article169.BG06.large hn)
  have aux (k : ℕ) (hk : 21 ≤ k) : 1000000000000000000000 ≤ E 1 k := by
    rw [E_one]
    exact le_trans (by decide : 1000000000000000000000 ≤ 10^21) (Nat.pow_le_pow_right (by decide) hk)
  have hs : 1000000000000000000000 ≤ Mertens52.start := by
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
  have hs' : (1000000000000000000000:ℝ) ≤ Mertens52.start := by exact_mod_cast hs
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
    d ∈ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t + 1/10^36)⌋₊ := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩
  have h := (T17.coeff_bounds (D := Article169.BQ06.radius t N r) hn (by norm_num : (0:ℝ) < 0.1249) true hd).2 hw
  rw [Article169.BQ06.level hn hr ht, Article169.BQ06.radius] at h
  refine h.le.trans ((mul_le_mul_of_nonneg_right (pre hn) (by positivity)).trans ?_)
  refine le_trans ?_ (rpow_le_rpow (by positivity) (Article169.BP06.row_length hn hr)
    (by linarith only [ht] : 0 ≤ t + 1/10^36))
  rw [← rpow_add (zero_lt_one.trans (Article169.BG06.large hn)), ← rpow_mul (Nat.cast_nonneg _)]
  change _ ≤ (N:ℝ) ^ (Article169.BQ06.u N r * (t + 1/10^36))
  apply rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
  linarith only [(Article169.BQ06.range_u hn hr).1]

theorem density (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) :
    wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) * (t * Article169.BQ06.u N r) ≤
      (4+1/10^40) * CN N / log N := by
  obtain ⟨hl,hu⟩ := Article169.BQ06.window hn hr ht
  have ht0 : 0 < t * Article169.BQ06.u N r := by linarith only [hl]
  have hL := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hs : log (Kernel53.level N 0.1249 (Article169.BQ06.radius t N r)) / log (Core53.z N 0.1249) =
      t * Article169.BQ06.u N r / 0.1249 := by
    rw [Article169.BQ06.level hn hr ht.1, Article169.BQ06.radius, Core53.z, log_rpow hp, log_rpow hp,
      mul_div_mul_right _ _ hL.ne']

  have hf : Kernel53.factor true N 0.1249 (Article169.BQ06.radius t N r) * (t * Article169.BQ06.u N r) ≤
      cBuchstab * 0.1249 + 1 / 10^45 := by
    have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^45)
      (pow_le_pow_right₀ (by norm_num) (by decide : 45 ≤ 9995))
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


open A76N09 A77N09 A78N19
open private Article169.A76N09.sub Article169.A76N09.active_sub
  Article169.A76N09.upper Article169.A76N09.lower from A76N09
open private Article169.R64A08.cost_eq from R64A08
open private Article169.A77N09.facts Article169.A77N09.proportions
  Article169.A77N09.portion_nn Article169.A77N09.length_bound
  Article169.A77N09.tiny_error from A77N09
open private Article169.A78N19.cover Article169.A78N19.split_comp
  Article169.A78N19.cutoff_le Article169.A78N19.both_eq
  Article169.A78N19.removed_nn Article169.A78N19.top Article169.A78N19.band
  Article169.A78N19.top_large Article169.A78N19.top_sq Article169.A78N19.spec
  Article169.A78N19.cap_lower Article169.A78N19.Accurate Article169.A78N19.distribution_top
  Article169.A78N19.dominates_sharp Article169.A78N19.removed_sharp from A78N19
open private Article169.BG13.scale Article169.BG13.band from Route57.G13
local notation "U" => Article169.BQ06.u
def rate79 : ℝ := 1/2 - 2/10^36
def factor79 : ℝ := 8 + 1/10^33
local notation "τ" => rate79
local notation "κ" => factor79

private def y (N r : ℕ) : ℝ := (N:ℝ) ^ ((1-1/10^37):ℝ) / r

private theorem logs (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log (y N r) = (Article169.BQ06.u N r - (1/10^37)) * log N ∧
    log ((N:ℝ)/r) = Article169.BQ06.u N r * log N := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [y, log_div (by positivity) hpr.ne', log_rpow hp, log_div hp.ne' hpr.ne',
    Article169.BQ06.u, Article169.BP06.span, Article169.BE13.x, sub_add_cancel, sub_mul, sub_mul, sub_mul, one_mul,
    div_mul_cancel₀ _ (log_pos (Article169.BG06.large hn)).ne']
  exact ⟨by ring,rfl⟩

private theorem logbounds (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (1-2/10^37) * Article169.BQ06.u N r * log N ≤ log (y N r) ∧ log (y N r) ≤ log ((N:ℝ)/r) := by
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
  let a := (1/10^37) * log N
  have hpow := pow_div_factorial_le_exp a (by unfold a; positivity) 3
  norm_num [Nat.factorial] at hpow
  have hg : 10^101 * log N ^ 2 ≤ exp a := by
    refine le_trans ?_ hpow
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) (sq_nonneg (log N)),sq_nonneg (log N)]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ht : (N:ℝ)^((1-1/10^37):ℝ) ≤ H N / 10^100 := by
    rw [rpow_def_of_pos hp,show log N * (1-1/10^37) = log N - a by unfold a; ring,
      exp_sub,exp_log hp,H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hg hcn.le,
      mul_le_mul_of_nonneg_right (Sector.cn N).le (sq_nonneg (log N)),sq_nonneg (log N)]
  have hs : BE13.active N ⊆ rows N := filter_subset _ _
  have hrec : ∑ r ∈ BE13.active N, 1 / (r:ℝ) ≤ 0.1942 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (BG06.reciprocal hn)
  calc
    _ = 2 * (N:ℝ) ^ ((1-1/10^37):ℝ) * (∑ r ∈ BE13.active N, 1 / (r:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by unfold y; ring
    _ ≤ 2 * (N:ℝ) ^ ((1-1/10^37):ℝ) * 0.1942 :=
      mul_le_mul_of_nonneg_left hrec (by positivity)
    _ ≤ _ := by linarith only [ht, P13.hpos (above hn)]


local notation "Y" => y
private theorem compare (hn : threshold ≤ N) (hr : r ∈ rows N)
    {s w : Finset ℕ} (hs : s ⊆ row N r) (hw : s ⊆ w) :
    (s.card:ℝ) ≤ (∑ q ∈ w, BQ06.weight N r q) / log (Y N r) + 2 * Y N r := by
  have hl := logpos hn hr
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hy : 0 < Y N r := by unfold y; have := (row_prime hr).pos; positivity
  have hz : (N:ℝ) ^ (0.1249:ℝ) < Y N r := by
    rw [← log_lt_log_iff (by positivity) hy, log_rpow hp, (logs hn hr).1]
    exact mul_lt_mul_of_pos_right (by linarith only [(Article169.BQ06.range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have point (q : ℕ) (hq : q ∈ s) :
      (1:ℝ) ≤ BQ06.weight N r q / log (Y N r) + (if (q:ℝ) ≤ Y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ Y N r then 1 else 0) := by
    have hnq := div_nonneg (Article169.BQ06.weight_pos N r q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨_,hq',hval⟩ := mem_filter.mp (hs hq)
    have hsi : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      rcases hval with hval | hval
      · intro d hd hdv
        exact ((S10.small_lt_z hn hd).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
          ((Nat.prime_dvd_prime_iff_eq (is_prime N _ d hd) hval).mp hdv))
      · exact hval.2
    rw [add_zero,add_zero,one_le_div hl,BQ06.weight,hsi,mul_one,
      vonMangoldt_apply_prime hq']
    exact (log_lt_log hy (lt_of_not_ge h1)).le
  have hq := Article169.BN06.short (s := s) (f := fun q ↦ q)
    (fun _ h ↦ (Article169.A77N09.facts (hs h)).1.pos) (fun _ _ _ _ h ↦ h) hy.le
  have hv := Article169.BN06.short (s := s) (f := fun q ↦ N-r*q)
    (fun _ h ↦ (Article169.A77N09.facts (hs h)).2.1) (by
      intro a ha b hb heq
      have ha' := (Article169.A77N09.facts (hs ha)).2.2
      have hb' := (Article169.A77N09.facts (hs hb)).2.2
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hh := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,← sum_div] at hh
  have he := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hw
    (fun q _ _ ↦ Article169.BQ06.weight_pos N r q)) hl.le
  linarith only [hh,hq,hv,he]

private theorem distribution : ∀ᶠ N : ℕ in atTop, ∀ r ∈ main N,
    BQ06.uniform (τ+1/10^36) (N/r+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv
    (by norm_num [rate79] : τ + 1/10^36 < 0.5))
  filter_upwards [eventually_ge_atTop (m^2)] with N hN r hr
  have hm' : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
  exact hm _ (Nat.cast_le.mp (hm'.trans (Article169.BG06.scale (Article169.A76N09.sub hr))))

/-! Localization. Subtract two prefixes of the same upper weights.
The one-sided sieve inequalities are never subtracted. -/
local notation "Λ₀" => Article169.BQ06.lam rate79

private def major (N r q : ℕ) :=
  vonMangoldt q * wSum (BG06.sieving N) (Λ₀ N r) (N-r*q)

private def mean (N r : ℕ) :=
  wDensity (BG06.sieving N) Decomp.gShift (Λ₀ N r)

private theorem prefix_eq (hn : threshold ≤ N) (hr : r ∈ rows N) {x : ℕ} (hx : x ≤ N/r) :
    (∑ q ∈ Icc 1 x, major N r q) = ∑ d ∈ BG06.moduli N,
      Λ₀ N r d * F20.psiAP (x:ℝ) d (BG06.residue N r d) := by
  simp only [major,wSum,sum_filter,mul_sum,F20.psiAP,Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ sum_congr rfl fun q hq ↦ ?_
  simp only [BG06.switch_iff hn hr hd ((mem_Icc.mp hq).2.trans hx)]
  split <;> simp [mul_comm]

private theorem upper (hn : threshold ≤ N) (r q : ℕ) : BQ06.weight N r q ≤ major N r q := by
  have hD : 1 < Kernel53.level N 0.1249 (Article169.BQ06.radius τ N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  have h : siftInd (BG06.sieving N) (N-r*q) ≤ wSum (BG06.sieving N) (Λ₀ N r) (N-r*q) :=
    (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper _
  exact mul_le_mul_of_nonneg_left h vonMangoldt_nonneg

private theorem deviation (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hb : BQ06.uniform (τ+1/10^36) (N/r+1)) {x : ℕ} (hx : x ≤ N/r) :
    |(∑ q ∈ Icc 1 x, major N r q) - x * mean N r| ≤
      ((N:ℝ)/r) * ((1/10^120) * CN N / log N) := by
  let e (d : ℕ) := F20.psiAP (x:ℝ) d (BG06.residue N r d) - (x:ℝ) / d.totient
  let A := (BG06.moduli N).filter fun d ↦ Λ₀ N r d ≠ 0
  have hsub : A ⊆ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(τ+1/10^36)⌋₊ :=
    fun _ h ↦ support hn hr (by norm_num [rate79] : 0.49 ≤ τ)
      (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  have eq : (∑ q ∈ Icc 1 x, major N r q) - x * mean N r =
      ∑ d ∈ A, Λ₀ N r d * e d := by
    rw [prefix_eq hn hr hx, show (∑ d ∈ A, Λ₀ N r d * e d) =
      ∑ d ∈ BG06.moduli N, Λ₀ N r d * e d from
        sum_filter_of_ne fun d _ h ↦ left_ne_zero_of_mul h]
    rw [mean,wDensity,BG06.moduli,modulus,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    unfold e
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ d ∈ A, |e d|) (sum_le_sum fun d hd ↦ ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
      (D:=Article169.BQ06.radius τ N r) hn (by norm_num : (0:ℝ) < 0.1249)
      true (mem_filter.mp hd).1).1
  · exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) x (hx.trans (Nat.le_succ _))).trans
        (Article169.A77N09.tiny_error hn hr))


/-- Signed difference of two weighted progression discrepancies, in units of counts. -/
def drift (N r a b : ℕ) :=
  ((∑ q ∈ Ioc (a/r) (b/r), major N r q) -
    ((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * mean N r) / log (Y N r)

theorem drift_upper (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hb : BQ06.uniform (τ+1/10^36) (N/r+1)) (hab : a ≤ b) (hy : b ≤ N) :
    drift N r a b ≤ (1/10^118) * (κ * H N * R64A08.rowCost N r) := by
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hz : b/r ≤ N/r := Nat.div_le_div_right hy
  have h₁ := (abs_le.mp (deviation hn hr hb hz)).2
  have h₂ := (abs_le.mp (deviation hn hr hb (hx.trans hz))).1
  have h : Ioc (a/r) (b/r) = Icc 1 (b/r) \ Icc 1 (a/r) := by
    refine Finset.ext fun q ↦ ?_
    rw [Finset.mem_Ioc,Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc]
    have hx0 : 0 ≤ a/r := Nat.zero_le _
    omega
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have hp : 0 < κ := by norm_num [factor79]
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [drift,h,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hx),div_le_iff₀ (logpos hn hr)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logbounds hn hr).1
    (by unfold R64A08.rowCost H; positivity))
  rw [Article169.R64A08.cost_eq,H]
  refine le_trans (b := 2 * (((N:ℝ)/r) * ((1/10^120) * CN N / log N)))
    (by linarith only [h₁,h₂]) ?_
  field_simp
  unfold factor79
  linarith only [mul_le_mul_of_nonneg_left (Article169.BQ06.range_u hn hr).2 (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]

private theorem local_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (_hb : b ≤ N) :
    ((slice N a b r).card:ℝ) ≤ (proportion N a b + 1/10^120) *
      (κ * H N * R64A08.rowCost N r) + 2 * Y N r + drift N r a b := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < τ := by norm_num [rate79]
  have hp : 0 < κ := by norm_num [factor79]
  have hlog := logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hM : 0 ≤ proportion N a b + 1/10^120 :=
    add_nonneg (Article169.A77N09.portion_nn N hab) (by positivity)
  have hw : slice N a b r ⊆ Ioc (a/r) (b/r) := by
    intro q hq
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hq
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr).pos,
      Nat.le_div_iff_mul_le (row_prime hr).pos,mul_comm q r]
    exact ⟨hu,hv⟩
  refine (compare hn hr (filter_subset _ _) hw).trans ?_
  have hm := div_le_div_of_nonneg_right
    (sum_le_sum (s := Ioc (a/r) (b/r)) fun q _ ↦ upper hn r q) hlog.le
  suffices ((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * mean N r / log (Y N r) ≤
      (proportion N a b + 1/10^120) * (κ * H N * R64A08.rowCost N r) by
    rw [drift,sub_div]
    linarith only [this,hm]
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  have hd : mean N r * (τ * U N r) ≤ (4+1/10^40) * CN N / log N :=
    density hn he hr (by norm_num [rate79])
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd
    (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right hab)))).trans ?_
  refine (mul_le_mul_of_nonneg_right (Article169.A77N09.length_bound hn hr a b)
    (by positivity : 0 ≤ (4+1/10^40) * CN N / log N)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (logbounds hn hr).1 (by unfold R64A08.rowCost H; positivity :
        0 ≤ (proportion N a b + 1/10^120) * (κ * H N * R64A08.rowCost N r)))
    (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : 4+1/10^40 ≤ κ * (1-2/10^37) * τ := by
    norm_num [factor79,rate79]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N)) using 1 <;> field_simp


/-- The full amount restored by the old half-row convention is of lower order.
This controls the normalization change even when the heavier half changes. -/
theorem restoration (hn : threshold ≤ N) :
    earlyLoss N + lateLoss N ≤ 90 * (H N / log N) := by
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hh := P13.hpos (above hn)
  let X := √(N:ℝ)
  have hx : 0 < X := sqrt_pos.mpr hN
  have hx2 : X ^ 2 = N := sq_sqrt hN.le
  have hbig : 10^60 ≤ X := by
    have h := log_le_self hx.le
    rw [show log X = log N/2 from log_sqrt hN.le] at h
    linarith only [h,K15.huge hn]
  have root (p : ℕ) (hp : p ∈ main N) : (p:ℝ) ≤ X :=
    le_sqrt_of_sq_le (by exact_mod_cast (mem_filter.mp (Article169.A76N09.sub hp)).2.le)
  have sub : main N ⊆ (⌊X⌋₊).primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (root p hp),row_prime (Article169.A76N09.sub hp)⟩
  have ht : (∑ p ∈ main N, log p) ≤ 1.078 * X := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => log_natCast_nonneg p)).trans ?_
    rw [← Chebyshev.theta_eq_sum_primesLE]
    linarith only [(Article169.BG13.scale hbig).2 X hx.le le_rfl,hx]
  have haux (p : ℕ) (hp : p ∈ main N) :
      removed N 0 (N/2) p + removed N (N/2) N p ≤
        (81 * (H N / log N) / X) * log p := by
    have hr := Article169.A76N09.sub hp
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (row_prime hr).pos
    have huz : log p / log N ≤ 0.5 := Article169.A76N09.upper hn hr
    have hlo : 0.411 * log N ≤ log p := by
      have h : 0.411 < z N p := lt_trans (by norm_num [A76N09.start,b170] :
        0.411 < A76N09.start) (Article169.A76N09.lower hn hp)
      exact (lt_div_iff₀ hl).mp h |>.le
    have hc : A78N19.cap N p ≤ 33 * H N / p := by
      have hz : 0 < 1 - log p / log N := by linarith
      rw [A78N19.cap,R64A08.rowCost,← mul_div_assoc,mul_one]
      generalize log p / log N = w at huz hz ⊢
      field_simp
      unfold B76N09.factor
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5)
        (show 0.5 ≤ 1-w by linarith) 2]
    rw [Article169.A78N19.both_eq hp]
    have ht' : (↑(p*p-1:ℕ):ℝ) ≤ (p:ℝ)*X := by
      refine le_trans (b := ((p*p:ℕ):ℝ)) (Nat.cast_le.mpr (Nat.sub_le _ _)) ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (root p hp) hp'.le
    have hcap : 0 ≤ A78N19.cap N p := by unfold A78N19.cap B76N09.factor R64A08.rowCost; positivity
    refine (mul_le_mul (div_le_div_of_nonneg_right ht' hN.le) hc hcap (by positivity)).trans ?_
    rw [show (p:ℝ)*X/N = (p:ℝ)/X by rw [← hx2]; field_simp]
    field_simp
    linarith only [hlo,hl]
  rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib]
  refine (sum_le_sum haux).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  field_simp
  norm_num

def worst (N r : ℕ) :=
  max (drift N r (lo 0 (N/2) r) (N/2)) (drift N r (lo (N/2) N r) N)

def error (N : ℕ) := 2 * ∑ r ∈ main N, worst N r

theorem error_eventual : ∀ᶠ N : ℕ in atTop, error N ≤ H N / 10^115 := by
  filter_upwards [eventually_ge_atTop threshold,distribution] with N hn hd
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have hh := P13.hpos (above hn)
  have hw := B76N09.one_interval hn
  unfold A76N09.cost at hw
  have hd' (r : ℕ) (hr : r ∈ main N) :
      worst N r ≤ 1/10^118 * (κ * H N * R64A08.rowCost N r) := by
    have h {a b : ℕ} := drift_upper (a:=a) (b:=b) hn (Article169.A76N09.sub hr) (hd r hr)
    exact max_le (h (max_le (Nat.zero_le _) (min_le_left _ _)) hu)
      (h (max_le hu (min_le_left _ _)) le_rfl)
  have h := sum_le_sum hd'
  rw [← mul_sum,← mul_sum] at h
  unfold error
  unfold factor79 at h
  linarith only [h,mul_le_mul_of_nonneg_left hw hh.le,hh]

private theorem halves (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ r ∈ main N, max (left N r) (right N r)) ≤
      5.253438408685369297579384000000001 * H N + error N := by
  have hh := P13.hpos (above hn)
  have he' : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (ends hn)
    intro r _ _
    unfold y
    positivity
  have hw := B76N09.one_interval hn
  unfold A76N09.cost at hw
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have hrow (r : ℕ) (hr : r ∈ main N) :
      max (left N r) (right N r) ≤
      (1/2+1/10^120) * (κ * H N * R64A08.rowCost N r) + 2 * Y N r +
      worst N r + (removed N 0 (N/2) r + removed N (N/2) N r) := by
    have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hp : proportion N a b = 1/2)
        (hd : drift N r (lo a b r) b ≤ worst N r) :
        (cell N a b r).card ≤
          (1/2+1/10^120) * (κ * H N * R64A08.rowCost N r) + 2 * Y N r +
            worst N r := by
      have h := local_bound hn he (Article169.A76N09.sub hr)
        (a := lo a b r) (max_le hab (min_le_left _ _)) hb
      have hk : proportion N (lo a b r) b ≤ 1/2 := by
        rw [← hp,proportion,proportion]
        exact div_le_div_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr (le_max_left _ _)) _)
          (Nat.cast_nonneg _)
      refine h.trans (add_le_add (add_le_add ?_ le_rfl) hd)
      exact mul_le_mul_of_nonneg_right (add_le_add hk le_rfl)
        (by unfold factor79 R64A08.rowCost; positivity)
    have hf := hs 0 (N/2) (Nat.zero_le _) hu (Article169.A77N09.proportions hn he).1
      (le_max_left _ _)
    have hg := hs (N/2) N hu le_rfl (Article169.A77N09.proportions hn he).2 (le_max_right _ _)
    unfold left right value
    exact max_le (add_le_add hf (le_add_of_nonneg_right (Article169.A78N19.removed_nn hn hr _ _)))
      (add_le_add hg (le_add_of_nonneg_left (Article169.A78N19.removed_nn hn hr _ _)))
  have ht := sum_le_sum hrow
  simp only [sum_add_distrib,← mul_sum] at ht he'
  have hl : earlyLoss N + lateLoss N ≤ H N / 10^200 := by
    refine (restoration hn).trans ?_
    have hL := log_pos (Article169.BG06.large hn)
    field_simp
    linarith only [K15.huge hn]
  unfold earlyLoss lateLoss A78N19.saving at hl
  unfold error
  unfold factor79 at ht
  linarith only [ht,he',mul_le_mul_of_nonneg_left hw hh.le,hh,hl]

/-- Pointwise at the original threshold. Each row keeps the larger of
the signed discrepancies for its two admissible intervals. -/
theorem pointwise (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + recovered N ≤
      5.253438408685369297579384000000002 * H N + error N := by
  have hu := halves hn he
  rw [recovered,add_max]
  refine max_le ?_ ?_
  · have h : (∑ r ∈ main N, left N r) + (∑ r ∈ main N, right N r) + imbalance N =
        2 * ∑ r ∈ main N, max (left N r) (right N r) := by
      rw [imbalance,← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rcases le_total (left N r) (right N r) with hl|hl
      · rw [max_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
        ring
      · rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
        ring
    rw [split_count,← Article169.A78N19.split_comp]
    unfold earlyCount lateCount earlyLoss lateLoss front back
    unfold left right at h
    linarith only [h.trans_le (hu),Article169.A78N19.cover hn 0 (N/2),Article169.A78N19.cover hn (N/2) N,Q06.bound hn,P13.hpos (above hn)]
  have hl := sum_le_sum (s := main N) fun r _ ↦ le_max_left (left N r) (right N r)
  have hr := sum_le_sum (s := main N) fun r _ ↦ le_max_right (left N r) (right N r)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.1
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.2
  rw [Nat.cast_add] at h₁ h₂
  have hf : front N + earlyLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N 0 (N/2) r) ≤ _ at hl
    unfold front earlyLoss
    linarith only [Article169.A78N19.cover hn 0 (N/2),hl,h₁,Article169.A78N19.cutoff_le hn]
  have hb : back N + lateLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N (N/2) N r) ≤ _ at hr
    unfold back lateLoss
    linarith only [Article169.A78N19.cover hn (N/2) N,hr,h₂,Article169.A78N19.cutoff_le hn]
  have ht := max_le hf hb
  rw [max_add_add_right] at ht
  linarith only [ht,hu,split_count N,P13.hpos (above hn)]


theorem recovered_upper : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + recovered N ≤ 5.253438408685369297579384000000003 * H N := by
  filter_upwards [eventually_ge_atTop threshold,error_eventual] with N hn he' he
  linarith only [pointwise hn he,he',P13.hpos (above hn)]

theorem sharp : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + A78N19.improvement N ≤
      5.253438408685369297579384000000003 * H N := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A78N19.distribution_top,recovered_upper]
    with N hn ha hu he
  have hs : A78N19.improvement N ≤ recovered N := by
    rw [A78N19.improvement]
    refine max_le (Article169.A78N19.dominates_sharp hn he ha) ?_
    rw [recovered]
    refine le_trans ?_ (le_max_left _ _)
    linarith only [Article169.A78N19.removed_sharp hn ha]
  exact le_trans (add_le_add le_rfl hs) (hu he)
#print axioms sharp

/-! For a sorted row, the missing part of the second half is
max (0, r²-1-⌊N/2⌋). Integrate minorants of the corresponding cost
r - (1+⌊N/2⌋)/r over short intervals of the prime measure. -/

def ramp (A B x : ℝ) : ℝ := min (B-A) (max 0 (x-A))
def moment (X A B : ℝ) := ∑ p ∈ (⌊X⌋₊).primesLE, log p * ramp A B p

/-- An affine envelope for theta on [A,B] and a single lower bound at X suffice.
No distribution estimate for primes on short intervals is required. -/
theorem layer {X A B C E D : ℝ} (ha : 0 ≤ A) (hab : A < B) (hb : B ≤ X)
    (hl : D ≤ Chebyshev.theta X)
    (hu : ∀ u : ℝ, A ≤ u → u ≤ B → Chebyshev.theta u ≤ C*u+E) :
    (B-A) * (D-C*(B+A)/2-E) ≤ moment X A B := by
  have ht := sub_pos.mpr hab
  have hB := ha.trans hab.le
  let s := (⌊B⌋₊).primesLE
  let f (p : ℕ) := max 0 ((p:ℝ) - A)
  have hp (p : ℕ) (h : p ∈ s) : (p:ℝ) ≤ B :=
    (Nat.le_floor_iff hB).mp (Nat.le_of_mem_primesLE h)
  have hf (p : ℕ) (h : p ∈ s) : 0 ≤ f p ∧ f p ≤ B-A :=
    ⟨le_max_left _ _,max_le ht.le (sub_le_sub_right (hp p h) _)⟩
  have hi := M60.layer_integrable s (fun p => log p) f (B-A) 1
  have e := M60.layer_integral s (fun p => log p) f ht (le_refl 1) hf
  norm_num only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,pow_one] at hi e
  have hbound : (∑ p ∈ s, log p * (B-A-f p)) ≤
      (B-A)*(C*(B+A)/2+E) := by
    rw [← e]
    have hc : Continuous (fun t : ℝ => C*t+(C*A+E)) := by fun_prop
    refine (intervalIntegral.integral_mono_on ht.le hi (hc.intervalIntegrable _ _) ?_).trans_eq ?_
    · intro u huu
      have h₁ : A ≤ u + A := le_add_of_nonneg_left huu.1
      have h₂ : u + A ≤ B := by linarith only [huu.2]
      have he : s.filter (fun p => f p ≤ u) = (⌊u+A⌋₊).primesLE := by
        ext p
        rw [mem_filter,show f p ≤ u ↔ (p:ℝ) ≤ u + A by
          unfold f; rw [max_le_iff,sub_le_iff_le_add,and_iff_right huu.1],
          ← Nat.le_floor_iff (ha.trans h₁), Nat.mem_primesLE,Nat.mem_primesLE]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (Nat.floor_mono h₂),h.2⟩,h.1⟩⟩
      rw [← sum_filter, he, ← Chebyshev.theta_eq_sum_primesLE]
      linarith only [hu _ h₁ h₂]
    · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_id,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
  have eq : Chebyshev.theta X * (B-A) - moment X A B =
      ∑ p ∈ s, log p * (B-A-f p) := by
    rw [Chebyshev.theta_eq_sum_primesLE,moment,sum_mul,← sum_sub_distrib]
    symm
    refine Eq.trans ?_ (sum_subset (s₁:=s) (s₂:=(⌊X⌋₊).primesLE)
      (f:=fun p => log p * (B-A) - log p * ramp A B p)
      (Nat.primesLE_mono (Nat.floor_mono hb)) ?_)
    · refine sum_congr rfl fun p h => ?_
      rw [ramp,min_eq_right (hf p h).2,mul_sub]
    · intro p hp' h
      have hlt : B < (p:ℝ) := lt_of_not_ge fun hle =>
        h (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle,Nat.prime_of_mem_primesLE hp'⟩)
      rw [ramp,min_eq_left ((sub_le_sub_right hlt.le A).trans (le_max_right _ _)),sub_self]
  linarith only [eq,hbound,mul_le_mul_of_nonneg_right hl ht.le]

local notation "T" => Article169.A78N19.top
local notation "Band" => Article169.A78N19.band
local notation "Acc" => Article169.A78N19.Accurate

/-- Two chords for x - a²/x, with breakpoints 0.70711, 0.84, 1
in units of the upper endpoint. -/
def chord (X x : ℝ) :=
  (1+0.70711^2/0.84) * ramp (0.70711*X) X x +
  (0.70711*(1-0.70711)/0.84) * ramp (0.70711*X) (0.84*X) x

theorem chord_le {X x : ℝ} (h₁ : 0.70711*X ≤ x) (h₂ : x ≤ X) :
    x * chord X x ≤ x^2 - (0.70711*X)^2 := by
  rw [chord,ramp,ramp,max_eq_right (sub_nonneg.mpr h₁),
    min_eq_right (sub_le_sub_right h₂ _)]
  rcases le_total x (0.84*X) with h|h
  · rw [min_eq_right (sub_le_sub_right h _)]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
  · rw [min_eq_left (sub_le_sub_right h _)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂)]

private theorem chord_total {X : ℝ} (hx : 0 < X) (ha : Acc X) :
    0.07584294 * X^2 ≤ ∑ r ∈ (⌊X⌋₊).primesLE, log r * chord X r := by
  have hlo := ha.1
  have hup (u : ℝ) (hl : 0.70711*X ≤ u) (hu : u ≤ X) :
      Chebyshev.theta u ≤ 1*u + X/10^8 := by
    rw [one_mul]
    exact ha.2 u (by linarith only [hl,hx]) hu
  have h₁ := layer (by positivity : 0 ≤ 0.70711*X)
    (by linarith only [hx] : 0.70711*X < X) le_rfl hlo hup
  have h₂ := layer (by positivity : 0 ≤ 0.70711*X)
    (by linarith only [hx] : 0.70711*X < 0.84*X) (by linarith only [hx] : 0.84*X ≤ X)
    hlo (fun u hl hu => hup u hl (by linarith only [hu,hx]))
  have h : 0.07584294 * X^2 ≤ (1+0.70711^2/0.84) * moment X (0.70711*X) X +
      (0.70711*(1-0.70711)/0.84) * moment X (0.70711*X) (0.84*X) := by
    linarith only [h₁,h₂,sq_nonneg X]
  unfold moment at h
  rw [mul_sum,mul_sum,← sum_add_distrib] at h
  exact h.trans_eq (sum_congr rfl fun r _ => by unfold chord; ring)

/-- Convert a prime moment to the actual restored interval. The -1 in
r²-1 and the integer midpoint are retained. -/
private theorem transfer (hn : threshold ≤ N) (w : ℝ → ℝ)
    (hz : ∀ x, x < 0.70711*T N → w x = 0)
    (hw : ∀ x, 0.70711*T N ≤ x → x ≤ T N →
      0 ≤ w x ∧ x * w x ≤ x^2-(0.70711*T N)^2) :
    (63.9996 * (H N / log N) / N) *
      (∑ r ∈ (⌊T N⌋₊).primesLE, log r * w r) ≤ lateLoss N := by
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  let s := (⌊T N⌋₊).primesLE.filter (fun r : ℕ => 0.70711*T N ≤ (r:ℝ))
  have hsub (r : ℕ) (hr : r ∈ s) : r ∈ Band N := by
    obtain ⟨hr',hb⟩ := mem_filter.mp hr
    refine mem_sdiff.mpr ⟨hr',fun h => ?_⟩
    have hx := (Nat.le_floor_iff (by positivity : 0 ≤ T N / 10^7)).mp (Nat.le_of_mem_primesLE h)
    linarith only [hx,hb,ht]
  have hm : s ⊆ main N := fun r hr => (Article169.A78N19.spec hn (hsub r hr)).1
  have heq : (∑ r ∈ s, log r * w r) = ∑ r ∈ (⌊T N⌋₊).primesLE, log r * w r := by
    refine sum_filter_of_ne fun r _ h => le_of_not_gt fun hlt => h ?_
    rw [hz _ hlt,mul_zero]
  rw [← heq,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm
    (fun r h _ => Article169.A78N19.removed_nn hn h _ _))
  refine sum_le_sum fun r hr => ?_
  have hb := hsub r hr
  obtain ⟨hr',hx,hb',_,hu⟩ := Article169.A78N19.spec hn hb
  have hr0 := (row_prime (Article169.A76N09.sub hr')).pos
  have hpos : (0:ℝ) < r := Nat.cast_pos.mpr hr0
  obtain ⟨hwn,hwb⟩ := hw r (mem_filter.mp hr).2 hx
  have hg := (mem_filter.mp (Article169.A76N09.sub hr')).2
  rw [sq] at hg
  have h : (↑(r*r-1:ℕ):ℝ) ≤ (↑(lo (N/2) N r):ℝ) := Nat.cast_le.mpr
    (show r*r-1 ≤ lo (N/2) N r by unfold lo; omega)
  rw [Nat.cast_sub (Nat.mul_pos hr0 hr0),Nat.cast_one,Nat.cast_mul,← sq] at h
  have hm' : (↑(N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by exact_mod_cast
    (Nat.cast_div_le : (↑(N/2:ℕ):ℝ) ≤ (N:ℝ)/((2:ℕ):ℝ))
  have hs : (r:ℝ) * w r / N ≤ proportion N (N/2) (lo (N/2) N r) := by
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [h,hm',hwb,Article169.A78N19.top_sq hn,K15.huge hn,
      log_le_self (Nat.cast_nonneg N)]
  refine le_trans ?_ (mul_le_mul hs (Article169.A78N19.cap_lower hn hb) (by positivity)
    (Article169.A77N09.portion_nn N (le_max_left _ _)))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hwn,hu]

private theorem late_two (hn : threshold ≤ N) (ha : Acc (T N)) :
    4.85391 * (H N / log N) ≤ lateLoss N := by
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  refine le_trans ?_ (transfer hn (chord (T N)) ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord_total ht ha) (by positivity))
    rw [Article169.A78N19.top_sq hn]
    field_simp
    norm_num
  · intro x hx
    rw [chord,ramp,ramp,max_eq_left (sub_nonpos.mpr hx.le),
      min_eq_right (by linarith only [ht] : 0 ≤ T N - 0.70711*T N),
      min_eq_right (by linarith only [ht] : 0 ≤ 0.84*T N - 0.70711*T N)]
    ring
  · intro x hx hx'
    refine ⟨?_,chord_le hx hx'⟩
    have h₁ : 0 ≤ ramp (0.70711*T N) (T N) x :=
      le_min (by linarith only [ht]) (le_max_left _ _)
    have h₂ : 0 ≤ ramp (0.70711*T N) (0.84*T N) x :=
      le_min (by linarith only [ht]) (le_max_left _ _)
    unfold chord
    linarith only [h₁,h₂]

theorem late_eventual : ∀ᶠ N : ℕ in atTop, 4.85391 * (H N / log N) ≤ lateLoss N := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A78N19.distribution_top] with N hn ha
  exact late_two hn ha

/-- Chebyshev's effective envelope suffices below 0.871 times the endpoint.
Above that cutoff the ramp stays constant. -/
theorem late_finite (hn : threshold ≤ N) :
    1.5846 * (H N / log N) ≤ lateLoss N := by
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  let A := 0.70711 * T N
  let B := 0.871 * T N
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : A < B := by unfold A B; linarith only [ht]
  have hX : B ≤ T N := by unfold B; linarith only [ht]
  have h := Article169.BG13.scale (Article169.A78N19.top_large hn)
  have hv := layer hA hB hX h.1 (fun u hu hu' => h.2 u (hA.trans hu) (hu'.trans hX))
  refine le_trans ?_ (transfer hn (fun x => 1.70711 * ramp A B x) ?_ ?_)
  · have hc : (∑ r ∈ (⌊T N⌋₊).primesLE, log r * (1.70711 * ramp A B r)) =
        1.70711 * moment (T N) A B := by
      rw [moment,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
      (by norm_num : (0:ℝ) ≤ 1.70711)) (by positivity))
    have hk : (B-A)*(0.9383099*T N - 1.077*(B+A)/2 - T N/10^9) ≥
        0.01450388 * (T N)^2 := by
      unfold A B
      linarith only [sq_nonneg (T N)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0:ℝ) ≤ 1.70711)) (by positivity))
    rw [Article169.A78N19.top_sq hn]
    field_simp
    norm_num
  · intro x hx
    rw [ramp,max_eq_left (sub_nonpos.mpr hx.le),min_eq_right (sub_nonneg.mpr hB.le),mul_zero]
  · intro x hx hx'
    have hpos := hA.trans hx
    rw [ramp,max_eq_right (sub_nonneg.mpr hx)]
    refine ⟨mul_nonneg (by norm_num) (le_min (sub_nonneg.mpr hB.le) (sub_nonneg.mpr hx)),?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 1.70711)) hpos) ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
#print axioms late_eventual
#print axioms late_finite

/-- Relate the effective nonempty-interval charge to the actual r² shift.
The discrepancy and Selberg saving are those of A78N09. -/
theorem omitted (hn : threshold ≤ N) :
    earlyLoss N + lateLoss N ≤ B76N09.factor * A78N09.omitted N := by
  rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib,A78N09.omitted,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hh := P13.hpos (above hn)
  rw [Article169.A78N19.both_eq hr,A78N19.cap,A78N09.unitCost,proportion,Nat.cast_zero,sub_zero]
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by rw [sq]; exact Nat.sub_le (r*r) 1 :
      r*r-1 ≤ r^2)) (Nat.cast_nonneg (α:=ℝ) N))
    (by unfold B76N09.factor R64A08.rowCost; positivity)) ?_
  exact le_of_eq (by ring)

open private Article169.BG13.top from Route57.G13

/-- The full prime moment on the top band admits both a finite estimate
and a sharper eventual estimate by changing only the envelope for theta. -/
private theorem top_row (hn : threshold ≤ N) (hr : r ∈ Band N) :
    63.9999999 * (H N / log N) / N * (log r * r) ≤
      removed N 0 (N/2) r + removed N (N/2) N r := by
  obtain ⟨hm,_,hx,_,hu⟩ := Article169.A78N19.spec hn hr
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp : (0:ℝ) < r := by linarith only [hx]
  have hn' := zero_lt_one.trans (Article169.BG06.large hn)
  have hj : T N / 10^7 < r := lt_of_not_ge fun h ↦ (mem_sdiff.mp hr).2
    (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,row_prime (Article169.A76N09.sub hm)⟩)
  have hlo : Article169.BG13.top N ≤ 10^8 * (r:ℝ) := by
    unfold Article169.A78N19.top at hj
    linarith only [hj,hp]
  have hlog := log_le_log (exp_pos _) hlo
  rw [log_exp,log_mul (by positivity) hp.ne',log_pow,Nat.cast_ofNat] at hlog
  have hz : 0.499999999999 ≤ log r / log N := by
    apply (le_div_iff₀ hL).mpr
    linarith only [hlog,K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hc : 31.99999999 * H N / (r:ℝ) ≤ A78N19.cap N r := by
    have hz' := (div_le_iff₀ hL).mpr hu
    have h0 : 0 < 1 - log r / log N := by linarith only [hz']
    have hb := pow_le_pow_left₀ h0.le
      (show 1-log r/log N ≤ 0.500000000001 by linarith only [hz]) 2
    rw [A78N19.cap,R64A08.rowCost,← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity)]
    have h : 31.99999999 * (1 - log r / log N)^2 ≤ B76N09.factor := by
      unfold B76N09.factor
      linarith only [hb]
    convert mul_le_mul_of_nonneg_right h (mul_pos hh hp).le using 1 <;> ring
  have hsq : 0.999999999999 * (r:ℝ)^2 ≤ (↑(r*r-1:ℕ):ℝ) := by
    have hr' : 0 < r := Nat.cast_pos.mp hp
    rw [Nat.cast_sub (Nat.mul_pos hr' hr'),Nat.cast_mul,Nat.cast_one,← sq]
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  rw [Article169.A78N19.both_eq hm]
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right hsq hn'.le) hc
    (by positivity) (by positivity))
  field_simp
  linarith only [hu,hL]

private theorem full_layer (hn : threshold ≤ N) {B : ℝ}
    (hb : T N/10^7 < B) (_hx : B ≤ T N) :
    (63.9999999 * (H N / log N) / N) * moment (T N) (T N/10^7) B ≤
      earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hsub : Band N ⊆ main N := fun _ h => (Article169.A78N19.spec hn h).1
  rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun r h _ => add_nonneg (Article169.A78N19.removed_nn hn h _ _)
      (Article169.A78N19.removed_nn hn h _ _)))
  refine le_trans ?_ (sum_le_sum fun r h => top_row hn h)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub' : Band N ⊆ (⌊T N⌋₊).primesLE := sdiff_subset
  rw [moment,← sum_subset hsub' (f:=fun r : ℕ => log r * ramp (T N/10^7) B r) ?_]
  · refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _)
    exact le_trans (min_le_right _ _) (max_le (Nat.cast_nonneg _) (sub_le_self _ (by positivity)))
  · intro r hr h
    have hr' : r ∈ (⌊T N/10^7⌋₊).primesLE :=
      Classical.byContradiction fun h' => h (mem_sdiff.mpr ⟨hr,h'⟩)
    have hu := (Nat.le_floor_iff (by positivity : 0 ≤ T N/10^7)).mp (Nat.le_of_mem_primesLE hr')
    rw [ramp,max_eq_left (sub_nonpos.mpr hu),min_eq_right (sub_nonneg.mpr hb.le),mul_zero]

theorem full_finite (hn : threshold ≤ N) :
    26.15933 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have h₁ : T N/10^7 < 0.871*T N := by linarith only [ht]
  have h₂ : 0.871*T N ≤ T N := by linarith only [ht]
  have ha := Article169.BG13.scale (Article169.A78N19.top_large hn)
  have h := layer (by positivity) h₁ h₂ ha.1
    (fun u hu hu' => ha.2 u ((by positivity : 0 ≤ T N/10^7).trans hu) (hu'.trans h₂))
  have hk : 26.15933 * (N:ℝ) ≤ 63.9999999 * moment (T N) (T N/10^7) (0.871*T N) := by
    linarith only [h,Article169.A78N19.top_sq hn,hp]
  refine le_trans ?_ (full_layer hn h₁ h₂)
  field_simp
  simpa only [mul_comm (0.871:ℝ)] using hk

private theorem full_two (hn : threshold ≤ N) (ha : Acc (T N)) :
    31.999979 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have h₁ : T N/10^7 < T N := by linarith only [ht]
  have h := layer (by positivity) h₁ le_rfl ha.1 (C:=1) (E:=T N/10^8)
    (fun u hu hu' => by
      rw [one_mul]
      exact ha.2 u ((by positivity : 0 ≤ T N/10^7).trans hu) hu')
  have hk : 31.999979 * (N:ℝ) ≤ 63.9999999 * moment (T N) (T N/10^7) (T N) := by
    linarith only [h,Article169.A78N19.top_sq hn,hp]
  refine le_trans ?_ (full_layer hn h₁ le_rfl)
  field_simp
  linarith only [hk]
#print axioms full_finite

theorem finite_remainder (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + A78N09.credit N + 26.15933 * (H N / log N) ≤
      5.25343840868536930937467 * H N + A78N09.remainder N := by
  have h := A78N09.before_rounding hn he
  have hc := A78N09.cancellation hn
  have hu := omitted hn
  have hsum := mul_le_mul_of_nonneg_left (B76N09.one_interval hn) (P13.hpos (above hn)).le
  unfold A76N09.cost at hsum
  rw [mul_sum] at hsum
  unfold A78N09.unitCost at h hc
  unfold B76N09.factor at hc hu
  linarith only [h,hc,hu,hsum,P13.hpos (above hn),full_finite hn]
#print axioms finite_remainder


def gain79 (N : ℕ) (a b : ℝ) :=
  max (A77N09.gain N + a * (H N / log N))
    ((roughComposites N).card + ((Q06.diagonal N).card:ℝ) + imbalance N + b * (H N / log N))

private theorem collect (hn : threshold ≤ N) (he : Even N) {x z : ℝ}
    (hx : x * (H N / log N) ≤ lateLoss N)
    (hz : z * (H N / log N) ≤ earlyLoss N + lateLoss N)
    (h₁ : 2*x ≤ z) (h₂ : x ≤ 13.079) :
    gain79 N (2*x) z ≤ recovered N := by
  have hnn := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have hle := mul_le_mul_of_nonneg_right h₁ hnn
  have hearly := (mul_le_mul_of_nonneg_right h₂ hnn).trans (early_floor hn he)
  have hi : 0 ≤ imbalance N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [gain79,recovered]
  refine max_le ?_ (le_trans ?_ (le_max_left _ _))
  · rw [A77N09.gain,← max_add_add_right]
    apply max_le_max
    · linarith only [hz,hle,hi]
    · have hl := le_max_left (front N + earlyLoss N) (back N + lateLoss N)
      have hr := le_max_right (front N + earlyLoss N) (back N + lateLoss N)
      rcases le_total (front N) (back N) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hr,hx]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hl,hearly]
  · linarith only [hz]

theorem finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + gain79 N 3.1692 26.15933 ≤
      5.253438408685369297579384000000002 * H N + error N := by
  have h := collect hn he (late_finite hn) (full_finite hn) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*1.5846 = 3.1692 by norm_num] at h
  exact (add_le_add le_rfl h).trans (pointwise hn he)

theorem stronger : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + gain79 N 9.70782 31.999979 ≤
      5.253438408685369297579384000000003 * H N := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A78N19.distribution_top,recovered_upper]
    with N hn ha hu he
  have h := collect hn he (late_two hn ha) (full_two hn ha) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*4.85391 = 9.70782 by norm_num] at h
  exact (add_le_add le_rfl h).trans (hu he)

/-- The same scalar increment is available whichever R78 branch wins. -/
theorem additive : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + A78N19.improvement N + 0.000629 * (H N / log N) ≤
      5.253438408685369297579384000000003 * H N := by
  filter_upwards [eventually_ge_atTop threshold,stronger] with N hn hu he
  refine le_trans ?_ (hu he)
  rw [add_assoc,A78N19.improvement,← max_add_add_right,gain79]
  refine add_le_add le_rfl (max_le_max ?_ ?_) <;>
    linarith only [div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.174842738628462312420615999999998 * H N + 6.16568954546229764 * (H N / log N) -
      29.983 * Charge55.totalErr N - Window78.cost N + Window78.credit N +
      gain79 N 3.1692 26.15933 - error N < (D b170 N:ℝ) := by
  linarith only [Window78.combined hn he,finite hn he]

theorem count_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.174842738628462312420615999999996 * H N + 6.16568954546229764 * (H N / log N) -
      Window78.cost N + Window78.credit N + gain79 N 9.70782 31.999979 < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,stronger] with N hn hb hu he
  linarith only [Window78.combined hn he,hu he,Band55.small_error hn hb,P13.hpos (above hn)]
#print axioms pointwise
#print axioms error_eventual
#print axioms stronger
#print axioms additive
#print axioms count
#print axioms count_eventual

/-! Threshold version with the R78 switches retained. Every tile can
use the earlier linear weights, the Selberg cap, or the new level.
All three are converted to the same unit before taking a minimum. -/
open A78N09 (unitCost localCount)
open private Article169.A78N09.included Article169.A78N09.exists_best Article169.A78N09.unit_nn
  Article169.A78N09.unit_sum Article169.A78N09.loss_sum
  Article169.A78N09.full Article169.A78N09.empty_start from A78N09
open private Article169.R64A08.y from R64A08

def clipped (N r a b : ℕ) :=
  min (drift N r a b) (A78N09.capped N r a b +
    proportion N a b * ((B76N09.factor - κ) * unitCost N r))

private def overhead (N r : ℕ) :=
  A78N09.loss N r + 2*Y N r + 1/10^120 * (κ * unitCost N r)

private theorem old_nn (hn : threshold ≤ N) (r : ℕ) : 0 ≤ A78N09.loss N r := by
  have := Article169.A78N09.unit_nn hn r
  unfold A78N09.loss Article169.R64A08.y L17.budget B76N09.factor
  positivity

private theorem overhead_nn (hn : threshold ≤ N) (r : ℕ) : 0 ≤ overhead N r := by
  have := old_nn hn r
  have hu := Article169.A78N09.unit_nn hn r
  unfold overhead y factor79
  positivity

private theorem overhead_sum (hn : threshold ≤ N) :
    (∑ r ∈ main N, overhead N r) ≤ 6 * (H N / 10^100) := by
  have he : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (ends hn)
    intro r _ _
    unfold y
    positivity
  rw [show (∑ r ∈ main N, overhead N r) =
    (∑ r ∈ main N, A78N09.loss N r) + (∑ r ∈ main N, 2 * Y N r) +
      1/10^120 * (κ * ∑ r ∈ main N, unitCost N r) by
        simp only [overhead,sum_add_distrib,mul_sum]]
  unfold factor79
  linarith only [he,Article169.A78N09.loss_sum hn,Article169.A78N09.unit_sum hn,P13.hpos (above hn)]

private theorem tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤ proportion N a b * (κ * unitCost N r) +
      clipped N r a b + overhead N r := by
  have hinc := Article169.A78N09.included hn hr a b
  have hcard : localCount N r a b ≤ ((slice N a b r).card:ℝ) := by
    rw [localCount,← Nat.cast_add,← card_union_of_disjoint hinc.2.2]
    refine Nat.cast_le.mpr (card_le_card fun q hq => mem_filter.mpr ⟨hinc.1 hq,?_⟩)
    have h := hinc.2.1 hq
    rwa [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr).pos,
      Nat.le_div_iff_mul_le (row_prime hr).pos,mul_comm q r] at h
  have h := hcard.trans (local_bound hn he hr hab hb)
  rw [mul_assoc κ] at h
  change _ ≤ _ * (κ * unitCost N r) + 2 * Y N r + drift N r a b at h
  have hy : 0 ≤ 2 * Y N r := by unfold y; positivity
  have hu := mul_nonneg (by norm_num [factor79] : 0 ≤ κ) (Article169.A78N09.unit_nn hn r)
  rw [clipped,← min_add_add_left,← min_add_add_right]
  unfold overhead
  exact le_min (by linarith only [h,old_nn hn r])
    (by linarith only [A78N09.tile hn he hr hab hb,hy,hu])

def pick (N r x : ℕ) :=
  min (clipped N r 0 x + clipped N r x N)
    (clipped N r (r^2) N - proportion N 0 (r^2) * (κ * unitCost N r))

private theorem exists_pick (N r : ℕ) : ∃ x ∈ range (N+1), ∀ y ∈ range (N+1),
    pick N r x ≤ pick N r y :=
  exists_min_image _ _ (nonempty_range_iff.mpr (Nat.succ_ne_zero N))

def best79 (N r : ℕ) := Classical.choose (exists_pick N r)
def net79 (N : ℕ) := ∑ r ∈ main N, pick N r (best79 N r)

theorem net_le (hn : threshold ≤ N) :
    net79 N ≤ A78N09.net N + 0.00000000000000001179528269873640 * H N := by
  have h (r : ℕ) (hr : r ∈ main N) :
      pick N r (best79 N r) ≤ A78N09.selected N r (A78N09.best N r) +
        (B76N09.factor - κ) * unitCost N r := by
    have hs := (mem_filter.mp (Article169.A76N09.sub hr)).2.le
    let x := A78N09.best N r
    have ht : x ≤ N := by
      unfold x A78N09.best
      exact Nat.le_of_lt_succ (mem_range.mp (Classical.choose_spec (Article169.A78N09.exists_best N r)).1)
    refine le_trans ((Classical.choose_spec (exists_pick N r)).2 x
      (mem_range.mpr (Nat.lt_succ_of_le ht))) ?_
    rw [pick,A78N09.selected,← min_add_add_right]
    have e (a : ℕ) (ha : a ≤ N) := congrArg
      (fun z : ℝ => z * ((B76N09.factor - κ) * unitCost N r)) (Article169.A78N09.full hn ha)
    have c (a b : ℕ) : clipped N r a b ≤ A78N09.capped N r a b +
        proportion N a b * ((B76N09.factor - κ) * unitCost N r) := min_le_right _ _
    unfold x at *
    apply min_le_min
    · linarith only [c 0 (A78N09.best N r),c (A78N09.best N r) N,
        e (A78N09.best N r) ht]
    · linarith only [c (r^2) N,e (r^2) hs]
  have hw := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at hw
  unfold net79 A78N09.net
  refine hw.trans (add_le_add le_rfl ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (Article169.A78N09.unit_sum hn)
    (by norm_num [factor79,B76N09.factor] : 0 ≤ B76N09.factor - κ)) ?_
  unfold factor79 B76N09.factor
  linarith only [P13.hpos (above hn)]

theorem optimized (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + A78N09.credit N ≤ 5.253438408685369297579384000000002 * H N + net79 N := by
  have loc (r : ℕ) (hr : r ∈ main N) : ((Q16.Q N r).card:ℝ) + (more N 0 N r).card ≤
      κ * unitCost N r + pick N r (best79 N r) + 2 * overhead N r + 1 := by
    have hr' := Article169.A76N09.sub hr
    have ht : best79 N r ≤ N := Nat.le_of_lt_succ (mem_range.mp
      (Classical.choose_spec (exists_pick N r)).1)
    have hsq : r^2 ≤ N := (mem_filter.mp hr').2.le
    unfold pick
    rcases min_choice (clipped N r 0 (best79 N r) + clipped N r (best79 N r) N)
      (clipped N r (r^2) N - proportion N 0 (r^2) * (κ * unitCost N r)) with hx|hx
    · rw [hx,A78N09.glue hr' ht]
      have hp := congrArg (fun z : ℝ ↦ z * (κ * unitCost N r)) (Article169.A78N09.full hn ht)
      linarith only [tile hn he hr' (Nat.zero_le _) ht,tile hn he hr' ht le_rfl,hp]
    · rw [hx,A78N09.glue hr' hsq]
      have hp := congrArg (fun z : ℝ ↦ z * (κ * unitCost N r)) (Article169.A78N09.full hn hsq)
      have hl : 0 ≤ overhead N r := overhead_nn hn r
      linarith only [tile hn he hr' hsq le_rfl,hp,hl,Article169.A78N09.empty_start hr']
  have hs := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hu := covered hn
  unfold pairs at hu
  unfold A78N09.credit net79
  unfold factor79 at hs
  linarith only [hs,hu,overhead_sum hn,hcard,P13.hpos (above hn),Article169.A78N09.unit_sum hn]

#print axioms net_le
#print axioms optimized

/-- Keep the old normalization in this comparison. -/
theorem compare_net (hn : threshold ≤ N) :
    5.253438408685369297579384000000002 * H N + net79 N ≤
      5.25343840868536930937467 * H N + A78N09.net N := by
  linarith only [net_le hn,P13.hpos (above hn)]

/-- The new error uses only a prime-power sum modulo d and its expected term.
In particular no estimate for a count of prime values of N-rq is assumed. -/
def progressionSum (N r x : ℕ) :=
  (∑ d ∈ BG06.moduli N, Λ₀ N r d * F20.psiAP (x:ℝ) d (BG06.residue N r d))
    - x * mean N r

theorem drift_eq (hn : threshold ≤ N) (hr : r ∈ rows N) (hab : a ≤ b) (hb : b ≤ N) :
    drift N r a b = (progressionSum N r (b/r) - progressionSum N r (a/r)) /
      log ((N:ℝ)^((1-1/10^37):ℝ) / r) := by
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hs : Ioc (a/r) (b/r) = Icc 1 (b/r) \ Icc 1 (a/r) := by
    refine Finset.ext fun q ↦ ?_
    rw [mem_Ioc,Finset.mem_sdiff,mem_Icc,mem_Icc]
    have ha0 : 0 ≤ a/r := Nat.zero_le _
    omega
  rw [drift,hs,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hx),
    prefix_eq hn hr (Nat.div_le_div_right hb),prefix_eq hn hr (Nat.div_le_div_right (hab.trans hb)),
    progressionSum,progressionSum,y]
  ring

def residual (N : ℕ) := ∑ r ∈ main N, drift N r (r^2) N

theorem net_residual (hn : threshold ≤ N) :
    net79 N + 26.159329 * (H N / log N) ≤ residual N := by
  have h (r : ℕ) (hr : r ∈ main N) : pick N r (best79 N r) +
      κ * (proportion N 0 (r^2) * unitCost N r) ≤ drift N r (r^2) N := by
    have ht := (mem_filter.mp (Article169.A76N09.sub hr)).2.le
    have hp := (Classical.choose_spec (exists_pick N r)).2 (r^2)
      (mem_range.mpr (Nat.lt_succ_of_le ht))
    have hu : clipped N r (r^2) N ≤ drift N r (r^2) N := min_le_left _ _
    change pick N r (best79 N r) ≤ pick N r (r^2) at hp
    have hle : pick N r (best79 N r) ≤ clipped N r (r^2) N -
        proportion N 0 (r^2) * (κ * unitCost N r) := by
      refine hp.trans ?_
      unfold pick
      exact min_le_right _ _
    linarith only [hle,hu]
  have hs := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at hs
  change net79 N + κ * A78N09.omitted N ≤ residual N at hs
  have hc := (full_finite hn).trans (omitted hn)
  unfold B76N09.factor at hc
  unfold factor79 at hs
  linarith only [hs,hc,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem residual_eventual : ∀ᶠ N : ℕ in atTop, residual N ≤ H N / 10^117 := by
  filter_upwards [eventually_ge_atTop threshold,distribution] with N hn hd
  have h (r : ℕ) (hr : r ∈ main N) :=
    drift_upper hn (Article169.A76N09.sub hr) (hd r hr)
      (mem_filter.mp (Article169.A76N09.sub hr)).2.le le_rfl
  have hs := sum_le_sum h
  simp only [mul_assoc κ,← mul_sum] at hs
  have hu := Article169.A78N09.unit_sum hn
  unfold unitCost at hu
  rw [← mul_sum] at hu
  unfold residual
  unfold factor79 at hs
  linarith only [hs,hu,P13.hpos (above hn)]

theorem count_net (hn : threshold ≤ N) (he : Even N) :
    0.174842738628462312420615999999998 * H N + 6.16568954546229764 * (H N / log N) -
      29.983 * Charge55.totalErr N - Window78.cost N + Window78.credit N +
      A78N09.credit N - net79 N < (D b170 N:ℝ) := by
  linarith only [Window78.combined hn he,optimized hn he]

/-- The two credits use overlapping candidates, hence take the better
net bound after accounting for the respective arithmetic errors. -/
theorem count_best (hn : threshold ≤ N) (he : Even N) :
    0.174842738628462312420615999999998 * H N + 6.16568954546229764 * (H N / log N) -
      29.983 * Charge55.totalErr N - Window78.cost N + Window78.credit N +
      max (A78N09.credit N - net79 N) (gain79 N 3.1692 26.15933 - error N) <
      (D b170 N:ℝ) := by
  rw [add_max]
  exact max_lt (by linarith only [count_net hn he]) (by linarith only [count hn he])

#print axioms compare_net
#print axioms drift_eq
#print axioms net_residual
#print axioms residual_eventual
#print axioms count_best
end Article169.A79N19
