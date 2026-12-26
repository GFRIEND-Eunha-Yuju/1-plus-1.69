import Route60.Base60
import Route59.P15

/-! Switch on the active rows only. Keep the von Mangoldt mass outside the
target pairs as a nonnegative charge, with the logarithm of each row as divisor.
The finite bound uses the old BV range. The eventual bound uses a wider range. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.BQ06
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BP06.span Article169.BP06.bounds Article169.BP06.row_length
  from Route59.P06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.T17.start_gap from Route54.T17
open private Article169.BN06.short Article169.BN06.in_strip from Route58.N06
open private Article169.BE13.x Article169.BE13.w Article169.BE13.strip
  Article169.BE13.strip_mem Article169.BE13.poly Article169.BE13.majorant
  Article169.BE13.poly_nonneg Article169.BE13.integrated Article169.BE13.saved
  Article169.BE13.delta Article169.BE13.earlyBand from Route56.E13
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N r d M : ℕ} {t : ℝ}

/-- The modulus range is measured relative to the length of the switched row. -/
def uniform (b : ℝ) (M : ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ d, (a d).Coprime d) → ∀ X : ℕ, X ≤ M →
    (∑ d ∈ Icc 1 ⌊(M:ℝ)^b⌋₊, |F20.psiAP X d (a d) - (X:ℝ) / d.totient|) ≤
      (M:ℝ) / (1 + log M)^135

private theorem bv {b : ℝ} (hb : b < 0.5) : ∀ᶠ M : ℕ in atTop, uniform b M := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  have hg := (isLittleO_log_rpow_rpow_atTop B (sub_pos.mpr hb)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hg,
    Distribution51.absorb K, eventually_ge_atTop (2:ℕ)] with M hl hk hm a ha X hx
  have hp : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M from hm)
  have h0 := zero_lt_one.trans hp
  have hL := log_pos hp
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (rpow_pos_of_pos hL _),
    abs_of_pos (rpow_pos_of_pos h0 _)] at hl
  have hcap : (M:ℝ)^b ≤ √(M:ℝ) / log M ^ B := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (M:ℝ)^b)).trans_eq ?_
    rw [← rpow_add h0, add_sub_cancel, Real.sqrt_eq_rpow]
    norm_num
  refine le_trans ?_ ((h M (by exact_mod_cast hm) a ha (fun _ => (X:ℝ))
    (fun _ => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hx⟩)).trans hk)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono hcap))
    fun _ _ _ => abs_nonneg _

private def u (N r : ℕ) := Article169.BP06.span N r
private def radius (t : ℝ) (N r : ℕ) := (N:ℝ) ^ (t * u N r)
private def lam (t : ℝ) (N r : ℕ) := Kernel53.coeff true N 0.1249 (radius t N r)

private theorem range_u (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0.5 ≤ u N r ∧ u N r ≤ 0.58825 := Article169.BP06.bounds hn hr

/-- The cost of presieving is at most 10⁻¹⁰ of the ambient exponent. -/
private theorem pre (hn : threshold ≤ N) :
    T17.pre N 0.1249 ≤ (N:ℝ) ^ (0.0000000001:ℝ) := by
  have hn0 := zero_lt_one.trans (Article169.BG06.large hn)
  have aux (k : ℕ) (hk : 5 ≤ k) : 100000 ≤ E 1 k := by
    rw [E_one]
    exact le_trans (by decide : 100000 ≤ 10^5) (Nat.pow_le_pow_right (by decide) hk)
  have hs : 100000 ≤ Mertens52.start := by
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
  have hs' : (100000:ℝ) ≤ Mertens52.start := by exact_mod_cast hs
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
  linarith only [hlarge, mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num) hs' 2) (sq_nonneg (Mertens52.start:ℝ))]

private theorem level (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t) :
    Kernel53.level N 0.1249 (radius t N r) = radius t N r := by
  have hu := (range_u hn hr).1
  apply max_eq_right
  apply rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
  exact le_trans (by norm_num) (mul_le_mul ht hu (by norm_num) (by linarith only [ht]))

private theorem support (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t)
    (hd : d ∈ BG06.moduli N) (hw : lam t N r d ≠ 0) :
    d ∈ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t + 0.000000001)⌋₊ := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩
  have h := (T17.coeff_bounds (D := radius t N r) hn (by norm_num : (0:ℝ) < 0.1249) true hd).2 hw
  rw [level hn hr ht, radius] at h
  refine h.le.trans ((mul_le_mul_of_nonneg_right (pre hn) (by positivity)).trans ?_)
  refine le_trans ?_ (rpow_le_rpow (by positivity) (Article169.BP06.row_length hn hr)
    (by linarith only [ht] : 0 ≤ t + 0.000000001))
  rw [← rpow_add (zero_lt_one.trans (Article169.BG06.large hn)), ← rpow_mul (Nat.cast_nonneg _)]
  change _ ≤ (N:ℝ) ^ (u N r * (t + 0.000000001))
  apply rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
  linarith only [(range_u hn hr).1]

private theorem window (hn : threshold ≤ N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) : 0.245 ≤ t * u N r ∧ t * u N r ≤ 0.295 := by
  obtain ⟨h1,h2⟩ := range_u hn hr
  exact ⟨le_trans (by norm_num) (mul_le_mul ht.1 h1 (by norm_num) (by linarith only [ht.1])),
    (mul_le_mul ht.2 h2 (by linarith only [h1]) (by norm_num)).trans (by norm_num)⟩

/-- Multiplication by the actual modulus exponent cancels the reciprocal branch of F. -/
private theorem density (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) :
    wDensity (BG06.sieving N) Decomp.gShift (lam t N r) * (t * u N r) ≤
      4.000000598 * CN N / log N := by
  obtain ⟨hl,hu⟩ := window hn hr ht
  have ht0 : 0 < t * u N r := by linarith only [hl]
  have hL := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hs : log (Kernel53.level N 0.1249 (radius t N r)) / log (Core53.z N 0.1249) =
      t * u N r / 0.1249 := by
    rw [level hn hr ht.1, radius, Core53.z, log_rpow hp, log_rpow hp,
      mul_div_mul_right _ _ hL.ne']
  have hf : Kernel53.factor true N 0.1249 (radius t N r) * (t * u N r) ≤ 0.444911935481 := by
    have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^12)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
    simp only [Kernel53.factor, ite_true, hs]
    rw [buchstabF_on_zero_three _ (div_pos ht0 (by norm_num)) (by
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [hu]), S12.preGen_error, add_mul,
      show cBuchstab / (t * u N r / 0.1249) * (t * u N r) =
        cBuchstab * 0.1249 by rw [div_div_eq_mul_div, div_mul_cancel₀ _ ht0.ne']]
    exact (add_le_add (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.1249))
      (mul_le_mul heps hu ht0.le (by norm_num))).trans (by norm_num)
  have hd := (le_div_iff₀ hL).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1249) (by norm_num))
  refine (mul_le_mul_of_nonneg_right
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.1249) (radius t N r)).2 ht0.le).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 0.444911935481)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hL.le
  linarith only [Sector.cn N]

private theorem residual (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (↑(N/r+1 : ℕ) : ℝ) / (1 + log (↑(N/r+1 : ℕ) : ℝ))^135 ≤
      ((N:ℝ)/r) * (0.000000001 * CN N / log N) := by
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
  have h2 : 2 * log N ≤ (0.000000001 * CN N) * (1 + log x)^135 := by
    have hc : 0.00000000065 ≤ 0.000000001 * CN N := by linarith only [Sector.cn N]
    have hlog : 10^11 ≤ 1 + log x := by linarith only [ht,Sector.at_tower hn]
    refine le_trans ?_ (mul_le_mul hc (pow_le_pow_right₀ hx (by decide : 2 ≤ 135))
      (sq_nonneg _) (by linarith only [hc]))
    linarith only [mul_le_mul_of_nonneg_right hlog (zero_le_one.trans hx),ht,hl]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl]
  exact (mul_le_mul_of_nonneg_right hu hl.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (N:ℝ)/r)])

/-- Sift the complementary value while retaining the prime power weight in q. -/
def weight (N r q : ℕ) : ℝ :=
  vonMangoldt q * siftInd (BG06.sieving N) (N-r*q)

private theorem weight_pos (N r q : ℕ) : 0 ≤ weight N r q :=
  mul_nonneg vonMangoldt_nonneg (by unfold siftInd; split <;> norm_num)

/-- Charge the exact mass outside the target pairs, in units of the row logarithm. -/
def extra (N r : ℕ) : ℝ :=
  (∑ q ∈ Icc 1 (N/r) \ Q16.Q N r, weight N r q) / log ((N:ℝ)/r)

def credit (N : ℕ) : ℝ := ∑ r ∈ BE13.active N, extra N r

private theorem switch (hn : threshold ≤ N) (hr : r ∈ rows N) (t : ℝ) :
    (∑ q ∈ Icc 1 (N/r), weight N r q) ≤ ∑ d ∈ BG06.moduli N,
      lam t N r d * F20.psiAP ((N/r : ℕ) : ℝ) d (BG06.residue N r d) := by
  have hD : 1 < Kernel53.level N 0.1249 (radius t N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  have upper (n : ℕ) : siftInd (BG06.sieving N) n ≤
      wSum (BG06.sieving N) (lam t N r) n :=
    (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper n
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (upper (N-r*q)) (show 0 ≤ vonMangoldt q from vonMangoldt_nonneg)).trans_eq ?_
  simp only [wSum, sum_filter, mul_sum, F20.psiAP, Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun q hq => ?_
  simp only [BG06.switch_iff hn hr hd (mem_Icc.mp hq).2]
  split <;> simp [mul_comm]

private theorem error (hn : threshold ≤ N) (hr : r ∈ rows N) (ht : 0.49 ≤ t)
    (hb : uniform (t+0.000000001) (N/r+1)) :
    (∑ q ∈ Icc 1 (N/r), weight N r q) -
      ((N/r : ℕ):ℝ) * wDensity (BG06.sieving N) Decomp.gShift (lam t N r) ≤
        ((N:ℝ)/r) * (0.000000001 * CN N / log N) := by
  let x : ℝ := (N/r : ℕ)
  let e (d : ℕ) := F20.psiAP x d (BG06.residue N r d) - x / d.totient
  let A := (BG06.moduli N).filter fun d => lam t N r d ≠ 0
  have hsub : A ⊆ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(t+0.000000001)⌋₊ :=
    fun _ h => support hn hr ht (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  refine (sub_le_sub (switch hn hr t) le_rfl).trans ?_
  calc
    _ = ∑ d ∈ BG06.moduli N, lam t N r d * e d := by
      rw [wDensity, BG06.moduli, modulus, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
      unfold e x
      ring
    _ = ∑ d ∈ A, lam t N r d * e d := (sum_filter_of_ne fun d _ h => left_ne_zero_of_mul h).symm
    _ ≤ ∑ d ∈ A, |e d| := by
      refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=radius t N r) hn
        (by norm_num : (0:ℝ) < 0.1249) true (mem_filter.mp hd).1).1
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) (N/r) (Nat.le_succ _)).trans (residual hn hr))

private theorem mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.000000001) (N/r+1)) :
    (∑ q ∈ Icc 1 (N/r), weight N r q) * (t * u N r) ≤
      4.000000599 * (((N:ℝ)/r) * (CN N / log N)) := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  obtain ⟨h1,h2⟩ := window hn hr ht
  have hu := mul_le_mul_of_nonneg_right
    (show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le)
    (by positivity : 0 ≤ 4.000000598 * CN N / log N)
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (error hn hr ht.1 hb))
    (show 0 ≤ t * u N r by linarith only [h1])).trans ?_
  rw [add_mul, mul_assoc (↑(N/r : ℕ) : ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (show t * u N r ≤ 1 by linarith only [h2]) (by positivity))
    ((mul_le_mul_of_nonneg_left (density hn he hr ht) (Nat.cast_nonneg _)).trans hu)).trans ?_
  exact le_of_eq (by ring)

private def y (N r : ℕ) : ℝ := (N:ℝ) ^ (0.9999999999:ℝ) / r

private theorem logs (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log (y N r) = (u N r - 0.0000000001) * log N ∧
    log ((N:ℝ)/r) = u N r * log N := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [y, log_div (by positivity) hpr.ne', log_rpow hp, log_div hp.ne' hpr.ne',
    u, Article169.BP06.span, Article169.BE13.x, sub_add_cancel, sub_mul, sub_mul, one_mul,
    div_mul_cancel₀ _ (log_pos (Article169.BG06.large hn)).ne']
  exact ⟨by ring,rfl⟩

private theorem logbounds (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0.9999999998 * u N r * log N ≤ log (y N r) ∧ log (y N r) ≤ log ((N:ℝ)/r) := by
  rw [(logs hn hr).1, (logs hn hr).2]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (log_pos (Article169.BG06.large hn)).le <;>
    linarith only [(range_u hn hr).1]

private theorem logpos (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0 < log (y N r) := by
  rw [(logs hn hr).1]
  exact mul_pos (by linarith only [(range_u hn hr).1]) (log_pos (Article169.BG06.large hn))

theorem credit_nonneg (hn : threshold ≤ N) : 0 ≤ credit N := by
  refine sum_nonneg fun r hr => div_nonneg (sum_nonneg fun q _ => weight_pos N r q) ?_
  have hh : r ∈ rows N := (mem_filter.mp hr).1
  exact (logpos hn hh).le.trans (logbounds hn hh).2

/-- The two discarded intervals have a common power saving independent of the row. -/
private theorem ends (hn : threshold ≤ N) :
    (∑ r ∈ BE13.active N, 2 * y N r) ≤ H N / 10^100 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  let a := 0.0000000001 * log N
  have hpow := pow_div_factorial_le_exp a (by unfold a; positivity) 3
  norm_num [Nat.factorial] at hpow
  have hg : 10^101 * log N ^ 2 ≤ exp a := by
    refine le_trans ?_ hpow
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) (sq_nonneg (log N)),sq_nonneg (log N)]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ht : (N:ℝ)^(0.9999999999:ℝ) ≤ H N / 10^100 := by
    rw [rpow_def_of_pos hp,show log N * 0.9999999999 = log N - a by unfold a; ring,
      exp_sub,exp_log hp,H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hg hcn.le,
      mul_le_mul_of_nonneg_right (Sector.cn N).le (sq_nonneg (log N)),sq_nonneg (log N)]
  have hs : BE13.active N ⊆ rows N := filter_subset _ _
  have hrec : ∑ r ∈ BE13.active N, 1 / (r:ℝ) ≤ 0.1942 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (BG06.reciprocal hn)
  calc
    _ = 2 * (N:ℝ) ^ (0.9999999999:ℝ) * (∑ r ∈ BE13.active N, 1 / (r:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by unfold y; ring
    _ ≤ 2 * (N:ℝ) ^ (0.9999999999:ℝ) * 0.1942 :=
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
    exact mul_lt_mul_of_pos_right (by linarith only [(range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have hpoint (q : ℕ) (hq : q ∈ Q16.Q N r) :
      (1:ℝ) ≤ weight N r q / log (y N r) + (if (q:ℝ) ≤ y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ y N r then 1 else 0) := by
    have hnq := div_nonneg (weight_pos N r q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨hprime,_,_,hval,_⟩ := mem_filter.mp hq
    have hs : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      exact ((S10.small_lt_z hn h).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hval).mp hdiv))
    rw [add_zero,add_zero,one_le_div hl,weight,hs,mul_one,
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
    div_le_div_of_nonneg_left (sum_nonneg fun q _ => weight_pos N r q) hl (logbounds hn hr).2
  rw [← sum_sdiff hsub, add_div]
  linarith only [hh,hx,hq,hv]

/-- Local estimate before summation. The row charge may be multiplied by
any nonnegative function of r without modifying the distribution input. -/
theorem row_charge (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.000000001) (N/r+1)) :
    (((Q16.Q N r).card:ℝ) + extra N r - 2 * ((N:ℝ)^ (0.9999999999:ℝ) / r)) *
      (t * log ((N:ℝ)/r)^2) ≤ 4.0000006 * (((N:ℝ)/r) * CN N) := by
  let D := (∑ q ∈ Icc 1 (N/r), weight N r q) / log (y N r)
  let A := ((N:ℝ)/r) * CN N
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have htu : 0 ≤ t * u N r := by linarith only [(window hn hr ht).1]
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := div_nonneg (sum_nonneg fun q _ => weight_pos N r q) (logpos hn hr).le
  have h : D * (0.9999999998 * u N r * log N) * (t * u N r) ≤
      4.000000599 * (((N:ℝ)/r) * (CN N / log N)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logbounds hn hr).1 hd) htu).trans ?_
    rw [show D * log (y N r) = (∑ q ∈ Icc 1 (N/r), weight N r q)
      from div_mul_cancel₀ _ (logpos hn hr).ne']
    exact mass hn he hr ht hb
  have hh := mul_le_mul_of_nonneg_right h hl.le
  rw [mul_assoc (4.000000599:ℝ),mul_assoc ((N:ℝ)/r), div_mul_cancel₀ _ hl.ne'] at hh
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (compare hn hr))
    (by positivity : 0 ≤ t * log ((N:ℝ)/r)^2)).trans ?_
  rw [(logs hn hr).2]
  change D * (t * (u N r * log N)^2) ≤ 4.0000006 * A
  change _ ≤ 4.000000599 * A at hh
  linarith only [hh,ha]

private def price (N r : ℕ) :=
  Article169.BE13.w N r * Article169.BE13.poly (Article169.BE13.x N r)

private theorem quote {k : ℝ} (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.000000001) (N/r+1))
    (hk : 4.0000006 ≤ k * t) :
    ((Q16.Q N r).card:ℝ) + extra N r ≤ k * H N * price N r + 2 * y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp : 0 < log ((N:ℝ)/r) := (logpos hn hr).trans_le (logbounds hn hr).2
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hx := Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)
  have hw : Article169.BE13.w N r = (Article169.BE13.x N r + 0.41175) / r := by
    rw [Article169.BE13.w, Article169.BE13.x, sub_add_cancel]
    ring
  have hm : 1 ≤ (Article169.BE13.x N r + 0.41175) * u N r ^ 2 *
      Article169.BE13.poly (Article169.BE13.x N r) := Article169.BE13.majorant hx
  apply sub_le_iff_le_add.mp
  apply le_of_mul_le_mul_right _ (show 0 < t * log ((N:ℝ)/r)^2 by positivity)
  refine (row_charge hn he hr ht hb).trans ?_
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ((N:ℝ)/r) * CN N)).trans ?_
  have hkt : 0 ≤ k * t := by linarith only [hk]
  refine (le_mul_of_one_le_right (mul_nonneg hkt (by positivity)) hm).trans_eq ?_
  rw [price,hw,(logs hn hr).2,H]
  field_simp

/-- On the lower rectangle the condition q^b170 < r beats the sieve.
Remove its full polynomial mass before applying the row estimate. -/
private theorem active_price (hn : threshold ≤ N) :
    (∑ r ∈ BE13.active N, price N r) ≤ 0.656679801085919 := by
  let s := (Article169.BE13.strip N).filter fun p =>
    ¬ Article169.BE13.x N p ≤ Article169.BE13.delta
  have hsub : BE13.active N ⊆ s := by
    intro r hr
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨Article169.BN06.in_strip hr,fun hx => h ?_⟩
    unfold Article169.BE13.x Article169.BE13.delta at hx
    linarith only [hx]
  have hs := sum_filter_add_sum_filter_not (Article169.BE13.strip N)
    (fun r => Article169.BE13.x N r ≤ Article169.BE13.delta) (price N)
  change (∑ r ∈ Article169.BE13.earlyBand N, price N r) + (∑ r ∈ s, price N r) =
    ∑ r ∈ Article169.BE13.strip N, price N r at hs
  have h1 : 0.000098356401422 ≤ ∑ r ∈ Article169.BE13.earlyBand N, price N r :=
    Article169.BE13.saved hn
  have h2 : (∑ r ∈ Article169.BE13.strip N, price N r) ≤ 0.656778157487341 :=
    Article169.BE13.integrated hn
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans (by linarith only [hs,h1,h2])
  intro r hr _
  exact mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg r)
    (Nat.cast_nonneg _)) (log_natCast_nonneg N))
    (Article169.BE13.poly_nonneg (Article169.BE13.strip_mem hn (mem_filter.mp hr).1))

/-- Only rows above the power-saving rectangle require distribution.
Both the diagonal and the complementary charge are retained. -/
theorem charged (hn : threshold ≤ N) (he : Even N) (ht : 0.49 ≤ t ∧ t ≤ 0.5)
    (hb : ∀ r ∈ BE13.active N, uniform (t+0.000000001) (N/r+1)) :
    (OffDiagonal.count N : ℝ) + credit N + (Q06.diagonal N).card ≤
      (4.0000006 / t * 0.656679801085919 + 3 / 10^100) * H N := by
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp := P13.hpos (above hn)
  let k : ℝ := 4.0000006 / t
  have hk : 4.0000006 ≤ k * t := (div_mul_cancel₀ _ ht0.ne').symm.le
  have hh := sum_le_sum (s := BE13.active N) fun r hr =>
    quote hn he (mem_filter.mp hr).1 ht (hb r hr) hk
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hh
  have hs := sum_filter_add_sum_filter_not (rows N)
    (fun r : ℕ => log r / log N ≤ 0.411764013840016) (fun r => ((Q16.Q N r).card:ℝ))
  change (∑ r ∈ BE13.smallRows N, ((Q16.Q N r).card:ℝ)) +
    (∑ r ∈ BE13.active N, ((Q16.Q N r).card:ℝ)) = _ at hs
  have hz := mul_le_mul_of_nonneg_left (active_price hn)
    (by unfold k; positivity : 0 ≤ k * H N)
  rw [count_eq, Nat.cast_sum, ← hs, credit]
  unfold k at hh hz
  linarith only [hh,hz,ends hn,BE13.short_pairs hn,Q06.bound hn]

/-- With the original BP06 hypothesis, even its restriction to active rows suffices. -/
theorem finite (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ BE13.active N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) + credit N + (Q06.diagonal N).card ≤ 5.254490106 * H N := by
  have hu : ∀ r ∈ BE13.active N, uniform (0.499899999+0.000000001) (N/r+1) := by
    rw [show (0.499899999:ℝ)+0.000000001 = 0.4999 by norm_num]
    exact hb
  exact (charged hn he (t:=0.499899999) (by norm_num) hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem count (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) ≤ 5.254490106 * H N := by
  have h := finite hn he fun r hr => hb r (mem_filter.mp hr).1
  linarith only [h,credit_nonneg hn,Nat.cast_nonneg (α:=ℝ) (Q06.diagonal N).card]

/-- The wider BV level is unconditional for all sufficiently long rows. -/
theorem eventual_charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + credit N + (Q06.diagonal N).card ≤ 5.253439218 * H N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (bv (by norm_num : (0.499999998:ℝ)+0.000000001 < 0.5))
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop (m^2)] with N hn hN he
  have hu : ∀ r ∈ BE13.active N, uniform (0.499999998+0.000000001) (N/r+1) := by
    intro r hr
    have hs : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
    exact hm _ (Nat.cast_le.mp (hs.trans (Article169.BG06.scale (mem_filter.mp hr).1)))
  exact (charged hn he (t:=0.499999998) (by norm_num) hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.253439218 * H N ∧
    (Sector.highB N : ℝ) ≤ 5.253439218 * H N := by
  filter_upwards [eventually_ge_atTop threshold,eventual_charged] with N hn h he
  have hb : (Sector.highB N : ℝ) ≤ (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  constructor <;> linarith only [hb,h he,credit_nonneg hn,Nat.cast_nonneg (α:=ℝ) (Q06.diagonal N).card]

/-- Eliminate the off-diagonal variable from the Pool59 sufficient condition.
The balance between the top cost and the displayed credits is still required. -/
theorem without_off : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 38.68592337772 * H N ≤ J07a.credit N + V17.saving N +
      5.3207547 * Third58.refund N + 18 * (credit N + (Q06.diagonal N).card) →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [eventually_ge_atTop threshold, Prefix54.eventual, eventual_charged]
    with N hn hb hc he h
  apply Pool59.count hn he hb
  unfold Sharp54.bill
  linarith only [h,hc he]

end Article169.BQ06
