import Close85
import Ordinary82
import B81N12

/-! Removal of smoothing on the whole logarithmic interval.
The actual support of the bump makes the discrepancy one-sided. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.A86N01
open Finset LeanLab.PNTPort Wider51
open ArithmeticFunction (vonMangoldt)
open private Article169.A81N11.bump Article169.A81N11.bump_nn
  Article169.A81N11.bump_mass Article169.A81N11.bump_support
  Article169.A81N11.supp Article169.A81N11.bump_smooth from A81N11
open private Article169.B81N01.zero_modulus from B81N01

local notation "Λ" => vonMangoldt
local notation "F" => Article169.A81N11.bump
variable {N q : ℕ} {x ε u : ℝ}

def smoothed (χ : DirichletCharacter ℂ q) (ε x : ℝ) : ℂ :=
  ∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 F ε (n / x)

/-- Smoothing leaves each term at or below the endpoint unchanged. -/
theorem below (he : 0 < ε) (hu : 0 < u) (h : u ≤ 1) : Smooth1 F ε u = 1 := by
  rw [Smooth1,MellinConvolutionSymmetric _ _ hu,MellinConvolution]
  refine Eq.trans ?_ (DeltaSpikeMass Article169.A81N11.bump_mass he)
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := hy
  by_cases hd : DeltaSpike F ε y = 0
  · simp [hd]
  have hy1 : 1 ≤ y := by
    by_contra! ht
    have hn : F (y ^ (1 / ε)) ≠ 0 := fun h0 => hd (by rw [DeltaSpike,h0,zero_div])
    exact (Real.rpow_lt_one hy0.le ht (one_div_pos.mpr he)).not_ge
      (Article169.A81N11.bump_support (Function.mem_support.mpr hn)).1
  have hh : 0 < u / y ∧ u / y ≤ 1 := ⟨div_pos hu hy0,(div_le_one hy0).mpr (h.trans hy1)⟩
  simp [hh]

theorem above_spike (he : 0 < ε) (h : (2:ℝ) ^ ε < u) : Smooth1 F ε u = 0 := by
  have hu : 0 < u := (Real.rpow_pos_of_pos (by norm_num) ε).trans h
  rw [Smooth1,MellinConvolutionSymmetric _ _ hu,MellinConvolution]
  refine (MeasureTheory.setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioi ?_).trans
    (by simp)
  intro y hy
  have hy0 : 0 < y := hy
  by_cases hd : DeltaSpike F ε y = 0
  · simp [hd]
  have hy2 := (DeltaSpikeSupport' he hy0.le Article169.A81N11.supp hd).2
  have hno : ¬ (0 < u/y ∧ u/y ≤ 1) := fun hs =>
    (hy2.trans_lt h).not_ge ((div_le_one hy0).mp hs.2)
  simp [hno]

/-- Exact identity, including endpoints that are integers. -/
theorem tail (χ : DirichletCharacter ℂ q) (hx : 0 < x) (he : 0 < ε) :
    smoothed χ ε x - BV.psiChi x χ =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x * (2:ℝ)^ε⌋₊,
        χ (n : ZMod q) * Λ n * Smooth1 F ε (n / x) := by
  let f : ℕ → ℂ := fun n => χ (n : ZMod q) * Λ n * Smooth1 F ε (n / x)
  have hb : x ≤ x * (2:ℝ)^ε :=
    le_mul_of_one_le_right hx.le (Real.one_le_rpow (by norm_num) he.le)
  have ht : smoothed χ ε x = ∑ n ∈ Ioc 0 ⌊x * (2:ℝ)^ε⌋₊, f n := by
    apply tsum_eq_sum
    intro n hn
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    have hlt : x * (2:ℝ)^ε < n :=
      lt_of_not_ge fun hh => hn (mem_Ioc.mpr ⟨h,Nat.le_floor hh⟩)
    have hs : (2:ℝ)^ε < n / x := (lt_div_iff₀ hx).mpr (by rwa [mul_comm])
    simp [above_spike he hs]
  have hp : BV.psiChi x χ = ∑ n ∈ Ioc 0 ⌊x⌋₊, f n := by
    have hs : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp only [mem_Icc,mem_Ioc]; omega
    rw [BV.psiChi,hs]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast h1
    have hu := (Nat.cast_le.mpr h2).trans (Nat.floor_le hx.le)
    simp [f,below he (div_pos hn0 hx) ((div_le_one hx).mpr hu),mul_comm]
  rw [ht,hp,← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hb),add_sub_cancel_left]

theorem one_sided (χ : DirichletCharacter ℂ q) (hx : 0 < x) (he : 0 < ε) :
    ‖BV.psiChi x χ - smoothed χ ε x‖ ≤
      Chebyshev.psi (x * (2:ℝ)^ε) - Chebyshev.psi x := by
  have hb : x ≤ x * (2:ℝ)^ε :=
    le_mul_of_one_le_right hx.le (Real.one_le_rpow (by norm_num) he.le)
  rw [PsiChi.psi_sub_eq hb]
  by_cases hq : q = 0
  · subst q
    rw [smoothed,Article169.B81N01.zero_modulus,norm_zero]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  let _ : NeZero q := ⟨hq⟩
  rw [norm_sub_rev,tail χ hx he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  have hu := div_pos hn0 hx
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have h0 := Smooth1Nonneg Article169.A81N11.bump_nn hu he
  have h1 := Smooth1LeOne Article169.A81N11.bump_nn Article169.A81N11.bump_mass he hu
  have hc : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hΛ,abs_of_nonneg h0]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc hΛ) h1 h0
    (by positivity)).trans_eq (by ring)

#print axioms below
#print axioms one_sided

private theorem even_bound {n : ℕ} (hn : 2 ∣ n) : Λ n ≤ 1 := by
  rw [ArithmeticFunction.vonMangoldt_apply,(Nat.minFac_eq_two_iff n).mpr hn]
  split
  · push_cast
    linarith only [Real.log_two_lt_d9]
  exact zero_le_one

/-- In each adjacent pair one von Mangoldt coefficient is at most log 2. -/
private theorem paired (a k : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ n ∈ Ioc a (a+k), Λ n ≤ L) :
    (∑ n ∈ Ioc a (a+k), Λ n) ≤ ((k:ℝ)+1)/2 * (L+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [Nat.add_zero,Ioc_self,sum_empty,Nat.cast_zero]
      positivity
    | 1 =>
      rw [sum_Ioc_succ_top (le_refl a),Ioc_self,sum_empty,zero_add,Nat.cast_one]
      linarith only [h (a+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)]
    | k+2 =>
      have h₀ := ih k (by omega) fun n hn => h n
        (Ioc_subset_Ioc le_rfl (show a+k ≤ a+(k+2) by omega) hn)
      have h₁ := h (a+k+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have h₂ := h (a+k+2) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have ht : Λ (a+k+1) + Λ (a+k+2) ≤ L + 1 := by
        rcases (show 2 ∣ a+k+1 ∨ 2 ∣ a+k+2 by omega) with h'|h'
        · linarith only [even_bound h',h₂]
        linarith only [even_bound h',h₁]
      rw [show a+(k+2) = a+k+1+1 by omega,sum_Ioc_succ_top (by omega : a ≤ a+k+1),
        sum_Ioc_succ_top (by omega : a ≤ a+k)]
      push_cast
      linarith only [h₀,ht]

theorem short_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a ≤ (b-a+2)/2 * (Real.log b + 1) := by
  have hl := Real.log_nonneg hb
  have he := Nat.add_sub_of_le (Nat.floor_mono hab)
  have h : ∀ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ n ≤ Real.log b := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt h1
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hn0 ((Nat.cast_le.mpr h2).trans (Nat.floor_le (ha.trans hab))))
  have ht := paired ⌊a⌋₊ (⌊b⌋₊ - ⌊a⌋₊) hl (by rwa [he])
  rw [he,Nat.cast_sub (Nat.floor_mono hab)] at ht
  rw [PsiChi.psi_sub_eq hab]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith only [Nat.lt_floor_add_one a,Nat.floor_le (ha.trans hab)]

theorem width (he : 0 < ε) (hu : ε ≤ 1/10^6) :
    (2:ℝ) ^ ε ≤ 1 + 0.69315 * ε := by
  have ht := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le he.le
  have h := Real.add_one_le_exp (-(Real.log 2 * ε))
  rw [Real.exp_neg,← one_div] at h
  have hpos : 0 < 1 - 0.693148 * ε := by linarith only [hu]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_of_mul_le_mul_left _ hpos
  have hh : 1 - 0.693148 * ε ≤ 1 / Real.exp (Real.log 2 * ε) := by linarith only [he,ht,h]
  refine ((le_div_iff₀ (Real.exp_pos _)).mp hh).trans ?_
  linarith only [he,mul_le_mul_of_nonneg_right hu he.le]

theorem uniform (χ : DirichletCharacter ℂ q) (hx : 0 < x)
    (hl : 10^6 ≤ Real.log x) (he : 0 < ε) (hu : ε ≤ 1/10^6) (hw : 10^6 ≤ x * ε) :
    ‖BV.psiChi x χ - smoothed χ ε x‖ ≤ 0.34658 * ε * x * Real.log x := by
  have hb : x ≤ x * (2:ℝ)^ε :=
    le_mul_of_one_le_right hx.le (Real.one_le_rpow (by norm_num) he.le)
  have hx1 : 1 ≤ x := by linarith only [hl,Real.log_le_sub_one_of_pos hx]
  refine (one_sided χ hx he).trans ((short_interval hx.le hb (hx1.trans hb)).trans ?_)
  have h1 : (x * (2:ℝ)^ε - x + 2) / 2 ≤ 0.346576 * ε * x := by
    linarith only [mul_le_mul_of_nonneg_left (width he hu) hx.le,hw]
  have h2 : Real.log (x * (2:ℝ)^ε) + 1 ≤ 1.000002 * Real.log x := by
    rw [Real.log_mul hx.ne' (by positivity),Real.log_rpow (by norm_num)]
    linarith only [hl,he,hu,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le he.le]
  have hl0 : 0 < Real.log x := by linarith only [hl]
  refine (mul_le_mul h1 h2 (add_nonneg (Real.log_nonneg (hx1.trans hb)) zero_le_one)
    (by positivity)).trans ?_
  linarith only [show 0 < ε*x*Real.log x by positivity]

#print axioms uniform

open Real (log)

theorem range_log (hn : threshold ≤ N) (hl : 0.41 * log N ≤ log x) :
    10^39 ≤ log x := by
  linarith only [Grid80.tall hn,hl]

/-- Both the moving scale log x and the fixed scale log N satisfy these
bounds, including the lower bound for absorbing the integer endpoints. -/
theorem parameters {y : ℝ} (hx : 0 < x) (hy : 10^39 ≤ log x)
    (h₁ : log x ≤ y) (h₂ : y ≤ 3 * log x) :
    0 < (y^16)⁻¹ ∧ (y^16)⁻¹ ≤ 1/10^6 ∧ 10^6 ≤ x * (y^16)⁻¹ := by
  have hx0 : 0 < log x := by linarith only [hy]
  have hy0 : 0 < y := hx0.trans_le h₁
  refine ⟨by positivity,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith only [h₁,hy] : 10^6 ≤ y)
        (le_self_pow₀ (by linarith only [h₁,hy]) (by decide)))
  have hp := pow_le_pow_left₀ hx0.le
    (Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/17)) 17
  rw [div_pow,← Real.rpow_mul_natCast hx.le] at hp
  norm_num at hp
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have ht := pow_le_pow_left₀ hy0.le h₂ 16
  rw [mul_pow] at ht
  linarith only [ht,hp,mul_le_mul_of_nonneg_right hy (pow_nonneg hx0.le 16),
    pow_nonneg hx0.le 16]

theorem scale_bound (χ : DirichletCharacter ℂ q) {y : ℝ} (hx : 0 < x)
    (hy : 10^39 ≤ log x) (h₁ : log x ≤ y) (h₂ : y ≤ 3 * log x) :
    ‖BV.psiChi x χ - smoothed χ ((y^16)⁻¹) x‖ ≤ 0.34658 * x / y^15 := by
  obtain ⟨he,hu,hw⟩ := parameters hx hy h₁ h₂
  have hy0 : 0 < y := by linarith only [hy,h₁]
  refine (uniform χ hx (by linarith only [hy]) he hu hw).trans ?_
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 0.34658 * (y^16)⁻¹ * x)).trans_eq (by field_simp)

theorem unsmooth_fifteen (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi x χ - smoothed χ ((log x ^ 16)⁻¹) x‖ ≤ 0.34658 * x / log x ^ 15 :=
  scale_bound χ hx (range_log hn hl) le_rfl (by linarith only [range_log hn hl])

theorem unsmooth_range (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi x χ - ∑' n : ℕ, χ (n : ZMod q) * Λ n *
      Smooth1 F ((log x ^ 16)⁻¹) (n/x)‖ ≤ 0.01 * x / log x ^ 14 := by
  have hy := range_log hn hl
  have hy0 : 0 < log x := by linarith only [hy]
  refine (unsmooth_fifteen hn hx hl χ).trans ?_
  field_simp
  linarith only [hy]

theorem unsmooth_fixed (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (hu : log x ≤ log N) (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi x χ - smoothed χ ((log N ^ 16)⁻¹) x‖ ≤ 0.34658 * x / log N ^ 15 :=
  scale_bound χ hx (range_log hn hl) hu (by linarith only [hl,Grid80.tall hn])

#print axioms unsmooth_range
#print axioms unsmooth_fixed

/-- Fixed denominator for summing over a single packet throughout the interval.
The smoothing width here still depends on x. -/
theorem unsmooth_common (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi x χ - smoothed χ ((log x ^ 16)⁻¹) x‖ ≤ 222867 * x / log N ^ 15 := by
  have hN : 0 < log N := by linarith only [Grid80.tall hn]
  have hy : 0 < log x := by linarith only [range_log hn hl]
  refine (unsmooth_fifteen hn hx hl χ).trans ?_
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 0.41 * log N) hl 15
  rw [mul_pow] at h
  field_simp
  linarith only [h,pow_pos hN 15]

theorem unsmooth_vertical [NeZero q] (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (χ : DirichletCharacter ℂ q) :
    ‖BV.psiChi x χ - VerticalIntegral'
        (PsiChi.SmoothedChiIntegrand χ F ((log x ^ 16)⁻¹) x)
        (1 + (log x)⁻¹)‖ ≤ 0.34658 * x / log x ^ 15 := by
  have hy := range_log hn hl
  obtain ⟨he,hu,_⟩ := parameters hx hy le_rfl (by linarith only [hy])
  have hx3 : 3 < x := by linarith only [hy,Real.log_le_sub_one_of_pos hx]
  rw [PsiChi.smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth
    Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
    hx3 he (by linarith only [hu])]
  exact unsmooth_fifteen hn hx hl χ

open A80N05 (Pair low proj atMod)

def projection (x : ℝ) (a : ℕ) (p : Pair) : ℝ :=
  ((starRingEnd ℂ) (p.2 a) * Prime82.smooth p x).re

theorem proj_le (x : ℝ) (a : ℕ) (p : Pair) :
    |proj x a p - projection x a p| ≤ ‖BV.psiChi x p.2 - Prime82.smooth p x‖ := by
  rw [proj,projection,← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)

theorem projected (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (a : ℕ) (p : Pair) :
    |proj x a p - projection x a p| ≤ 0.34658 * x / log x ^ 15 :=
  (proj_le _ _ _).trans (unsmooth_fifteen hn hx hl p.2)

/-- Summation for all low conductors, with the cutoff fixed at N.
This also bounds any subpacket, without summing a pointwise model. -/
theorem low_weighted (hn : threshold ≤ N) (he : Even N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) :
    (∑ p ∈ low N N, ‖BV.psiChi x p.2 - Prime82.smooth p x‖ / p.1.totient) ≤
      0.00001114335 * x / log N ^ 7 := by
  have hN : 0 < log N := by linarith only [Grid80.tall hn]
  let A := 222867 * x / log N ^ 15
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ 10^30 * log N ^ 7 := by positivity
  calc
    _ ≤ A * ∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (unsmooth_common hn hx hl p.2) (Nat.cast_nonneg _)
    _ ≤ A * (10^30 * log N ^ 7 / 2) := mul_le_mul_of_nonneg_left
      ((A80N05.low_weight he N).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hD) (by norm_num))) hA
    _ ≤ _ := by
      unfold A
      field_simp
      linarith only [Grid80.tall hn]

def projectedCost (S : Finset Pair) (x : ℝ) (a : ℕ) (f : Pair → ℝ) :=
  ∑ p ∈ S, |projection x a p - f p| / p.1.totient

/-- The signed correction can be arbitrary. In particular this applies
to a real exceptional character without discarding its contribution. -/
theorem low_cost (hn : threshold ≤ N) (he : Even N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (hu : log x ≤ log N) (f : Pair → ℝ) :
    |A80N05.small N x f - projectedCost (low N x) x N f| ≤
      0.00001114335 * x / log N ^ 7 := by
  have hsub : low N x ⊆ low N N := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ha,hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [range_log hn hl]) hu 7) (by norm_num))⟩
  rw [A80N05.small,projectedCost,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (low_weighted hn he hx hl)))
  refine sum_le_sum fun p _ => ?_
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ p.1.totient)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact proj_le x N p

#print axioms unsmooth_vertical
#print axioms low_weighted
#print axioms low_cost

/- The contribution of every induced character lifting to q. The only
normalization is the totient of q, even for a changing endpoint. -/
theorem induction_error (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (hq : q ∈ slice N) :
    BV.psiBad x q ≤ 0.00001 * x / log x ^ 15 := by
  have hy := range_log hn hl
  have hy0 : 0 < log x := by linarith only [hy]
  have hx1 : 1 ≤ x := by linarith only [hy,Real.log_le_sub_one_of_pos hx]
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := Real.log_le_log (Nat.cast_pos.mpr h1) h3
  have hd : 0 < log 2 := by linarith only [Real.log_two_gt_d9]
  have h5 : log q / log 2 ≤ 4 * log x := by
    rw [div_le_iff₀ hd]
    linarith only [h4,hl,hy0,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hy0.le]
  refine (BV.psiBad_le hx1 h1).trans ((mul_le_mul_of_nonneg_right h5 hy0.le).trans ?_)
  have hp := pow_le_pow_left₀ hy0.le
    (Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/18)) 18
  rw [div_pow,← Real.rpow_mul_natCast hx.le] at hp
  norm_num at hp
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,hx,mul_le_mul_of_nonneg_right hy (pow_nonneg hy0.le 17),
    pow_nonneg hy0.le 17]

theorem ap_unsmooth (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (hq : q ∈ slice N) :
    |F20.psiAP x q N -
      (Chebyshev.psi x + ∑ p ∈ atMod (capN N) q, projection x N p) / q.totient| ≤
      0.34659 * x / log x ^ 15 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  let _ : NeZero q := ⟨by omega⟩
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  have hy : 0 < log x := by linarith only [range_log hn hl]
  have hs : |(∑ p ∈ atMod (capN N) q, proj x N p) -
      ∑ p ∈ atMod (capN N) q, projection x N p| ≤
      (q.totient:ℝ) * (0.34658 * x / log x ^ 15) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => projected hn hx hl N p).trans ?_)
    rw [sum_const,nsmul_eq_mul,B81N12.packet_card h2]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
  have ha := (A80N05.signed h2 x (mem_filter.mp hq).2.symm).trans (induction_error hn hx hl hq)
  refine (abs_sub_le _ _ _).trans ((add_le_add ha ?_).trans_eq
    (show 0.00001 * x / log x ^ 15 + 0.34658 * x / log x ^ 15 =
      0.34659 * x / log x ^ 15 by ring))
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
  exact hs

theorem ap_model (hn : threshold ≤ N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (hq : q ∈ slice N) :
    |F20.psiAP x q N - A80N05.model N x (projection x N) q| ≤
      ((q.totient:ℝ)⁻¹ + 1e-40) * x / log x ^ 14 := by
  have hy := range_log hn hl
  have hy0 : 0 < log x := by linarith only [hy]
  have hψ := A81N11.psi_fourteen (by linarith only [hy,Real.log_le_sub_one_of_pos hx] : 2 ≤ x)
    (by linarith only [hy])
  have h := ap_unsmooth hn hx hl hq
  have h' : 0.34659 * x / log x ^ 15 ≤ 1e-40 * x / log x ^ 14 := by
    field_simp
    linarith only [hl,Grid80.tall hn]
  rw [A80N05.model,← add_div]
  refine (abs_sub_le _ _ _).trans ((add_le_add (h.trans h') ?_).trans_eq
    (show 1e-40 * x / log x ^ 14 + x / log x ^ 14 / (q.totient:ℝ) =
      ((q.totient:ℝ)⁻¹ + 1e-40) * x / log x ^ 14 by ring))
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ q.totient)]
  exact div_le_div_of_nonneg_right hψ (Nat.cast_nonneg _)

#print axioms induction_error
#print axioms ap_unsmooth
#print axioms ap_model

/-- Modulus-averaged cost of replacing only the low primitive twists.
No assertion about the other conductors enters this bound. -/
theorem low_moduli (hn : threshold ≤ N) (he : Even N) (hx : 0 < x)
    (hl : 0.41 * log N ≤ log x) (a : ℕ) :
    (∑ q ∈ slice N, (q.totient:ℝ)⁻¹ *
      |∑ p ∈ atMod (capN N) q ∩ low N N, (proj x a p - projection x a p)|) ≤
      0.000003611 * x / log N ^ 6 := by
  let g := fun p : Pair => if p ∈ low N N then |proj x a p - projection x a p| else 0
  have hg : ∀ p, 0 ≤ g p := fun p => ite_nonneg (abs_nonneg _) le_rfl
  have hN : 0 < log N := by linarith only [Grid80.tall hn]
  have hsum : (∑ p ∈ A80N05.active N, g p / p.1.totient) ≤
      0.00001114335 * x / log N ^ 7 := by
    have hsub : low N N ⊆ A80N05.active N := filter_subset _ _
    have heq : (A80N05.active N).filter (fun p => p ∈ low N N) = low N N := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
    simp only [g,ite_div,zero_div,← sum_filter,heq]
    exact (sum_le_sum fun p _ => div_le_div_of_nonneg_right (proj_le x a p)
      (Nat.cast_nonneg _)).trans (low_weighted hn he hx hl)
  refine le_trans ?_ ((A80N05.weight_sum hn he g hg).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_))
  · refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    unfold g
    rw [← sum_filter]
    have hs : (atMod (capN N) q).filter (fun p => p ∈ low N N) =
        atMod (capN N) q ∩ low N N := by ext p; simp only [mem_filter,mem_inter]
    rw [hs]
  · field_simp
    norm_num

#print axioms tail
#print axioms unsmooth_fifteen
#print axioms unsmooth_common
#print axioms low_moduli
end Article169.A86N01
