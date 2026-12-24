import Forum11
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I12
open Z216.Fold.Print.T17.LocalJ (coeff)
open BesselPort214.Ord.T17Paper (imag_step series_abs)

variable {t x : ℝ} {w : ℂ}

/-- Reflection at the purely imaginary order used in the same-sign kernel. -/
theorem gamma_two_I_sq (ht : 0 < t) :
    ‖Complex.Gamma (2 * Complex.I * t + 1)‖ ^ 2 =
      2 * Real.pi * t / Real.sinh (2 * Real.pi * t) := by
  have hz : 2 * Complex.I * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hc : conj (2 * Complex.I * t + 1) = 1 - 2 * Complex.I * t := by
    rw [map_add, map_one, map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.Gamma_conj, hc,
    Complex.Gamma_add_one _ hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
    show (Real.pi : ℂ) * (2 * Complex.I * t) = (2 * (Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.sin_mul_I, ← mul_div_assoc,
    show 2 * Complex.I * t * (Real.pi : ℂ) = 2 * (Real.pi : ℂ) * t * Complex.I by ring,
    mul_div_mul_right _ _ Complex.I_ne_zero, Complex.ofReal_div, Complex.ofReal_sinh,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Uniform contraction of the defining series on the unit interval. -/
theorem coeff_step (hx : 0 < x) (hx' : x ≤ 1) (hw : w.re = 0) (k : ℕ) :
    ‖coeff (k + 1) w x‖ ≤ (1 / 4 : ℝ) * ‖coeff k w x‖ := by
  have hn : 1 ≤ ‖(k : ℂ) + w + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hw]
  have hk : 1 ≤ ‖(k : ℂ) + 1‖ := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    simp
  rw [imag_step _ hx hw, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hx).le, norm_mul, mul_comm (1 / 4 : ℝ)]
  refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hk hn)).trans ?_
  exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)

/-- The entire tail costs at most one third of the leading term, uniformly in the order. -/
theorem series_tail (hx : 0 < x) (hx' : x ≤ 1) (hw : w.re = 0) :
    ‖besselJ w x - coeff 0 w x‖ ≤ ‖coeff 0 w x‖ / 3 := by
  have hs := series_abs hx hw
  have hs' := (summable_nat_add_iff 1).mpr hs
  have h := hs'.tsum_le_tsum (coeff_step hx hx' hw) (hs.mul_left (1 / 4 : ℝ))
  rw [hs.tsum_mul_left, hs.tsum_eq_zero_add] at h
  change ‖(∑' k, coeff k w x) - coeff 0 w x‖ ≤ _
  rw [hs.of_norm.tsum_eq_zero_add, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  linarith only [h]

theorem coeff_zero_norm (hx : 0 < x) (hw : w.re = 0) :
    ‖coeff 0 w x‖ = 1 / ‖Complex.Gamma (w + 1)‖ := by
  simp only [LocalJ.coeff, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
    zero_add, pow_zero, one_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (half_pos hx),
    hw, Real.rpow_zero]

/-- Exact size of the zeroth summand, independent of the positive argument. -/
theorem leading (hx : 0 < x) (ht : 0 < t) :
    ‖coeff 0 (2 * Complex.I * t) x‖ =
      Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t)) := by
  rw [coeff_zero_norm hx (by simp), one_div]
  have hh : 0 < Real.sinh (2 * Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), inv_pow, gamma_two_I_sq ht, inv_div]

/-- Two-sided estimate for a single imaginary order. In particular J has no
zeros here. The exponential factor is retained before kernel normalization. -/
theorem individual (hx : 0 < x) (hx' : x ≤ 1) (ht : 0 < t) :
    2 / 3 * Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t)) ≤
      ‖besselJ (2 * Complex.I * t) x‖ ∧
    ‖besselJ (2 * Complex.I * t) x‖ ≤
      4 / 3 * Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t)) := by
  rw [← leading hx ht]
  have h := series_tail hx hx' (w := 2 * Complex.I * t) (by simp)
  have h' := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  constructor <;> linarith only [h'.1, h'.2]

theorem individual_pos (hx : 0 < x) (hx' : x ≤ 1) (ht : 0 < t) :
    0 < ‖besselJ (2 * Complex.I * t) x‖ := by
  have hh : 0 < Real.sinh (2 * Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  exact lt_of_lt_of_le (by positivity) (individual hx hx' ht).1

theorem norm_neg (hx : 0 < x) (t : ℝ) :
    ‖besselJ (-(2 * Complex.I * t)) x‖ = ‖besselJ (2 * Complex.I * t) x‖ := by
  have h := T24Projection.conj_J hx (2 * Complex.I * t)
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, mul_neg, neg_mul] at h
  rw [← h, Complex.norm_conj]

/-- Cancellation of the exponential growth by the T17 hyperbolic denominator. -/
theorem scale_bound (ht : 1 ≤ t) :
    4 * Real.pi / Real.sinh (Real.pi * t) *
      (2 * Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t))) ≤
        16 / Real.sqrt t := by
  have hp := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have hs : 3 ≤ Real.sinh (Real.pi * t) :=
    (Real.pi_gt_three.le.trans (le_mul_of_one_le_right hp.le ht)).trans
      (Real.self_le_sinh_iff.mpr (by positivity))
  have hs0 : 0 < Real.sinh (Real.pi * t) := by linarith
  have hc := Real.cosh_pos (Real.pi * t)
  have hh : Real.pi * Real.cosh (Real.pi * t) ≤ 4 * Real.sinh (Real.pi * t) := by
    have hh' : Real.cosh (Real.pi * t) ≤ 5 / 4 * Real.sinh (Real.pi * t) := by
      nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
    nlinarith [Real.pi_lt_d2]
  have h2 := Real.sinh_pos_iff.mpr (show 0 < 2 * Real.pi * t by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow 2, Real.sq_sqrt (by positivity), div_pow 16, Real.sq_sqrt ht0.le,
    mul_assoc 2 Real.pi t, Real.sinh_two_mul]
  field_simp
  nlinarith

/-- A pointwise estimate on a single order suffices for the strip estimate. -/
theorem strip_of_individual (hx : 0 < x) (ht : 1 ≤ t)
    (h : ‖besselJ (2 * Complex.I * t) x‖ ≤
      2 * Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t))) :
    R75.Strip t x ‖Green75.J t x‖ := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  refine ⟨0, le_rfl, ?_, Or.inl rfl⟩
  unfold Green75.J
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)) ?_
  rw [norm_neg hx, ← two_mul, ← mul_assoc, show 2 * Real.pi * 1 /
    Real.sinh (Real.pi * t) * 2 = 4 * Real.pi / Real.sinh (Real.pi * t) by ring]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ((scale_bound ht).trans ?_)
  simp only [div_eq_mul_inv]
  linarith [inv_pos.mpr ht0]

theorem strip_small (hx : 0 < x) (hx' : x ≤ 1) (ht : 1 ≤ t) :
    R75.Strip t x ‖Green75.J t x‖ := by
  refine strip_of_individual hx ht ((individual hx hx' (by linarith : 0 < t)).2.trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- The Sonin energy for the imaginary-order Bessel equation. -/
def energy (t : ℝ) (V W : ℝ → ℂ) (x : ℝ) : ℝ :=
    ‖V x‖ ^ 2 + ‖W x‖ ^ 2 / (4 * t ^ 2 + x ^ 2)

theorem energy_deriv {V W : ℝ → ℂ} (hx : 0 < x) (h : R75.Equation 1 t x V W) :
    HasDerivAt (energy t V W) (-(‖W x‖ ^ 2 * (2 * x)) / (4 * t ^ 2 + x ^ 2) ^ 2) x := by
  have hp : 0 < 4 * t ^ 2 + x ^ 2 := by positivity
  have hd : HasDerivAt (fun y : ℝ ↦ 4 * t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (4 * t ^ 2)
  have ha : W x / (x : ℂ) = x⁻¹ • W x := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have hb : -(R75.pole 1 t x : ℂ) * V x / (x : ℂ) =
      (-(4 * t ^ 2 + x ^ 2) / x) • V x := by
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg, R75.pole, one_mul]
    ring
  convert h.1.norm_sq.add (h.2.norm_sq.div hd hp.ne') using 1
  · rfl
  rw [ha, hb, real_inner_smul_right, real_inner_smul_right, real_inner_comm (V x) (W x)]
  field_simp
  ring

theorem energy_anti {V W : ℝ → ℂ} (h : ∀ y, 0 < y → R75.Equation 1 t y V W) :
    AntitoneOn (energy t V W) (Ioi 0) := by
  have hd : DifferentiableOn ℝ (energy t V W) (Ioi 0) :=
    fun y hy ↦ (energy_deriv hy (h y hy)).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hd.continuousOn (hd.mono interior_subset)
  intro y hy
  have hy' : 0 < y := interior_subset hy
  rw [(energy_deriv hy' (h y hy')).deriv, neg_div]
  exact neg_nonpos.mpr (by positivity)


/-- Control the first Euler derivative at the starting point for energy propagation. -/
theorem first_bound (hw : w.re = 0) :
    ‖JEquation75.first w 1‖ ≤ (‖w‖ + 1 / 2) * (4 / 3 * ‖coeff 0 w 1‖) := by
  have hs := series_abs zero_lt_one hw
  have hu := (summable_nat_add_iff 1).mpr hs
  have hh := hu.tsum_le_tsum (coeff_step zero_lt_one le_rfl hw) (hs.mul_left (1 / 4 : ℝ))
  rw [hs.tsum_mul_left, hs.tsum_eq_zero_add] at hh
  have hsum : (∑' k, ‖coeff k w 1‖) ≤ 4 / 3 * ‖coeff 0 w 1‖ := by
    rw [hs.tsum_eq_zero_add]
    linarith only [hh]
  have hb (k : ℕ) : ‖JEquation75.a w (k+1) * coeff (k+1) w 1‖ ≤
      ‖w‖ * ‖coeff (k+1) w 1‖ + 1 / 2 * ‖coeff k w 1‖ := by
    rw [JEquation75.a, add_mul, add_comm, ← norm_mul w]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hn : 1 ≤ ‖(k : ℂ) + w + 1‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [hw]
    have hf : 0 < ‖(k : ℂ) + w + 1‖ := by linarith
    rw [norm_mul, norm_mul, Complex.norm_ofNat, imag_step _ zero_lt_one hw, norm_div,
      norm_mul, _root_.norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_mul, ← Nat.cast_succ, Complex.norm_natCast]
    field_simp
    nlinarith [norm_nonneg (coeff k w 1)]
  have hm := (hu.mul_left ‖w‖).add (hs.mul_left (1 / 2 : ℝ))
  have ht : Summable (fun k : ℕ ↦ JEquation75.a w (k+1) * coeff (k+1) w 1) :=
    .of_norm_bounded hm hb
  have hh' := ht.norm.tsum_le_tsum hb hm
  rw [Summable.tsum_add (hu.mul_left _) (hs.mul_left _), hu.tsum_mul_left, hs.tsum_mul_left] at hh'
  unfold JEquation75.first
  rw [((summable_nat_add_iff 1).mp ht).tsum_eq_zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show JEquation75.a w 0 = w by simp [JEquation75.a]]
  refine (add_le_add le_rfl ((norm_tsum_le_tsum_norm ht.norm).trans hh')).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ‖w‖ + 1 / 2))
  rw [hs.tsum_eq_zero_add]
  exact le_of_eq (by ring)

/-- Uniform single-order bound on the whole positive ray by Sonin's method. -/
theorem individual_global (hx : 0 < x) (ht : 16 < t) :
    ‖besselJ (2 * Complex.I * t) x‖ ≤
      2 * Real.sqrt (Real.sinh (2 * Real.pi * t) / (2 * Real.pi * t)) := by
  have ht0 : 0 < t := by linarith
  rcases le_total x 1 with h | h
  · exact (individual hx h ht0).2.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.sqrt_nonneg _))
  let w := 2 * Complex.I * (t : ℂ)
  let C := ‖coeff 0 w 1‖
  have hC : 0 ≤ C := norm_nonneg _
  have hw : w.re = 0 := by simp [w]
  have hw2 : w ^ 2 = -(4 : ℂ) * t ^ 2 := by
    unfold w
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  have hn : ‖w‖ = 2 * t := by
    simp [w, abs_of_pos ht0]
  have h0 : ‖besselJ w 1‖ ≤ 4 / 3 * C := by
    simpa only [C, w, leading zero_lt_one ht0] using (individual zero_lt_one le_rfl ht0).2
  have h1 : ‖JEquation75.first w 1‖ ≤ (2 * t) * (7 / 5 * C) := by
    refine (first_bound hw).trans ?_
    rw [hn]
    change (2 * t + 1 / 2) * (4 / 3 * C) ≤ _
    nlinarith
  have h2 : ‖JEquation75.first w 1‖ ^ 2 / (4 * t ^ 2 + (1 : ℝ) ^ 2) ≤ (7 / 5 * C) ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg C]
  have ha := energy_anti (fun y hy ↦ JEquation75.single t hw hw2 hy)
  have he := ha (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one) (show x ∈ Ioi 0 from hx) h
  unfold energy at he
  rw [← leading zero_lt_one ht0]
  change ‖besselJ w x‖ ≤ 2 * C
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hd : 0 ≤ ‖JEquation75.first w x‖ ^ 2 / (4 * t ^ 2 + x ^ 2) := by positivity
  nlinarith only [hd, he, h2, pow_le_pow_left₀ (norm_nonneg _) h0 2, sq_nonneg C]

/-- Full positive-sign strip, with no need for the upper cut on x. -/
theorem strip (hx : 0 < x) (ht : 16 < t) : R75.Strip t x ‖Green75.J t x‖ :=
  strip_of_individual hx (by linarith) (individual_global hx ht)

theorem local_J (ht : 16 < t) : Green75.Local 1 t (Green75.J t) := by
  obtain ⟨W, hW⟩ := JEquation75.equation t
  exact ⟨W, fun x hx _ ↦ ⟨hW x hx, strip hx ht⟩⟩

open BesselPort214.Ord.T17Paper (formula formula_zero extend_J)
variable {X Y : ℝ} {f : ℝ → ℂ}

theorem euler_J (hx : 0 < X) (hy : 0 < Y)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 16 * max X 1 < t) :
    R75.EulerData X Y t ‖formula 0 false f t‖ := by
  rw [formula_zero]
  change R75.EulerData X Y t ‖tildeJ f t‖
  rw [← extend_J f, ← Green75.applyJ]
  exact Green75.kernel_tail (.inl rfl) hx hy (hf.extend24 hx) ht
    (local_J (by linarith [le_max_right X (1 : ℝ)]))

/-- The same-sign tail in R10.Journal.Kernels. The cutoff and constant are independent. -/
theorem kernels_tail_false (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 16 * max X 1 < t) :
    ‖formula 0 false f t‖ ≤ 13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3) := by
  have hx := hy.trans_le hxy
  obtain ⟨K, a, b, c, hK, ha, hb, hc, hu⟩ := euler_J hx hy hf ht
  have ht16 : 16 ≤ t := by linarith [le_max_right X (1 : ℝ)]
  have ht0 : 0 < t := by linarith
  have hq : 1 ≤ X/Y := (one_le_div hy).mpr hxy
  have hk : ∀ y ∈ Icc X (8*X), K y ≤ 28 / Real.sqrt t := by
    intro y h
    exact R75.strip_bound ht16 (hx.le.trans h.1) (by linarith [h.2, le_max_left X (1 : ℝ)]) (hK y h)
  exact (hu _ (by positivity : 0 ≤ 28 / Real.sqrt t) hk).trans
    ((mul_le_mul_of_nonneg_left (R75.mass hq ha hb hc) (by positivity)).trans (R75.scale hx hy ht0))

#print axioms gamma_two_I_sq
#print axioms individual
#print axioms individual_pos
#print axioms strip_small
#print axioms energy_anti
#print axioms first_bound
#print axioms individual_global
#print axioms strip
#print axioms local_J
#print axioms euler_J
#print axioms kernels_tail_false
end I12
end R12
end GoldbachBelowTwo.Hydra051.Independent
