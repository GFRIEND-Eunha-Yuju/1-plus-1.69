import Standard69
import EKDeriv051
/-! Purely imaginary order. No polynomial control on either sign is used in
    the spatial regularity argument. Arbitrarily low horizontal lines suffice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Audit236 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Spatial70
open EKLimit
variable {b x : ℝ} {r : ℤ → ℂ} {F : ℍ → ℂ}

def cost (t b : ℝ) (j : ℕ) := ∫ u in Set.Ioi (0:ℝ), ‖kSlice t j b u‖

theorem moment (t : ℝ) (j : ℕ) (hb : 0 < b) {n : ℕ} (hn : 0 < n)
    (hx : 2 * b * n ≤ x) :
    ‖kMoment t j x‖ ≤ Real.exp (-(b*n)) * cost t b j := by
  unfold kMoment cost
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((kSlice_integrable t j hb).integrable.norm.const_mul _)
  filter_upwards with u
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb' : b ≤ b*n := le_mul_of_one_le_right hb.le hn'
  have h : -x * Real.cosh u ≤ -(b*n) + -b * Real.cosh u := by
    nlinarith [mul_le_mul_of_nonneg_right (show b*n ≤ x-b by linarith) (Real.cosh_pos u).le,
      le_mul_of_one_le_right (show 0 ≤ b*n by positivity) (Real.one_le_cosh u)]
  simp only [kSlice,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  rw [← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (norm_nonneg _)) (norm_nonneg _)

def amp (r : ℤ → ℂ) (m : ℤ) : ℂ := r m * (2 * (Real.sqrt m.natAbs : ℂ))

def weight (r : ℤ → ℂ) (b : ℝ) (m : ℤ) : ℝ :=
  ‖amp r m‖ * m.natAbs * Real.exp (-(b*m.natAbs))

theorem principal (h : 1/4 ≤ x) : spec x = (Real.sqrt (x-1/4) : ℂ) := by
  simp only [spec, ite_eq_right (not_lt.mpr h)]

private theorem low_mode (hx : 1/4 ≤ x) (l : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ‖mode150 x r l m‖ = ‖amp r m‖ * Real.sqrt l *
      ‖besselK (Complex.I * (Real.sqrt (x-1/4):ℂ)) (2*Real.pi*l*m.natAbs)‖ := by
  rw [mode150, ite_eq_right hm, principal hx, norm_mul]
  change ‖r m‖ * ‖wk _ _‖ = _
  rw [Lower.norm_wk, amp, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- For each b>0 the signed amplitudes times |m| exp(-b|m|) are summable.
Use the lower estimate only beyond its threshold: no nonvanishing claim for small m. -/
theorem weights (hs : Sym150 x r F) (hx : 1/4 ≤ x) (hb : 0 < b) :
    Summable (weight r b) := by
  obtain ⟨A,c,R,hA,hc,hr⟩ := Lower.eventual_lower (Real.sqrt (x-1/4))
  let l := b/(4*Real.pi*A)
  have hl : 0 < l := by unfold l; positivity
  have hp : 0 < 2*Real.pi*l := by positivity
  have he : 2*Real.pi*l*A = b/2 := by unfold l; field_simp; norm_num
  obtain ⟨N,hN⟩ := exists_nat_gt (R/(2*Real.pi*l))
  have hu := (hs l hl).eventually_bounded
  have ha : ‖Real.exp (-(b/2))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]; linarith
  have hg : Summable (fun n : ℕ => (Real.sqrt l * c)⁻¹ * ((n : ℝ) * Real.exp (-(b/2))^n)) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 ha).mul_left (Real.sqrt l * c)⁻¹
  have bound : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, m.natAbs = n →
      ‖weight r b m‖ ≤ (Real.sqrt l * c)⁻¹ * ((n : ℝ) * Real.exp (-(b/2))^n) := by
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,hu] with n hn hn' hmn m hm
    have hnz : m ≠ 0 := by omega
    have hxl : R < 2*Real.pi*l*n := by
      rw [mul_comm]; exact (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hlm : ‖mode150 x r l m‖ ≤ 1 := by
      rcases Int.natAbs_eq_iff.mp hm with rfl | rfl
      · exact hmn.1
      · exact hmn.2
    rw [low_mode hx l hnz,hm] at hlm
    have ht := (mul_le_mul_of_nonneg_left (hr _ hxl)
      (show 0 ≤ ‖amp r m‖ * Real.sqrt l by positivity)).trans hlm
    rw [show -(2*Real.pi*l*(n:ℝ))*A = (n:ℝ)*(-(b/2)) by rw [← he];ring,Real.exp_nat_mul] at ht
    rw [weight,hm,Real.norm_of_nonneg (by positivity),
      show -(b*(n:ℝ)) = (n:ℝ)*(-(b/2)) + (n:ℝ)*(-(b/2)) by ring,
      Real.exp_add, Real.exp_nat_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ) * Real.exp (-(b/2))^n by positivity) using 1 <;> ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply hg.of_norm_bounded_eventually_nat
    filter_upwards [bound] with n hn; exact hn _ (Int.natAbs_natCast n)
  · apply hg.of_norm_bounded_eventually_nat
    filter_upwards [bound] with n hn; exact hn _ (by simp)

#print axioms moment
#print axioms weights
end GoldbachBelowTwo.Hydra051.Spatial70
