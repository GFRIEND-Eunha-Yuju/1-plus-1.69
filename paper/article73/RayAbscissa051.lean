import RaySum051
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Linearity

/-! Absolute lines for R.3. The frequency sign `σ` and the ray `ε` are different
indices. `c n` is raw (K normalization), not a W column or a twisted coefficient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
open Calibration Calibration.Split Calibration.GammaRay

section Power
variable {M C x : ℝ} {c : ℕ → ℂ}

/-- A single summable majorant for every twist on the closed half-plane `x ≤ re s`.
The constant is the one in the raw coefficient bound; no value at zero is needed. -/
theorem raw_majorant (hc : ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hx : M + 1 < x) :
    Summable (fun i : ℕ ↦ C * ((i+1 : ℕ) : ℝ) ^ (M - x)) ∧
    ∀ (q : ℕ) (ε σ : ℝ) (s : ℂ), x ≤ s.re → ∀ n : ℕ, n ≠ 0 →
      ‖LSeries.term (a q ε σ c) s n‖ ≤ C * (n : ℝ) ^ (M - x) := by
  constructor
  · have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (M - x)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr (hp.mul_left C)
  intro q ε σ s hs n hn
  refine (LSeries.norm_term_le_of_re_le_re _ (s := (x : ℂ)) hs n).trans ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re, Real.rpow_sub hn',
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hn'.le x)
  rw [norm_a, div_le_iff₀ (Real.sqrt_pos_of_pos hn'), Real.sqrt_eq_rpow,
    mul_assoc, ← Real.rpow_add hn']
  exact hc n hn

/-- Direct comparison, simultaneously on the two rays for one surviving frequency sign. -/
theorem twists_of_raw (q : ℕ) (σ : ℝ)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hx : M + 1 < x) :
    LSeriesSummable (a q 1 σ c) x ∧ LSeriesSummable (a q (-1) σ c) x := by
  obtain ⟨C, hc⟩ := hg
  obtain ⟨hp, hd⟩ := raw_majorant hc hx
  have h (ε : ℝ) : LSeriesSummable (a q ε σ c) x := by
    unfold LSeriesSummable
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_norm_bounded hp fun i ↦ hd q ε σ x le_rfl (i+1) (Nat.succ_ne_zero i)
  exact ⟨h 1, h (-1)⟩

/-- If both frequency signs are present, allow unrelated bounds and phases. The value
and the signed difference converge absolutely; this is not a one-sidedness claim. -/
theorem signed_twists (q : ℕ) (ε : ℝ) {cp cm : ℕ → ℂ} {Mp Mm : ℝ} {s : ℂ}
    (hp : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖cp n‖ ≤ C * (n : ℝ) ^ (Mp + 1/2))
    (hm : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖cm n‖ ≤ C * (n : ℝ) ^ (Mm + 1/2))
    (hs : max Mp Mm + 1 < s.re) :
    LSeriesSummable (a q ε 1 cp) s ∧ LSeriesSummable (a q ε (-1) cm) s ∧
    LSeriesSummable (a q ε 1 cp + a q ε (-1) cm) s ∧
    LSeriesSummable (a q ε 1 cp - a q ε (-1) cm) s := by
  have hu := summable_of_power q ε 1 (s := s) hp (by linarith [le_max_left Mp Mm])
  have hv := summable_of_power q ε (-1) (s := s) hm (by linarith [le_max_right Mp Mm])
  exact ⟨hu, hv, hu.add hv, hu.sub hv⟩

/-- In particular, the two spectral parameters and all rows of a finite span may
have different constants. No bound on the mixing coefficients is assumed. -/
theorem twist_finset {ι : Type*} (S : Finset ι) (b : ι → ℂ) (f : ι → ℕ → ℂ)
    (q : ℕ) (ε σ : ℝ) {s : ℂ}
    (hf : ∀ j ∈ S, ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖f j n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hs : M + 1 < s.re) :
    LSeriesSummable (a q ε σ (fun n ↦ ∑ j ∈ S, b j * f j n)) s := by
  have he : a q ε σ (fun n ↦ ∑ j ∈ S, b j * f j n) =
      ∑ j ∈ S, b j • a q ε σ (f j) := by
    funext n
    simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he]
  exact LSeriesSummable.sum fun j hj ↦ (summable_of_power q ε σ (hf j hj) hs).smul (b j)

/-- Sharp for a growth hypothesis alone, not an assertion about an automorphic row.
At equality the norms of the terms are exactly the harmonic sequence. -/
theorem saturated_iff (q : ℕ) (ε σ M : ℝ) (s : ℂ) :
    LSeriesSummable (a q ε σ (fun n ↦ ↑((n : ℝ) ^ (M + 1/2)))) s ↔ M + 1 < s.re := by
  rw [summable_iff]
  have he (i : ℕ) :
      ‖(↑(((i+1 : ℕ) : ℝ) ^ (M + 1/2)) : ℂ)‖ / ((i+1 : ℕ) : ℝ) ^ (s.re + 1/2) =
        ((i+1 : ℕ) : ℝ) ^ (M - s.re) := by
    have hi : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    rw [Complex.norm_of_nonneg (Real.rpow_nonneg hi.le _), ← Real.rpow_sub hi]
    ring_nf
  simp_rw [he]
  rw [summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (M - s.re)) 1,
    Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

end Power

section Twist
open scoped UpperHalfPlane MatrixGroups
variable {q : ℕ} {ε σ M x : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {α β p r : ℂ} {w X : ℍ → ℂ}

/-- Reversing the frequency sign reverses the ray phase, not the raw coefficient. -/
theorem twist_neg_frequency (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) :
    a q ε (-σ) c = a q (-ε) σ c := by
  funext n
  simp only [a, phase, mul_neg, neg_mul]

/-- The inverse multiplier is explicit. This never divides by a Fourier coefficient. -/
theorem untwist (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    a q ε σ c n * ((Real.sqrt n : ℂ) * phase q (-ε) σ n) = c n := by
  have he : phase q ε σ n * phase q (-ε) σ n = 1 := by
    rw [phase, phase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show 2 * Real.pi * (ε * σ * n / q) + 2 * Real.pi * (-ε * σ * n / q) = 0 by ring,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hr := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
  rw [a, mul_mul_mul_comm, he, mul_one, div_mul_cancel₀ _ hr]

/-- The chart restricted to the ray uses precisely the same twist as the Mellin sum. -/
theorem chart_dilate (hq : 0 < q) (ε σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    c n * chartKernel σ k (line hq ε t ht) n =
      a q ε σ c n * scaled q (radial k) (n * t) :=
  (chart_mode hq ε σ c k n ht).trans (mode_eq q ε σ c k hn t).symm

/-- Simultaneous supply of an absolute point and the chart sum in *those same*
twisted coordinates. `HasSum` implies the prefix limit by `HasSum.tendsto_sum_nat`. -/
theorem Chart.twisted_of_power (h : Chart σ c k α β p r w) (q : ℕ) (ε : ℝ)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hx : M + 1 < x) :
    LSeriesSummable (a q ε σ c) x ∧ ∀ v : ℍ, HasSum (fun i : ℕ ↦
      a q ε σ c (i+1) * (((Real.sqrt (i+1 : ℕ) : ℂ) * phase q (-ε) σ (i+1)) *
        chartKernel σ k v (i+1))) (w v - dc α β p r v.im) := by
  refine ⟨summable_of_power q ε σ hg hx, fun v ↦ (h v).congr_fun fun i ↦ ?_⟩
  rw [← mul_assoc, untwist q ε σ c (Nat.succ_pos i)]

/-- Supply the two Mellin transforms at the chosen real `x`. The normal derivative
shifts only the radial moment, never the Dirichlet exponent. -/
theorem Chart.mellin_of_power (h : Chart σ c k α β p r w) {hq : 0 < q}
    (hσ : σ ^ 2 = 1) (hd : Horizontal hq ε σ c k X)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hx : M + 1 < x) (h0 : HasMellin (radial k) x (B₀ α β x))
    (h1 : HasMellin (radial k) ↑(x+1) (B₀ α β (x+1))) :
    HasMellin (subDC hq ε w α β p r) x (base q x * G α β x * LSeries (a q ε σ c) x) ∧
    HasMellin (normal q σ (along hq ε X)) x
      (base q x * (2 * G α β (x+1)) * LSeries (a q ε σ c) x) :=
  (h.fourier hσ hd).of_power hq hg hx h0 h1

open GoldbachBelowTwo.V7Port.Spectral

/-- Direct entry at `M+2`: no independent abscissa or convergence premise. -/
theorem Chart.oneSided_of_power (h : Chart σ c k α β p r w) {hq : 0 < q}
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k X) (hm : Horizontal hq (-1) σ c k X)
    (hr : Inversion hq w X) (hk : RadialTail k α β)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (ha : 0 < α.re) (hb : 0 < β.re)
    (inv : ∀ g : SL2R, InGamma0 q g → ∀ v : ℍ, w (g • v) = w v) :
    FoldPairs.oneSided q w :=
  h.oneSided hσ hp hm hr hk (twists_of_raw q σ hg (x := M+2) (by linarith)).1 ha hb inv

end Twist
end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
