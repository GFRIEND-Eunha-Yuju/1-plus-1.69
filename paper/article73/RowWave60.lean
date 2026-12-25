import ZeroRow60
import Radial60
/-! Horizontal unfolding on the genuine width-one chart. The signed raw row
is (-w*C, D+w*C*j), where w is the cusp denominator, not the chart width. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped UpperHalfPlane Classical
open GoldbachBelowTwo.V7Port.Spectral Review189 Review208
namespace GoldbachBelowTwo.Hydra051.RowWave60
open Projective59 OrbitRead59 ZeroRow60
variable {q C D k : ℕ} {j : ℤ}

/-- Width normalization multiplies both entries of the bottom row by √height. -/
lemma scaled_entry (i : IndexB q) (γ : GammaAt q) (b : Fin 2) :
    ent ((chart i)⁻¹ * γ.1) 1 b = Real.sqrt (height i.1 : ℝ) *
      ent ((frame i).mat⁻¹ * γ.1) 1 b := by
  let A := diag (height i.1) (width_formula i).1
  have e : (chart i)⁻¹ * γ.1 = A⁻¹ * ((frame i).mat⁻¹ * γ.1) := by
    unfold chart A
    rw [mul_inv_rev, mul_assoc]
  have e0 : ent A 1 0 = 0 := rfl
  have e1 : ent A 0 0 = Real.sqrt ((height i.1 : ℤ) : ℝ) := rfl
  rw [e, lsEnt_mul, (lsEnt_inv A).2.2.1, (lsEnt_inv A).2.2.2, e0, e1,
    Int.cast_natCast, neg_zero, zero_mul, zero_add]

lemma horizontal_im (g : SL2R) (hk : 0 < k) (x : ℝ) :
    (g • horizontal k x : ℍ).im = (k:ℝ) /
      ((ent g 1 0*x + ent g 1 1)^2 + (ent g 1 0*(k:ℝ))^2) := by
  have hi : (horizontal k x).im = (k:ℝ) := by
    change (horizontal k x : ℂ).im = _
    rw [coe_horizontal hk]; simp
  rw [height_action, hi, coe_horizontal hk, Complex.normSq_apply]
  simp [sq]

lemma denominator (H w c d j x y : ℝ) (hH : 0 ≤ H) (hw : 0 < w) (hc : 0 < c) :
    (Real.sqrt H * (-w*c) * x + Real.sqrt H * (d+w*c*j))^2 +
      (Real.sqrt H * (-w*c) * y)^2 =
      (H*w^2)*c^2*((x-d/(w*c)-j)^2+y^2) := by
  have he : Real.sqrt H * (-w*c) * x + Real.sqrt H * (d+w*c*j) =
      Real.sqrt H * (-w*c) * (x-d/(w*c)-j) := by
    field_simp
    ring
  simp only [he, mul_pow, Real.sq_sqrt hH]
  ring

/-- No sign restriction on the translate or reduction condition on D is needed. -/
theorem row_height (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -(i.1.val:ℝ)*C)
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+(i.1.val:ℝ)*C*j)
    (hk : 0 < k) (x : ℝ) :
    (((chart i)⁻¹ * γ.1) • horizontal k x : ℍ).im =
      (((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹ / (C:ℝ)^2) *
        ((k:ℝ)/((x-(D:ℝ)/((i.1.val:ℝ)*C)-j)^2 + (k:ℝ)^2)) := by
  have hw : 0 < (i.1.val:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors i.1.property)
  rw [horizontal_im _ hk, scaled_entry, scaled_entry, hc, hd,
    denominator _ _ _ _ _ _ _ (Nat.cast_nonneg _) hw (Nat.cast_pos.mpr hC)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma phase (m : ℕ) (j : ℤ) (x d r : ℝ) :
    eAdd (-((m:ℤ):ℝ)*x) = eAdd (-(m:ℝ)*d/r) * eAdd (-((m:ℤ):ℝ)*(x-d/r-j)) := by
  rw [← Kl.eAdd_add, show -(m:ℝ)*d/r + -((m:ℤ):ℝ)*(x-d/r-j) =
    -((m:ℤ):ℝ)*x + (((m:ℤ)*j:ℤ):ℝ) by push_cast; ring,
    Kl.eAdd_add, HoloAL.eAdd_intCast, mul_one]

lemma split_scale {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 0 < C) (s : ℂ) :
    ((((u/(C:ℝ)^2)*v:ℝ):ℂ))^s = (u:ℂ)^s / (C:ℂ)^(2*s) * (v:ℂ)^s := by
  have hn : (C:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (div_nonneg hu (sq_nonneg _)) hv,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hu (sq_nonneg _), sq (C:ℝ),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg C),
    Complex.ofReal_natCast, two_mul, Complex.cpow_add _ _ hn]

/-- The actual coset integrand, with the C-power separated exactly as in
`OrbitRead59.contribution`. The Fourier sign is negative. -/
theorem row_wave (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -(i.1.val:ℝ)*C)
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+(i.1.val:ℝ)*C*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) (x : ℝ) :
    waveTerm (chart_ok i).1 k m s (Quotient.mk _ γ) x =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((i.1.val:ℝ)*C)) *
        Radial60.line m k s.1 (x-(D:ℝ)/((i.1.val:ℝ)*C)-j) := by
  simp only [waveTerm, cosetTerm, Quotient.lift_mk, one_smul]
  rw [row_height i γ hC hc hd hk x, split_scale (by positivity) (by positivity) hC,
    phase m j x D ((i.1.val:ℝ)*C), Radial60.line]
  ring

/-- This version uses the exact cast of the natural modulus in `RawExist60.realize`. -/
theorem row_wave_nat (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) (x : ℝ) :
    waveTerm (chart_ok i).1 k m s (Quotient.mk _ γ) x =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ)) *
        Radial60.line m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j) := by
  have he : ((C*i.1.val:ℕ):ℝ) = (i.1.val:ℝ)*C := by rw [Nat.cast_mul, mul_comm]
  rw [he, ← neg_mul] at hc
  rw [he] at hd ⊢
  exact row_wave i γ hC hc hd hk m s x

/-- The right-hand integral is one tile, with a constant independent of j. -/
theorem row_integral (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    (∫ x in (0:ℝ)..1, waveTerm (chart_ok i).1 k m s (Quotient.mk _ γ) x) =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ)) *
        ∫ x in (0:ℝ)..1, Radial60.line m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j) := by
  simp_rw [row_wave_nat i γ hC hc hd hk m s, intervalIntegral.integral_const_mul]

/-- Transfer a radial tile sum directly to a family of actual cosets. The
representatives may be supplied separately at each j. No choice of section
and no coset enumeration hypothesis is used here. -/
theorem row_tiles (i : IndexB q) (c : ℤ → Cosets (chart_ok i).1) (hC : 0 < C)
    (hrow : ∀ j : ℤ, ∃ γ : GammaAt q, Quotient.mk _ γ = c j ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) {v : ℂ}
    (tiles : HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1,
      Radial60.line m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j)) v) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1, waveTerm (chart_ok i).1 k m s (c j) x)
      ((((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 * v *
        (eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ)) / (C:ℂ)^(2*s.1))) := by
  let A := (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1
  let b := eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ))
  let L := (C:ℂ)^(2*s.1)
  change HasSum _ (A * v * (b / L))
  rw [show A * v * (b / L) = A / L * b * v by ring]
  refine (tiles.mul_left (A / L * b)).congr_fun (fun j ↦ ?_)
  obtain ⟨γ, he, hc, hd⟩ := hrow j
  rw [← he]
  exact row_integral i γ hC hc hd hk m s

#print axioms scaled_entry
#print axioms horizontal_im
#print axioms denominator
#print axioms row_height
#print axioms phase
#print axioms split_scale
#print axioms row_wave
#print axioms row_wave_nat
#print axioms row_integral
#print axioms row_tiles
end GoldbachBelowTwo.Hydra051.RowWave60
