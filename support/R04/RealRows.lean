import RealStrip
/-! Horizontal unfolding on the genuine width-one chart. The signed raw row
is (-w*C, D+w*C*j), where w is the cusp denominator, not the chart width. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped UpperHalfPlane Classical
open GoldbachBelowTwo.V7Port.Spectral Review189 Review208
namespace GoldbachBelowTwo.Hydra051.RealRows
open Projective59 OrbitRead59 RealStrip
open RowWave60 (scaled_entry denominator phase split_scale)
variable {q C D : ℕ} {k : ℝ} {j : ℤ}

def kernel (m : ℕ) (k : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (((k:ℝ)/(x^2+(k:ℝ)^2):ℝ):ℂ)^s * eAdd (-((m:ℤ):ℝ)*x)

lemma horizontal_im (g : SL2R) (hk : 0 < k) (x : ℝ) :
    (g • upperLine k hk x : ℍ).im = (k:ℝ) /
      ((ent g 1 0*x + ent g 1 1)^2 + (ent g 1 0*(k:ℝ))^2) := by
  have hi : (upperLine k hk x).im = (k:ℝ) := by
    change (upperLine k hk x : ℂ).im = _
    rw [coe_upperLine hk]; simp
  rw [height_action, hi, coe_upperLine hk, Complex.normSq_apply]
  simp [sq]

/-- No sign restriction on the translate or reduction condition on D is needed. -/
theorem row_height (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -(i.1.val:ℝ)*C)
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+(i.1.val:ℝ)*C*j)
    (hk : 0 < k) (x : ℝ) :
    (((chart i)⁻¹ * γ.1) • upperLine k hk x : ℍ).im =
      (((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹ / (C:ℝ)^2) *
        ((k:ℝ)/((x-(D:ℝ)/((i.1.val:ℝ)*C)-j)^2 + (k:ℝ)^2)) := by
  have hw : 0 < (i.1.val:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors i.1.property)
  rw [horizontal_im _ hk, scaled_entry, scaled_entry, hc, hd,
    denominator _ _ _ _ _ _ _ (Nat.cast_nonneg _) hw (Nat.cast_pos.mpr hC)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual coset integrand, with the C-power separated exactly as in
`OrbitRead59.contribution`. The Fourier sign is negative. -/
theorem row_wave (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -(i.1.val:ℝ)*C)
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+(i.1.val:ℝ)*C*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) (x : ℝ) :
    real_waveTerm (chart_ok i).1 hk m s (Quotient.mk _ γ) x =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((i.1.val:ℝ)*C)) *
        kernel m k s.1 (x-(D:ℝ)/((i.1.val:ℝ)*C)-j) := by
  simp only [real_waveTerm, cosetTerm, Quotient.lift_mk, one_smul]
  rw [row_height i γ hC hc hd hk x, split_scale (by positivity) (by positivity) hC,
    phase m j x D ((i.1.val:ℝ)*C), kernel]
  ring

/-- This version uses the exact cast of the natural modulus in `RawExist60.realize`. -/
theorem row_wave_nat (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) (x : ℝ) :
    real_waveTerm (chart_ok i).1 hk m s (Quotient.mk _ γ) x =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ)) *
        kernel m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j) := by
  have he : ((C*i.1.val:ℕ):ℝ) = (i.1.val:ℝ)*C := by rw [Nat.cast_mul, mul_comm]
  rw [he, ← neg_mul] at hc
  rw [he] at hd ⊢
  exact row_wave i γ hC hc hd hk m s x

/-- The right-hand integral is one tile, with a constant independent of j. -/
theorem row_integral (i : IndexB q) (γ : GammaAt q) (hC : 0 < C)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j)
    (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    (∫ x in (0:ℝ)..1, real_waveTerm (chart_ok i).1 hk m s (Quotient.mk _ γ) x) =
      (((((height i.1:ℝ)*(i.1.val:ℝ)^2)⁻¹:ℝ):ℂ))^s.1 / (C:ℂ)^(2*s.1) *
        eAdd (-(m:ℝ)*D/((C*i.1.val:ℕ):ℝ)) *
        ∫ x in (0:ℝ)..1, kernel m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j) := by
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
      kernel m k s.1 (x-(D:ℝ)/((C*i.1.val:ℕ):ℝ)-j)) v) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1, real_waveTerm (chart_ok i).1 hk m s (c j) x)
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

#print axioms row_tiles
end GoldbachBelowTwo.Hydra051.RealRows
