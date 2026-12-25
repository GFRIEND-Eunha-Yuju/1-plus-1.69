import SeedLink59
/-! Positive horizontal Fourier projections of the actual parabolic cosets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped UpperHalfPlane Classical
open GoldbachBelowTwo.V7Port.Spectral Review208 MeasureTheory
namespace GoldbachBelowTwo.Hydra051.ZeroRow60
open Projective59
variable {q m k : ℕ} {σ : SL2R}

/-- The left entry is tested BEFORE width scaling, on the genuine integral frame.
The representative need not be a chosen normal form. -/
theorem zero_row (i : Review189.IndexB q) (γ : GammaAt q)
    (h : ent ((frame i).mat⁻¹ * γ.1) 1 0 = 0)
    (hm : 0 < m) (hk : 0 < k) (s : HalfPlane) :
    (∫ x in (0:ℝ)..1, cosetTerm (chart_ok i).1 ((1:SL2R) • horizontal k x) s
      (Quotient.mk _ γ) * eAdd (-((m:ℤ):ℝ)*x)) = 0 := by
  have hc := triangle (chart_ok i).2 h
  rw [mul_assoc, mul_inv_cancel_left] at hc
  have hv := pulse (-(m:ℤ))
  simp [ne_of_gt hm] at hv
  simp [cosetTerm, height_action, hc, horizontal, hk,
    intervalIntegral.integral_of_le zero_le_one, integral_const_mul, hv]

theorem plus_const (hm : 0 < m) {f : ℝ → ℂ} {v : ℂ} (hf : Reads (m:ℤ) f v) (c : ℂ) :
    (∫ x in (0:ℝ)..1, (c + f x) * eAdd (-((m:ℤ):ℝ)*x)) = v := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (hf.plus_const (by exact_mod_cast ne_of_gt hm) c).2

#print axioms zero_row
#print axioms plus_const
end GoldbachBelowTwo.Hydra051.ZeroRow60

namespace GoldbachBelowTwo.Hydra051.ZeroRow60
open Projective59
variable {q m k : ℕ} {σ : SL2R}

def waveTerm (hσ : IsScalingMatrix q σ) (k m : ℕ) (s : HalfPlane)
    (c : Cosets hσ) (x : ℝ) : ℂ :=
  cosetTerm hσ ((1:SL2R) • horizontal k x) s c * eAdd (-((m:ℤ):ℝ)*x)

theorem continuous_term (hσ : IsScalingMatrix q σ) (hk : 0 < k) (m : ℕ)
    (s : HalfPlane) (c : Cosets hσ) : Continuous (waveTerm hσ k m s c) := by
  have hx : Continuous (horizontal k) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def, coe_horizontal hk]
    fun_prop
  refine Quotient.inductionOn c ?_
  intro γ
  unfold waveTerm
  simp only [one_smul, cosetTerm, Quotient.lift_mk]
  refine Continuous.mul ?_ (by unfold eAdd; fun_prop)
  have ht : Continuous (fun x => ((σ⁻¹ * γ.1) • horizontal k x : ℍ).im) :=
    UpperHalfPlane.continuous_im.comp ((continuous_const_smul (σ⁻¹ * γ.1)).comp hx)
  exact (Complex.continuous_ofReal.comp ht).cpow continuous_const
    (fun x => Or.inl ((σ⁻¹ * γ.1) • horizontal k x : ℍ).im_pos)

/-- A single summable majorant for the entire horizontal segment, from the
integral lattice injection for this scaling. No estimate on the critical line. -/
theorem strip (hσ : IsScalingMatrix q σ) (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    Countable (Cosets hσ) ∧ ∃ B : Cosets hσ → ℝ, Summable B ∧
      ∀ c x, x ∈ Set.Ioc (0:ℝ) 1 → ‖waveTerm hσ k m s c x‖ ≤ B c := by
  obtain ⟨t,_,hv⟩ := uniform_row hσ
  choose v hv using hv
  have hin : Function.Injective (fun c => v (orbitEquiv hσ c)) := by
    intro c d he
    apply (orbitEquiv hσ).injective
    exact Subtype.ext (funext fun z => by rw [hv, hv, show v (orbitEquiv hσ c) = v (orbitEquiv hσ d) from he])
  have hs : 2 < 2*s.1.re := by linarith [s.2]
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let w : ℍ := ⟨⟨1,k⟩,hK⟩
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow hs).mul_left
    (EisensteinSeries.r w ^ (-(2*s.1.re)))).mul_left ((t^2*(k:ℝ)) ^ s.1.re)
  refine ⟨hin.countable, _, hsum.comp_injective hin, ?_⟩
  intro c x hx
  let z := horizontal k x
  have hi : z.im = k := by rw [← UpperHalfPlane.coe_im, coe_horizontal hk]; simp
  have hr : z.re = x := by rw [← UpperHalfPlane.coe_re, coe_horizontal hk]; simp
  have hz : z ∈ UpperHalfPlane.verticalStrip 1 k := by
    simp [UpperHalfPlane.mem_verticalStrip_iff,hi,hr,abs_of_pos hx.1,hx.2]
  have hp : 0 < (orbitEquiv hσ c).1 z := by
    obtain ⟨f,γ,_,rfl⟩ := orbitEquiv hσ c
    exact UpperHalfPlane.im_pos _
  have hp' : 0 ≤ t^2 * (k:ℝ) := mul_nonneg (sq_nonneg _) hK.le
  rw [waveTerm, norm_mul, phase_norm, mul_one, one_smul, coset_term,
    Complex.norm_cpow_eq_rpow_re_of_pos hp,hv,latticeHeight,hi,
    Real.div_rpow hp' (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq,div_eq_mul_inv,
    ← Real.rpow_two ‖(v (orbitEquiv hσ c) 0 : ℂ) * z + v (orbitEquiv hσ c) 1‖,
    ← Real.rpow_mul (norm_nonneg _),← Real.rpow_neg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (EisensteinSeries.summand_bound_of_mem_verticalStrip
    (by linarith : 0 ≤ 2*s.1.re) (v (orbitEquiv hσ c)) hK hz) (Real.rpow_nonneg hp' _)

theorem absolute (hσ : IsScalingMatrix q σ) (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    Summable (fun c => ∫ x in Set.Ioc (0:ℝ) 1, ‖waveTerm hσ k m s c x‖) := by
  obtain ⟨_,B,hB,h⟩ := strip hσ hk m s
  refine hB.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro c
  have he := setIntegral_mono_on (μ := (volume : Measure ℝ)) ((continuous_term hσ hk m s c).norm.integrableOn_Ioc)
    (continuous_const (y:=B c)).integrableOn_Ioc measurableSet_Ioc (h c)
  simpa only [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul] using he

/-- Unconditional exchange in the right half plane on the actual quotient. -/
theorem exchange (hσ : IsScalingMatrix q σ) (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    HasSum (fun c => ∫ x in (0:ℝ)..1, waveTerm hσ k m s c x)
      (∫ x in (0:ℝ)..1, Review205.heightSeries (Review205.orbit q σ)
        ((1:SL2R) • horizontal k x) s * eAdd (-((m:ℤ):ℝ)*x)) := by
  let : Countable (Cosets hσ) := (strip hσ hk m s).1
  have he := hasSum_integral_of_summable_integral_norm (F:=waveTerm hσ k m s)
    (fun c => (continuous_term hσ hk m s c).integrableOn_Ioc) (absolute hσ hk m s)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [waveTerm, tsum_mul_right, coset_sum] using he

theorem seed_exchange (i : Review189.IndexB q) (hk : 0 < k) (m : ℕ) (s : HalfPlane) :
    (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val ((1:SL2R) • horizontal k x) s *
        eAdd (-((m:ℤ):ℝ)*x)) =
      ∑' c, ∫ x in (0:ℝ)..1, waveTerm (chart_ok i).1 k m s c x :=
  (exchange (chart_ok i).1 hk m s).tsum_eq.symm

#print axioms continuous_term
#print axioms strip
#print axioms absolute
#print axioms exchange
#print axioms seed_exchange
end GoldbachBelowTwo.Hydra051.ZeroRow60

namespace GoldbachBelowTwo.Hydra051.ZeroRow60
open Projective59
variable {q m k : ℕ}

/-- No representative of this coset has zero first entry in the raw lower row. -/
def nonzero (i : Review189.IndexB q) : Set (Cosets (chart_ok i).1) :=
  {c | ∀ γ : GammaAt q, Quotient.mk _ γ = c → ent ((frame i).mat⁻¹ * γ.1) 1 0 ≠ 0}

/-- The unfolding target after exchange and removal of all constant rows.
The index is still the actual quotient, not an arithmetic parametrization. -/
theorem nonzero_sum (i : Review189.IndexB q) (hm : 0 < m) (hk : 0 < k) (s : HalfPlane) :
    HasSum (fun c : ↥(nonzero i) => ∫ x in (0:ℝ)..1, waveTerm (chart_ok i).1 k m s c.val x)
      (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val ((1:SL2R) • horizontal k x) s *
        eAdd (-((m:ℤ):ℝ)*x)) := by
  refine (hasSum_subtype_iff_of_support_subset (s:=nonzero i)
    (f:=fun c => ∫ x in (0:ℝ)..1, waveTerm (chart_ok i).1 k m s c x) ?_).2
      (exchange (chart_ok i).1 hk m s)
  intro c hc γ hγ h
  subst c
  exact hc (zero_row i γ h hm hk s)

#print axioms nonzero_sum
end GoldbachBelowTwo.Hydra051.ZeroRow60
