import KMajor70
/-! Real Fréchet regularity in the space variable from all-height symmetric
  expansion alone, uniformly on every upper half-plane im z > a > 0 after
  dividing out the square root. Not analyticity in the spectral parameter. -/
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
open EKLimit FoldPairs
variable {b x t : ℝ} {r : ℤ → ℂ} {F : ℍ → ℂ}

private theorem along (L : ℂ →L[ℝ] ℝ) (hL : ∀ v, |L v| ≤ ‖v‖) (z : ℂ)
    {f : ℝ → ℂ} {c : ℂ} (h : HasDerivAt f c (L z)) :
    DifferentiableAt ℝ (f ∘ L) z ∧ ‖fderiv ℝ (f ∘ L) z‖ ≤ ‖c‖ := by
  have hd := h.hasFDerivAt.comp z L.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖L v • c‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (hL v) (norm_nonneg _)

def phase (m : ℤ) (z : ℂ) : ℂ := Complex.exp (↑(2*Real.pi*(m:ℝ)*z.re : ℝ) * Complex.I)
def radial (t : ℝ) (m : ℤ) (z : ℂ) : ℂ := kMoment t 0 (2*Real.pi*m.natAbs*z.im)
def term (r : ℤ → ℂ) (t : ℝ) (m : ℤ) (z : ℂ) : ℂ := amp r m * (radial t m z * phase m z)

private theorem dphase (m : ℤ) (z : ℂ) : DifferentiableAt ℝ (phase m) z ∧
    ‖fderiv ℝ (phase m) z‖ ≤ 2*Real.pi*m.natAbs := by
  have h := (((hasDerivAt_id' z.re).const_mul (2*Real.pi*(m:ℝ))).ofReal_comp.mul_const Complex.I).cexp
  have hd := along Complex.reCLM Complex.abs_re_le_norm z h
  refine ⟨hd.1,hd.2.trans_eq ?_⟩
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,mul_one,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

private theorem dradial (t : ℝ) (m : ℤ) (z : ℂ) (hm : m ≠ 0) (hz : 0 < z.im) :
    DifferentiableAt ℝ (radial t m) z ∧ ‖fderiv ℝ (radial t m) z‖ ≤
      2*Real.pi*m.natAbs * ‖kMoment t 1 (2*Real.pi*m.natAbs*z.im)‖ := by
  have hn := Int.natAbs_pos.mpr hm
  have hp : 0 < 2*Real.pi*m.natAbs*z.im := by positivity
  have h := (kMoment_hasDerivAt t 0 hp).scomp z.im ((hasDerivAt_id' z.im).const_mul (2*Real.pi*m.natAbs))
  have hd := along Complex.imCLM Complex.abs_im_le_norm z h
  refine ⟨hd.1,hd.2.trans_eq ?_⟩
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_one]

theorem derivative (r : ℤ → ℂ) (t : ℝ) (hb : 0 < b) (m : ℤ) (z : ℂ) (hz : b < Real.pi*z.im) :
    DifferentiableAt ℝ (term r t m) z ∧ ‖fderiv ℝ (term r t m) z‖ ≤
      weight r b m * (2*Real.pi*(cost t b 0 + cost t b 1)) := by
  by_cases hm : m = 0
  · subst m
    have hz0 : term r t 0 = fun _ => 0 := by funext w; simp [term,amp]
    rw [hz0]; exact ⟨differentiableAt_const _,by simp [weight]⟩
  have hn := Int.natAbs_pos.mpr hm
  have hz' : 0 < z.im := pos_of_mul_pos_right (hb.trans hz) Real.pi_pos.le
  have he : 2*b*m.natAbs ≤ 2*Real.pi*m.natAbs*z.im := by
    rw [show 2*Real.pi*(m.natAbs:ℝ)*z.im = 2*(Real.pi*z.im)*m.natAbs by ring]
    gcongr
  obtain ⟨hk,hk'⟩ := dradial t m z hm hz'
  obtain ⟨hp,hp'⟩ := dphase m z
  have hh := (hk.hasFDerivAt.mul hp.hasFDerivAt).const_mul (amp r m)
  refine ⟨hh.differentiableAt,?_⟩
  change ‖fderiv ℝ (fun v => amp r m * (radial t m * phase m) v) z‖ ≤ _
  rw [hh.fderiv,norm_smul]
  have hph : ‖phase m z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hk0 : ‖radial t m z‖ ≤ _ := moment t 0 hb hn he
  have hk1 := hk'.trans (mul_le_mul_of_nonneg_left (moment t 1 hb hn he) (by positivity))
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,hph,one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hk0 hp' (norm_nonneg _) ((norm_nonneg _).trans hk0)) hk1)
    (norm_nonneg _)).trans_eq ?_
  unfold weight;ring

private theorem term_mode (hx : 1/4 ≤ x) (v : ℍ) (m : ℤ) :
    (Real.sqrt v.im : ℂ) * term r (Real.sqrt (x-1/4)/2) m v =
      mode150 x r v.im m * eAdd ((m:ℝ)*v.re) := by
  by_cases hm : m = 0
  · simp [hm,term,amp,mode150]
  have hh : phase m v = eAdd ((m:ℝ)*v.re) := by
    unfold phase eAdd; congr 1; push_cast; change _ * (v.re:ℂ) * _ = _; ring
  rw [term,hh,amp,radial,kMoment_zero,mode150,ite_eq_right hm,principal hx]
  change _ * (_ * (besselK _ (2*Real.pi*m.natAbs*v.im) * _)) = r m * wk _ _ * _
  rw [wk_eq,Review208.Wzero,Real.sqrt_mul (by positivity), Complex.ofReal_mul,
    show 2*Complex.I*↑(Real.sqrt (x-1/4)/2) = Complex.I*(Real.sqrt (x-1/4):ℂ) by push_cast;ring]
  ring

/-- No differentiability hypotheses, and no identification of the two signs. -/
theorem spatial (hx : 1/4 ≤ x) (hs : Sym150 x r F) (v : ℍ) :
    DifferentiableAt ℝ (↑ₕ F) (v : ℂ) := by
  let a := v.im/2
  have ha : 0 < a := half_pos v.im_pos
  let b := Real.pi*a
  have hb : 0 < b := mul_pos Real.pi_pos ha
  let t := Real.sqrt (x-1/4)/2
  let S := {z : ℂ | a < z.im}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected S := (convex_halfSpace_gt Complex.imCLM.isLinear a).isPreconnected
  have hv : (v:ℂ) ∈ S := half_lt_self v.im_pos
  have der (m : ℤ) (z : ℂ) (hz : z ∈ S) := derivative r t hb m z (mul_lt_mul_of_pos_left hz Real.pi_pos)
  have series (w : ℍ) : HasSum (fun m => term r t m w) ((Real.sqrt w.im : ℂ)⁻¹ * F w) := by
    have h := (hs.sum (by linarith) w).mul_left (Real.sqrt w.im : ℂ)⁻¹
    refine h.congr_fun fun m => ?_
    have hn : (Real.sqrt w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.im_pos).ne'
    rw [← term_mode hx w m,inv_mul_cancel_left₀ hn]
  have hd := hasFDerivAt_tsum_of_isPreconnected (f:=term r t) (f':=fun m => fderiv ℝ (term r t m))
    ((weights hs hx hb).mul_right (2*Real.pi*(cost t b 0 + cost t b 1))) ho hc
    (fun m z hz => (der m z hz).1.hasFDerivAt) (fun m z hz => (der m z hz).2) hv (series v).summable hv
  have ds : DifferentiableAt ℝ (fun z : ℂ => (Real.sqrt z.im : ℂ)) (v : ℂ) :=
    (Complex.differentiableAt_ofReal _).comp _
      ((Real.hasDerivAt_sqrt v.im_pos.ne').differentiableAt.comp (v:ℂ) Complex.imCLM.differentiableAt)
  apply (ds.mul hd.differentiableAt).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hv] with z hz
  have hp : 0 < z.im := ha.trans hz
  let w : ℍ := ⟨z,hp⟩
  change F (UpperHalfPlane.ofComplex z) = (Real.sqrt w.im : ℂ) * ∑' m, term r t m w
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp, (series w).tsum_eq,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.im_pos).ne')]

theorem withDC {p s α β : ℂ} (hx : 1/4 ≤ x)
    (hs : Sym150 x r (fun w => F w - dc α β p s w.im)) (v : ℍ) :
    DifferentiableAt ℝ (↑ₕ F) (v : ℂ) := by
  have dy (a : ℂ) : DifferentiableAt ℝ (fun z : ℂ => (z.im:ℂ)^a) (v : ℂ) := by
    have hr : DifferentiableAt ℝ (fun y : ℝ => (y:ℂ)^a) v.im :=
      differentiableAt_id.ofReal_cpow_const a v.im_pos.ne'
    exact hr.comp (v : ℂ) Complex.imCLM.differentiableAt
  have d : DifferentiableAt ℝ (fun z : ℂ => dc α β p s z.im) (v:ℂ) :=
    ((dy α).const_mul p).add ((dy β).const_mul s)
  apply ((spatial hx hs v).add d).congr_of_eventuallyEq
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ho.mem_nhds (show (v : ℂ) ∈ {z : ℂ | 0 < z.im} from v.im_pos)] with z hz
  change F (UpperHalfPlane.ofComplex z) = F (UpperHalfPlane.ofComplex z) -
    dc α β p s (UpperHalfPlane.ofComplex z).im + dc α β p s z.im
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]; exact (sub_add_cancel _ _).symm

#print axioms spatial
#print axioms withDC
end GoldbachBelowTwo.Hydra051.Spatial70
