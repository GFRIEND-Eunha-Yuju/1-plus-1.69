import A81N11
import Region81
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Unsmooth
import A81N12

/-! A nonprincipal zero contributes a negative residue to the smoothed
Perron integral. The contour and its orientation are those of PNTPort. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical Topology Real
namespace Article169.B81N07
open Complex Filter Set MeasureTheory LeanLab.PNTPort LeanLab.PNTPort.PsiChi
open DirichletCharacter (LFunction)
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
  Article169.A81N11.decay Article169.A81N11.width_small from A81N11
local notation "F" => Article169.A81N11.bump
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {β X ε a b T : ℝ}

/-- The principal part is obtained from the difference quotient. The
values assigned to division by zero at the centre play no role. -/
theorem log_limit {f : ℂ → ℂ} {p : ℂ} (hf : Differentiable ℂ f)
    (hz : f p = 0) (hs : deriv f p ≠ 0) :
    Tendsto (fun s => (s-p) * (-deriv f s / f s)) (𝓝[≠] p) (𝓝 (-1)) := by
  have hq := hasDerivAt_iff_tendsto_slope.mp (hf p).hasDerivAt
  have hd : Tendsto (deriv f) (𝓝[≠] p) (𝓝 (deriv f p)) :=
    (hf.analyticAt p).deriv.continuousAt.continuousWithinAt
  have h := hd.neg.div hq hs
  rw [neg_div,div_self hs] at h
  apply h.congr'
  filter_upwards with s
  rw [Pi.div_apply,slope_def_field,hz,sub_zero,div_div_eq_mul_div]
  ring

/-- This is the Mellin value multiplied by X^β, with positive sign.
The integral contains its negative. -/
def main (X ε β : ℝ) : ℂ :=
  (X:ℂ) ^ (β:ℂ) * mellin (fun x => (Smooth1 F ε x : ℂ)) (β:ℂ)

theorem integrand_limit (hc : χ ≠ 1) (hx : 0 < X) (he : 0 < ε) (he' : ε < 1)
    (hb : 0 < β) (hz : LFunction χ β = 0) (hs : deriv (LFunction χ) β ≠ 0) :
    Tendsto (fun s => (s-(β:ℂ)) * SmoothedChiIntegrand χ F ε X s)
      (𝓝[≠] (β:ℂ)) (𝓝 (-main X ε β)) := by
  have hm := Smooth1MellinDifferentiable Article169.A81N11.bump_smooth
    Article169.A81N11.supp ⟨he,he'⟩ Article169.A81N11.bump_nn Article169.A81N11.bump_mass
    (s:=(β:ℂ)) (by simpa using hb)
  have hp : DifferentiableAt ℂ (fun s : ℂ => (X:ℂ)^s) (β:ℂ) :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hx.ne'))
  have h := ((log_limit (DirichletCharacter.differentiable_LFunction hc) hz hs).mul
    (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul
    (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [show -main X ε β = (-1:ℂ) * mellin (fun x => (Smooth1 F ε x : ℂ)) (β:ℂ) *
      (X:ℂ)^(β:ℂ) by unfold main; ring]
  apply h.congr'
  filter_upwards with s
  simp only [SmoothedChiIntegrand]
  ring

/-- Normalized integral over an arbitrary positively oriented rectangle
in the right half-plane, with just one simple real zero in its interior. -/
theorem residue (hc : χ ≠ 1) (hx : 0 < X) (he : 0 < ε) (he' : ε < 1)
    (ha : 0 < a) (hl : a < β) (hr : β < b) (ht : 0 < T)
    (hz : LFunction χ β = 0) (hs : deriv (LFunction χ) β ≠ 0)
    (hu : ∀ s ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T), LFunction χ s = 0 → s = β) :
    RectangleIntegral' (SmoothedChiIntegrand χ F ε X)
      ((a:ℂ) - I*T) ((b:ℂ) + I*T) = -main X ε β := by
  have hab := hl.trans hr
  have hrect : Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T) ∈ 𝓝 (β:ℂ) := by
    rw [rectangle_mem_nhds_iff,Complex.mem_reProdIm]
    simp only [sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,mul_zero,
      sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,zero_sub]
    unfold uIoo
    rw [min_eq_left hab.le,max_eq_right hab.le,min_eq_left (by linarith : -T ≤ T),
      max_eq_right (by linarith : -T ≤ T)]
    exact ⟨⟨hl,hr⟩,by exact ⟨neg_lt_zero.mpr ht,ht⟩⟩
  have hh : HolomorphicOn (SmoothedChiIntegrand χ F ε X)
      (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T) \ {(β:ℂ)}) := by
    intro s h
    have h1 := (Complex.mem_reProdIm.mp h.1).1
    simp only [sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,mul_zero,
      sub_zero,add_re,sub_self,add_zero,uIcc_of_le hab.le] at h1
    exact (integrand_differentiableAt hc Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass hx he he' (ha.trans_le h1.1)
      (fun hz' => h.2 (hu s h.1 hz'))).differentiableWithinAt
  obtain ⟨U,hU,hbdd⟩ := ResidueOfTendsTo hrect hh
    (integrand_limit hc hx he he' (ha.trans hl) hz hs)
  refine ResidueTheoremOnRectangleWithSimplePole' (by simpa using hab.le)
    (by simp; linarith) hrect hh ?_
  simpa only [div_eq_mul_inv] using BddAbove_to_IsBigO hU hbdd

theorem rectangle (hc : χ ≠ 1) (hx : 0 < X) (he : 0 < ε) (he' : ε < 1)
    (ha : 0 < a) (hl : a < β) (hr : β < b) (ht : 0 < T)
    (hz : LFunction χ β = 0) (hs : deriv (LFunction χ) β ≠ 0)
    (hu : ∀ s ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T), LFunction χ s = 0 → s = β) :
    RectangleIntegral (SmoothedChiIntegrand χ F ε X) ((a:ℂ) - I*T) ((b:ℂ) + I*T) =
      -(2 * π * I) * (X:ℂ) ^ (β:ℂ) * mellin (fun x => (Smooth1 F ε x : ℂ)) (β:ℂ) := by
  have h := residue hc hx he he' ha hl hr ht hz hs hu
  rw [RectangleIntegral',smul_eq_mul,one_div] at h
  have hn : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hh := congrArg (fun x : ℂ => (2 * π * I : ℂ) * x) h
  rw [mul_inv_cancel_left₀ hn] at hh
  rw [hh,main]
  ring
#print axioms log_limit
#print axioms integrand_limit
#print axioms residue
#print axioms rectangle

/-- The order-one hypothesis in the analytic zero isolation API is enough. -/
theorem deriv_ne_of_order {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (hs : analyticOrderNatAt f p = 1) : deriv f p ≠ 0 := by
  have hnt : analyticOrderAt f p ≠ ⊤ := by
    intro heq
    simp [analyticOrderNatAt,heq] at hs
  have h := hf.analyticOrderAt_eq_natCast.mpr ((hf.analyticOrderNatAt_eq_iff hnt).mp hs)
  simpa using ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp h).2

/-- Exact shift with PNTPort's orientations. The two tails remain on the right. -/
theorem shift {f : ℂ → ℂ} {m : ℂ}
    (hint : Integrable (fun t : ℝ => f ((b:ℂ)+t*I)))
    (hr : RectangleIntegral' f ((a:ℂ)-I*T) ((b:ℂ)+I*T) = -m) :
    VerticalIntegral' f b + m = (1/(2*π*I):ℂ) •
      (I • (∫ t in Iic (-T), f (b+t*I)) + VIntegral f a (-T) T -
        HIntegral f a b (-T) + HIntegral f a b T + I • ∫ t in Ici T, f (b+t*I)) := by
  simp only [RectangleIntegral', RectangleIntegral, sub_re, ofReal_re, mul_re,
    I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero, add_re, one_mul, sub_self,
    add_zero, sub_im, mul_im, add_im, zero_add, zero_sub] at hr
  rw [VerticalIntegral',verticalIntegral_split_three (-T) T hint]
  simp only [smul_eq_mul] at hr ⊢
  linear_combination hr

open A80N05 (Pair low)
open A81N05 (cutoff cutoff_ge)
open A78N12 (node)
variable {N k : ℕ} {p : Pair}

/-- Nominal width at the common height. -/
def delta (X : ℝ) := A81N11.width (100 * Real.log (Real.log X))

theorem height_upper (hn : threshold ≤ N) (hk : k ≠ 0) {T : ℝ} (ht0 : 0 ≤ T)
    (ht1 : T ≤ Real.log (node N k) ^ 40 + 1) :
    Region81.height N T ≤ 50 * Real.log (Real.log (node N k)) := by
  let y := Real.log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy1 : 1 < y := by linarith
  have ly := Real.log_pos hy1
  have hl : Real.log N ≤ 2 * y := by
    have hf : 0.99999 * Real.log N ≤ y := A80N05.node_log hn hk
    linarith
  have hl0 : 0 ≤ Real.log N := by linarith only [K15.huge hn]
  have hc := cutoff_ge hn
  have cq : cutoff N ≤ y ^ 9 := by
    unfold cutoff
    calc
      _ ≤ 10^30 * (2*y)^7 := by gcongr
      _ = 128 * 10^30 * y^7 := by ring
      _ ≤ y^2 * y^7 := by
        have hh : 128 * 10^30 ≤ y^2 := by linarith only [hy,sq_nonneg (y-1)]
        gcongr
      _ = _ := by ring
  have hy0 : 0 < y := by linarith
  have hq0 : 0 < cutoff N := by linarith
  have ht : 4 ≤ y^40 := by linarith [le_self_pow₀ hy1.le (by decide : 40 ≠ 0)]
  have hm : Region81.height N T ≤ 50 * Real.log y := by
    refine max_le ?_ ?_
    · have h : 18 * cutoff N ^ 2 ≤ y ^ 19 := by
        calc
          _ ≤ y * (y ^ 9) ^ 2 := by gcongr; linarith
          _ = _ := by ring
      have ht' := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at ht'
      norm_num at ht'
      linarith
    · have h : 6 * cutoff N * (T + 3) ≤ y ^ 50 := by
        calc
          _ ≤ 6 * y ^ 9 * (y^40 + y^40) := by
            change T ≤ y^40 + 1 at ht1
            exact mul_le_mul (mul_le_mul_of_nonneg_left cq (by norm_num))
              (by linarith only [ht1,ht]) (by positivity) (by positivity)
          _ = 12 * y^49 := by ring
          _ ≤ y * y^49 := by gcongr; linarith
          _ = _ := by ring
      have ht' := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at ht'
      norm_num at ht'
      exact ht'
  exact hm

/-- There is room to move the left edge, even when the nominal line goes
through the exceptional zero. -/
theorem room (hn : threshold ≤ N) (hk : k ≠ 0) {T : ℝ} (ht0 : 0 ≤ T)
    (ht1 : T ≤ Real.log (node N k) ^ 40 + 1) :
    4 * delta (node N k) < Region81.width N T := by
  let y := Real.log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have ly : 0 < Real.log y := Real.log_pos (by linarith only [hy])
  have hm : Region81.height N T ≤ 50 * Real.log y := height_upper hn hk ht0 ht1
  have hm0 : 0 < Region81.height N T :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  change 4 * (1/(2*10^7*(100*Real.log y))) < 1/(5200000*Region81.height N T)
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hm,ly]

#print axioms deriv_ne_of_order
#print axioms shift
#print axioms room

theorem delta_bounds (hy : 10^38 ≤ Real.log X) : 0 < delta X ∧ delta X ≤ 1/18 := by
  have h : 1 ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hy])]
    linarith only [hy,Real.exp_one_lt_d9]
  unfold delta A81N11.width
  constructor
  · exact one_div_pos.mpr (by linarith only [h])
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h])

/-- At low conductor it suffices to know *one* real zero to the right
of the left edge. Both simplicity and uniqueness follow from R81. -/
theorem residue_low (hn : threshold ≤ N) (hp : p ∈ low N N) [NeZero p.1]
    (hx : 0 < X) (he : 0 < ε) (he' : ε < 1) (ht : 0 < T)
    (ha : 0 < a) (hw : 1 - Region81.width N T < a) (hb : 1 ≤ b)
    (hl : a < β) (hz : LFunction p.2 β = 0) :
    RectangleIntegral' (SmoothedChiIntegrand p.2 F ε X)
        ((a:ℂ) - I*T) ((b:ℂ) + I*T) = -main X ε β := by
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  have hcand := Region81.strip hn hp (z:=(β:ℂ)) ⟨inferInstance,hz⟩
    (by simpa using ht.le) (hw.trans hl)
  have hβ : β < b :=
    (A81N05.real_box hn hcand.1 hcand.2.1 hcand.2.2).2.2.trans_le hb
  have hs := deriv_ne_of_order ((DirichletCharacter.differentiable_LFunction hc).analyticAt _)
    (A81N05.simple_box hn hcand.1 hz hcand.2.2)
  refine residue hc hx he he' ha hl hβ ht hz hs ?_
  intro s hs' hz'
  have hh := Complex.mem_reProdIm.mp hs'
  simp only [sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,mul_zero,
    sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
    zero_sub,uIcc_of_le (hl.trans hβ).le,uIcc_of_le (neg_le_self ht.le)] at hh
  exact (Page81.unique hn (Region81.strip hn hp (z:=s) ⟨inferInstance,hz'⟩
    (abs_le.mpr hh.2) (hw.trans_le hh.1.1)) hcand).2

/-- Common parameters, with the nominal line a = 1-w or a further left
line down to 1-3w. -/
theorem node_residue (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - 3 * delta (node N k) ≤ a) (hl : a < β) (hz : LFunction p.2 β = 0) :
    let X : ℝ := node N k
    let y := Real.log X
    RectangleIntegral' (SmoothedChiIntegrand p.2 F ((y^16)⁻¹) X)
      ((a:ℂ) - I*(y^40:ℝ)) (((1 + y⁻¹:ℝ):ℂ) + I*(y^40:ℝ)) =
        -main X ((y^16)⁻¹) β := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hy1 : 1 < Real.log (node N k) := by linarith only [hy]
  have hw := delta_bounds hy
  have hd := room hn hk (T:=Real.log (node N k)^40) (by positivity) (by linarith)
  refine residue_low hn hp (by linarith only [hx]) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hy1 (by decide))) (by positivity)
    (by linarith only [hw.2,ha]) (by linarith only [hw.1,hd,ha])
    (le_add_of_nonneg_right (by positivity)) hl hz

#print axioms residue_low
#print axioms node_residue


-- Right-line comparison as in PNTPort/PsiChi/Assembly, with A81N05.pole
-- replacing the existential zeta error.
open ArithmeticFunction (vonMangoldt)
open scoped LSeries.notation
local notation "Λ" => vonMangoldt
local notation "𝓜" => mellin

private lemma norm_real_term (σ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n ↦ (Λ n : ℂ)) (σ : ℂ) n‖ =
      (LSeries.term (fun n ↦ (Λ n : ℂ)) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hn0]; norm_cast
  rw [e, ← Complex.ofReal_div, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]

theorem right_bound (χ : DirichletCharacter ℂ q) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ‖deriv (LFunction χ) (((1 + d : ℝ) : ℂ) + t * I) /
      LFunction χ (((1 + d : ℝ) : ℂ) + t * I)‖ ≤ 1 / d + 6 := by
  set s : ℂ := ((1 + d : ℝ) : ℂ) + t * I with hsdef
  have hsre : s.re = 1 + d := by simp [hsdef]
  have hs : 1 < s.re := by rw [hsre]; linarith [hd]
  have hσ : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd]
  have e := LSeries_chi_vonMangoldt_eq χ hs
  have hn : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
      ‖LSeries (↗χ * ↗Λ) s‖ := by rw [e, neg_div, norm_neg]
  rw [hn]
  have s1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have s2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ).norm
  have hterm : ∀ n, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤
      ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ := by
    intro n
    refine (LSeries.norm_term_le s (g := fun n ↦ (Λ n : ℂ)) ?_).trans
      (LSeries.norm_term_le_of_re_le_re _ (by rw [hsre]; simp) n)
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  have hle : ‖LSeries (↗χ * ↗Λ) s‖ ≤
      ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ :=
    (norm_tsum_le_tsum_norm s1).trans (s1.tsum_le_tsum hterm s2)
  have hre : ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ =
      (LSeries (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ)]
    congr 1; ext n; exact norm_real_term (1 + d) n
  exact (hle.trans_eq hre).trans (A81N05.pole hd)

#print axioms right_bound

/-- The PNTPort/PsiChi/Contour edge estimates with the nonzero residue
retained. The smoothing constant is explicit for A81N11.bump. -/
theorem shifted_bound (hχ : χ ≠ 1) {σ₁ M₀ M : ℝ} {m : ℂ}
    (hX : 3 < X) (εpos : 0 < ε) (ε1 : ε < 1) (hσ₁ : 1 / 2 ≤ σ₁) (hσ₁1 : σ₁ < 1)
    (hT : 1 ≤ T) (hM₀0 : 0 ≤ M₀) (hM0 : 0 ≤ M)
    (hrect : RectangleIntegral' (SmoothedChiIntegrand χ F ε X)
      ((σ₁ : ℂ) - I * T) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T) = -m)
    (hM₀ : ∀ t : ℝ, ‖deriv (LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀)
    (hleft : ∀ t : ℝ, |t| ≤ T → ‖deriv (LFunction χ) ((σ₁ : ℂ) + t * I) /
        LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M)
    (hhor : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (LFunction χ) ((σ : ℂ) + T * I) / LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (LFunction χ) ((σ : ℂ) + (-T) * I) / LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) :
    ‖(∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 F ε (n / X)) + m‖ ≤
        1800 / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
  let C : ℝ := 1800
  have Cpos : 0 < C := by norm_num [C]
  set σ₀ : ℝ := 1 + (Real.log X)⁻¹ with hσ₀
  have hX0 : 0 < X := by linarith
  have log_gt : 1 < Real.log X := logt_gt_one hX.le
  have hσ₀1 : 1 < σ₀ := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ₀2 : σ₀ ≤ 2 := by
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  have hXσ₀ : X ^ σ₀ = Real.exp 1 * X := rpow_sigma0 hX
  set f := SmoothedChiIntegrand χ F ε X with hf
  have hT0 : 0 < T := by linarith
  -- the Mellin bound in the form used below
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (Smooth1 F ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay εpos ε1 (by linarith only [h1]) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  have im_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).im = t := by intro σ t; simp
  -- pointwise bound on the line σ₀
  have hline : ∀ t : ℝ, ‖f ((σ₀ : ℂ) + t * I)‖ ≤
      M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X) := by
    intro t
    have h := integrand_norm_le χ hX0 (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith))
      (hM₀ t)
    rw [re_line, hXσ₀] at h
    calc _ ≤ _ := h
      _ = _ := by rw [mul_inv]; ring
  have hLne : ∀ t : ℝ, DirichletCharacter.LFunction χ ((σ₀ : ℂ) + t * I) ≠ 0 := fun t ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [re_line]; linarith)
  have hcont : Continuous fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    have hd := integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
      hX0 εpos ε1 (s := (σ₀ : ℂ) + t * I) (by rw [re_line]; linarith) (hLne t)
    exact ContinuousAt.comp (g := f) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) t)
  have hint : Integrable fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      (M₀ * C * ε⁻¹ * 4 * (Real.exp 1 * X))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    refine (hline t).trans ?_
    have h4 := inv_normSq_le_one_add σ₀ t (by linarith)
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
        ≤ M₀ * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * (Real.exp 1 * X) := by gcongr
      _ = _ := by ring
  have hσ₁σ₀ : σ₁ ≤ σ₀ := by linarith
  have hX1 : 1 ≤ X := by linarith
  -- the tails
  set K := M₀ * C * ε⁻¹ * (Real.exp 1 * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, 0 < t → ‖f ((σ₀ : ℂ) + t * I)‖ ≤ K * t ^ (-2 : ℝ) ∧
      ‖f ((σ₀ : ℂ) + (-t) * I)‖ ≤ K * t ^ (-2 : ℝ) := by
    intro t ht
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    constructor
    · refine (hline t).trans ?_
      have := inv_normSq_le_t σ₀ t ht.ne'
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / t ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    · have h1 := hline (-t)
      push_cast at h1
      refine h1.trans ?_
      have := inv_normSq_le_t σ₀ (-t) (by linarith)
      push_cast at this
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + -(t : ℂ) * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / (-t) ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
  have htail1 : ‖∫ t in Ici T, f (σ₀ + t * I)‖ ≤ K / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact tail_le hT0 hK0 fun t ht ↦ (hpt t (by linarith)).1
  have htail2 : ‖∫ t in Iic (-T), f (σ₀ + t * I)‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    refine tail_le hT0 hK0 fun t ht ↦ ?_
    have := (hpt t (by linarith)).2
    push_cast at this ⊢
    exact this
  -- the left edge
  set KL := M * C * ε⁻¹ * 4 * X ^ σ₁ with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hleft' : ‖VIntegral f σ₁ (-T) T‖ ≤ KL * π := by
    simp only [VIntegral, norm_smul, Complex.norm_I, one_mul]
    have hb : ∀ᵐ t, t ∈ Ioc (-T) T → ‖f ((σ₁ : ℂ) + t * I)‖ ≤ KL * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t ht ↦ ?_
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith)) (hleft t habs)
      rw [re_line] at h
      refine h.trans ?_
      have h4 := inv_normSq_le_one_add σ₁ t hσ₁
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      have hXs : 0 ≤ X ^ σ₁ := by positivity
      rw [hKL, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ σ₁
          = M * C * ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ σ₁ := by ring
        _ ≤ M * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ σ₁ := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  -- the horizontal edges
  set KH := M * C * ε⁻¹ * (T ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = T ∨ y = -T) → ‖HIntegral f σ₁ σ₀ y‖ ≤ KH * (3 / 2) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc σ₁ σ₀, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + y * I) /
          DirichletCharacter.LFunction χ ((x : ℂ) + y * I)‖ ≤ M := by
        rcases hy with rfl | rfl
        · exact (hhor x hx.1.le hx.2).1
        · have := (hhor x hx.1.le hx.2).2
          push_cast; exact this
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith [hx.1]) (by rw [re_line]; linarith [hx.2])) hM'
      rw [re_line] at h
      refine h.trans ?_
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact hT0.ne'; linarith]
      have h4 := inv_normSq_le_t x y hy0
      have hy2 : y ^ 2 = T ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [hy2] at h4
      have hXx : X ^ x ≤ Real.exp 1 * X := by
        rw [← hXσ₀]; exact Real.rpow_le_rpow_of_exponent_le hX1 hx.2
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * C * ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * C * ε⁻¹ * (1 / T ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have : |σ₀ - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_left this hKH0
  -- assembly
  have hS := smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass hX
    εpos ε1
  rw [← hS, shift hint hrect, norm_smul]
  have hnorm : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have htot : ‖I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
      HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I)‖ ≤
      K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ (hhor' T (Or.inl rfl)))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hhor' (-T) (Or.inr rfl)))
      refine (norm_add_le _ _).trans (add_le_add ?_ hleft')
      rw [norm_smul, Complex.norm_I, one_mul]; exact htail2
    · rw [norm_smul, Complex.norm_I, one_mul]; exact htail1
  have hpi : 0 < 2 * π := by positivity
  calc 1 / (2 * π) * ‖_‖ ≤ 1 / (2 * π) * (K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by
        rw [hK, hKL, hKH]
        unfold C
        field_simp
        ring

#print axioms shifted_bound

open LeanLab.PNTPort.DirichletZF
open private Article169.A81N11.log_four Article169.A81N11.save from A81N11

/-- A zero with real part greater than 1-4w and ordinate of modulus at
most T+1 must coincide with the common exceptional candidate. -/
theorem near_candidate (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    [NeZero p.1] {z : ℂ} (hz : LFunction p.2 z = 0)
    (ht : |z.im| ≤ Real.log (node N k) ^ 40 + 1)
    (hl : 1 - 4 * delta (node N k) < z.re) : Page81.Candidate N p z := by
  have h := room hn hk (abs_nonneg _) ht
  exact Region81.strip hn hp ⟨inferInstance,hz⟩ le_rfl (by linarith only [h,hl])

private lemma edge_cost {y B : ℝ} (hy : 10^38 ≤ y) (hb : 1 ≤ B)
    (hu : B ≤ 50 * Real.log y) :
    K0 * B + B / Real.log (10/9) / A81N11.width (100 * Real.log y) ≤ 2 * y := by
  have hl : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith only [hy])]
    linarith only [hy,Real.exp_one_lt_d9]
  have h109 : 1/10 ≤ Real.log (10/9) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 : K0 * B ≤ 16000 * (50 * Real.log y ^ 2) :=
    mul_le_mul A81N05.K0_le (hu.trans (by nlinarith only [hl]))
      (by linarith only [hb]) (by norm_num)
  have h2 : B / Real.log (10/9) ≤ 500 * Real.log y := by
    rw [div_le_iff₀ (by linarith only [h109])]
    linarith only [hu,mul_le_mul_of_nonneg_left h109 (zero_le_one.trans hl)]
  unfold A81N11.width
  rw [one_div,div_inv_eq_mul]
  have h3 := mul_le_mul_of_nonneg_right h2
    (by linarith only [hl] : 0 ≤ 2 * 10^7 * (100 * Real.log y))
  linarith only [h1,h3,Article169.A81N11.log_four hy,hy]

/-- Uniform bound on all three new edges. A gap is required only from
the unique real candidate, never from an unspecified complex zero. -/
theorem edge_bound (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    {σ t : ℝ} (hs : 1 - 3 * delta (node N k) ≤ σ) (hu : σ ≤ 2)
    (ht : |t| ≤ Real.log (node N k) ^ 40)
    (hgap : ∀ z : ℂ, Page81.Candidate N p z →
      delta (node N k) ≤ |σ - z.re| ∨ delta (node N k) ≤ |t|) :
    ‖deriv (LFunction p.2) ((σ:ℂ) + t*I) / LFunction p.2 ((σ:ℂ) + t*I)‖ ≤
      2 * Real.log (node N k) := by
  have hy := (Small80.at_node hn hk).2.1
  have hw := delta_bounds hy
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  let s := (σ:ℂ) + t*I
  let c := (3:ℂ)/2 + I*t
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hsc : ‖s - c‖ ≤ 2/3 := by
    have e : s-c = ((σ - 3/2:ℝ):ℂ) := by apply Complex.ext <;> simp [s,c]
    rw [e,norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hw.2,hs,hu]
  have hd : ∀ z : ℂ, LFunction p.2 z = 0 → ‖z - c‖ ≤ 3/4 →
      delta (node N k) ≤ ‖s-z‖ := by
    intro z hz hzc
    by_cases hl : 1 - 4 * delta (node N k) < z.re
    · have hv : |z.im - t| ≤ 3/4 := by
        simpa [c] using (Complex.abs_im_le_norm (z-c)).trans hzc
      have hcand := near_candidate hn hk hp hz
        (by linarith only [abs_sub_abs_le_abs_sub z.im t,hv,ht]) hl
      rcases hgap z hcand with h|h
      · apply le_trans _ (Complex.abs_re_le_norm (s-z))
        rwa [sub_re,hre]
      · apply le_trans _ (Complex.abs_im_le_norm (s-z))
        rw [sub_im,him,(A81N05.real_box hn hcand.1 hcand.2.1 hcand.2.2).1,sub_zero]
        exact h
    · apply le_trans _ (Complex.re_le_norm (s-z))
      rw [sub_re,hre]
      linarith only [hl,hs]
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hd s hz (hsc.trans (by norm_num))
    rw [sub_self,norm_zero] at h
    exact hw.1.not_ge h
  refine (logDeriv_le_of_dist hc t hsc hne hw.1 hd).trans
    (edge_cost hy (one_le_log_Bt _) ?_)
  have hq : (p.1:ℝ) ≤ cutoff N := (Finset.mem_filter.mp hp).2
  have h0 : 0 < (p.1:ℝ) := by exact_mod_cast NeZero.pos p.1
  have hQ := cutoff_ge hn
  have hlim : Real.log (Bt p.1 t) ≤ Region81.height N |t| := by
    have hh := A81N05.Z_le
    have hp0 := Z_pos
    refine le_trans (Real.log_le_log ?_ ?_) (le_max_right _ _)
    · unfold Bt; positivity
    · unfold Bt
      calc
        _ ≤ 2 * cutoff N * (|t| + 3) * 3 := by gcongr
        _ = _ := by ring
  exact hlim.trans (height_upper hn hk (abs_nonneg _) (by linarith only [ht]))

#print axioms edge_bound

private lemma cost {y v : ℝ} (hy : 10^38 ≤ y) (hx : 0 < X) (hv0 : 0 ≤ v)
    (hv : v ≤ X / (y^40)^2) :
    1800 / (2 * π * (y^16)⁻¹) *
      (2 * Real.exp 1 * (2*y) * X / y^40 + 4 * π * (2*y) * v +
        3 * Real.exp 1 * (2*y) * X / (y^40)^2) ≤ X / y^22 := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have h1 : 1 ≤ y^40 := one_le_pow₀ hy1
  have h2 : y^40 ≤ (y^40)^2 := le_self_pow₀ h1 (by decide)
  have hv' : v ≤ X / y^40 := hv.trans (div_le_div_of_nonneg_left hx.le (by positivity) h2)
  have hp : 1 ≤ π := by linarith only [Real.pi_gt_three]
  have hpi : π ≤ 4 := Real.pi_lt_four.le
  have hE : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  calc
    _ ≤ 1800 / (2 * 1 * (y^16)⁻¹) *
        (2 * 3 * (2*y) * X / y^40 + 4 * 4 * (2*y) * (X/y^40) +
          3 * 3 * (2*y) * X / y^40) := by gcongr
    _ = 55800 * X / y^23 := by field_simp; ring
    _ ≤ y * X / y^23 := by gcongr; linarith only [hy]
    _ = _ := by field_simp

def smooth (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 F ((Real.log X ^ 16)⁻¹) (n / X)

/-- All numerical estimates for either placement of the left edge. -/
theorem node_bound (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    {m : ℂ} (ha : 1 - 3 * delta (node N k) ≤ a) (ha' : a ≤ 1 - delta (node N k))
    (hgap : ∀ z : ℂ, Page81.Candidate N p z → delta (node N k) ≤ |a-z.re|)
    (hres : let X : ℝ := node N k
            let y := Real.log X
            RectangleIntegral' (SmoothedChiIntegrand p.2 F ((y^16)⁻¹) X)
              ((a:ℂ) - I*(y^40:ℝ)) (((1 + y⁻¹:ℝ):ℂ) + I*(y^40:ℝ)) = -m) :
    ‖smooth p.2 (node N k) + m‖ ≤ (node N k:ℝ) / Real.log (node N k)^22 := by
  let X : ℝ := node N k
  let y := Real.log X
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hx0 : 0 < X := by have h : 2 ≤ X := (Small80.at_node hn hk).1; linarith only [h]
  have hx : 3 < X := by
    have h : y ≤ X - 1 := Real.log_le_sub_one_of_pos hx0
    linarith only [h,hy]
  have hy1 : 1 < y := by linarith only [hy]
  have hy0 : 0 < y := by linarith only [hy1]
  have hw : 0 < delta X ∧ delta X ≤ 1/18 := delta_bounds hy
  change 1 - 3 * delta X ≤ a at ha
  change a ≤ 1 - delta X at ha'
  have ht : 1 ≤ y^40 := one_le_pow₀ hy1.le
  have htop : 1 + y⁻¹ ≤ 2 := by linarith only [inv_le_one_of_one_le₀ hy1.le]
  have hxa := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : 1 ≤ X) ha').trans
    (Article169.A81N11.save hx hy)
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  refine (shifted_bound hc hx (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hy1 (by decide : 16 ≠ 0)))
    (by linarith only [ha,hw.2]) (by linarith only [ha',hw.1]) ht
    (M₀:=2*y) (M:=2*y) (by positivity) (by positivity) hres ?_ ?_ ?_).trans
      (cost hy hx0 (by positivity) hxa)
  · intro t
    refine (right_bound p.2 (d:=y⁻¹) (by positivity) t).trans ?_
    rw [one_div,inv_inv]
    linarith only [hy]
  · intro t h
    exact edge_bound hn hk hp ha (by linarith only [ha',hw.1]) h
      (fun z hz => Or.inl (hgap z hz))
  · intro σ h1 h2
    have h3 := ha.trans h1
    have h4 := h2.trans htop
    have h5 : delta X ≤ y^40 := by linarith only [hw.2,ht]
    constructor
    · exact edge_bound hn hk hp h3 h4 (by rw [abs_of_pos (by positivity : 0 < y ^ 40)])
        (fun _ _ => Or.inr (h5.trans (le_abs_self _)))
    · exact edge_bound hn hk hp h3 h4 (t:=-(y^40)) (by rw [abs_neg,abs_of_pos (by positivity)])
        (fun _ _ => Or.inr (by rw [abs_neg]; exact h5.trans (le_abs_self _)))

#print axioms node_bound

/-- The pole is integrated at distance at least w from the left edge.
This includes the case β = 1-w, where the nominal rectangle is invalid. -/
theorem smooth_pole (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (hl : 1 - 2 * delta (node N k) < β) (hz : LFunction p.2 β = 0) :
    let X : ℝ := node N k
    let y := Real.log X
    ‖smooth p.2 X + main X ((y^16)⁻¹) β‖ ≤ X / y^22 := by
  have hw := (delta_bounds (Small80.at_node hn hk).2.1).1
  have hc := near_candidate hn hk hp (z:=(β:ℂ)) hz
    (by rw [ofReal_im,abs_zero]; positivity) (by rw [ofReal_re]; linarith only [hl,hw])
  have hb : 1 - 3 * delta (node N k) < β := by linarith only [hl,hw]
  refine node_bound hn hk hp le_rfl (by linarith only [hw] :
    1 - 3 * delta (node N k) ≤ 1 - delta (node N k)) ?_
    (node_residue hn hk hp le_rfl hb hz)
  intro z h
  rw [(Page81.unique hn h hc).2,ofReal_re]
  exact le_trans (by linarith only [hl]) (neg_le_abs _)

/-- Complementary branch, including a candidate too far left to be crossed. -/
theorem smooth_free (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (hf : ∀ z : ℂ, Page81.Candidate N p z → z.re ≤ 1 - 2 * delta (node N k)) :
    ‖smooth p.2 (node N k)‖ ≤ (node N k:ℝ) / Real.log (node N k)^22 := by
  let X : ℝ := node N k
  let y := Real.log X
  let a := 1 - delta X
  let b := 1 + y⁻¹
  let T := y^40
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hw := delta_bounds hy
  have hy1 : 1 < y := by change 10^38 ≤ y at hy; linarith only [hy]
  have ht : 0 < T := by unfold T; positivity
  have ha : 0 < a := by unfold a X; linarith only [hw.2]
  have hab : a ≤ b := by
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ y⁻¹))
    exact sub_le_self _ hw.1.le
  rw [← add_zero (smooth _ _)]
  refine node_bound hn hk hp (a:=a) (by unfold a X; linarith only [hw.1]) le_rfl ?_ ?_
  · intro z h
    apply le_trans _ (le_abs_self _)
    unfold a X
    linarith only [hf z h]
  · have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
    have hh : HolomorphicOn (SmoothedChiIntegrand p.2 F ((y^16)⁻¹) X)
        (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T)) := by
      intro s hs
      have h := Complex.mem_reProdIm.mp hs
      simp only [sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,mul_zero,
        sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
        zero_sub,uIcc_of_le hab,uIcc_of_le (neg_le_self ht.le)] at h
      have h1 := h.1.1
      have h2 := abs_le.mpr h.2
      refine (integrand_differentiableAt hc Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
        Article169.A81N11.supp Article169.A81N11.bump_mass (by linarith only [hx] : 0 < (node N k:ℝ))
        (by positivity : 0 < (y^16)⁻¹) (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hy1 (by decide)))
        (ha.trans_le h1) ?_).differentiableWithinAt
      intro hz
      change 1 - delta (node N k) ≤ s.re at h1
      have hcand := near_candidate hn hk hp hz (h2.trans (le_add_of_nonneg_right zero_le_one))
        (by linarith only [h1,hw.1])
      linarith only [h1,hf s hcand,hw.1]
    have hh' := HolomorphicOn.vanishesOnRectangle hh subset_rfl
    change RectangleIntegral' _ ((a:ℂ) - I*T) ((b:ℂ) + I*T) = -(0:ℂ)
    rw [RectangleIntegral',hh',smul_zero,neg_zero]

#print axioms smooth_pole
#print axioms smooth_free

open private Article169.A81N11.rho_err Article169.A81N11.smooth_size from A81N11

/-- No integration estimates are lost in replacing the pole by X^β / β.
Apply the original mass estimate with smoothing width εβ. -/
theorem main_error (hx : 1 ≤ X) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hb : 0 < β) (hb' : β ≤ 1) :
    ‖main X ε β - ((X ^ β / β : ℝ):ℂ)‖ ≤ 2 * ε * X := by
  have ht := mul_pos he hb
  have hm := Article169.A81N11.rho_err ht
    ((mul_le_of_le_one_right he.le hb').trans hu)
  rw [MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp ht
    (by simp),inv_one,one_mul,mul_one,ofReal_mul] at hm
  rw [main,MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp he
    (by simpa using hb),← ofReal_cpow (zero_le_one.trans hx)]
  have heq (m : ℂ) : ((X ^ β:ℝ):ℂ) * ((β:ℂ)⁻¹ * m) - ((X ^ β / β:ℝ):ℂ) =
      ((X ^ β / β:ℝ):ℂ) * (m - 1) := by rw [ofReal_div]; ring
  rw [heq,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [show X ^ β / β * (2 * (ε * β)) = 2 * ε * X^β by field_simp]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hx hb').trans_eq (Real.rpow_one _)) (by positivity)

#print axioms main_error

private lemma epsilon_small {y : ℝ} (hy : 10^38 ≤ y) : (y^16)⁻¹ ≤ 1/2 := by
  have h : 1 ≤ y := by linarith only [hy]
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ y by linarith only [hy]).trans (le_self_pow₀ h (by decide)))

/-- Direct short-window estimate, including the endpoint from the floors. -/
theorem remove_smoothing (χ : DirichletCharacter ℂ q) (hx : 3 < X)
    (hy : 10^38 ≤ Real.log X) :
    ‖BV.psiChi X χ - smooth χ X‖ ≤ (77/20) * X / Real.log X ^ 15 := by
  let ε := (Real.log X ^ 16)⁻¹
  have hx0 : 0 < X := by linarith only [hx]
  have hy0 : 0 < Real.log X := by linarith only [hy]
  have he : 0 < ε := by unfold ε; positivity
  have hu : ε ≤ 1/2 := epsilon_small hy
  have hX : 2 ≤ X * ε := Article169.A81N11.smooth_size hx hy
  let A := X * (1-ε)
  let B := X * (1+2*ε)
  have ha : 0 ≤ A := mul_nonneg hx0.le (by linarith only [hu])
  have hab : A ≤ B := mul_le_mul_of_nonneg_left (by linarith only [he]) hx0.le
  have hb : B ≤ X * 2 := mul_le_mul_of_nonneg_left (by linarith only [hu]) hx0.le
  have hc : ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).card:ℝ) ≤ (7/2) * X * ε := by
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_le_floor hab)]
    have h1 := Nat.lt_floor_add_one A
    have h2 := Nat.floor_le (ha.trans hab)
    unfold A at h1
    unfold B at h2
    linarith only [h1,h2,hX]
  have ht : ∀ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, Λ n ≤ (11/10) * Real.log X := by
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hn
    have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt h1)
    have hn' := ((Nat.le_floor_iff (ha.trans hab)).mp h2).trans hb
    refine ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn0 hn').trans ?_)
    rw [Real.log_mul hx0.ne' (by norm_num)]
    linarith only [hy,Real.log_two_lt_d9]
  refine (unsmooth_le Article169.A81N11.bump_nn Article169.A81N11.supp
    Article169.A81N11.bump_mass χ hx0 he (by linarith only [hu])).trans ?_
  rw [psi_sub_eq hab]
  refine (Finset.sum_le_sum ht).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (11/10) * Real.log X)).trans_eq ?_
  unfold ε
  field_simp
  ring

private lemma total {y : ℝ} (hy : 10^38 ≤ y) (hx : 0 < X)
    {u v m z : ℂ} (h1 : ‖u - v‖ ≤ 77/20 * X / y^15) (h2 : ‖v + m‖ ≤ X / y^22)
    (h3 : ‖m - z‖ ≤ 2 * (y^16)⁻¹ * X) : ‖u + z‖ ≤ 4 * X / y^15 := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have h4 : X / y^22 ≤ X / y^16 :=
    div_le_div_of_nonneg_left hx.le (by positivity)
      (pow_le_pow_right₀ hy1 (by decide))
  rw [show u + z = (u-v)+(v+m)-(m-z) by ring]
  refine (norm_sub_le_of_le (norm_add_le_of_le h1 (h2.trans h4)) h3).trans ?_
  field_simp
  linarith only [hy]

private lemma xlarge (hn : threshold ≤ N) (hk : k ≠ 0) : 3 < (node N k:ℝ) := by
  obtain ⟨h,hy,_⟩ := Small80.at_node hn hk
  linarith only [hy,Real.log_le_sub_one_of_pos (zero_lt_two.trans_le h)]

/-- A candidate which is outside the nominal contour is harmless. -/
private lemma far {y : ℝ} (hy : 10^38 ≤ y) (hx : 0 < X) (hb : 1/2 ≤ β)
    (hs : X^β ≤ X/(y^40)^2) :
    ‖(0:ℂ) - ((X ^ β / β : ℝ):ℂ)‖ ≤ 2 * (y^16)⁻¹ * X := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have hb0 : 0 < β := by linarith only [hb]
  rw [zero_sub,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h : y^16 ≤ (y^40)^2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hy1 (by decide)
  calc
    _ ≤ (X / y^16) / (1/2) := by
      apply div_le_div₀ (by positivity) _ (by norm_num) hb
      exact hs.trans (div_le_div_of_nonneg_left hx.le (by positivity) h)
    _ = _ := by ring

#print axioms remove_smoothing

/-- Complete twist bound, with the *same* candidate at every node.
It is valid on both sides of the contour crossing. -/
theorem psi_candidate (hn : threshold ≤ N) (hk : k ≠ 0) [NeZero p.1]
    {z : ℂ} (hc : Page81.Candidate N p z) :
    let X : ℝ := node N k
    ‖BV.psiChi X p.2 + ((X ^ z.re / z.re : ℝ):ℂ)‖ ≤ 4 * X / Real.log X ^ 15 := by
  let X : ℝ := node N k
  let y := Real.log X
  have hx : 3 < X := xlarge hn hk
  have hx1 : 1 ≤ X := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hx1
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hp := (Finset.mem_filter.mp hc.1).1
  obtain ⟨hi,hb,hb'⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hu := remove_smoothing p.2 hx hy
  by_cases hl : 1 - 2 * delta (node N k) < z.re
  · have hz : LFunction p.2 (z.re:ℂ) = 0 := by
      rw [show (z.re:ℂ) = z by apply Complex.ext <;> simp [hi]]
      exact hc.2.1.choose_spec
    exact total hy hx0 hu (smooth_pole hn hk hp hl hz)
      (main_error hx1 (by positivity) (epsilon_small hy) (by linarith only [hb]) hb'.le)
  · have hf := smooth_free hn hk hp (fun w h => by
      rw [(Page81.unique hn h hc).2]; exact le_of_not_gt hl)
    have hle : z.re ≤ 1 - delta X := by
      change ¬ 1 - 2 * delta X < z.re at hl
      have hw : 0 < delta X := (delta_bounds hy).1
      linarith only [hl,hw]
    have hs := (Real.rpow_le_rpow_of_exponent_le hx1 hle).trans (Article169.A81N11.save hx hy)
    rw [← add_zero (smooth _ _)] at hf
    exact total hy hx0 hu hf (far hy hx0 hb.le hs)

/-- No real candidate for this character. -/
theorem psi_free (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (hf : ∀ z : ℂ, ¬ Page81.Candidate N p z) :
    ‖BV.psiChi (node N k) p.2‖ ≤ 4 * (node N k:ℝ) / Real.log (node N k)^15 := by
  have hx := xlarge hn hk
  have hx0 : 0 < (node N k:ℝ) := by linarith only [hx]
  have hy := (Small80.at_node hn hk).2.1
  have hb := smooth_free hn hk hp (fun z h => (hf z h).elim)
  rw [← add_zero (smooth _ _)] at hb
  rw [← add_zero (BV.psiChi _ _)]
  exact total hy hx0 (remove_smoothing p.2 hx hy) hb
    (by rw [sub_zero,norm_zero]; positivity)

#print axioms psi_candidate
#print axioms psi_free

open A80N05 (proj small spike active)
open private Article169.A81N11.relax from A81N11
open private Article169.A81N12.phi_sq from A81N12

theorem low_at_node (hn : threshold ≤ N) (hk : k ≠ 0) :
    low N (node N k) ⊆ low N N := by
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hx := xlarge hn hk
  have h : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hlog := Real.log_le_log (by linarith only [hx] : 0 < (node N k:ℝ)) (Nat.cast_le.mpr h)
  exact Finset.mem_filter.mpr ⟨ha,hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 7) (by positivity))⟩

private lemma node_bill (hn : threshold ≤ N) (hk : k ≠ 0) {f : Pair → ℝ}
    (h : ∀ p ∈ low N (node N k), |proj (node N k) N p - f p| ≤
        4 * (node N k:ℝ) / Real.log (node N k)^15) :
    Small80.bill N (node N k) f ≤
      0.08000001 * node N k / Real.log (node N k)^2 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hx0 := zero_lt_two.trans_le hx
  have hy1 : 1 ≤ Real.log (node N k) := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  refine Small80.uniform hx0 hy ?_ ?_
  · refine ((A81N11.psi_node hn hk).trans (Article169.A81N11.relax hx hy)).trans ?_
    gcongr; norm_num
  intro p hp
  refine (h p hp).trans ?_
  field_simp
  linarith only [hy,le_self_pow₀ hy1 (by decide : 5 ≠ 0)]

private lemma free_proj (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N (node N k))
    (hf : ∀ z : ℂ, ¬ Page81.Candidate N p z) :
    |proj (node N k) N p| ≤ 4 * (node N k:ℝ) / Real.log (node N k)^15 := by
  have ht := (A80N05.in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  exact (A80N05.abs_proj _ _ _).trans (psi_free hn hk (low_at_node hn hk hp) hf)

/-- Signed low-conductor estimate with one exceptional primitive twist.
The spike need not lie in the cutoff at every node. -/
theorem bill_candidate (hn : threshold ≤ N) (hk : k ≠ 0) {r : Pair} {z : ℂ}
    (hc : Page81.Candidate N r z) :
    Small80.bill N (node N k) (spike r (Power79.value z.re (-(r.2 N).re) (node N k))) ≤
      0.08000001 * node N k / Real.log (node N k)^2 := by
  apply node_bill hn hk
  intro p hp
  by_cases heq : p = r
  · subst p
    have ht := Page81.large hn hc
    have : NeZero r.1 := ⟨by omega⟩
    let X : ℝ := node N k
    let t := X ^ z.re / z.re
    have hid : proj X N r - -(r.2 N).re * t =
        ((starRingEnd ℂ) (r.2 N) * (BV.psiChi X r.2 + (t:ℂ))).re := by
      rw [mul_add,Complex.add_re,Complex.mul_re _ (t:ℂ),Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,Complex.conj_re,neg_mul,sub_neg_eq_add]
      rfl
    rw [spike,ite_eq_left rfl,Power79.value,hid]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r.2.norm_le_one _)).trans
      (psi_candidate hn hk hc)
  · rw [spike,ite_eq_right heq,sub_zero]
    exact free_proj hn hk hp (fun _ h => heq (Page81.unique hn h hc).1)

theorem bill_free (hn : threshold ≤ N) (hk : k ≠ 0)
    (hf : ¬ ∃ r z, Page81.Candidate N r z) :
    Small80.bill N (node N k) (fun _ => 0) ≤
      0.08000001 * node N k / Real.log (node N k)^2 := by
  apply node_bill hn hk
  intro p hp
  rw [sub_zero]
  exact free_proj hn hk hp (fun z h => hf ⟨p,z,h⟩)

private lemma erase_spike (N : ℕ) (x : ℝ) (r : Pair) (v : ℝ) :
    Small80.bill N x (fun _ => 0) ≤ Small80.bill N x (spike r v) + |v| / r.1.totient := by
  have hs : (fun _ : Pair => (0:ℝ)) = spike r 0 := by ext p; simp [spike]
  unfold Small80.bill
  rw [add_assoc]
  apply add_le_add le_rfl
  by_cases hr : r ∈ low N x
  · rw [hs,A80N05.small_spike hr,A80N05.small_spike hr,sub_zero,add_right_comm,← add_div]
    exact add_le_add (div_le_div_of_nonneg_right
      (by simpa using abs_sub_le (proj x N r) v 0) (Nat.cast_nonneg _)) le_rfl
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
  unfold small
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [spike,ite_eq_right (show p ≠ r from fun e => hr (e ▸ hp))]

#print axioms bill_candidate
#print axioms bill_free

/-- A conductor not guaranteed to be present at all nodes can be paid
without a correction, even at nodes where it does occur. -/
theorem outer_charge (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    {r : Pair} {z : ℂ} (hc : Page81.Candidate N r z)
    (hout : 10^30 * (0.99999 * Real.log N)^7 < (r.1:ℝ)) :
    |Power79.value z.re (-(r.2 N).re) (node N k)| / r.1.totient ≤
      0.000001 * node N k / Real.log (node N k)^2 := by
  obtain ⟨hr,hr2⟩ := Finset.mem_filter.mp hc.1
  have ha := (Finset.mem_filter.mp hr).1
  have hφ := Article169.A81N12.phi_sq he (A80N05.active_real he ha hr2).1
    (Finset.mem_filter.mp ha).2
  have hn1 : 1 ≤ Real.log N := by linarith only [Grid80.tall hn]
  have hx := xlarge hn hk
  have hx0 : 0 < (node N k:ℝ) := by linarith only [hx]
  have hy0 := Real.log_pos (by linarith only [hx] : 1 < (node N k:ℝ))
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hy := Real.log_le_log hx0 (Nat.cast_le.mpr hm)
  have ht : 10^6 * Real.log (node N k)^2 ≤ (r.1.totient:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine le_trans ?_ (hout.le.trans hφ)
    calc
      _ ≤ (10^6 * Real.log N^2)^2 := by gcongr
      _ = 10^12 * Real.log N^4 := by ring
      _ ≤ (10^30 * 0.99999^7) * Real.log N^7 := by
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hn1 (by decide))
          (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hs : |-(r.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
  have hv : |Power79.value z.re (-(r.2 N).re) (node N k)| ≤ (node N k:ℝ) := by
    rw [Power79.value,← Power79.uncut hl.le hu.le (Power79.node_large hn hk)]
    exact (Power79.profile hl.le hu.le hs N).1 _ (min_le_left _ _)
  refine (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_left hx0.le (by positivity) ht).trans_eq ?_
  ring

/-- Unconditional low-conductor alternative across the full grid. -/
theorem pooled (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  by_cases h : ∃ r z, Page81.Candidate N r z
  · obtain ⟨r,z,hc⟩ := h
    by_cases hcut : (r.1:ℝ) ≤ 10^30 * (0.99999 * Real.log N)^7
    · obtain ⟨hr,hr2⟩ := Finset.mem_filter.mp hc.1
      have ha := (Finset.mem_filter.mp hr).1
      have hs : |-(r.2 N).re| ≤ 1 := by
        rw [abs_neg]
        exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
      obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
      have hlarge : 10^20 ≤ r.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
      refine Small80.exceptional hn he (Finset.mem_filter.mp ha).1 hl.le hu.le hs
        (Or.inl ⟨(A80N05.active_real he ha hr2).1,hlarge⟩) hcut ?_
      intro k _ hk
      refine (bill_candidate hn hk hc).trans ?_
      gcongr; norm_num
    · apply Small80.pooled hn he
      intro k _ hk
      refine (erase_spike N (node N k) r _).trans
        ((add_le_add (bill_candidate hn hk hc) (outer_charge hn he hk hc (lt_of_not_ge hcut))).trans ?_)
      rw [← add_div,← add_mul]
      gcongr; norm_num
  apply Small80.pooled hn he
  intro k _ hk
  refine (bill_free hn hk h).trans ?_
  gcongr; norm_num

#print axioms outer_charge
#print axioms pooled
end Article169.B81N07
