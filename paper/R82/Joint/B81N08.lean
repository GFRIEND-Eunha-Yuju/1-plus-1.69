import A81N05
import A81N11
import Region81

/-! Analytic removal of a simple L-zero. The same divided difference
regularizes the logarithmic derivative on every zero-free part of a contour.
The Mellin integrand in PsiChi has the negative logarithmic derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
open scoped Classical Topology
namespace Article169.B81N08
open Complex Filter Set MeasureTheory LeanLab.PNTPort.PsiChi
open DirichletCharacter (LFunction)
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.supp Article169.A81N11.bump_nn Article169.A81N11.bump_mass from A81N11
local notation "ν" => Article169.A81N11.bump
variable {q N k : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable {β s : ℂ} {X ε : ℝ}

theorem deriv_ne_of_simple {f : ℂ → ℂ} (ha : AnalyticAt ℂ f β)
    (ho : analyticOrderNatAt f β = 1) : deriv f β ≠ 0 := by
  have ht : analyticOrderAt f β ≠ ⊤ := by
    intro h
    simp [analyticOrderNatAt,h] at ho
  obtain ⟨u,hu,hu0,he⟩ := (ha.analyticOrderNatAt_eq_iff ht).mp ho
  have e : f =ᶠ[𝓝 β] ((fun z : ℂ ↦ z - β) * u) := by
    filter_upwards [he] with z h
    simpa only [pow_one, smul_eq_mul, Pi.mul_apply] using h
  rw [e.deriv_eq, (((hasDerivAt_id' β).sub_const β).mul hu.differentiableAt.hasDerivAt).deriv]
  simpa using hu0

/-- Removing the linear factor globally makes the regular part explicit. -/
def regular (χ : DirichletCharacter ℂ q) (β : ℂ) : ℂ → ℂ :=
  logDeriv (dslope (LFunction χ) β)

private theorem factor (hz : LFunction χ β = 0) :
    LFunction χ = (fun z ↦ z - β) * dslope (LFunction χ) β := by
  ext1 z
  simpa only [Pi.mul_apply,smul_eq_mul,hz,sub_zero] using
    (sub_smul_dslope (LFunction χ) β z).symm

private theorem unit_at (hχ : χ ≠ 1) (ho : analyticOrderNatAt (LFunction χ) β = 1) :
    dslope (LFunction χ) β β ≠ 0 := by
  rw [dslope_same]
  exact deriv_ne_of_simple ((DirichletCharacter.differentiable_LFunction hχ).analyticAt β) ho

private theorem unit_away (hz : LFunction χ β = 0) (hs : s ≠ β) (hne : LFunction χ s ≠ 0) :
    dslope (LFunction χ) β s ≠ 0 := by
  rw [dslope_of_ne _ hs, slope_def_field, hz, sub_zero]
  exact div_ne_zero hne (sub_ne_zero.mpr hs)

theorem regular_analytic (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hn : s ≠ β → LFunction χ s ≠ 0) : AnalyticAt ℂ (regular χ β) s := by
  have ha := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).dslope β
  refine ha.deriv.div ha ?_
  by_cases hs : s = β
  · subst s
    exact unit_at hχ ho
  exact unit_away hz hs (hn hs)

theorem regular_eq (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (hs : s ≠ β) (hne : LFunction χ s ≠ 0) :
    regular χ β s = deriv (LFunction χ) s / LFunction χ s - 1 / (s - β) := by
  have hu := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).dslope β
  have hd := (hasDerivAt_id' s).sub_const β
  have h := logDeriv_mul (f := fun z ↦ z - β) s (sub_ne_zero.mpr hs)
    (unit_away hz hs hne) hd.differentiableAt hu.differentiableAt
  rw [← factor hz, logDeriv_apply (LFunction χ), logDeriv_apply (fun z ↦ z - β), hd.deriv] at h
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm))

theorem punctured_nonzero (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) :
    ∀ᶠ s in 𝓝[≠] β, LFunction χ s ≠ 0 := by
  have hu := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt β).dslope β
  have h := hu.continuousAt.eventually_ne (unit_at hχ ho)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hu' hs
  rw [factor hz, Pi.mul_apply]
  exact mul_ne_zero (sub_ne_zero.mpr hs) hu'

theorem removable (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧
      ∀ᶠ s in 𝓝[≠] β, g s = deriv (LFunction χ) s / LFunction χ s - 1 / (s - β) := by
  refine ⟨regular χ β, regular_analytic hχ hz ho (fun h ↦ (h rfl).elim), ?_⟩
  filter_upwards [punctured_nonzero hχ hz ho, self_mem_nhdsWithin] with s hn hs
  exact regular_eq hχ hz hs hn

/-- This is the weight in the article convention, with an argument of type ℂ. -/
def weight (X ε : ℝ) (s : ℂ) :=
  (X:ℂ) ^ s * mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s

theorem weight_analytic (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hs : 0 < s.re) :
    AnalyticAt ℂ (weight X ε) s := by
  have hd : DifferentiableOn ℂ (weight X ε) {z : ℂ | 0 < z.re} := by
    intro z hz
    have hM := Smooth1MellinDifferentiable Article169.A81N11.bump_smooth
      Article169.A81N11.supp he Article169.A81N11.bump_nn Article169.A81N11.bump_mass
      (show 0 < z.re from hz)
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ (X:ℂ) ^ w) z :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hX.ne'))
    exact (hc.mul hM).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

#print axioms removable
#print axioms weight_analytic

/-- The regular part of the positive logarithmic derivative times a weight. -/
def weightedPart (χ : DirichletCharacter ℂ q) (β : ℂ) (W : ℂ → ℂ) (s : ℂ) :=
  W s * regular χ β s + dslope W β s

theorem weightedPart_analytic (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) {W : ℂ → ℂ}
    (ha : AnalyticAt ℂ W s) (hn : s ≠ β → LFunction χ s ≠ 0) :
    AnalyticAt ℂ (weightedPart χ β W) s :=
  (ha.mul (regular_analytic hχ hz ho hn)).add (ha.dslope β)

theorem weightedPart_eq (hχ : χ ≠ 1) (hz : LFunction χ β = 0) (W : ℂ → ℂ)
    (hs : s ≠ β) (hn : LFunction χ s ≠ 0) :
    weightedPart χ β W s =
      W s * (deriv (LFunction χ) s / LFunction χ s) - W β / (s - β) := by
  rw [weightedPart,regular_eq hχ hz hs hn,dslope_of_ne _ hs,slope_def_field]
  ring

theorem weighted_removable (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hb : 0 < β.re) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧ ∀ᶠ s in 𝓝[≠] β,
      g s = weight X ε s * (deriv (LFunction χ) s / LFunction χ s) -
        weight X ε β / (s - β) := by
  refine ⟨weightedPart χ β (weight X ε),
    weightedPart_analytic hχ hz ho (weight_analytic hX he hb) (fun h ↦ (h rfl).elim), ?_⟩
  filter_upwards [punctured_nonzero hχ hz ho, self_mem_nhdsWithin] with s hn hs
  exact weightedPart_eq hχ hz _ hs hn

/-- The regular term for the negative sign used in the contour integral. -/
def remainder (χ : DirichletCharacter ℂ q) (β : ℂ) (X ε : ℝ) : ℂ → ℂ :=
  -weightedPart χ β (weight X ε)

theorem remainder_analytic (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hs : 0 < s.re)
    (hn : s ≠ β → LFunction χ s ≠ 0) : AnalyticAt ℂ (remainder χ β X ε) s :=
  (weightedPart_analytic hχ hz ho (weight_analytic hX he hs) hn).neg

theorem remainder_eq (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (hs : s ≠ β) (hn : LFunction χ s ≠ 0) (X ε : ℝ) :
    remainder χ β X ε s =
      SmoothedChiIntegrand χ ν ε X s - (-weight X ε β) / (s - β) := by
  rw [remainder, Pi.neg_apply, weightedPart_eq hχ hz _ hs hn]
  unfold SmoothedChiIntegrand weight
  ring

theorem smoothed_removable (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hb : 0 < β.re) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧ ∀ᶠ s in 𝓝[≠] β,
      g s = SmoothedChiIntegrand χ ν ε X s - (-weight X ε β) / (s - β) := by
  refine ⟨remainder χ β X ε, remainder_analytic hχ hz ho hX he hb (fun h ↦ (h rfl).elim), ?_⟩
  filter_upwards [punctured_nonzero hχ hz ho, self_mem_nhdsWithin] with s hn hs
  exact remainder_eq hχ hz hs hn X ε

theorem residue_of_regular {F : ℂ → ℂ} {a : ℂ}
    (h : ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧
      ∀ᶠ s in 𝓝[≠] β, g s = F s - a / (s - β)) : residue F β = a := by
  obtain ⟨g,hg,he⟩ := h
  have hc : ContinuousAt (fun s ↦ (s - β) * g s + a) β :=
    ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt).add continuousAt_const
  have ht : Tendsto (fun s ↦ (s - β) * g s + a) (𝓝[≠] β) (𝓝 a) := by
    simpa only [sub_self,zero_mul,zero_add] using hc.continuousWithinAt (s := {β}ᶜ) |>.tendsto
  apply residue_eq_of_tendsto
  refine ht.congr' ?_
  filter_upwards [he,self_mem_nhdsWithin] with s e hs
  have hn : s - β ≠ 0 := sub_ne_zero.mpr hs
  rw [e,mul_sub,mul_div_cancel₀ _ hn,sub_add_cancel]

theorem log_residue (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) :
    residue (fun s ↦ deriv (LFunction χ) s / LFunction χ s) β = 1 :=
  residue_of_regular (removable hχ hz ho)

theorem weighted_residue (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hb : 0 < β.re) :
    residue (fun s ↦ weight X ε s * (deriv (LFunction χ) s / LFunction χ s)) β = weight X ε β :=
  residue_of_regular (weighted_removable hχ hz ho hX he hb)

theorem smoothed_residue (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) (hb : 0 < β.re) :
    residue (SmoothedChiIntegrand χ ν ε X) β = -weight X ε β :=
  residue_of_regular (smoothed_removable hχ hz ho hX he hb)

#print axioms weighted_removable
#print axioms smoothed_removable
#print axioms log_residue
#print axioms weighted_residue
#print axioms smoothed_residue

/-- A single function is analytic on the entire rectangle. This avoids
any unspecified choice of a local extension when shifting contours. -/
theorem rectangle_residue (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1)
    {z w : ℂ} (hr : z.re ≤ w.re) (hi : z.im ≤ w.im) (hb : Rectangle z w ∈ 𝓝 β)
    (hl : 0 < z.re) (hn : ∀ s ∈ Rectangle z w, s ≠ β → LFunction χ s ≠ 0) :
    RectangleIntegral' (SmoothedChiIntegrand χ ν ε X) z w = -weight X ε β := by
  refine ResidueTheoremOnRectangleWithSimplePole (g := remainder χ β X ε) hr hi hb ?_ ?_
  · intro s hs
    have hs' := hl.trans_le ((mem_Rect hr hi s).mp hs).1
    exact (remainder_analytic hχ hz ho hX he hs' (hn s hs)).differentiableWithinAt
  · intro s hs
    exact (remainder_eq hχ hz hs.2 (hn s hs.1 hs.2) X ε).symm

open A80N05 (Pair lowReal low)
open A81N05 (Box radius cutoff)
open Page81 (Candidate)
open A78N12 (node)
variable {p : Pair} [NeZero p.1]

theorem from_box (hn : threshold ≤ N) (hp : p ∈ lowReal N N)
    (hz : LFunction p.2 β = 0) (hb : Box (radius (cutoff N)) β) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧
      ∀ᶠ s in 𝓝[≠] β, g s = deriv (LFunction p.2) s / LFunction p.2 s - 1 / (s - β) :=
  removable (Page81.principal_excluded (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    hz (A81N05.simple_box hn hp hz hb)

theorem candidate_data (hn : threshold ≤ N) (h : Candidate N p β) :
    p.2 ≠ 1 ∧ LFunction p.2 β = 0 ∧ analyticOrderNatAt (LFunction p.2) β = 1 ∧
      β.im = 0 ∧ 1/2 < β.re ∧ β.re < 1 := by
  obtain ⟨_,hz⟩ := h.2.1
  exact ⟨Page81.principal_excluded (Finset.mem_filter.mp (Finset.mem_filter.mp h.1).1).1,
    hz, A81N05.simple_box hn h.1 hz h.2.2, A81N05.real_box hn h.1 h.2.1 h.2.2⟩

theorem eps_mem {y : ℝ} (hy : 10^38 ≤ y) : (y^16)⁻¹ ∈ Ioo (0:ℝ) 1 := by
  have h : 1 < y := by linarith
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (one_lt_pow₀ h (by decide))⟩

/-- The residue used by the node calculation, with the sign and the
argument order of PsiChi.SmoothedChiIntegrand. -/
theorem smoothed_node (hn : threshold ≤ N) (hk : k ≠ 0) (h : Candidate N p β) :
    let X := (node N k : ℝ)
    let ε := (Real.log X ^ 16)⁻¹
    residue (SmoothedChiIntegrand p.2 ν ε X) β =
      -((X:ℂ) ^ β * mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) β) := by
  obtain ⟨hc,hz,ho,_,hl,_⟩ := candidate_data hn h
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  exact smoothed_residue hc hz ho (by linarith : 0 < (node N k:ℝ))
    (eps_mem hy) (by linarith)

theorem smoothed_box (hn : threshold ≤ N) (hp : p ∈ lowReal N N)
    (hz : LFunction p.2 β = 0) (hb : Box (radius (cutoff N)) β)
    (hX : 0 < X) (hy : 10^38 ≤ Real.log X) :
    let ε := (Real.log X ^ 16)⁻¹
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g β ∧ ∀ᶠ s in 𝓝[≠] β,
      g s = SmoothedChiIntegrand p.2 ν ε X s + weight X ε β / (s - β) := by
  have h : Candidate N p β := ⟨hp,⟨inferInstance,hz⟩,hb⟩
  obtain ⟨hc,_,ho,_,hl,_⟩ := candidate_data hn h
  simpa only [neg_div,sub_neg_eq_add] using
    smoothed_removable hc hz ho hX (eps_mem hy) (show 0 < β.re by linarith)

/-- The Page uniqueness theorem excludes any other zero in the strip. -/
theorem nonzero_off (hn : threshold ≤ N) (h : Candidate N p β) {T : ℝ}
    (ht : |s.im| ≤ T) (hl : 1 - Region81.width N T < s.re) (hne : s ≠ β) :
    LFunction p.2 s ≠ 0 := by
  intro hz
  have hh := Region81.strip hn (Finset.mem_filter.mp h.1).1
    (show A81N05.Root p s from ⟨inferInstance,hz⟩) ht hl
  exact hne (Page81.unique hn hh h).2

theorem candidate_rectangle (hn : threshold ≤ N) (h : Candidate N p β)
    (hX : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) {a b T : ℝ}
    (ha : 0 < a) (hl : 1 - Region81.width N T < a) (haβ : a < β.re)
    (hb : 1 ≤ b) (ht : 0 < T) :
    RectangleIntegral' (SmoothedChiIntegrand p.2 ν ε X) ((a:ℂ) - I * T) ((b:ℂ) + I * T) =
      -weight X ε β := by
  obtain ⟨hc,hz,ho,hreal,_,hu⟩ := candidate_data hn h
  have hab := (haβ.trans hu).le.trans hb
  have hT : -T ≤ T := by linarith
  have hr : ((a:ℂ) - I * T).re ≤ ((b:ℂ) + I * T).re := by simpa using hab
  have hi : ((a:ℂ) - I * T).im ≤ ((b:ℂ) + I * T).im := by simpa using hT
  refine rectangle_residue hc hz ho hX he hr hi ?_ (by simpa using ha) ?_
  · rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_lt, Set.uIoo_of_lt]
    · exact ⟨by simpa only [mem_Ioo,sub_re,add_re,mul_re,I_re,I_im,ofReal_im,ofReal_re,
        zero_mul,one_mul,sub_zero,add_zero] using And.intro haβ (hu.trans_le hb),
        by simp [hreal,ht]⟩
    · simp; linarith
    · simp; linarith
  intro s hs hsβ
  rw [mem_Rect hr hi s] at hs
  simp only [sub_re,sub_im,add_re,add_im,mul_re,mul_im,I_re,I_im,ofReal_im,ofReal_re,
    zero_mul,one_mul,sub_zero,add_zero,zero_add,zero_sub] at hs
  exact nonzero_off hn h (abs_le.mpr hs.2.2) (hl.trans_le hs.1) hsβ

#print axioms from_box
#print axioms smoothed_box
#print axioms smoothed_node
#print axioms candidate_rectangle

section Node
/-- Compare the height used to isolate the exceptional zero with the
height parameter of the node. One extra unit of height is allowed. -/
theorem height_le (hn : threshold ≤ N) (hk : k ≠ 0) {T : ℝ}
    (ht : 0 < T) (hu : T ≤ Real.log (node N k) ^ 40 + 1) :
    Region81.height N T ≤ 50 * Real.log (Real.log (node N k)) := by
  let y := Real.log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hn0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hc0 : 0 < cutoff N := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hc : cutoff N ≤ y ^ 8 := by
    have h : Real.log N ≤ 2*y := by
      have h' : 0.99999 * Real.log N ≤ y := A80N05.node_log hn hk
      linarith only [h',hy0]
    calc
      _ ≤ 10^30 * (2*y)^7 := by
        unfold A81N05.cutoff
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0 h 7) (by norm_num)
      _ = (128 * 10^30) * y^7 := by ring
      _ ≤ y * y^7 := mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
      _ = _ := by ring
  have hl : Real.log (y^50) = 50 * Real.log y := by rw [Real.log_pow]; norm_num
  change Region81.height N T ≤ 50 * Real.log y
  rw [← hl,Region81.height]
  refine max_le (Real.log_le_log (by positivity) ?_) (Real.log_le_log (by positivity) ?_)
  · calc
      _ ≤ y * (y^8)^2 := by gcongr; linarith only [hy]
      _ = y^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy1 (by decide)
  · have hT : T + 3 ≤ 5 * y^40 := by
      change T ≤ y ^ 40 + 1 at hu
      linarith only [hu,one_le_pow₀ hy1 (n:=40)]
    calc
      _ ≤ 6 * y^8 * (5 * y^40) := by gcongr
      _ = 30 * y^48 := by ring
      _ ≤ y * y^48 := mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
      _ = y^49 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy1 (by decide)

/-- In particular, one can choose the left edge at either one or two
times the prescribed width, and still stay inside the uniqueness strip. -/
theorem width_at_node (hn : threshold ≤ N) (hk : k ≠ 0) {T : ℝ}
    (ht : 0 < T) (hu : T ≤ Real.log (node N k) ^ 40 + 1) :
    let y := Real.log (node N k)
    let w := A81N11.width (100 * Real.log y)
    0 < w ∧ 7*w < 1/2 ∧ 7*w < Region81.width N T := by
  let y := Real.log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy0 : 0 < y := by linarith
  have hL : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    linarith only [hy,Real.exp_one_lt_d9]
  have hl : 0 < Real.log y := by linarith
  have h0 : 0 < Region81.height N T := (Region81.positive hn).trans_le (le_max_left _ _)
  have hh : Region81.height N T ≤ 50 * Real.log y := height_le hn hk ht hu
  change 0 < A81N11.width (100 * Real.log y) ∧ 7 * A81N11.width (100 * Real.log y) < 1/2 ∧
    7 * A81N11.width (100 * Real.log y) < Region81.width N T
  unfold A81N11.width Region81.width
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hL]
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hl,hh]

theorem node_rectangle (hn : threshold ≤ N) (hk : k ≠ 0) (h : Candidate N p β)
    {a : ℝ} (ha : 1 - 7 * A81N11.width (100 * Real.log (Real.log (node N k))) ≤ a)
    (haβ : a < β.re) :
    let X := (node N k : ℝ)
    let y := Real.log X
    let ε := (y^16)⁻¹
    let T := y^40
    let b := 1 + y⁻¹
    RectangleIntegral' (SmoothedChiIntegrand p.2 ν ε X) ((a:ℂ) - I * T) ((b:ℂ) + I * T) =
      -weight X ε β := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hy0 : 0 < Real.log (node N k) := by linarith only [hy]
  have ht : 0 < Real.log (node N k)^40 := by positivity
  obtain ⟨_,hs,hw⟩ := width_at_node hn hk ht (by linarith)
  exact candidate_rectangle hn h (by linarith : 0 < (node N k:ℝ)) (eps_mem hy)
    (by linarith only [ha,hs] : 0 < a) (by linarith only [ha,hw]) haβ
    (show 1 ≤ 1 + (Real.log (node N k))⁻¹ from le_add_of_nonneg_right (by positivity)) ht

/-- The finite vertical integral on the right edge. The normalizations
match the primed integrals in the contour library. -/
theorem node_shift (hn : threshold ≤ N) (hk : k ≠ 0) (h : Candidate N p β)
    {a : ℝ} (ha : 1 - 7 * A81N11.width (100 * Real.log (Real.log (node N k))) ≤ a)
    (haβ : a < β.re) :
    let X := (node N k : ℝ)
    let y := Real.log X
    let ε := (y^16)⁻¹
    let T := y^40
    let b := 1 + y⁻¹
    let F := SmoothedChiIntegrand p.2 ν ε X
    VIntegral' F b (-T) T = VIntegral' F a (-T) T -
      HIntegral' F a b (-T) + HIntegral' F a b T - weight X ε β := by
  have hr := node_rectangle hn hk h ha haβ
  dsimp only at hr ⊢
  simp only [RectangleIntegral',RectangleIntegral,sub_re,sub_im,add_re,add_im,
    mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,smul_sub,smul_add] at hr
  unfold VIntegral' HIntegral'
  linear_combination hr

#print axioms width_at_node
#print axioms node_rectangle
#print axioms node_shift
end Node

section Size
open private Article169.A81N11.bump_support Article169.A81N11.pp Article169.A81N11.u from A81N11

/-- The first moment of the fixed smoothing measure about 1. -/
theorem bump_first :
    (∫ x in Icc (1:ℝ) 2, (x-1) * (ν x / x)) = 1/2 := by
  let F := fun x : ℝ ↦ (15/2)*(x-1)^4 - 12*(x-1)^5 + 5*(x-1)^6
  let P := fun x : ℝ ↦ 30*(x-1)^3 * (2-x)^2
  have hd : ∀ x ∈ uIcc (1:ℝ) 2, HasDerivAt F (P x) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub_const 1
    convert (((h.pow 4).const_mul (15/2)).sub ((h.pow 5).const_mul 12)).add
      ((h.pow 6).const_mul 5) using 1
    unfold P
    ring
  have h : (∫ x in Icc (1:ℝ) 2, (x-1) * (ν x / x)) = ∫ x : ℝ in 1..2, P x := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro x hx
    have h0 : x ≠ 0 := by linarith [hx.1]
    have hu : 0 ≤ Article169.A81N11.u x :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    change (x-1) * (ν x / x) = P x
    rw [Article169.A81N11.bump, Article169.A81N11.pp, max_eq_left hu]
    unfold Article169.A81N11.u P
    field_simp
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold P; fun_prop : Continuous P).intervalIntegrable _ _)]
  norm_num [F]

/-- On the real interval [0,1] the Mellin transform of the bump is real
and lies between one and the secant bound given by its first moment. -/
theorem mellin_real {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    ∃ m : ℝ, 1 ≤ m ∧ m ≤ 1 + d/2 ∧ mellin (fun x ↦ (ν x:ℂ)) (d:ℂ) = m := by
  let a := fun x : ℝ ↦ ν x / x
  let b := fun x : ℝ ↦ (x-1) * a x
  have hb : Function.support a ⊆ Icc 1 2 :=
    fun x hx ↦ Article169.A81N11.bump_support (show ν x ≠ 0 from fun hh ↦ hx (by simp [a,hh]))
  have ha : ∫ x in Icc 1 2, a x = 1 :=
    (SetIntegral.integral_eq_integral_inter_of_support_subset_Icc (μ := volume) hb
      ((Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num) : Icc (1:ℝ) 2 ⊆ Ioi 0)).symm.trans
        Article169.A81N11.bump_mass
  have hb' : ∫ x in Icc 1 2, b x = 1/2 := bump_first
  have hca : ContinuousOn a (Icc 1 2) :=
    Article169.A81N11.bump_smooth.continuous.continuousOn.div continuousOn_id
      (by intro x hx; simp; linarith [hx.1])
  have hcb : ContinuousOn b (Icc 1 2) :=
    (continuousOn_id.sub continuousOn_const).mul hca
  have hc : ContinuousOn (fun x ↦ x^d * a x) (Icc 1 2) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr hd.1)).continuousOn.mul hca
  have bounds (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      a x ≤ x^d * a x ∧ x^d * a x ≤ a x + d * b x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    have han : 0 ≤ a x := div_nonneg (Article169.A81N11.bump_nn _ hx0) hx0.le
    have he := convexOn_exp.2 (mem_univ (Real.log x)) (mem_univ 0)
      hd.1 (sub_nonneg.mpr hd.2) (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_log hx0,Real.exp_zero,mul_one] at he
    rw [mul_comm, ← Real.rpow_def_of_pos hx0] at he
    refine ⟨le_mul_of_one_le_left han (Real.one_le_rpow hx.1 hd.1), ?_⟩
    exact (mul_le_mul_of_nonneg_right he han).trans_eq (by unfold b; ring)
  refine ⟨∫ x in Icc (1:ℝ) 2, x^d * a x, ?_, ?_, ?_⟩
  · exact ha.ge.trans (setIntegral_mono_on (μ := volume) hca.integrableOn_Icc
      hc.integrableOn_Icc measurableSet_Icc fun x hx ↦ (bounds x hx).1)
  · have hh := setIntegral_mono_on (μ := volume) hc.integrableOn_Icc
      (hca.integrableOn_Icc.add (hcb.integrableOn_Icc.const_mul d)) measurableSet_Icc
      (fun x hx ↦ (bounds x hx).2)
    refine hh.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hca.integrableOn_Icc (hcb.integrableOn_Icc.const_mul d),
      ha,integral_const_mul,hb']
    ring
  have hi : Function.support (fun x : ℝ ↦ (x:ℂ)^((d:ℂ)-1) * (ν x:ℂ)) ⊆ Icc 1 2 :=
    fun x hx ↦ Article169.A81N11.bump_support (show ν x ≠ 0 from fun hh ↦ hx (by simp [hh]))
  simp only [mellin,smul_eq_mul]
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset_Icc hi
    ((Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num))]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x^d * a x)
    (μ := volume.restrict (Icc 1 2)))
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro x hx
  have hx1 : 0 < x := by linarith only [hx.1]
  change (x:ℂ)^((d:ℂ)-1) * (ν x:ℂ) = ((x ^ d * a x : ℝ) : ℂ)
  rw [Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hx1.ne'),cpow_one,ofReal_mul,ofReal_cpow hx1.le]
  unfold a
  push_cast
  ring

#print axioms bump_first
#print axioms mellin_real

/-- For a real exceptional zero this smoothing increases the positive
weight by at most ε X^b / 2, with no loss of a factor 1 / b. -/
theorem weight_real {b : ℝ} (hx : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hu : b ≤ 1) :
    ∃ e : ℝ, e ∈ Icc 0 (ε * X^b / 2) ∧
      weight X ε (b:ℂ) = ((X^b / b + e : ℝ) : ℂ) := by
  have hd : ε*b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg he.1.le hb.le, (mul_le_of_le_one_right he.1.le hu).trans he.2.le⟩
  obtain ⟨m,hm,hmu,heq⟩ := mellin_real hd
  have hp := Real.rpow_pos_of_pos hx b
  have hdiv := div_pos hp hb
  refine ⟨X^b / b * (m-1), ⟨mul_nonneg hdiv.le (sub_nonneg.mpr hm), ?_⟩, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (show m-1 ≤ ε*b/2 by linarith only [hmu]) hdiv.le).trans_eq ?_
    field_simp
  rw [weight,MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp he.1
    (show 0 < (b:ℂ).re from hb),← ofReal_mul,heq,← ofReal_cpow hx.le]
  push_cast
  ring

omit [NeZero p.1] in
theorem weight_candidate (hn : threshold ≤ N) (h : Candidate N p β)
    (hx : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ e : ℝ, e ∈ Icc 0 (ε * X^β.re / 2) ∧
      weight X ε β = ((X^β.re / β.re + e : ℝ) : ℂ) := by
  obtain ⟨hreal,hl,hu⟩ := A81N05.real_box hn h.1 h.2.1 h.2.2
  have hb : (β.re:ℂ) = β := Complex.ext rfl hreal.symm
  obtain ⟨e,he',eq⟩ := weight_real hx he (show 0 < β.re by linarith) hu.le
  exact ⟨e,he',(congrArg (weight X ε) hb.symm).trans eq⟩

/-- The smoothing factor does not cancel the pole. -/
theorem smoothed_residue_ne_zero (hn : threshold ≤ N) (h : Candidate N p β)
    (hx : 0 < X) (he : ε ∈ Ioo (0:ℝ) 1) :
    residue (SmoothedChiIntegrand p.2 ν ε X) β ≠ 0 := by
  obtain ⟨hc,hz,ho,_,hl,_⟩ := candidate_data hn h
  have hb : 0 < β.re := by linarith
  obtain ⟨e,he',eq⟩ := weight_candidate hn h hx he
  rw [smoothed_residue hc hz ho hx he hb,eq]
  exact neg_ne_zero.mpr (ofReal_ne_zero.mpr
    (add_pos_of_pos_of_nonneg (div_pos (Real.rpow_pos_of_pos hx _) hb) he'.1).ne')

theorem node_residue_signed (hn : threshold ≤ N) (hk : k ≠ 0) (h : Candidate N p β) :
    let X := (node N k:ℝ)
    let ε := (Real.log X ^ 16)⁻¹
    ∃ e : ℝ, e ∈ Icc 0 (ε * X^β.re / 2) ∧
      residue (SmoothedChiIntegrand p.2 ν ε X) β = -((X^β.re / β.re + e : ℝ) : ℂ) := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  obtain ⟨e,he',eq⟩ := weight_candidate hn h (by linarith : 0 < (node N k:ℝ)) (eps_mem hy)
  exact ⟨e,he',(smoothed_node hn hk h).trans (congrArg Neg.neg eq)⟩

theorem node_residue_error (hn : threshold ≤ N) (hk : k ≠ 0) (h : Candidate N p β) :
    let X := (node N k:ℝ)
    let y := Real.log X
    ‖residue (SmoothedChiIntegrand p.2 ν (y^16)⁻¹ X) β + ((X^β.re / β.re : ℝ) : ℂ)‖ ≤
      X / (2 * y^16) := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have h1 : 1 ≤ (node N k:ℝ) := by linarith only [hx]
  have hi := (A81N05.real_box hn h.1 h.2.1 h.2.2).2.2
  have hu : (node N k:ℝ) ^ β.re ≤ (node N k:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h1 hi.le).trans_eq (Real.rpow_one _)
  obtain ⟨e,he,eq⟩ := node_residue_signed hn hk h
  dsimp only at eq he ⊢
  rw [eq,ofReal_add,neg_add_rev,add_assoc,neg_add_cancel,add_zero,norm_neg,
    norm_real,Real.norm_eq_abs,abs_of_nonneg he.1]
  refine he.2.trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (Real.log (node N k) ^ 16)⁻¹))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

#print axioms weight_real
#print axioms smoothed_residue_ne_zero
#print axioms node_residue_signed
#print axioms node_residue_error
end Size

/-- Identify the value of the extension by differentiating the global
factorization twice at the zero. -/
theorem regular_value (hχ : χ ≠ 1) (hz : LFunction χ β = 0) :
    regular χ β β = deriv (deriv (LFunction χ)) β / (2 * deriv (LFunction χ) β) := by
  let u := dslope (LFunction χ) β
  have hu (z : ℂ) : AnalyticAt ℂ u z :=
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).dslope β
  have hd : deriv (LFunction χ) = u + (fun z : ℂ ↦ z - β) * deriv u := by
    funext z
    have e := ((hasDerivAt_id' z).sub_const β).mul (hu z).differentiableAt.hasDerivAt
    refine (congrArg (fun f : ℂ → ℂ ↦ deriv f z) (factor hz)).trans ?_
    simpa only [one_mul,Pi.add_apply,Pi.mul_apply] using e.deriv
  have h2 : deriv (deriv (LFunction χ)) β = 2 * deriv u β := by
    rw [hd]
    have e := (hu β).differentiableAt.hasDerivAt.add
      (((hasDerivAt_id' β).sub_const β).mul (hu β).deriv.differentiableAt.hasDerivAt)
    simpa only [one_mul,sub_self,zero_mul,add_zero,two_mul] using e.deriv
  change deriv u β / u β = _
  rw [h2,show u β = deriv (LFunction χ) β from dslope_same _ _]
  ring

theorem regular_limit (hχ : χ ≠ 1) (hz : LFunction χ β = 0)
    (ho : analyticOrderNatAt (LFunction χ) β = 1) :
    Tendsto (fun s ↦ deriv (LFunction χ) s / LFunction χ s - 1 / (s-β)) (𝓝[≠] β)
      (𝓝 (deriv (deriv (LFunction χ)) β / (2 * deriv (LFunction χ) β))) := by
  rw [← regular_value hχ hz]
  have ha := regular_analytic hχ hz ho (s:=β) (fun h ↦ (h rfl).elim)
  refine (ha.continuousAt.continuousWithinAt (s := {β}ᶜ)).tendsto.congr' ?_
  filter_upwards [punctured_nonzero hχ hz ho,self_mem_nhdsWithin] with s hn hs
  exact regular_eq hχ hz hs hn

theorem remainder_value (hχ : χ ≠ 1) (hz : LFunction χ β = 0) (X ε : ℝ) :
    remainder χ β X ε β =
      -(weight X ε β * (deriv (deriv (LFunction χ)) β / (2 * deriv (LFunction χ) β))
        + deriv (weight X ε) β) := by
  rw [remainder,Pi.neg_apply,weightedPart,dslope_same,regular_value hχ hz]

#print axioms regular_value
#print axioms regular_limit
#print axioms remainder_value
end Article169.B81N08
