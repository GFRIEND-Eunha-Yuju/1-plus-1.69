import Region81
import A81N11

/-! Effective strip estimates at the article nodes, uniform in all the low pairs.
The width here is the one from the principal-character contour. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B81N18
open Finset Real A80N05 A81N05 Page81 LeanLab.PNTPort.DirichletZF
open A78N12 (node)
open Complex (I)
open DirichletCharacter (LFunction)
open A81N11 (width)
open private Article169.A81N11.width_small Article169.A81N11.log_four from A81N11

variable {N k : ℕ} {p : Pair} {s ρ : ℂ} {y t : ℝ}

private lemma log_ge (hy : 10^38 ≤ y) : 1 ≤ log y := by
  rw [le_log_iff_exp_le (by linarith only [hy] : 0 < y)]
  linarith only [hy, exp_one_lt_d9]

private lemma cutoff_le (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y) :
    cutoff N ≤ y^8 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hx' : log N ≤ 2 * y := by linarith only [hy0, hx]
  have hn0 := Real.log_natCast_nonneg N
  calc
    cutoff N ≤ 10^30 * (2*y)^7 := by unfold cutoff; gcongr
    _ = (10^30 * 2^7) * y^7 := by ring
    _ ≤ y * y^7 := mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
    _ = y^8 := by ring

/-- The 40 powers in the contour height cost only 49 powers including the conductor. -/
theorem height49 (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y) :
    Region81.height N (y^40+1) ≤ 49 * log y := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have hc := zero_lt_one.trans_le (cutoff_ge hn)
  have hq := cutoff_le hy hx
  have ht : y^40 + 1 + 3 ≤ 2 * y^40 := by
    linarith only [hy, le_self_pow₀ hy1 (by decide : (40:ℕ) ≠ 0)]
  apply max_le
  · have h : 18 * cutoff N ^ 2 ≤ y^17 := calc
      _ ≤ y * (y^8)^2 := by gcongr; linarith only [hy]
      _ = y^17 := by ring
    refine (log_le_log (by positivity) h).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith only [log_ge hy]
  · have h : 6 * cutoff N * (y^40 + 1 + 3) ≤ y^49 := calc
      _ ≤ 6 * y^8 * (2 * y^40) := by gcongr
      _ = 12 * y^48 := by ring
      _ ≤ y * y^48 := mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
      _ = y^49 := by ring
    refine (log_le_log (by positivity) h).trans ?_
    rw [Real.log_pow]
    norm_num

/-- Comparison to the common height before specializing to a node. -/
theorem log_Bt_height {T : ℝ} (hp : p ∈ low N N) (ht : |t| ≤ T) :
    log (Bt p.1 t) ≤ Region81.height N T := by
  have hpr := A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hp0 : 0 < p.1 := by have := hpr.1; omega
  have hb : (p.1:ℝ) ≤ cutoff N := (mem_filter.mp hp).2
  have hc := (Nat.cast_nonneg (α:=ℝ) p.1).trans hb
  have hv := Z_pos
  have hT := (abs_nonneg t).trans ht
  refine le_trans (log_le_log ?_ ?_)
    (le_max_right _ _ : log (6 * cutoff N * (T + 3)) ≤ Region81.height N T)
  · unfold Bt; positivity
  · unfold Bt
    calc
      _ ≤ 2 * cutoff N * (T + 3) * 3 := by
        have hh := Z_le
        gcongr
      _ = _ := by ring

theorem height (hn : threshold ≤ N) (hk : k ≠ 0) :
    Region81.height N (log (node N k)^40 + 1) ≤ 100 * log (log (node N k)) := by
  have hy := (Small80.at_node hn hk).2.1
  exact (height49 hn hy (node_log hn hk)).trans (by linarith only [log_ge hy])

theorem log_Bt (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (ht : |t| ≤ log (node N k)^40 + 1) :
    log (Bt p.1 t) ≤ 100 * log (log (node N k)) :=
  (log_Bt_height hp ht).trans (height hn hk)

theorem width7 (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y) :
    7 * width (100 * log y) ≤ Region81.width N (y^40 + 1) := by
  have h := height49 hn hy hx
  have hh : 0 < Region81.height N (y^40 + 1) :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  have hl := zero_lt_one.trans_le (log_ge hy)
  unfold width Region81.width
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,hl]

private lemma width_bounds (hy : 10^38 ≤ y) :
    0 < width (100 * log y) ∧ width (100 * log y) ≤ 1/6 :=
  Article169.A81N11.width_small (by linarith only [log_ge hy])

/-- Every nonexceptional root is at least five contour widths from the rectangle.
This is a global assertion, prior to truncation to the local zero disk. -/
theorem near_candidate (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) (hl : 1 - 2 * width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40)
    (hz : Root p ρ) (hd : ‖s - ρ‖ < 5 * width (100 * log y)) : Candidate N p ρ := by
  apply Region81.strip (T := y^40+1) hn hp hz
  · have h := Complex.abs_im_le_norm (s - ρ)
    rw [Complex.sub_im,abs_sub_comm] at h
    linarith only [ht, abs_sub_abs_le_abs_sub ρ.im s.im, h, hd, (width_bounds hy).2]
  · have h := Complex.re_le_norm (s - ρ)
    rw [Complex.sub_re] at h
    linarith only [hl,h,hd,width7 hn hy hx]

/-- Only candidates for the same character have to be avoided. -/
theorem root_dist_wide (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) (hl : 1 - 2 * width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s - z‖)
    (hz : Root p ρ) : width (100 * log y) / 4 ≤ ‖s - ρ‖ := by
  by_contra! hd
  exact hd.not_ge (hfar ρ (near_candidate hn hy hx hp hl ht hz
    (by linarith only [hd, (width_bounds hy).1])))

private lemma width12 (hy : 10^38 ≤ y) : width (100 * log y) ≤ 1/12 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith only [log_ge hy])

theorem root_dist (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) (hl : 1 - width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s - z‖)
    (hz : Root p ρ) : width (100 * log y) / 4 ≤ ‖s - ρ‖ :=
  root_dist_wide hn hy hx hp (by linarith only [hl,(width_bounds hy).1]) ht hfar hz


/-- The exact disk input of DirichletZF.logDeriv_le_of_dist. -/
theorem disk (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (hl : 1 - width (100 * log (log (node N k))) ≤ s.re) (ht : |s.im| ≤ log (node N k)^40)
    (hfar : ∀ r : Pair, ∀ z : ℂ, Candidate N r z →
      width (100 * log (log (node N k))) / 4 ≤ ‖s - z‖) :
    ∀ ρ : ℂ, LFunction p.2 ρ = 0 → ‖ρ - (3/2 + I*s.im)‖ ≤ 3/4 →
      width (100 * log (log (node N k))) / 4 ≤ ‖s - ρ‖ := by
  intro ρ hz _
  exact root_dist hn (Small80.at_node hn hk).2.1 (node_log hn hk) hp hl ht
    (hfar p) ⟨inferInstance,hz⟩

/-- Same bound in the translated coordinates of the zero multiset. -/
theorem tset_dist (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] {hχ : p.2 ≠ 1}
    (hl : 1 - width (100 * log y) ≤ s.re) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s - z‖)
    {v : ℂ} (hv : v ∈ Tset hχ s.im) :
    width (100 * log y) / 4 ≤ ‖s - (3/2 + I*s.im) - v‖ := by
  rw [sub_sub,add_comm (3/2 + I*s.im : ℂ)]
  exact root_dist hn hy hx hp hl ht hfar ⟨inferInstance,(mem_Tset.mp hv).2⟩

private theorem deriv_budget (hy : 10^38 ≤ y) {b : ℝ} (hb : 1 ≤ b) (hu : b ≤ 49 * log y) :
    K0 * b + b / log (10/9) / (width (100 * log y) / 4) ≤ 4 * y := by
  have hl := log_ge hy
  have hl0 := zero_lt_one.trans_le hl
  have h109 : 1/10 ≤ log (10/9) := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 := mul_le_mul K0_le hu (zero_le_one.trans hb) (by norm_num)
  have h2 : b / log (10/9) ≤ 490 * log y := by
    rw [div_le_iff₀ (by linarith only [h109])]
    linarith only [hu,mul_le_mul_of_nonneg_left h109 hl0.le]
  have h3 := div_le_div_of_nonneg_right h2
    (div_nonneg (width_bounds hy).1.le (by norm_num) : 0 ≤ width (100 * log y) / 4)
  rw [show 490 * log y / (width (100 * log y) / 4) = 3920000000000 * log y^2 by
    unfold width; rw [div_div_eq_mul_div,one_div,div_inv_eq_mul]; ring] at h3
  linarith only [h1,h3,sq_nonneg (log y), Article169.A81N11.log_four hy, mul_le_mul_of_nonneg_left hl hl0.le]

/-- On the part of the rectangle outside the one possible small disk, the
logarithmic derivative is bounded linearly in log X. -/
theorem derivative_wide (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] (hl : 1 - 2 * width (100 * log y) ≤ s.re)
    (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s - z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ 4 * y := by
  have hχ := principal_excluded (mem_filter.mp hp).1
  have hw := width_bounds hy
  have hg : 0 < width (100 * log y) / 4 := div_pos hw.1 (by norm_num)
  let c : ℂ := 3/2 + I*s.im
  have hs : ‖s-c‖ ≤ 2/3 := by
    have e : s-c = ((s.re - 3/2:ℝ):ℂ) := by apply Complex.ext <;> simp [c]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [width12 hy,hl,hu]
  have hd : ∀ ρ : ℂ, LFunction p.2 ρ = 0 → ‖ρ-c‖ ≤ 3/4 →
      width (100 * log y) / 4 ≤ ‖s-ρ‖ :=
    fun _ hz _ => root_dist_wide hn hy hx hp hl ht hfar ⟨inferInstance,hz⟩
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hd s hz (hs.trans (by norm_num))
    rw [sub_self,norm_zero] at h
    exact hg.not_ge h
  have hB := log_Bt_height hp (ht.trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨hne,(logDeriv_le_of_dist hχ s.im hs hne hg hd).trans
    (deriv_budget hy (one_le_log_Bt _) (hB.trans (height49 hn hy hx)))⟩

theorem derivative (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] (hl : 1 - width (100 * log y) ≤ s.re)
    (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s - z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ 4 * y :=
  derivative_wide hn hy hx hp (by linarith only [hl,(width_bounds hy).1]) hu ht hfar

/-! Removing the pole, including its value at the candidate. -/
open Metric
variable {β : ℂ}

private lemma dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b : ℂ) :
    Differentiable ℂ (dslope f b) := by
  have h : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  exact fun z => (h.dslope b z (Set.mem_univ z)).differentiableAt

private lemma factor {f : ℂ → ℂ} (hz : f β = 0) :
    f = (fun z => z - β) * dslope f β := by
  funext z
  simpa only [Pi.mul_apply,smul_eq_mul,hz,sub_zero] using (sub_smul_dslope f β z).symm

/-- Canonical entire factor after dividing out the exceptional simple zero. -/
theorem factor_ne (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    [NeZero p.1] (hb : Candidate N p β) (hl : 1 - 2 * width (100 * log y) ≤ s.re)
    (ht : |s.im| ≤ y^40) : dslope (LFunction p.2) β s ≠ 0 := by
  have hp := (mem_filter.mp hb.1).1
  have hz : LFunction p.2 β = 0 := by obtain ⟨_,h⟩ := hb.2.1; exact h
  by_cases he : s = β
  · rw [he,dslope_same]
    have hf := DirichletCharacter.differentiable_LFunction (principal_excluded (mem_filter.mp hp).1)
    have ho := (ENat.toNat_eq_iff (by decide : (1:ℕ) ≠ 0)).mp (simple_box hn hb.1 hz hb.2.2)
    have hd : analyticOrderAt (deriv (LFunction p.2)) β = 0 := by
      simpa using (analyticOrderAt_deriv_of_pos (hf.analyticAt β) (n:=0) (by simpa using ho))
    exact (analyticOrderAt_eq_zero.mp hd).resolve_left (not_not.mpr (hf.deriv.analyticAt β))
  · intro h
    have hs : LFunction p.2 s = 0 := by
      nth_rw 1 [factor hz]
      rw [Pi.mul_apply,h,mul_zero]
    have hcan := near_candidate hn hy hx hp hl ht (ρ:=s) ⟨inferInstance,hs⟩
      (by rw [sub_self,norm_zero]; linarith only [(width_bounds hy).1])
    exact he (Page81.unique hn hcan hb).2

/-- Identification of the pole-subtracted logarithmic derivative away from β. -/
theorem subtract_pole {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hz : f β = 0)
    (hs : f s ≠ 0) :
    deriv (dslope f β) s / dslope f β s = deriv f s / f s - 1 / (s - β) := by
  have hn : s - β ≠ 0 := sub_ne_zero.mpr (by intro he; exact hs (he ▸ hz))
  have hg : dslope f β s ≠ 0 := by
    intro h
    apply hs
    nth_rw 1 [factor hz]
    rw [Pi.mul_apply,h,mul_zero]
  have hlin : DifferentiableAt ℂ (fun z => z - β) s := by fun_prop
  have he := logDeriv_mul (f:=fun z => z - β) s hn hg hlin (dslope_entire hf β s)
  rw [← factor hz] at he
  change deriv f s / f s = deriv (fun z => z - β) s / (s - β) +
    deriv (dslope f β) s / dslope f β s at he
  rw [show deriv (fun z => z - β) s = 1 by simp] at he
  rw [he, add_sub_cancel_left]

private lemma inv_gap (hy : 10^38 ≤ y) : 1 / (width (100 * log y) / 4) ≤ y := by
  have hl := log_ge hy
  rw [width,div_div_eq_mul_div,one_div,div_inv_eq_mul]
  linarith only [Article169.A81N11.log_four hy,
    mul_le_mul_of_nonneg_left hl (zero_le_one.trans hl),sq_nonneg (log y)]

private lemma regular_outside (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hx : 0.99999 * log N ≤ y) [NeZero p.1] (hb : Candidate N p β)
    (hl : 1 - 2 * width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hfar : width (100 * log y) / 4 ≤ ‖s - β‖) :
    ‖deriv (dslope (LFunction p.2) β) s / dslope (LFunction p.2) β s‖ ≤ 5 * y := by
  have hp := (mem_filter.mp hb.1).1
  obtain ⟨hs,hd⟩ := derivative_wide hn hy hx hp hl hu ht
    (fun z hz => (Page81.unique hn hb hz).2 ▸ hfar)
  have hf := DirichletCharacter.differentiable_LFunction (principal_excluded (mem_filter.mp hp).1)
  have hz : LFunction p.2 β = 0 := by obtain ⟨_,h⟩ := hb.2.1; exact h
  rw [subtract_pole hf hz hs]
  refine (norm_sub_le _ _).trans ?_
  rw [show ‖1 / (s - β)‖ = 1 / ‖s - β‖ by rw [norm_div,norm_one]]
  have hw := (width_bounds hy).1
  have hi := (one_div_le_one_div_of_le (by positivity) hfar).trans (inv_gap hy)
  linarith only [hd,hi]

/-- Removing the unique simple zero gives an analytic logarithmic derivative
bounded throughout the closed rectangle, even at β. No separation hypothesis. -/
theorem regular (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    [NeZero p.1] (hb : Candidate N p β)
    (hl : 1 - width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40) :
    AnalyticAt ℂ (fun z => deriv (dslope (LFunction p.2) β) z / dslope (LFunction p.2) β z) s ∧
    ‖deriv (dslope (LFunction p.2) β) s / dslope (LFunction p.2) β s‖ ≤ 5 * y := by
  let w := width (100 * log y)
  let g := dslope (LFunction p.2) β
  let D := fun z => deriv g z / g z
  have hw : 0 < w := (width_bounds hy).1
  have hwu : w ≤ 1/6 := (width_bounds hy).2
  have hlow : 1 - 2*w ≤ s.re := by change 1 - w ≤ s.re at hl; linarith only [hl,hw]
  have hp := (mem_filter.mp hb.1).1
  have hg : Differentiable ℂ g := dslope_entire
    (DirichletCharacter.differentiable_LFunction (principal_excluded (mem_filter.mp hp).1)) β
  have ha : ∀ z : ℂ, 1 - 2*w ≤ z.re → |z.im| ≤ y^40 → AnalyticAt ℂ D z :=
    fun z hr hi => (hg.deriv.analyticAt z).div (hg.analyticAt z) (factor_ne hn hy hx hb hr hi)
  refine ⟨ha s hlow ht,?_⟩
  by_cases hs : w / 4 ≤ ‖s - β‖
  · exact regular_outside hn hy hx hb hlow hu ht hs
  have hnear := lt_of_not_ge hs
  obtain ⟨hb0,_,hb1⟩ := real_box hn hb.1 hb.2.1 hb.2.2
  have hbox (z : ℂ) (hz : ‖z - β‖ ≤ w / 4) :
      1 - 2*w ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ y^40 := by
    have h1 := (Complex.re_le_norm (s - β)).trans hnear.le
    have h2 := (Complex.re_le_norm (β - z)).trans ((norm_sub_rev _ _).le.trans hz)
    have h3 := (Complex.re_le_norm (z - β)).trans hz
    rw [Complex.sub_re] at h1 h2 h3
    have h4 := (Complex.abs_im_le_norm (z - β)).trans hz
    rw [Complex.sub_im,hb0,sub_zero] at h4
    change 1 - w ≤ s.re at hl
    exact ⟨by linarith only [hl,h1,h2,hw], by linarith only [hb1,h3,hwu],
      by linarith only [h4,hwu,one_le_pow₀ (by linarith only [hy] : 1 ≤ y) (n:=40)]⟩
  have hdiff : DiffContOnCl ℂ D (closedBall β (w/4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_closedBall]
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    obtain ⟨hr,_,hi⟩ := hbox z hz
    exact (ha z hr hi).differentiableAt.differentiableWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hdiff
  · rw [frontier_closedBall β (by positivity : w / 4 ≠ 0)]
    intro z hz
    rw [mem_sphere,dist_eq_norm] at hz
    obtain ⟨hr,hr',hi⟩ := hbox z hz.le
    exact regular_outside hn hy hx hb hr hr' hi hz.ge
  · rw [closure_closedBall,mem_closedBall,dist_eq_norm]
    exact hnear.le

/-- In particular the right edge, only 1/y from the line Re s = 1, is admissible. -/
theorem derivative_six (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hx : 0.99999 * log N ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] (hl : 1 - width (100 * log y) ≤ s.re)
    (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hfar : ∀ z : ℂ, Candidate N p z → 1 / y ≤ ‖s - z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ 6 * y := by
  have hy0 : 0 < y := by linarith only [hy]
  by_cases hc : ∃ z, Candidate N p z
  · obtain ⟨b,hb⟩ := hc
    have hδ := hfar b hb
    have hne : LFunction p.2 s ≠ 0 := by
      intro hz
      have hw := (width_bounds hy).1
      have hs := near_candidate hn hy hx hp (s:=s) (ρ:=s) (by linarith only [hw,hl])
        ht ⟨inferInstance,hz⟩ (by rw [sub_self,norm_zero]; positivity)
      have h := hfar s hs
      rw [sub_self,norm_zero] at h
      exact (not_le.mpr (by positivity : 0 < 1/y)) h
    have hf := DirichletCharacter.differentiable_LFunction (principal_excluded (mem_filter.mp hp).1)
    have hb0 : LFunction p.2 b = 0 := by obtain ⟨_,h⟩ := hb.2.1; exact h
    have hd := (regular hn hy hx hb hl hu ht).2
    rw [subtract_pole hf hb0 hne] at hd
    have hi : ‖1 / (s - b)‖ ≤ y := by
      rw [norm_div,norm_one]
      exact (one_div_le_one_div_of_le (by positivity) hδ).trans_eq (one_div_one_div _)
    refine ⟨hne, (norm_le_norm_sub_add _ (1/(s-b))).trans ?_⟩
    linarith only [hd,hi]
  · obtain ⟨hne,h⟩ := derivative hn hy hx hp hl hu ht (fun z hz => (hc ⟨z,hz⟩).elim)
    exact ⟨hne,h.trans (by linarith only [hy0])⟩

/-- Two choices of left edge suffice simultaneously for all primitive pairs. -/
theorem safe_side (hn : threshold ≤ N) (w : ℝ) :
    ∃ a : ℝ, (a = 1 - w ∨ a = 1 - w/2) ∧
      ∀ r : Pair, ∀ z : ℂ, Candidate N r z → w/4 ≤ |a - z.re| := by
  by_cases h : ∀ r : Pair, ∀ z : ℂ, Candidate N r z → w/4 ≤ |1 - w - z.re|
  · exact ⟨1-w,Or.inl rfl,h⟩
  push Not at h
  obtain ⟨p,b,hb,hclose⟩ := h
  refine ⟨1-w/2,Or.inr rfl,?_⟩
  intro r z hz
  rw [← (Page81.unique hn hb hz).2]
  exact le_trans (by linarith only [(abs_lt.mp hclose).1]) (le_abs_self _)

theorem side_saving {X a : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ log X)
    (ha : a ≤ 1 - width (100 * log (log X)) / 2) :
    X ^ a ≤ X / (log X ^ 40)^2 := by
  have hx0 : 0 < X := by linarith only [hx]
  have hy0 : 0 < log X := by linarith only [hy]
  have hl := zero_lt_one.trans_le (log_ge hy)
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) ha).trans ?_
  rw [Real.rpow_sub hx0, Real.rpow_one]
  apply div_le_div_of_nonneg_left hx0.le (by positivity)
  rw [Real.rpow_def_of_pos hx0, ← Real.log_le_iff_le_exp (by positivity),
      Real.log_pow,Real.log_pow,width, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  norm_num
  linarith only [Article169.A81N11.log_four hy, sq_nonneg (log (log X))]

/-- Common closed contour at every nonzero node. The power saving and all
four logarithmic-derivative bounds hold without any candidate-distance input. -/
theorem contour (hn : threshold ≤ N) (hk : k ≠ 0) :
    let X : ℝ := node N k
    let y := log X
    let w := width (100 * log y)
    ∃ a : ℝ, (a = 1 - w ∨ a = 1 - w/2) ∧ 1/2 ≤ a ∧ a < 1 ∧ X^a ≤ X / (y^40)^2 ∧
      (∀ r : Pair, ∀ z : ℂ, Candidate N r z → w/4 ≤ |a - z.re|) ∧
      ∀ p ∈ low N N, ∀ [NeZero p.1], ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → |s.im| ≤ y^40 →
        (s.re = a ∨ 1 + y⁻¹ ≤ s.re ∨ |s.im| = y^40) →
        LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ 6 * y := by
  intro X y w
  obtain ⟨hX,hy,_⟩ := Small80.at_node hn hk
  change 10^38 ≤ y at hy
  have hw : 0 < w := (width_bounds hy).1
  have hwu : w ≤ 1/6 := (width_bounds hy).2
  have hy1 : 1 ≤ y := by linarith only [hy]
  obtain ⟨a,he,hfar⟩ := safe_side hn w
  have ha : 1 - w ≤ a ∧ a ≤ 1 - w/2 := by
    rcases he with h|h <;> constructor <;> linarith only [hw,h]
  refine ⟨a,he,by linarith only [ha.1,hwu],by linarith only [ha.2,hw],
    side_saving hX hy ha.2,hfar,?_⟩
  intro p hp inst s hl hu ht hedge
  apply derivative_six hn hy (node_log hn hk) hp (ha.1.trans hl) hu ht
  intro z hz
  obtain ⟨hi,_,hr⟩ := real_box hn hz.1 hz.2.1 hz.2.2
  rcases hedge with heq|hright|heq
  · have hi' : 1/y ≤ w/4 :=
      (one_div_le_one_div_of_le (by positivity : 0 < 1 / (w/4)) (inv_gap hy)).trans_eq
        (one_div_one_div _)
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,heq]
    exact hi'.trans (hfar p z hz)
  · apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,one_div]
    linarith only [hright,hr]
  · apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,hi,sub_zero,heq,one_div]
    exact (inv_le_one_of_one_le₀ hy1).trans (one_le_pow₀ hy1)

/-- One analytic function on the full rectangle for each low character.
The only term to restore in L'/L is the unit simple pole, if present. -/
theorem analytic_split (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1] :
    let y := log (node N k)
    let w := width (100 * log y)
    ∃ D : ℂ → ℂ, ∀ s : ℂ, 1 - w ≤ s.re → s.re ≤ 2 → |s.im| ≤ y^40 →
      AnalyticAt ℂ D s ∧ ‖D s‖ ≤ 5 * y ∧
      (LFunction p.2 s = 0 ↔ Candidate N p s) ∧
      ((¬ ∃ z, Candidate N p z) → deriv (LFunction p.2) s / LFunction p.2 s = D s) ∧
      (∀ b, Candidate N p b → s ≠ b →
        deriv (LFunction p.2) s / LFunction p.2 s = D s + 1 / (s - b)) := by
  intro y w
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hx : 0.99999 * log N ≤ y := node_log hn hk
  have hw : 0 < w := (width_bounds hy).1
  have hf := DirichletCharacter.differentiable_LFunction (principal_excluded (mem_filter.mp hp).1)
  have hz (s : ℂ) (hl : 1 - w ≤ s.re) (ht : |s.im| ≤ y^40) :
      LFunction p.2 s = 0 ↔ Candidate N p s := by
    constructor
    · intro h
      apply near_candidate hn hy hx hp (s:=s) _ ht ⟨inferInstance,h⟩
      · rw [sub_self,norm_zero]
        change 0 < 5 * w
        positivity
      · change 1 - 2 * w ≤ s.re
        linarith only [hl,hw]
    · intro h
      obtain ⟨_,he⟩ := h.2.1
      exact he
  by_cases hc : ∃ z, Candidate N p z
  · obtain ⟨β,hb⟩ := hc
    let g := dslope (LFunction p.2) β
    refine ⟨fun s => deriv g s / g s,?_⟩
    intro s hl hu ht
    obtain ⟨ha,hd⟩ := regular hn hy hx hb hl hu ht
    refine ⟨ha,hd,hz s hl ht,fun h => (h ⟨β,hb⟩).elim,?_⟩
    intro b h he
    have hne : LFunction p.2 s ≠ 0 := fun h0 =>
      he (Page81.unique hn ((hz s hl ht).mp h0) h).2
    have hb0 : LFunction p.2 β = 0 := by obtain ⟨_,h0⟩ := hb.2.1; exact h0
    rw [← (Page81.unique hn hb h).2]
    exact (sub_add_cancel _ _).symm.trans (congrArg (fun v => v + 1 / (s - β))
      (subtract_pole hf hb0 hne).symm)
  · refine ⟨fun s => deriv (LFunction p.2) s / LFunction p.2 s,?_⟩
    intro s hl hu ht
    obtain ⟨hne,hd⟩ := derivative hn hy hx hp hl hu ht (fun z h => (hc ⟨z,h⟩).elim)
    exact ⟨(hf.deriv.analyticAt s).div (hf.analyticAt s) hne,
      hd.trans (by linarith only [hy]), hz s hl ht, fun _ => rfl,
      fun z h => (hc ⟨z,h⟩).elim⟩

#print axioms height49
#print axioms log_Bt_height
#print axioms height
#print axioms log_Bt
#print axioms width7
#print axioms near_candidate
#print axioms root_dist_wide
#print axioms root_dist
#print axioms disk
#print axioms tset_dist
#print axioms derivative_wide
#print axioms derivative
#print axioms factor_ne
#print axioms subtract_pole
#print axioms regular
#print axioms derivative_six
#print axioms safe_side
#print axioms side_saving
#print axioms contour
#print axioms analytic_split
end Article169.B81N18
