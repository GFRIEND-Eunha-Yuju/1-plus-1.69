import Close85

/-! Scale-uniform Page contour, retaining both the low conductor cutoff
and the exceptional candidate at N. The contour height, width, smoothing
and abscissae depend on X only (apart from the Page choice of side). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
open scoped Classical Real
namespace Article169.A86N12
open Real A80N05
open Complex (I Rectangle)
open DirichletCharacter (LFunction)
variable {N : ℕ} {p : Pair} {s z : ℂ} {X y : ℝ}

/-- The scale need not be a quadratic mesh point. -/
theorem size (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log X) :
    10^38 ≤ log X := by
  linarith only [K15.huge hn,hl]

theorem large (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X) :
    3 < X := by
  apply (log_lt_log_iff (by norm_num : (0:ℝ) < 3) hx).mp
  linarith only [size hn hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

section PageStrip
open Finset LeanLab.PNTPort.DirichletZF
open Page81 (Candidate)
open A81N11 (width)
open private Article169.A81N11.width_small from A81N11
open private Article169.B81N05.log_lower Article169.B81N05.scale_lower
  Article169.B81N05.disk Article169.B81N05.price from B81N05


theorem height_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) :
    Region81.height N (y^40 + 1) ≤ 60 * log y := by
  have hl := Article169.B81N05.log_lower hy
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have hN : 0 < log N := by linarith only [K15.huge hn]
  have hq := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hll := log_le_log hN (show log N ≤ 4*y by linarith only [hny,hy0])
  rw [log_mul (by norm_num) hy0.ne'] at hll
  have hc : log (A81N05.cutoff N) ≤ 15 * log y := by
    unfold A81N05.cutoff
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hll,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have ht : log (y^40 + 1 + 3) ≤ log (5*y^40) :=
    log_le_log (by positivity) (by linarith only [one_le_pow₀ hy1 (n:=40)])
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at ht
  apply max_le
  · rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hc,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)]
  · rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hq.ne']
    linarith only [hc,hl,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

/-- Six times the contour offset is still inside the Page strip. -/
theorem width_margin (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) :
    6 * width (100 * log y) ≤ Region81.width N (y^40 + 1) := by
  have h := height_bound hn hy hny
  have hr : 0 < Region81.height N (y^40 + 1) :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  have hl : 0 < log y := by linarith only [Article169.B81N05.log_lower hy]
  unfold width Region81.width
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,hl]

private lemma log_B_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    {t : ℝ} (ht : |t| ≤ y^40) :
    log (Bt p.1 t) ≤ 60 * log y := by
  have hc : (p.1:ℝ) ≤ A81N05.cutoff N := (mem_filter.mp hp).2
  have hv := Z_pos
  have hh := A81N05.Z_le
  have h1 : |t| + 3 ≤ y^40 + 1 + 3 := by linarith only [ht]
  refine le_trans (b := log (6 * A81N05.cutoff N * (y^40 + 1 + 3))) ?_
    ((le_max_right _ _).trans (height_bound hn hy hny))
  apply log_le_log (zero_lt_one.trans (one_lt_Bt _))
  unfold Bt
  calc
    _ ≤ 2 * A81N05.cutoff N * (y^40 + 1 + 3) * 3 := by
      have hq := A81N05.cutoff_ge hn
      gcongr
    _ = _ := by ring
/-- Zeros that are not Page candidates are separated from the whole
rectangle. For ordinates beyond T+1 use the imaginary part instead. -/
private lemma other_distance_aux {a : ℝ} (ha : a ≤ 1) (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) (hp : p ∈ low N N)
    (hs : 1 - 6 * width (100 * log y) + a ≤ s.re) (ht : |s.im| ≤ y^40)
    (hz : A81N05.Root p z) (hc : ¬ Candidate N p z) :
    a ≤ ‖s-z‖ := by
  by_cases ht' : |z.im| ≤ y^40 + 1
  · have h := le_of_not_gt (fun h => hc (Region81.strip hn hp hz ht' h))
    refine le_trans ?_ (Complex.re_le_norm (s-z))
    rw [Complex.sub_re]
    linarith only [hs,h,width_margin hn hy hny]
  · refine le_trans ?_ (Complex.abs_im_le_norm (s-z))
    rw [Complex.sub_im,abs_sub_comm]
    linarith only [ht,ht',abs_sub_abs_le_abs_sub z.im s.im,ha]
/-- Quantitative form, with a stronger cost than the y² contour allowance. -/
theorem derivative_wide (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - 2 * width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hd : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ y / 10000 := by
  have hχ := Page81.principal_excluded (mem_filter.mp hp).1
  have hw := (Article169.A81N11.width_small (Article169.B81N05.scale_lower hy)).1
  have hgap : ∀ z : ℂ, LFunction p.2 z = 0 → width (100 * log y) / 4 ≤ ‖s-z‖ := by
    intro z hz
    by_cases h : Candidate N p z
    · exact hd z h
    · exact other_distance_aux (by linarith only [(Article169.A81N11.width_small (Article169.B81N05.scale_lower hy)).2])
        hn hy hny hp (by linarith only [hs,hw]) ht (z:=z) ⟨inferInstance,hz⟩ h
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hgap s hz
    rw [sub_self,norm_zero] at h
    linarith only [hw,h]
  refine ⟨hne, (logDeriv_le_of_dist hχ s.im (Article169.B81N05.disk hy hs hu) hne
    (by positivity : 0 < width (100 * log y) / 4) (fun z hz _ => hgap z hz)).trans ?_⟩
  exact Article169.B81N05.price hy (one_le_log_Bt _) (log_B_bound hn hy hny hp ht)

/-- The standard contour, with its effective cost. -/
theorem derivative_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y)
    (hny : 0.25 * log N ≤ y) (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - width (100 * log y) ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ y^40)
    (hd : ∀ z : ℂ, Candidate N p z → width (100 * log y) / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ y / 10000 := by
  exact derivative_wide hn hy hny hp
    (by linarith only [hs,(Article169.A81N11.width_small (Article169.B81N05.scale_lower hy)).1]) hu ht hd

end PageStrip


open B81N09
open Line82 (ratio)

/-- Small derivative on the full rectangle away from the Page disk. -/
theorem strip (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - w X ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ T X)
    (hd : ∀ z, Page81.Candidate N p z → w X / 4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ ratio p s ≤ log X / 10000 :=
  derivative_bound hn (size hn hl) hl hp hs hu ht hd

/-- On the regular branch, even the interior has the derivative bound. -/
theorem regular_box (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z)
    (hs : s ∈ Rectangle ((a N p X : ℂ) - I*T X) ((b X : ℂ) + I*T X)) :
    LFunction p.2 s ≠ 0 ∧ ratio p s ≤ log X / 10000 := by
  have hy := size hn hl
  obtain ⟨l,u,t⟩ := Line82.box hy hs
  refine strip hn hl hp ((bounds N p hy).1.trans l) (u.trans (sides hy).2.1) t ?_
  intro z hz
  have hgap := (far_side hn hz (fun hh => h ⟨z,hh⟩)).2
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re]
  linarith only [l,hgap]


theorem left (hn : threshold ≤ N) (hlow : 0.25 * log N ≤ log X) (hp : p ∈ low N N) [NeZero p.1]
    (t : ℝ) (ht : |t| ≤ T X) :
    ratio p ((a N p X:ℂ) + t*I) ≤ log X / 10000 := by
  have hy := size hn hlow
  have h := bounds N p hy
  refine (strip hn hlow hp ?_ ?_ ?_
    (fun _ hz => left_gap hn hy hz t)).2
  · simpa [w,L] using h.1
  · simpa using h.2.2.2.le.trans (show (1:ℝ) ≤ 2 by norm_num)
  · simpa [T] using ht

theorem horizontal (hn : threshold ≤ N) (hlow : 0.25 * log N ≤ log X) (hp : p ∈ low N N) [NeZero p.1]
    (σ : ℝ) (hσ : a N p X ≤ σ) (hσ' : σ ≤ b X) :
    ratio p ((σ:ℂ) + (T X:ℂ)*I) ≤ log X / 10000 ∧
    ratio p ((σ:ℂ) + -(T X:ℂ)*I) ≤ log X / 10000 := by
  have hy := size hn hlow
  have ht : 0 ≤ T X := by linarith only [height_min hy]
  have hl := (bounds N p hy).1.trans hσ
  have hu := hσ'.trans (sides hy).2.1
  constructor
  · refine (strip hn hlow hp ?_ ?_ ?_
      (fun _ hz => (horizontal_gap hn hy hz σ).1)).2
    · simpa [w,L] using hl
    · simpa using hu
    · simp [abs_of_nonneg ht]
  rw [neg_mul,← sub_eq_add_neg]
  refine (strip hn hlow hp ?_ ?_ ?_
    (fun _ hz => (horizontal_gap hn hy hz σ).2)).2
  · simpa [w,L] using hl
  · simpa using hu
  · simp [abs_of_nonneg ht]


theorem right (hy : 10^38 ≤ log X) (p : Pair) [NeZero p.1] (t : ℝ) :
    ratio p ((b X:ℂ) + t*I) ≤ log X + 6 := by
  have hv : 0 < log X := by linarith only [hy]
  simpa only [b,one_div,ratio] using B81N04.right_linear p.2 hv t

#print axioms height_bound
#print axioms strip
#print axioms regular_box
#print axioms left
#print axioms horizontal
#print axioms right

/-- Keeping the linear estimates on both sides saves a full log power
compared with using a quadratic envelope on the entire contour. -/
theorem contour_price {u : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y)
    (hpow : X^u ≤ X/(y^40)^2) :
    1800 / (2 * π * (y^16)⁻¹) *
      (2 * Real.exp 1 * (y+6) * X / y^40 + 4 * π * (y/10000) * X^u +
        3 * Real.exp 1 * (y/10000) * X / (y^40)^2) ≤ 1562 * X / y^23 := by
  have h1 : 1 < y := by linarith only [hy]
  have h0 : 0 < y := by linarith only [h1]
  have ht : 100 ≤ y^40 := by
    exact le_trans (by linarith only [hy]) (le_self_pow₀ h1.le (by decide : 40 ≠ 0))
  have he : Real.exp 1 ≤ 2.719 := by linarith only [Real.exp_one_lt_d9]
  have hpi : π ≤ 4 := Real.pi_lt_four.le
  have hc : 1800 / (2 * π * (y^16)⁻¹) ≤ 287 * y^16 := by
    rw [div_le_iff₀ (by positivity)]
    have h : y^16 * (y^16)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    calc
      (1800:ℝ) ≤ 574 * π := by linarith only [Real.pi_gt_d2]
      _ = 287 * y^16 * (2 * π * (y^16)⁻¹) := by
        linear_combination -574 * π * h
  have hv : y+6 ≤ 1.0001*y := by linarith only [hy]
  calc
    _ ≤ 287 * y^16 * (2 * 2.719 * (1.0001*y) * X / y^40 +
        4 * 4 * (y/10000) * (X/(y^40)^2) + 3 * 2.719 * (y/10000) * X / (y^40)^2) := by
      refine mul_le_mul hc (add_le_add (add_le_add ?_ ?_) ?_) (by positivity) (by positivity)
      · gcongr
      · gcongr
      · gcongr
    _ = (287 * 2 * 2.719 * 1.0001 + (287 * (16 + 3 * 2.719) / 10000)/y^40) * X / y^23 := by
      field_simp
      ring
    _ ≤ 1562 * X / y^23 := by
      have hs : (287 * (16 + 3 * 2.719) / 10000)/y^40 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith only [ht])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hs]) hx.le) (by positivity)

open LeanLab.PNTPort LeanLab.PNTPort.PsiChi
open private Article169.A81N11.bump Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
  Article169.A81N11.supp Article169.A81N11.bump_mass from A81N11
open Prime82 (smooth residue)

/-- The regular rectangle has vanishing integral at every scale. -/
theorem regular_at (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (h : ¬ ∃ z, Near N p X z) :
    RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump δ X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) = 0 := by
  have hy := size hn hl
  have hh : HolomorphicOn (SmoothedChiIntegrand p.2 Article169.A81N11.bump δ X)
      (Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X)) := by
    intro s hs
    have l := (Line82.box hy hs).1
    exact (integrand_differentiableAt (Page81.principal_excluded (Finset.mem_filter.mp hp).1)
      Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp
      Article169.A81N11.bump_mass hx hd hd1
      (by linarith only [l,(bounds N p hy).2.2.1])
      (regular_box hn hl hp h hs).1).differentiableWithinAt
  exact HolomorphicOn.vanishesOnRectangle hh Set.Subset.rfl

theorem regular_integral (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    RectangleIntegral (integrand p X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) = 0 := by
  have he := (sides (size hn hl)).2.2
  exact regular_at hn hx hl hp he.1 (he.2.trans_lt (by norm_num)) h

private theorem contour (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {R : ℂ}
    (hrect : RectangleIntegral (integrand p X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
      -(2*π*I) * R) :
    ‖smooth p X + R‖ ≤ 1562 * X / log X ^ 23 := by
  have hy := size hn hl
  have hv : 0 < log X := by linarith only [hy]
  have hh := large hn hx hl
  have he := (sides hy).2.2
  obtain ⟨_,_,ha,hb⟩ := bounds N p hy
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  refine le_trans ?_ (contour_price hx hy (save N p hh hy))
  exact B81N11.contour_bound hc hh he.1 (he.2.trans_lt (by norm_num))
    (by linarith only [ha]) hb (by linarith only [height_min hy] : 1 ≤ T X)
    (by positivity : 0 ≤ log X + 6) (by positivity : 0 ≤ log X / 10000)
    hrect (right hy p) (left hn hl hp) (horizontal hn hl hp)

theorem regular_strong (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    ‖smooth p X‖ ≤ 1562 * X / log X ^ 23 := by
  simpa only [add_zero] using contour hn hx hl hp (R:=0)
    (by rw [mul_zero]; exact regular_integral hn hx hl hp h)

#print axioms contour_price
#print axioms regular_integral
#print axioms regular_strong

/-- A Page candidate is the only possible pole inside the box.
No distribution assumption or smaller conductor cutoff enters here. -/
private theorem candidate_in_box (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (hs : s ∈ Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X))
    (hs0 : LFunction p.2 s = 0) : Page81.Candidate N p s := by
  have hy := size hn hl
  obtain ⟨l,_,t⟩ := Line82.box hy hs
  have hm : 6*w X ≤ Region81.width N (T X + 1) := width_margin hn hy hl
  exact Region81.strip hn hp (show A81N05.Root p s from ⟨inferInstance,hs0⟩)
    (show |s.im| ≤ T X + 1 by linarith only [t])
    (by linarith only [l,(bounds N p hy).1,(widths hy).1,hm])

theorem shifted_at (hn : threshold ≤ N) (hx : 0 < X) (hscale : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hz : Near N p X z) :
    RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump δ X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
      -(2*π*I) * (B81N09.kernel δ z * (X:ℂ)^z) := by
  have hy := size hn hscale
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  obtain ⟨hl,_,ha,_⟩ := inside hn hy hz
  have hr : (z.re : ℂ) = z := by
    have h := (A81N05.real_box hn hz.1.1 hz.1.2.1 hz.1.2.2).1
    apply Complex.ext <;> simp [h]
  have u : ∀ s ∈ Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X),
      LFunction p.2 s = 0 → s = z.re := by
    intro s hs hs0
    rw [hr]
    exact (Page81.unique hn (candidate_in_box hn hscale hp hs hs0) hz.1).2
  have h2 : 0 < a N p X := lt_of_lt_of_le (by norm_num) (bounds N p hy).2.2.1
  have h3 : a N p X < z.re := by linarith only [hl,(widths hy).1]
  have h4 : 0 < T X := lt_trans (by norm_num) (height_min hy)
  have h := B81N07.rectangle hc hx hd hd1 h2 h3 ha h4
    (by rw [hr]; exact (B81N09.simple hn hz).1)
    (by rw [hr]; exact B81N05.candidate_deriv_ne hn hz.1) u
  rw [hr] at h
  exact h.trans (by unfold B81N09.kernel; ring)

theorem shifted (hn : threshold ≤ N) (hx : 0 < X) (hscale : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (hz : Near N p X z) :
    RectangleIntegral (integrand p X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
      -(2*π*I) * residue X z := by
  have he := (sides (size hn hscale)).2.2
  exact shifted_at hn hx hscale hp he.1 (he.2.trans_lt (by norm_num)) hz

theorem near_strong (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (hz : Near N p X z) :
    ‖smooth p X + residue X z‖ ≤ 1562 * X / log X ^ 23 :=
  contour hn hx hl hp (shifted hn hx hl hp hz)

theorem quarter (hn : threshold ≤ N) (hl : 0.41 * log N ≤ log X) :
    0.25 * log N ≤ log X := by linarith only [hl,K15.huge hn]

/-- Ordinary82.regular_sum away from the mesh, with the original low set,
Page cutoff and numerical target. No upper restriction on X is needed. -/
theorem regular_sum (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    ‖smooth p X‖ ≤ 0.1 * X / log X ^ 14 := by
  have hs := quarter hn hl
  have hy := size hn hs
  have hy1 : 1 ≤ log X := by linarith only [hy]
  have hy0 : 0 < log X := by linarith only [hy]
  refine (regular_strong hn hx hs hp h).trans (le_trans ?_ (B81N02.budget hx hy))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (1562:ℝ) ≤ 1801) hx.le)
    (pow_nonneg hy0.le 23)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hy1 (by decide)))

#print axioms shifted
#print axioms near_strong
#print axioms regular_sum

section Integrals
open Set Filter MeasureTheory
open Complex hiding log exp
open private Article169.A81N11.decay from A81N11
local notation "bump86" => Article169.A81N11.bump

/-- A bound for the actual truncated vertical integral, with no
regularity assumption on the zeros in the interior. -/
theorem left_integral (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    ‖VIntegral (integrand p X) (a N p X) (-T X) (T X)‖ ≤ 2.88 * X / log X ^ 63 := by


  have hy := size hn hl
  have hh := large hn hx hl
  have hy0 : 0 < log X := by linarith only [hy]
  let u := a N p X
  let H := T X
  let δ := ε X
  let M := log X / 10000
  let C : ℝ := 1800
  let f := integrand p X
  have hX0 := hx
  have hM : 0 < M := by unfold M; positivity
  have hC : 0 < C := by norm_num [C]
  have hT0 : 0 < H := lt_trans (by norm_num) (height_min hy)
  have hδ : 0 < δ := (sides hy).2.2.1
  have hσ₁ : 1/2 ≤ u := (by norm_num : (1:ℝ)/2 ≤ 5/6).trans (bounds N p hy).2.2.1
  have hσ₁1 : u < 1 := (bounds N p hy).2.2.2
  have hMel : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (Smooth1 bump86 δ x : ℂ)) s‖ ≤ C * (δ * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay hδ ((sides hy).2.2.2.trans_lt (by norm_num))
      (by linarith only [h1]) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  have hleft := left hn hl hp
  set KL := M * C * δ⁻¹ * 4 * X ^ u with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hleft' : ‖VIntegral f u (-H) H‖ ≤ KL * π := by
    simp only [VIntegral, norm_smul, Complex.norm_I, one_mul]
    have hb : ∀ᵐ t, t ∈ Ioc (-H) H → ‖f ((u : ℂ) + t * I)‖ ≤ KL * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t ht ↦ ?_
      have habs : |t| ≤ H := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h := integrand_norm_le p.2 hX0
        (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith)) (hleft t habs)
      rw [re_line] at h
      refine h.trans ?_
      have h4 := inv_normSq_le_one_add u t hσ₁
      have hk : 0 ≤ M * C * δ⁻¹ := by positivity
      have hXs : 0 ≤ X ^ u := by positivity
      rw [hKL, mul_inv]
      calc M * (C * (δ⁻¹ * (‖(u : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ u
          = M * C * δ⁻¹ * (‖(u : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ u := by ring
        _ ≤ M * C * δ⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ u := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-H) H :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  refine hleft'.trans ?_
  have hu : X^u ≤ X / H^2 := save N p hh hy
  calc
    _ ≤ M * C * δ⁻¹ * 4 * (X / H^2) * 4 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        Real.pi_lt_four.le Real.pi_pos.le (by positivity)
    _ = 2.88 * X / log X ^ 63 := by
      unfold M C δ ε H T
      field_simp
      ring


/-- Both horizontal integrals are estimated before combining them. -/
theorem horizontal_integral (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {r : ℝ} (hr : r = T X ∨ r = -T X) :
    ‖HIntegral (integrand p X) (a N p X) (b X) r‖ ≤ 0.108 * X / log X ^ 63 := by
  have hy := size hn hl
  have hh := large hn hx hl
  have hy0 : 0 < log X := by linarith only [hy]
  let u := a N p X
  let H := T X
  let δ := ε X
  let M := log X / 10000
  let C : ℝ := 1800
  let f := integrand p X
  have hX0 := hx
  have hM : 0 < M := by unfold M; positivity
  have hC : 0 < C := by norm_num [C]
  have hT0 : 0 < H := lt_trans (by norm_num) (height_min hy)
  have hδ : 0 < δ := (sides hy).2.2.1
  have hσ₁ : 1/2 ≤ u := (by norm_num : (1:ℝ)/2 ≤ 5/6).trans (bounds N p hy).2.2.1
  have hσ₁1 : u < 1 := (bounds N p hy).2.2.2
  have hMel : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (Smooth1 bump86 δ x : ℂ)) s‖ ≤ C * (δ * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay hδ ((sides hy).2.2.2.trans_lt (by norm_num))
      (by linarith only [h1]) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  let v := b X
  have hX1 : 1 ≤ X := by linarith only [hh]
  have hσ₀ : 1 < v := (sides hy).1
  have hσ₀2 : v ≤ 2 := (sides hy).2.1
  have hσ₁σ₀ : u ≤ v := hσ₁1.le.trans hσ₀.le
  have hXσ₀ : X ^ v = Real.exp 1 * X := rpow_sigma0 hh
  have hhor := horizontal hn hl hp
  set KH := M * C * δ⁻¹ * (H ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = H ∨ y = -H) → ‖HIntegral f u v y‖ ≤ KH * (1 / 5) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc u v, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (DirichletCharacter.LFunction p.2) ((x : ℂ) + y * I) /
          DirichletCharacter.LFunction p.2 ((x : ℂ) + y * I)‖ ≤ M := by
        rcases hy with rfl | rfl
        · exact (hhor x hx.1.le hx.2).1
        · have := (hhor x hx.1.le hx.2).2
          push_cast; exact this
      have h := integrand_norm_le p.2 hX0
        (hMel _ (by rw [re_line]; linarith [hx.1]) (by rw [re_line]; linarith [hx.2])) hM'
      rw [re_line] at h
      refine h.trans ?_
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact hT0.ne'; linarith]
      have h4 := inv_normSq_le_t x y hy0
      have hy2 : y ^ 2 = H ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [hy2] at h4
      have hXx : X ^ x ≤ Real.exp 1 * X := by
        rw [← hXσ₀]; exact Real.rpow_le_rpow_of_exponent_le hX1 hx.2
      have hk : 0 ≤ M * C * δ⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * (C * (δ⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * C * δ⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * C * δ⁻¹ * (1 / H ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have hsmall : (log X)⁻¹ ≤ 1/30 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [size hn hl])
    have hv : v = 1 + (log X)⁻¹ := rfl
    have hw : 5/6 ≤ u := (bounds N p (size hn hl)).2.2.1
    have : |v-u| ≤ 1/5 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσ₁σ₀)]
      linarith only [hv,hsmall,hw]
    exact mul_le_mul_of_nonneg_left this hKH0
  refine (hhor' r hr).trans ?_
  rw [hKH]
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  calc
    _ ≤ M * C * δ⁻¹ * (H ^ 2)⁻¹ * (3*X) * (1/5) := by gcongr
    _ = 0.108 * X / log X ^ 63 := by
      unfold M C δ ε H T
      field_simp
      ring

#print axioms left_integral
#print axioms horizontal_integral
end Integrals

section Truncated
open Complex hiding log exp

/-- For the truncated Perron integral the infinite right tails do not
occur. Pay for the three displaced sides only. -/
private theorem truncated (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {R : ℂ}
    (hrect : RectangleIntegral (integrand p X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
      -(2*π*I) * R) :
    ‖VIntegral (integrand p X) (b X) (-T X) (T X) + (2*π*I)*R‖ ≤
      3.096 * X / log X ^ 63 := by
  have heq : VIntegral (integrand p X) (b X) (-T X) (T X) + (2*π*I)*R =
      VIntegral (integrand p X) (a N p X) (-T X) (T X) -
      HIntegral (integrand p X) (a N p X) (b X) (-T X) +
      HIntegral (integrand p X) (a N p X) (b X) (T X) := by
    simp only [RectangleIntegral,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,
      mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
      zero_sub] at hrect
    linear_combination hrect
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (left_integral hn hx hl hp) (horizontal_integral hn hx hl hp (Or.inr rfl))))
    (horizontal_integral hn hx hl hp (Or.inl rfl))).trans_eq ?_)
  ring

theorem truncated_regular (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    ‖VIntegral (integrand p X) (b X) (-T X) (T X)‖ ≤ 3.096 * X / log X ^ 63 := by
  simpa only [mul_zero,add_zero] using truncated hn hx hl hp (R:=0)
    (by rw [mul_zero]; exact regular_integral hn hx hl hp h)

theorem truncated_near (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (hz : Near N p X z) :
    ‖VIntegral (integrand p X) (b X) (-T X) (T X) + (2*π*I)*Prime82.residue X z‖ ≤
      3.096 * X / log X ^ 63 :=
  truncated hn hx hl hp (shifted hn hx hl hp hz)

#print axioms truncated_regular
#print axioms truncated_near
end Truncated

/-! Balance the smoothing loss against the right tails. With the same
height y^40 and y = log X, widths c/y^20 give order X/y^19. -/
section Balanced
theorem power_gap (hx : 0 < X) (hy : 10^38 ≤ log X) : 6 * log X ^ 21 ≤ X := by
  have hh : 0 < log X := by linarith only [hy]
  have h := Real.pow_div_factorial_le_exp (log X) hh.le 22
  rw [Real.exp_log hx] at h
  norm_num [Nat.factorial] at h
  linarith only [h,hx,mul_le_mul_of_nonneg_right hy (show 0 ≤ log X ^ 21 by positivity)]

private theorem params {c : ℝ} (hx : 0 < X) (hy : 10^38 ≤ log X)
    (hc : 1 ≤ c) (hu : c ≤ 40) :
    0 < c / log X ^ 20 ∧ c / log X ^ 20 ≤ 1/2 ∧ 2 ≤ X * (c / log X ^ 20) := by
  have hh : 1 ≤ log X := by linarith only [hy]
  have hp : 0 < log X := by linarith only [hy]
  have hc0 : 0 < c := by linarith only [hc]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith only [hu,hy,le_self_pow₀ hh (by decide : 20 ≠ 0)]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [power_gap hx hy,pow_le_pow_right₀ hh (by decide : 20 ≤ 21),
    mul_le_mul_of_nonneg_left hc hx.le,show 0 ≤ log X ^ 20 by positivity]

def delta (X : ℝ) := 16 / log X ^ 20

/-- Reuse the linear price at the new smoothing width instead of
paying the quadratic derivative envelope. -/
private theorem price20 {u : ℝ} (hx : 0 < X) (hy : 10^38 ≤ log X)
    (hpow : X^u ≤ X / T X^2) :
    1800 / (2 * π * delta X) *
      (2 * Real.exp 1 * (log X+6) * X / T X + 4 * π * (log X/10000) * X^u +
        3 * Real.exp 1 * (log X/10000) * X / T X^2) ≤ 97.625 * X / log X ^ 19 := by
  have hy0 : 0 < log X := by linarith only [hy]
  have hc := mul_le_mul_of_nonneg_left (contour_price hx hy hpow)
    (show 0 ≤ log X ^ 4 / 16 by positivity)
  rw [← mul_assoc] at hc
  have h1 : log X ^ 4 / 16 * (1800 / (2 * π * (log X ^ 16)⁻¹)) =
      1800 / (2 * π * delta X) := by
    unfold delta
    field_simp
  rw [h1] at hc
  refine hc.trans_eq ?_
  field_simp
  norm_num

private theorem twist (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] {R : ℂ}
    (hrect : RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump (delta X) X)
      ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) = -(2*π*I) * R) :
    ‖BV.psiChi X p.2 + R‖ ≤ 181.625 * X / log X ^ 19 := by
  have hy := size hn hl
  have hv : 0 < log X := by linarith only [hy]
  have hh := large hn hx hl
  obtain ⟨hd,hu,hw⟩ := params (c:=16) hx hy (by norm_num) (by norm_num)
  obtain ⟨_,_,ha,hb⟩ := bounds N p hy
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  have hs := (B81N11.contour_bound hc hh hd (hu.trans_lt (by norm_num))
    (by linarith only [ha] : 1/2 ≤ a N p X) hb (by linarith only [height_min hy] : 1 ≤ T X)
    (by positivity : 0 ≤ log X + 6) (by positivity : 0 ≤ log X / 10000)
    hrect (right hy p) (left hn hl hp) (horizontal hn hl hp)).trans
      (price20 hx hy (save N p hh hy))
  have ht := B81N01.unsmooth_sharp p.2 hh.le hd hu hw
  refine le_trans ?_ ((add_le_add ht hs).trans_eq ?_)
  · let S := ∑' n : ℕ, p.2 (n : ZMod p.1) * ArithmeticFunction.vonMangoldt n *
      Smooth1 Article169.A81N11.bump (delta X) (n/X)
    rw [show BV.psiChi X p.2 + R = (BV.psiChi X p.2 - S) + (S+R) by ring]
    exact norm_add_le _ _
  field_simp
  norm_num

private theorem nonzero (hp : p ∈ low N N) : NeZero p.1 := by
  have hq := (in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  exact ⟨by omega⟩

theorem ordinary (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) (h : ¬ ∃ z, Near N p X z) :
    ‖BV.psiChi X p.2‖ ≤ 181.625 * X / log X ^ 19 := by
  let _ := nonzero hp
  obtain ⟨hd,hu,_⟩ := params (c:=16) hx (size hn hl) (by norm_num) (by norm_num)
  simpa only [add_zero] using twist hn hx hl hp (R:=0)
    (by rw [mul_zero]; exact regular_at hn hx hl hp hd (hu.trans_lt (by norm_num)) h)

/-- Approximation to the Page power even when the contour misses it. -/
theorem residue_power (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hz : Page81.Candidate N p z) :
    ‖(if Near N p X z then B81N09.kernel (delta X) z * (X:ℂ)^z else 0) -
      ((X:ℂ)^z / z)‖ ≤ 32 * X / log X ^ 20 := by
  have hy := size hn hl
  have hh := large hn hx hl
  obtain ⟨hi,hb,hu⟩ := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
  have hb0 : 0 < z.re := by linarith only [hb]
  have hy0 : 0 < log X := by linarith only [hy]
  have hy1 : 1 ≤ log X := by linarith only [hy]
  have hx1 : 1 ≤ X := by linarith only [hh]
  have heq : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  split
  · obtain ⟨hd,hd',_⟩ := params (c:=16) hx hy (by norm_num) (by norm_num)
    have hk : ‖B81N09.kernel (delta X) z - z⁻¹‖ ≤ 2 * delta X := by
      simpa only [heq] using (B81N09.kernel_error (δ:=delta X) hd hd' hb0 hu.le)
    rw [div_eq_inv_mul,← sub_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
    refine (mul_le_mul hk (Real.rpow_le_self_of_one_le hx1 hu.le)
      (by positivity) (by unfold delta; positivity)).trans_eq ?_
    unfold delta
    ring
  next h =>
    have hl' : z.re ≤ 1 - 3*w X/4 := le_of_not_gt fun e => h ⟨hz,e⟩
    have hs := (rpow_le_rpow_of_exponent_le hx1
      (show z.re ≤ 1 - w X/2 by linarith only [hl',(widths hy).1])).trans (save_half hh hy)
    rw [zero_sub,norm_neg,Prime82.match_power hn hz _ hx.le,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine le_trans (div_le_div₀ (by positivity) hs (by norm_num : (0:ℝ)<1/2) hb.le) ?_
    unfold T
    rw [← pow_mul]
    calc
      _ = 2 * X / log X ^ 80 := by field_simp
      _ ≤ 32 * X / log X ^ 20 := by gcongr <;> norm_num

/-- The character correction depends on the original Page problem, not X. -/
theorem secondary (hn : threshold ≤ N) (hx : 0 < X) (hl : 0.25 * log N ≤ log X)
    (hp : p ∈ low N N) (hz : Page81.Candidate N p z) :
    ‖BV.psiChi X p.2 + ((X:ℂ)^z / z)‖ ≤ 182 * X / log X ^ 19 := by
  let _ := nonzero hp
  have hy := size hn hl
  have hy0 : 0 < log X := by linarith only [hy]
  obtain ⟨hd,hu,_⟩ := params (c:=16) hx hy (by norm_num) (by norm_num)
  let R := if Near N p X z then B81N09.kernel (delta X) z * (X:ℂ)^z else 0
  have h : ‖BV.psiChi X p.2 + R‖ ≤ 181.625 * X / log X ^ 19 := by
    refine twist hn hx hl hp ?_
    unfold R
    split
    · next h => exact shifted_at hn hx hl hp hd (hu.trans_lt (by norm_num)) h
    next h =>
      rw [mul_zero]
      exact regular_at hn hx hl hp hd (hu.trans_lt (by norm_num)) (fun ht =>
        h ⟨hz,(B81N09.branch hn hz X).mp ht⟩)
  rw [show BV.psiChi X p.2 + ((X:ℂ)^z / z) =
    (BV.psiChi X p.2 + R) - (R - (X:ℂ)^z / z) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add h (residue_power hn hx hl hz)).trans ?_)
  field_simp
  linarith only [hy]

#print axioms ordinary
#print axioms residue_power
#print axioms secondary

section Principal
open Complex hiding log exp
open A81N11 (width derivative_strip)
open private Article169.B81N05.log_square from B81N05
open private Article169.A81N11.ht_mono Article169.A81N11.height Article169.A81N11.log_four Article169.A81N11.width_small Article169.A81N11.save Article169.A81N11.contour from A81N11
local notation "ζ" => riemannZeta
/-- Reprice the principal contour with a linear derivative bound and
width 38/y^20, so the principal term also saves nineteen powers. -/
theorem principal {X : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ Real.log X) :
    |Chebyshev.psi X - X| ≤ 2448 * X / Real.log X ^ 19 := by
  have hx0 : 0 < X := by linarith
  have hx3 : 3 < X := by linarith [Real.log_le_sub_one_of_pos hx0]
  let y := Real.log X
  let L := 100 * Real.log y
  let T := y^40
  let a := 1 - width L
  change 10^38 ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hlog : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    linarith [Real.exp_one_lt_d9]
  have hL : 1 ≤ L := by unfold L; linarith
  have hLp : 0 < L := by linarith
  have hw := Article169.A81N11.width_small hL
  have ha : 1/2 ≤ a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have ht : 3 < T := by unfold T; linarith [le_self_pow₀ hy1 (by decide : 40 ≠ 0)]
  have hs := Article169.A81N11.log_four hy
  have hw' : 1/y ≤ width L := by
    unfold width
    apply one_div_le_one_div_of_le (by positivity)
    unfold L
    nlinarith [mul_le_mul_of_nonneg_right hlog (by linarith : 0 ≤ Real.log y)]
  have ht' : ∀ s : ℂ, |s.im| ≤ T → 1000 * (2 * (|s.im| + 1) + 5)^2 ≤ Real.exp L :=
    fun s h ↦ Article169.A81N11.ht_mono (Article169.A81N11.height hy) (by positivity) (by unfold T at h; linarith)
  have hM : 3*10^8*L^2 + y ≤ 1.00003*y := by
    unfold L
    linarith only [Article169.B81N05.log_square hy]
  have hder : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → 1/y ≤ ‖s-1‖ →
      ‖deriv ζ s / ζ s‖ ≤ 1.00003*y := by
    intro s h1 h2 h3 h4
    have hn : s ≠ 1 := by
      intro h
      rw [h,sub_self,norm_zero] at h4
      exact (not_le.mpr (by positivity : 0 < 1/y)) h4
    refine (derivative_strip hL (ht' s h3) h1 h2 hn).2.trans (le_trans (add_le_add le_rfl ?_) hM)
    exact (one_div_le_one_div_of_le (by positivity : 0 < 1/y) h4).trans_eq (one_div_one_div _)
  obtain ⟨hd,hu,hw₀⟩ := params (c:=38) hx0 hy (by norm_num) (by norm_num)
  have hcost : 32*(38/y^20)*X*y + 46800*(1.00003*y)*(38/y^20)⁻¹*X/y^40 ≤
      2448 * X / y^19 := by
    field_simp
    norm_num
  refine le_trans ?_ hcost
  refine Article169.A81N11.contour hx3 hd hu hw₀ ht (by positivity) ha ha'
    (Article169.A81N11.save hx3 hy) ?_ ?_ ?_ ?_
  · intro s h1 h2 h3 hn
    exact (derivative_strip hL (ht' s h3) h1 h2 hn).1
  · let b := 1 + y⁻¹
    have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
    have hb' : b ≤ 2 := by unfold b; linarith [inv_le_one_of_one_le₀ hy1]
    apply hder (s := b)
    · rw [ofReal_re];linarith
    · rwa [ofReal_re]
    · rw [ofReal_im,abs_zero];linarith
    · apply le_trans _ (Complex.re_le_norm _)
      rw [sub_re,ofReal_re,one_re,one_div]
      unfold b
      linarith
  · intro t hh
    apply hder (s := a + t * I) (by simp) (by simp;linarith) (by simpa using hh)
    apply hw'.trans
    apply le_trans _ (abs_re_le_norm _)
    simp only [sub_re,one_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_zero]
    rw [abs_of_neg (by linarith : a-1 < 0)]
    unfold a
    linarith
  · intro σ h1 h2
    apply hder (s := σ + T * I) (by simpa using h1) (by simpa using h2)
      (by simp [abs_of_pos (by linarith : 0 < T)])
    apply hw'.trans
    apply le_trans _ (abs_im_le_norm _)
    simp [abs_of_pos (by linarith : 0 < T)]
    linarith

#print axioms principal
end Principal
end Balanced

section AP
open Finset Wider51
variable {m q : ℕ} {M : Choice81.Model}

private theorem sample_pos (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log m) :
    0 < (m:ℝ) := by
  have hy := size hn hl
  apply Nat.cast_pos.mpr
  by_contra! h
  have : m = 0 := by omega
  rw [this,Nat.cast_zero,log_zero] at hy
  norm_num at hy

/-- No hypothesis on which branch of the Page alternative occurs. -/
theorem project (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) (hp : p ∈ low N N) :
    |proj m N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0)| ≤
      182 * m / log m ^ 19 := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have h0 : 0 < log m := by linarith only [hy]
  refine B81N13.projection hn he hp hm (fun _ hz => secondary hn hx hl hp hz) ?_
  intro h
  refine (ordinary hn hx hl hp (fun ⟨z,hz⟩ => h ⟨z,hz.1⟩)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx.le) (by positivity)

private theorem bad_small (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log m) (hq : q ∈ slice N) :
    BV.psiBad m q ≤ 6 * (log m)^2 := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have h0 : 0 < log m := by linarith only [hy]
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hd : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h5 : log q / log 2 ≤ 6 * log m := by
    rw [div_le_iff₀ hd]
    linarith only [h4,hl,h0,mul_le_mul_of_nonneg_left log_two_gt_d9.le h0.le]
  refine (BV.psiBad_le (by linarith only [large hn hx hl] : (1:ℝ) ≤ m) h1).trans
    ((mul_le_mul_of_nonneg_right h5 h0.le).trans ?_)
  exact le_of_eq (by ring)

theorem induction (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log m) (hq : q ∈ slice N) :
    BV.psiBad m q ≤ (m:ℝ) / log m ^ 19 := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have h0 : 0 < log m := by linarith only [hy]
  refine (bad_small hn hl hq).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [power_gap hx hy]

/-- Only one slot in the totient average pays for the principal term. -/
theorem ap_sharp (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7) :
    Correct80.dist N M.b M.f m q ≤
      (183 + 2266 / (q.totient:ℝ)) * m / log m ^ 19 := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  have hs := B81N12.sum_bound (M:=M) hq (fun p hp =>
    project hn he hm hl (B81N12.packet_low hq hb hp))
  have hz := principal (by linarith only [large hn hx hl] : (2:ℝ) ≤ m) hy
  refine (B81N12.ap_signed hn he hm hq m).trans ((add_le_add (induction hn hl hq)
    (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hz hs)) ht.le)).trans_eq ?_)
  have hnz := ht.ne'
  field_simp
  ring

#print axioms project
#print axioms induction
#print axioms ap_sharp

theorem ap (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N) :
    Correct80.dist N M.b M.f m q ≤ 2449 * m / log m ^ 19 := by
  have hq1 : (1:ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  have h0 : 0 < log m := by linarith only [size hn hl]
  have h := div_le_self (by norm_num : (0:ℝ) ≤ 2266) hq1
  refine (ap_sharp hn he hm hl hq hb).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h]) (Nat.cast_nonneg _)) (by positivity)

open private Article169.A81N12.induced from A81N12
open A81N12 (mass lower cut high tail)
open Correct80 (adjust correction dist)

theorem low_sum (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) :
    ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ *
      |cut N m (A81N05.cutoff N) q - correction M.b (M.f m) q| ≤
      0.324021 * log N * (9800 * A81N05.cutoff N * m / log m ^ 19) := by
  have hc := A81N05.cutoff_ge hn
  have hB : 0 ≤ A81N05.cutoff N := zero_le_one.trans hc
  have h0 : 0 < log m := by linarith only [size hn hl]
  have hb : M.b ∈ lower N (A81N05.cutoff N) := by
    refine mem_filter.mpr ⟨B81N12.conductor_mem hn hm,?_⟩
    rcases hm with ⟨_,rfl⟩|⟨p,z,h,rfl⟩
    · simpa [Choice81.plain] using hc
    exact (mem_filter.mp (mem_filter.mp h.1).1).2
  have hs := A81N12.of_pointwise (N:=N) (b:=M.b) (f:=M.f) (m:=m)
    hB (by positivity : 0 ≤ 2449 * (m:ℝ) / log m ^ 19)
    (fun q hq => ap hn he hm hl (mem_filter.mp hq).1 (mem_filter.mp hq).2)
  have hr := Article169.A81N12.induced hB (by positivity : 0 ≤ (m:ℝ) / log m ^ 19)
    hs (fun q hq => induction hn hl (mem_filter.mp hq).1)
  refine (A81N12.low hb hn he hc).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact hr.trans_eq (by ring)

/-- Level chosen at m. The Page cutoff in the character sum remains at N. -/
def level (m : ℕ) := ⌊√(m:ℝ) / (1000 * A81N05.cutoff m)⌋₊
def rangeQ (N m : ℕ) := (slice N).filter fun q => q ≤ level m

private def part (N m : ℕ) (p : Pair) :=
  if p.1 ≤ level m then A81N12.tail N m (A81N05.cutoff N) p else 0

private theorem part_nn (N m : ℕ) (p : Pair) : 0 ≤ part N m p :=
  ite_nonneg (A81N12.tail_nn _ _ _ _) le_rfl

private theorem high_sum (hx : 0 < (m:ℝ)) (hmn : m ≤ N) :
    ∑ p ∈ active N, part N m p / p.1.totient ≤ high m (A81N05.cutoff m) := by
  have hc : A81N05.cutoff m ≤ A81N05.cutoff N := by
    unfold A81N05.cutoff
    gcongr
  let P := fun p : Pair => p.1 ≤ level m ∧ A81N05.cutoff N < (p.1:ℝ)
  have hs : (active N).filter P ⊆ (BV.primSigma (level m)).filter
      (fun p => A81N05.cutoff m < p.1) := by
    intro p hp
    obtain ⟨ha,hq,hh⟩ := mem_filter.mp hp
    obtain ⟨h1,_,h3⟩ := in_packet.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨(mem_filter.mp (in_packet.mpr
      ⟨h1,hq,h3⟩ : p ∈ packet (level m))).1,hc.trans_lt hh⟩
  rw [← sum_filter_add_sum_filter_not (active N) P]
  have hz : ∑ p ∈ (active N).filter (fun p => ¬ P p),
      part N m p / p.1.totient = 0 := by
    refine sum_eq_zero fun p hp => ?_
    by_cases h : p.1 ≤ level m
    · have hh := le_of_not_gt fun ht => (mem_filter.mp hp).2 ⟨h,ht⟩
      simp [part,h,A81N12.tail,hh]
    simp [part,h]
  rw [hz,add_zero]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun p : Pair => ‖BV.psiChi m p.2‖ / p.1.totient) hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
  rw [part,ite_eq_left h1,A81N12.tail,ite_eq_right (not_le.mpr h2)]
  exact div_le_div_of_nonneg_right (abs_proj m N p) (Nat.cast_nonneg _)

theorem main_sum (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) (hmn : m ≤ N) :
    ∑ q ∈ rangeQ N m, dist N M.b M.f m q ≤
      (∑ q ∈ rangeQ N m, BV.psiBad m q) + 0.324021 * log N *
      (9800 * A81N05.cutoff N * m / log m ^ 19 +
        25000 * log m ^ 4 * ((m:ℝ)/A81N05.cutoff m)) := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have hB : 1 ≤ A81N05.cutoff m :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [hy]))
  have hf := (weight_sum hn he _ (part_nn N m)).trans
    (mul_le_mul_of_nonneg_left ((high_sum hx hmn).trans (A81N12.high_bound
      (by linarith only [large hn hx hl]) hy hB le_rfl)) (by positivity))
  rw [mul_add (0.324021 * log N)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (low_sum hn he hm hl) hf))
  rw [← sum_add_distrib]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (show rangeQ N m ⊆ slice N from filter_subset _ _) ?_))
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hs,hq⟩ := mem_filter.mp hq
    have eq : (∑ p ∈ atMod (capN N) q, part N m p) =
        ∑ p ∈ atMod (capN N) q, A81N12.tail N m (A81N05.cutoff N) p := by
      exact sum_congr rfl fun p hp => ite_eq_left ((Nat.le_of_dvd
        (mem_Icc.mp (mem_filter.mp hs).1).1 (mem_filter.mp hp).2).trans hq)
    rw [eq]
    exact A81N12.point hs m M.b (M.f m)
  intro q _ _
  have hnn : 0 ≤ ∑ p ∈ atMod (capN N) q, part N m p := sum_nonneg fun p _ => part_nn _ _ _
  positivity

#print axioms low_sum
#print axioms main_sum

private theorem bad_sum (hn : threshold ≤ N) (hl : 0.25 * log N ≤ log m) :
    (∑ q ∈ rangeQ N m, BV.psiBad m q) ≤ (1/10^30) * m / log m ^ 2 := by
  have hx := sample_pos hn hl
  have hy := size hn hl
  have h1 : 1 ≤ log m := by linarith only [hy]
  have h0 : 0 < log m := by linarith only [hy]
  have hc : (rangeQ N m).card ≤ level m := by
    refine le_trans (card_le_card (t:=Icc 1 (level m)) ?_) (by simp)
    exact fun q hq => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1,
      (mem_filter.mp hq).2⟩
  have hcc : ((rangeQ N m).card:ℝ) ≤ m / (1000 * (10^30 * log m ^ 7)) := by
    refine le_trans (Nat.cast_le.mpr hc) ?_
    unfold level A81N05.cutoff
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_right (rpow_le_self_of_one_le (by linarith only [large hn hx hl]) (by norm_num))
      (by positivity)
  refine (sum_le_sum (s:=rangeQ N m) fun q hq => bad_small hn hl (mem_filter.mp hq).1).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcc (by positivity : 0 ≤ 6 * log m ^ 2)).trans ?_
  field_simp
  linarith only [one_le_pow₀ (n:=3) h1]

private theorem scalar {x L : ℝ} (hx : 0 < x) (hy : 10^38 ≤ y)
    (hL : 0 ≤ L) (hl : 0.25*L ≤ y) :
    (1/10^30)*x/y^2 + 0.324021 * L *
      (9800 * (10^30 * L^7) * x / y^19 + 25000 * y^4 * (x/(10^30*y^7))) ≤
      (33/10^27) * x / y^2 := by
  have h1 : 1 ≤ y := by linarith only [hy]
  have h0 : 0 < y := by linarith only [hy]
  have hL' : L ≤ 4*y := by linarith only [hl]
  have hm : 9800 * (10^30 * L^7) * x / y^19 ≤ (1/10^30)*x / y^3 := by
    have h9 : (10^38:ℝ)^2 ≤ y^9 := (pow_le_pow_left₀ (by norm_num) hy 2).trans
      (pow_le_pow_right₀ h1 (by decide))
    calc
      _ ≤ 9800 * (10^30 * (4*y)^7) * x / y^19 := by gcongr
      _ ≤ _ := by
        field_simp
        linarith only [h9]
  calc
    _ ≤ (1/10^30)*x/y^2 + 0.324021 * (4*y) *
        ((1/10^30)*x / y^3 + 25000*y^4*(x/(10^30*y^7))) := by gcongr
    _ ≤ _ := by
      field_simp
      norm_num

/-- A scale-dependent BV bound under the N-level Page choice, including
all coprime moduli in the original slice up to sqrt(m)/(10^33 log^7 m). -/
theorem bv (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.25 * log N ≤ log m) (hmn : m ≤ N) :
    ∑ q ∈ rangeQ N m, dist N M.b M.f m q ≤ (33/10^27) * m / log m ^ 2 :=
  (main_sum hn he hm hl hmn).trans ((add_le_add (bad_sum hn hl) le_rfl).trans
    (scalar (sample_pos hn hl) (size hn hl) (log_natCast_nonneg N) hl))

#print axioms bv

theorem coverage (hn : threshold ≤ N) (hmn : m ≤ N) (hlog : 0.99999 * log N ≤ log m) :
    rangeQ N m = slice N := by
  have hl := Sector.at_tower hn
  have hx0 := sample_pos (m:=m) hn (by linarith only [hl,hlog])
  have hx : (m:ℝ) ≤ N := Nat.cast_le.mpr hmn
  have hN := hx0.trans_le hx
  have hx1 : 0 < log m := by linarith only [hlog,hl]
  have hc : capN N ≤ level m := by
    unfold level A81N05.cutoff
    rw [show 1000 * (10^30 * log m ^ 7) = 10^33 * log m ^ 7 by ring]
    apply Nat.floor_mono
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hN,
      log_div (by positivity) (by positivity),log_sqrt hx0.le,
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    have h1 := log_le_log hx1 ((log_le_log hx0 hx).trans (show log N ≤ 1+log N by linarith))
    linarith only [h1,hl,hlog,Sector.log_cut hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  exact filter_true_of_mem fun _ hq => (mem_Icc.mp (mem_filter.mp hq).1).2.trans hc

/-- In particular, for a terminal sample there is no restriction left
on the original modulus slice. The estimate is simultaneous in m. -/
theorem terminal (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hl : 0.99999 * log N ≤ log m) (hmn : m ≤ N) :
    Modal79.discrepancy N M.b M.f m ≤ (33/10^27) * m / log m ^ 2 := by
  have h := bv (m:=m) hn he hm (by linarith only [hl,K15.huge hn]) hmn
  rw [coverage hn hmn hl] at h
  have key (q : ℕ) : Modal79.target M.b M.f m q =
      ((m:ℝ) + correction M.b (M.f m) q) / q.totient := by
    unfold Modal79.target Bias79.bias Correct80.correction
    split <;> simp [add_div]
  unfold Modal79.discrepancy
  simp only [key]
  exact h

theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    ∃ M : Choice81.Model, Choice81.Valid N M ∧
      ∀ m : ℕ, 0.41 * log N ≤ log m → m ≤ N →
      ∑ q ∈ rangeQ N m, dist N M.b M.f m q ≤ (33/10^27) * m / log m ^ 2 := by
  obtain ⟨M,hm,_⟩ := Choice81.canonical hn
  exact ⟨M,hm,fun _ hl hmn => bv hn he hm (quarter hn hl) hmn⟩

#print axioms terminal
#print axioms simultaneous
end AP

open Finset Modal79 Abel54 Pool54 Charge55
open private Article169.A77N12.cn from A77N12
variable {m : ℕ} {M : Choice81.Model}

theorem after_cut (hn : threshold ≤ N) (hm : A77N12.cutoff N 0.000001 < m) :
    0.99999 * log N ≤ log m := by
  have ht := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [ht]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  unfold A77N12.cutoff at hm
  have h := log_le_log (by positivity) hm.le
  rw [log_div (by positivity) hp.ne',log_mul (by norm_num) hN.ne'] at h
  have hv := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.000001 by norm_num)
  linarith only [h,hv,ht,Sector.log_cut ht,log_le_log hp (show log N ≤ 1+log N by linarith)]

theorem late (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hm : A77N12.cutoff N 0.000001 < m) (hu : m ≤ N) :
    discrepancy N M.b M.f m ≤ 1/10^20 * H N := by
  have ht := after_cut hn hm
  have hp : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (terminal hn he hv ht hu).trans ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) ht 2)) ?_
  unfold H
  field_simp
  linarith only [(Nat.cast_le.mpr hu : (m:ℝ) ≤ N),
    mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem bias (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M) :
    Bias79.error N M.b (amplitude N (Modal79.cut N M.f)) ≤
      0.00000087100000000003 * H N := by
  have hp := P13.hpos (above hn)
  have hs : A77N12.middle N 0.000001 ⊆ cuts N := fun _ h =>
    (mem_sdiff.mp (mem_erase.mp h).2).1
  have hd := (sum_le_sum_of_subset_of_nonneg (f:=diff N) hs
    (fun _ h _ => Abel54.pos h)).trans (small_mass N)
  have hm := sum_le_sum (s:=A77N12.middle N 0.000001) fun m h =>
    mul_le_mul_of_nonneg_left (late hn he hv ((A77N12.middle_spec _).mp h).2.2
      ((cut_bounds (hs h)).2.trans (Nat.sub_le _ _))) (Abel54.pos (hs h))
  rw [← sum_mul] at hm
  have hb := hm.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hc := A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)
  have ht := late hn he hv hc (Nat.sub_le _ _)
  have hl : 1 ≤ log (N-2:ℕ) := by linarith only [after_cut hn hc,Sector.at_tower hn]
  have h0 : 0 ≤ discrepancy N M.b M.f (N-2) := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Modal79.split hn he M.b M.f,hb,ht,div_le_self h0 hl,hp]

#print axioms late
#print axioms bias
end Article169.A86N12
