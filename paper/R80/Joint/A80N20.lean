import Window79
import A79N20

/-! Same signed anchor receipts, two decompositions. The old low cut
is refunded only on the complement of the selected eleventh band.
For bands 3–11 the pair minorant keeps both chord corrections and the
quadratic remainder of the tangent. The anchor correction uses nested
interior intervals. The second correction leaves a positive quadratic
coefficient, priced via a reciprocal-prime concentration bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A80N20
open Finset Sift Base57 BQ16 Anchor57 Charge55
open A79N04.Estimate (signedPick reserveAt signedAt mult unused rowPay zone hitsA selected newFee)
variable {N p i q : ℕ} {z : ℕ × ℕ}

theorem same_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    A79N20.pairRow N p + A79N20.localGain N p + A79N20.reserve N p =
      signedAt N p + reserveAt N p := by
  rw [A79N04.Estimate.row_exact hn,A79N20.reserve,A79N20.returned]
  by_cases h : countAt N p 0 = 0
  · rw [ite_eq_left h,A79N04.refundAt,ite_eq_left h]
    ring
  rw [ite_eq_right h]
  linarith only [A79N04.cancel hn hp h]

theorem overlap (hn : threshold ≤ N) :
    A79N20.earned N + A79N20.extra N + A79N20.ordered N + A79N20.saved N =
      signedPick N + A79N04.reserve N := by
  have h := sum_congr (s₁:=V20.survivors N) rfl (fun _ hp => same_row hn hp)
  simp only [sum_add_distrib] at h
  unfold A79N20.earned A79N20.extra A79N20.saved signedPick A79N04.reserve
  linarith only [h]

section Distribution
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.R66A14.ap from R66A14
variable {m c R t : ℝ}

/-- A convenient radius that only uses rational operations.
A quadratic lower bound for exp controls every smaller radius. -/
private theorem log_cap (hm : 0 ≤ m) (hr : 0 ≤ R) (hc : 0.01 ≤ c-R)
    (he : R * (2 + m^2/2) = c*m) (hl : 0 ≤ t) (hu : t ≤ 1) :
    Real.log ((c + t*R)/(c - t*R)) ≤ t*m := by
  have h0 := mul_nonneg hl hr
  have h1 : t*R ≤ R := mul_le_of_le_one_left hr hu
  have hp : 0 < c - t*R := by linarith only [hc,h1]
  have hp' : 0 < c + t*R := by linarith only [hc,hr,h0]
  have hx := mul_nonneg hl hm
  rw [Real.log_le_iff_le_exp (div_pos hp' hp)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx 3)
  rw [div_le_iff₀ hp]
  norm_num [sum_range_succ,Nat.factorial]
  have hh : (t*m)^2 ≤ m^2 := pow_le_pow_left₀ hx (mul_le_of_le_one_left hm hu) 2
  have a := congrArg (fun u : ℝ => t*u) he
  have b := congrArg (fun u : ℝ => t*t*m*u) he
  linarith only [a,b,mul_le_mul_of_nonneg_left hh h0,mul_nonneg h0 (mul_nonneg hx (sq_nonneg m))]

private theorem outside_mass (hn : threshold ≤ N) (hi : i < 16)
    (hm : 0 ≤ m) (hr : 0 ≤ R) (hc : 0.01 ≤ c-R)
    (he : R * (2 + m^2/2) = c*m) (hl : 0 ≤ t) (hu : t ≤ 1)
    (hw : m + 1/10^12 ≤ (BL09.width i : ℝ) - 2/10^9) :
    (1-t) * m ≤ ∑ q ∈ J12a.band N i, if t*R ≤ |V04.size N q - c| then Z13.a q else 0 := by
  let S := (J12a.band N i).filter fun q => ¬ t*R ≤ |V04.size N q - c|
  have hsub : S ⊆ primes (Cut.z N (c+t*R)) \ primes (Cut.z N (c-t*R)) := by
    intro q hq
    obtain ⟨hb,hd⟩ := mem_filter.mp hq
    have hp := (Prime55.facts hn (mem_filter.mp hb).1).1
    obtain ⟨ha,hb'⟩ := abs_lt.mp (lt_of_not_ge hd)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Article169.BP11.cut_iff hn hp).mpr (by linarith only [hb'])),hp⟩,?_⟩
    intro hq'
    have hlt := (Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp hq').1)
    linarith only [ha,hlt]
  have hmass : ∑ q ∈ S, Z13.a q ≤ t*m + 1/10^12 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
    · intro q hq _
      have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    have h1 := mul_le_of_le_one_left hr hu
    have h2 := mul_nonneg hl hr
    exact (BL09.interval_sharp hn (by linarith only [hc,h1] : 0.01 ≤ c-t*R)
      (by linarith only [h2] : c-t*R ≤ c+t*R)).trans
      (add_le_add (log_cap hm hr hc he hl hu) le_rfl)
  have full : m + 1/10^12 ≤ ∑ q ∈ J12a.band N i, Z13.a q := hw.trans (BD11.band_numeric hn hi)
  rw [← sum_filter_add_sum_filter_not _ (fun q => t*R ≤ |V04.size N q - c|)] at full
  rw [← sum_filter]
  unfold S at hmass
  linarith only [full,hmass]

private theorem grid_sum (n : ℕ) :
    (∑ k ∈ range n, (2*(k:ℝ)+1)) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

private def rad (k : ℕ) := ((k:ℝ)+1)/10000
private def inc (R : ℝ) (k : ℕ) := (2*(k:ℝ)+1)*(R/10000)^2

private theorem step_lower (x : ℝ) (hr : 0 ≤ R) (n : ℕ) :
    (∑ k ∈ range n, if rad k*R ≤ |x| then inc R k else 0) ≤ x^2 := by
  induction n with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    by_cases h : rad n*R ≤ |x|
    · have hu := sum_le_sum (s:=range (n+1))
        (f:=fun k => if rad k*R ≤ |x| then inc R k else 0) (g:=inc R)
        (fun k _ => by split; exact le_rfl; unfold inc; positivity)
      refine hu.trans ?_
      simp only [inc,← sum_mul,grid_sum,Nat.cast_add,Nat.cast_one]
      have hp := pow_le_pow_left₀ (show 0 ≤ rad n * R by unfold rad; positivity) h 2
      rw [sq_abs] at hp
      unfold rad at hp
      linarith only [hp]
    rw [sum_range_succ,ite_eq_right h,add_zero]
    exact ih

private theorem layers_sum (m R : ℝ) (n : ℕ) :
    (∑ k ∈ range n, inc R k * ((1-rad k) * m)) =
      (R/10000)^2 * m * ((n:ℝ)^2 - n*((n:ℝ)+1)*(4*(n:ℝ)-1)/60000) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,inc,rad]
    ring

/-- No additional sieve cost. The reciprocal mass outside 10000 nested
central intervals controls the full quadratic defect of a tangent. -/
theorem variance (hn : threshold ≤ N) (hi : i < 16)
    (hm : 0 ≤ m) (hr : 0 ≤ R) (hc : 0.01 ≤ c-R)
    (he : R * (2 + m^2/2) = c*m)
    (hw : m + 1/10^12 ≤ (BL09.width i : ℝ) - 2/10^9) :
    0.333283335 * m * R^2 ≤ ∑ q ∈ J12a.band N i, (V04.size N q - c)^2 * Z13.a q := by
  have h (k : ℕ) (hk : k ∈ range 10000) := by
    have h1 : rad k ≤ 1 := by
      have ht : (k:ℝ) + 1 ≤ 10000 := by exact_mod_cast (mem_range.mp hk : k+1 ≤ 10000)
      unfold rad
      linarith only [ht]
    exact mul_le_mul_of_nonneg_left
      (outside_mass hn hi hm hr hc he (by unfold rad; positivity : 0 ≤ rad k) h1 hw)
      (show 0 ≤ inc R k by unfold inc; positivity)
  have hs := sum_le_sum h
  rw [layers_sum] at hs
  simp only [mul_sum,mul_ite,mul_zero] at hs
  rw [sum_comm] at hs
  refine le_trans (le_trans (le_of_eq ?_) hs) (sum_le_sum fun q hq => ?_)
  · push_cast
    ring
  have hp := mul_le_mul_of_nonneg_right (step_lower (V04.size N q - c) hr 10000)
    (Article169.R66A14.ap hq)
  simpa only [sum_mul,ite_mul,zero_mul] using hp

end Distribution

#print axioms overlap
#print axioms variance

section Quadratic
open private Article169.R66A14.ap from R66A14

private def minWt (i : ℕ) := BL09.width i - 3/10^9
private def spread (i : ℕ) (c : ℚ) := c*minWt i/(2+(minWt i)^2/2)
private def defect (i : ℕ) (c : ℚ) := 0.333283335 * minWt i * (spread i c)^2

private theorem square_sum (hn : threshold ≤ N) (hi : i < 16) {c : ℚ}
    (hm : 0 ≤ minWt i) (hr : 0 ≤ spread i c) (hc : 0.01 ≤ c - spread i c) :
    (defect i c : ℝ) ≤ ∑ q ∈ J12a.band N i, (V04.size N q - c)^2 * Z13.a q := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hh
  unfold defect
  push_cast
  refine variance hn hi (Rat.cast_nonneg.mpr hm) (Rat.cast_nonneg.mpr hr) hh ?_ ?_
  · unfold spread
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  unfold minWt
  push_cast
  linarith

/-- Keep the quadratic term in the product of the payment and the
affine minorant. 'gain' is the variance times the lower slope. -/
private theorem weighted (hn : threshold ≤ N) (hi : i < 16)
    (a b f g e l k w : ℚ)
    (hm : 0 ≤ minWt i) (hr : 0 ≤ spread i (e-g)) (hc : 0.01 ≤ e-g-spread i (e-g))
    (hb : 0 ≤ (b:ℝ) - f*(k:ℝ)) (hv : 0 ≤ ((f+g)*(a+b*g)+f*k*g*(w-g):ℚ))
    (hd : 0 ≤ (a:ℝ) + b * ((f:ℝ) + 2*(g:ℝ)) + (f:ℝ)*k*((w:ℝ)-2*g))
    (hl : (l:ℝ) ≤ ∑ q ∈ J12a.band N i, Z13.a q)
    (hg : (g:ℝ) * (∑ q ∈ J12a.band N i, Z13.a q) ≤
      ∑ q ∈ J12a.band N i, ((e:ℝ) - V04.size N q) * Z13.a q)
    (hk : 0 ≤ (k:ℝ))
    (hpos : ∀ q ∈ J12a.band N i, 0 ≤ Z13.a q)
    (hwidth : ∀ q ∈ J12a.band N i, (e:ℝ) - V04.size N q ≤ (w:ℝ))
    (he : ∀ q ∈ J12a.band N i, pay N q = (f:ℝ) + ((e:ℝ) - V04.size N q)) :
    ((l * ((f+g)*(a+b*g)+f*k*g*(w-g)) + (b-f*k) * defect i (e-g) : ℚ) : ℝ) ≤
      ∑ q ∈ J12a.band N i, pay N q * ((a:ℝ) + b * ((e:ℝ) - V04.size N q) +
        (k:ℝ)*((e:ℝ) - V04.size N q)*((w:ℝ) - ((e:ℝ) - V04.size N q))) * Z13.a q := by
  let d : ℝ := a + b * ((f:ℝ) + 2*(g:ℝ)) + (f:ℝ)*k*((w:ℝ)-2*g)
  let u : ℝ := ((f:ℝ) + g) * ((a:ℝ) + b * (g:ℝ)) + (f:ℝ)*k*g*((w:ℝ)-g)
  have hv' : 0 ≤ u := by
    have hx := (Rat.cast_nonneg (K:=ℝ)).mpr hv
    push_cast at hx
    exact hx
  have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ d from hd)
  have h2 := mul_le_mul_of_nonneg_right hl hv'
  have h3 := mul_le_mul_of_nonneg_left (square_sum hn hi hm hr hc) hb
  rw [Rat.cast_sub] at h3
  have hrow : (∑ q ∈ J12a.band N i, pay N q * ((a:ℝ) + b * ((e:ℝ) - V04.size N q) +
        (k:ℝ)*((e:ℝ) - V04.size N q)*((w:ℝ) - ((e:ℝ) - V04.size N q))) * Z13.a q) ≥
      (∑ q ∈ J12a.band N i, Z13.a q) * u +
      d * ((∑ q ∈ J12a.band N i, ((e:ℝ) - V04.size N q) * Z13.a q) -
        (g:ℝ) * (∑ q ∈ J12a.band N i, Z13.a q)) +
      ((b:ℝ)-f*(k:ℝ)) * (∑ q ∈ J12a.band N i, (V04.size N q - ((e:ℝ) - g))^2 * Z13.a q) := by
    simp only [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [he q hq]
    unfold u d
    have hrem := mul_nonneg (mul_nonneg (mul_nonneg hk
      (sq_nonneg ((e:ℝ) - V04.size N q))) (sub_nonneg.mpr (hwidth q hq))) (hpos q hq)
    linarith only [hrem]
  refine le_trans ?_ hrow
  push_cast
  unfold u at *
  linarith only [h1,h2,h3]

end Quadratic
#print axioms weighted
section Bend
open GoldbachBelowTwo.Sieve

/-- The sandwich for s f(s) allows a strictly stronger chord in the
interior. Only the difference of the two certified endpoints is needed. -/
private theorem strong_chord {s x w k : ℝ} (hs : 2 ≤ s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (f : ℝ → ℝ)
    (hf : (w-x) * f 0 + x * f w = w * f x)
    (he : ∀ z : ℝ, z = 0 ∨ z = w → f z ≤ buchstabf cBuchstab (s + z * 11.49) - 1/10^10)
    (hk : k * (s + x*11.49) * w ≤ 11.49 * (f w - f 0)) :
    f x + k*x*(w-x) ≤ buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  have e₁ := he 0 (.inl rfl)
  simp only [zero_mul,add_zero] at e₁
  have e₂ := he w (.inr rfl)
  have h₁ : s ≤ s + x * 11.49 := by linarith only [hx]
  have h₂ : s + x * 11.49 ≤ s + w * 11.49 := by linarith only [hu]
  have h₃ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos hs h₁).1
    (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (hs.trans h₁) h₂).2 hx
  have h₅ := mul_le_mul_of_nonneg_left e₁
    (mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s by linarith only [hs]))
  have h₆ := mul_le_mul_of_nonneg_left e₂
    (mul_nonneg hx (show 0 ≤ s+w*11.49 by linarith only [hs,h₁,h₂]))
  have h₇ := mul_le_mul_of_nonneg_left hk (mul_nonneg hx (sub_nonneg.mpr hu))
  have h₈ := congrArg (fun v : ℝ => v * (s + x*11.49)) hf
  apply le_of_mul_le_mul_left _ hw
  apply le_of_mul_le_mul_left _ (show 0 < s+x*11.49 by linarith only [hs,h₁])
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈]

end Bend
#print axioms strong_chord

section Inner
open private Article169.BP11.cut_iff from Route59.P11
open Real
variable {S : Finset ℕ} {u w m t : ℝ}

private theorem bulk (hn : threshold ≤ N) (hw : 0 ≤ w) (ha : 0.01 ≤ u-w) (hb : u ≤ 1)
    (hm : 0 ≤ m) (hc : 0.90 * m * u ≤ w)
    (hs : ∀ p : ℕ, p.Prime → ¬ p ∣ N → u-w ≤ V04.size N p → V04.size N p < u → p ∈ S)
    (hz : ∀ p ∈ S, 0 ≤ Z13.a p) (hl : 0 ≤ t) (hr : t ≤ 1/2) :
    0.90 * m * (1-2*t) - 2/10^12 ≤ ∑ p ∈ S,
      if t*w ≤ u - V04.size N p ∧ u - V04.size N p ≤ w-t*w then Z13.a p else 0 := by
  let a := u-w+t*w
  let b := u-t*w
  have h0 := mul_nonneg hl hw
  have ht := mul_le_mul_of_nonneg_right hr hw
  have h1 : 0.01 ≤ a := by unfold a; linarith only [ha,h0]
  have h2 : a ≤ b := by unfold a b; linarith only [ht]
  have h3 : b ≤ 1 := by unfold b; linarith only [h0,hb]
  have h4 : 0 < a := by linarith only [h1]
  have h5 := h4.trans_le h2
  have hx : 0.90 * m * (1-2*t) ≤ log (b/a) := by
    have he := Real.log_le_sub_one_of_pos (div_pos h4 h5)
    rw [log_div h4.ne' h5.ne'] at he
    rw [log_div h5.ne' h4.ne']
    have h6 : a/b ≤ 1 - 0.90*m*(1-2*t) := by
      rw [div_le_iff₀ h5]
      have h7 : 0 ≤ 1-2*t := by linarith only [hr]
      have h8 := mul_le_mul_of_nonneg_right hc h7
      have h9 := mul_nonneg (mul_nonneg hm h7) h0
      unfold a b
      linarith only [h8,h9]
    linarith only [he,h6]
  rw [← sum_filter]
  refine le_trans ((sub_le_sub hx (le_refl (2/10^12))).trans (BD11.interval_lower hn h1 h2 h3)) ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hlo⟩ := mem_sdiff.mp hp
    obtain ⟨hu,hp⟩ := mem_filter.mp hu
    have hu' := (Article169.BP11.cut_iff hn hp).mp (mem_range.mp hu)
    have hl' : a ≤ V04.size N p := le_of_not_gt fun h =>
      hlo (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr h),hp⟩)
    unfold a at hl'
    unfold b at hu'
    exact mem_filter.mpr ⟨hs p hp hd (by linarith only [hl',h0]) (by linarith only [hu',h0]),
      by constructor <;> linarith only [hl',hu']⟩
  · exact fun p hp _ => hz p (mem_filter.mp hp).1

private def frac (j : ℕ) := ((j:ℝ)+1)/2000
private def step (w : ℝ) (j : ℕ) := (1999-2*(j:ℝ))*(w/2000)^2

private theorem step_nn (hj : i < 1000) : 0 ≤ step w i := by
  have hi : (i:ℝ) ≤ 999 := by exact_mod_cast (show i ≤ 999 by omega)
  exact mul_nonneg (by linarith only [hi]) (sq_nonneg _)

private theorem steps (w : ℝ) (n : ℕ) :
    ∑ j ∈ range n, step w j = ((n:ℝ)*w/2000)*(w-(n:ℝ)*w/2000) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ,step]; ring

private theorem inside {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ w) (n : ℕ) (hn : n ≤ 1000) :
    (∑ j ∈ range n, if frac j*w ≤ x ∧ x ≤ w-frac j*w then step w j else 0) ≤ x*(w-x) := by
  induction n with
  | zero => simpa using mul_nonneg hx (sub_nonneg.mpr hu)
  | succ n ih =>
    by_cases h : frac n*w ≤ x ∧ x ≤ w-frac n*w
    · have hs := sum_le_sum (s:=range (n+1))
        (f:=fun j => if frac j*w ≤ x ∧ x ≤ w-frac j*w then step w j else 0) (g:=step w)
        (fun j hj => by
          have hj' := mem_range.mp hj
          split; exact le_rfl; exact step_nn (by omega))
      rw [steps,Nat.cast_succ] at hs
      unfold frac at h
      linarith only [hs,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
    rw [sum_range_succ,ite_eq_right h,add_zero]
    exact ih (by omega)

private theorem shell_sum (w m : ℝ) (n : ℕ) :
    (∑ j ∈ range n, step w j * (0.90*m*(1-2*frac j) - 2/10^12)) =
      (w/2000)^2 * (0.90*m/2000 * (1999*1998*(n:ℝ) -
      3997*(n:ℝ)*(n-1) + 4*(n:ℝ)*(n-1)*(2*(n:ℝ)-1)/6) -
      (2000*(n:ℝ)-(n:ℝ)^2)*2/10^12) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ,frac,step]; ring

/-- Integral of the anchor chord correction, via nested interior intervals. -/
theorem interior (hn : threshold ≤ N) (hw : 0 ≤ w) (ha : 0.01 ≤ u-w) (hb : u ≤ 1)
    (hm : 0.04 ≤ m) (hc : 0.90 * m * u ≤ w)
    (hs : ∀ p : ℕ, p.Prime → ¬ p ∣ N → u-w ≤ V04.size N p → V04.size N p < u → p ∈ S)
    (hz : ∀ p ∈ S, 0 ≤ Z13.a p)
    (hr : ∀ p ∈ S, 0 ≤ u - V04.size N p ∧ u - V04.size N p ≤ w) :
    0.1498 * w^2 * m ≤ ∑ p ∈ S, ((u - V04.size N p) * (w - (u - V04.size N p))) * Z13.a p := by
  have h (j : ℕ) (hj : j ∈ range 1000) := by
    have hj' : (j:ℝ)+1 ≤ 1000 := by exact_mod_cast (mem_range.mp hj : j+1 ≤ 1000)
    have hu : frac j ≤ 1/2 := by unfold frac; linarith only [hj']
    exact mul_le_mul_of_nonneg_left
      (bulk hn hw ha hb (by linarith only [hm] : 0 ≤ m) hc hs hz (by unfold frac; positivity) hu)
      (step_nn (w:=w) (mem_range.mp hj))
  have hh := sum_le_sum h
  rw [shell_sum] at hh
  simp only [mul_sum,mul_ite,mul_zero] at hh
  rw [sum_comm] at hh
  refine le_trans (le_trans ?_ hh) (sum_le_sum fun p hp => ?_)
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg w),sq_nonneg w]
  have hf := mul_le_mul_of_nonneg_right (inside (hr p hp).1 (hr p hp).2 1000 le_rfl) (hz p hp)
  simpa only [sum_mul,ite_mul,zero_mul] using hf

end Inner
#print axioms interior
section Tile
open private Article169.BP11.cut_iff from Route59.P11
private theorem tile (hn : threshold ≤ N) {a b w m : ℚ} {S : Finset ℕ}
    (hs : S = (primes (Cut.z N (b:ℝ)) \ primes (Cut.z N (a:ℝ))).filter (fun p => ¬ p ∣ N))
    (hw : w = b-a)
    (tab : 0 < w ∧ 0.01 ≤ a ∧ b ≤ 1 ∧ 0.04 ≤ m ∧ 0.90 * m * b ≤ w)
    (hu : (∑ p ∈ S, Z13.a p) ≤ (m:ℝ))
    (hz : ∀ p ∈ S, 0 ≤ Z13.a p)
    (hr : ∀ p ∈ S, 0 ≤ (b:ℝ) - V04.size N p ∧ (b:ℝ) - V04.size N p ≤ (w:ℝ)) :
    0.1498 * (w:ℝ)^2 * (∑ p ∈ S, Z13.a p) ≤
      ∑ p ∈ S, (((b:ℝ) - V04.size N p) * ((w:ℝ) - ((b:ℝ) - V04.size N p))) * Z13.a p := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := tab
  have h2' := (Rat.cast_le (K:=ℝ)).mpr h2
  have h3' := (Rat.cast_le (K:=ℝ)).mpr h3
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  have h5' := (Rat.cast_le (K:=ℝ)).mpr h5
  have he : (b:ℝ) - w = a := by rw [hw,Rat.cast_sub]; ring
  push_cast at h2' h3' h4' h5'
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 0.1498 * (w:ℝ)^2)).trans
    (interior hn (Rat.cast_nonneg.mpr h1.le) (by rw [he]; exact h2') h3' h4' h5' ?_ hz hr)
  intro p hp hd hl ht
  rw [he] at hl
  rw [hs]
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr ht),hp⟩,?_⟩,hd⟩
  exact fun h => hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))
end Tile

open Real Base60 GoldbachBelowTwo.Sieve
open private Article169.R66A14.ps Article169.R66A14.level from R66A14
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BQ13.bands_disjoint from Route60.Q13
section Higher
open private Article169.A79N04.Estimate.small Article169.A79N04.Estimate.avg
  Article169.A79N04.Estimate.edge Article169.A79N04.Estimate.lo
  Article169.A79N04.Estimate.lowerA Article169.A79N04.Estimate.floorPay
  Article169.A79N04.Estimate.gap Article169.A79N04.Estimate.mass
  Article169.A79N04.Estimate.massA Article169.A79N04.Estimate.slope
  Article169.A79N04.Estimate.mean Article169.A79N04.Estimate.intercept
  Article169.A79N04.Estimate.params Article169.A79N04.Estimate.wtA
  Article169.A79N04.Estimate.x0 Article169.A79N04.Estimate.X
  Article169.A79N04.Estimate.rowErr Article169.A79N04.Estimate.netRow
  Article169.A79N04.Estimate.comparison Article169.A79N04.Estimate.lossAt
  Article169.A79N04.Estimate.errAt Article169.A79N04.Estimate.payment
  Article169.A79N04.Estimate.width Article169.A79N04.Estimate.range_gap
  Article169.A79N04.Estimate.collect from A79N04

open private Article169.A79N04.Estimate.pf Article169.A79N04.Estimate.tf Article169.A79N04.Estimate.L
  Article169.A79N04.Estimate.B Article169.A79N04.Estimate.E1 Article169.A79N04.Estimate.F1
  Article169.A79N04.Estimate.ap Article169.A79N04.Estimate.lower_line Article169.A79N04.Estimate.posw
  Article169.A79N04.Estimate.pairsAt Article169.A79N04.Estimate.triplesAt Article169.A79N04.Estimate.triple_integral
  Article169.A79N04.Estimate.idx Article169.A79N04.Estimate.gapA Article169.A79N04.Estimate.rangeA
  Article169.A79N04.Estimate.spanA Article169.A79N04.Estimate.avgA Article169.A79N04.Estimate.subset from A79N04

private def highBend (i : ℕ) : ℚ :=
  (Article169.A79N04.Estimate.E1 i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.spanA i) / (0.499899 - 100/1149 - Article169.A79N04.Estimate.edge i)

private def highTerm (i : ℕ) (y : ℝ) : ℝ :=
  (highBend i : ℝ) * y * ((Article169.A79N04.Estimate.width i : ℝ) - y)

private def highPF (i : ℕ) (x y : ℝ) := Article169.A79N04.Estimate.pf i x y + highTerm i y

private theorem highLine (hi : i ∈ Article169.A79N04.Estimate.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A79N04.Estimate.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A79N04.Estimate.width i : ℝ)) :
    highPF i x y ≤ buchstabf cBuchstab ((Article169.A79N04.Estimate.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 2 ≤ Article169.A79N04.Estimate.L i ∧ 0 ≤ highBend i ∧ 0 ≤ Article169.A79N04.Estimate.F1 i ∧
      highBend i * (Article169.A79N04.Estimate.L i + (Article169.A79N04.Estimate.spanA i + Article169.A79N04.Estimate.width i)*11.49) ≤
        11.49 * (Article169.A79N04.Estimate.E1 i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.spanA i) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A79N04.Estimate.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.A79N04.Estimate.posw hi
  have eq (z : ℝ) : (Article169.A79N04.Estimate.L i : ℝ) + (x+z)*11.49 = (Article169.A79N04.Estimate.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold highPF highTerm
  refine strong_chord (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.A79N04.Estimate.pf i x) (by unfold Article169.A79N04.Estimate.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A79N04.Estimate.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.A79N04.Estimate.lower_line hi hx hz'
  · have hh : (highBend i:ℝ) * ((Article169.A79N04.Estimate.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.A79N04.Estimate.E1 i:ℝ) - Article169.A79N04.Estimate.F1 i*x) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.A79N04.Estimate.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

open private Article169.A79N04.Estimate.upperA from A79N04

/-- The anchor contribution is constant on the second coordinate, so
integrating it commutes with the existing collision bound. -/
private def highAnchor (i : ℕ) : ℚ :=
  (Article169.A79N04.Estimate.B i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i) / (0.499899 - 100/1149 - Article169.A79N04.Estimate.edge i)

private def highRealized (i : ℕ) : ℚ :=
  highAnchor i * (0.1498 * (Article169.A79N04.Estimate.spanA i)^2)

private def highFull (i : ℕ) (x y : ℝ) :=
  highPF i x y + (highAnchor i:ℝ) * (x * ((Article169.A79N04.Estimate.spanA i:ℝ)-x))

private theorem highFullLine (hi : i ∈ Article169.A79N04.Estimate.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A79N04.Estimate.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A79N04.Estimate.width i : ℝ)) :
    highFull i x y ≤ buchstabf cBuchstab ((Article169.A79N04.Estimate.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 2 ≤ Article169.A79N04.Estimate.L i ∧ 0 ≤ highAnchor i ∧ 0 ≤ Article169.A79N04.Estimate.F1 i ∧ 0 < Article169.A79N04.Estimate.spanA i ∧
      highAnchor i * (Article169.A79N04.Estimate.L i + (Article169.A79N04.Estimate.spanA i + Article169.A79N04.Estimate.width i)*11.49) ≤
        11.49 * (Article169.A79N04.Estimate.B i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i) := by decide +kernel
  obtain ⟨h1,h2,h3,h0,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A79N04.Estimate.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := (Rat.cast_pos (K:=ℝ)).mpr h0
  have eq (z : ℝ) : (Article169.A79N04.Estimate.L i : ℝ) + (z+y)*11.49 = (Article169.A79N04.Estimate.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  unfold highFull
  rw [← mul_assoc]
  refine strong_chord (by linarith only [h1',hy.1]) hw hx.1 hx.2 (fun z => highPF i z y)
    (by unfold highPF Article169.A79N04.Estimate.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A79N04.Estimate.spanA i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact highLine hi hz' hy
  · have hh : (highAnchor i:ℝ) * ((Article169.A79N04.Estimate.L i:ℝ)+y*11.49+x*11.49) ≤ 11.49*((Article169.A79N04.Estimate.B i:ℝ) - Article169.A79N04.Estimate.F1 i*y) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h3)]
    unfold highPF Article169.A79N04.Estimate.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private theorem highInterior (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    Article169.A79N04.Estimate.wtA N i * (highRealized i:ℝ) ≤ ∑ p ∈ zone N i,
      (highAnchor i:ℝ) * (Article169.A79N04.Estimate.gapA N i p * ((Article169.A79N04.Estimate.spanA i:ℝ) - Article169.A79N04.Estimate.gapA N i p)) * Z13.a p := by
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highAnchor i ∧ 0 < Article169.A79N04.Estimate.spanA i ∧ 0.01 ≤ A79N04.Estimate.bottomA ∧
      A79N04.Estimate.topA i ≤ 1 ∧ 0.04 ≤ Article169.A79N04.Estimate.upperA i ∧ 0.90 * (Article169.A79N04.Estimate.upperA i) * (A79N04.Estimate.topA i) ≤ Article169.A79N04.Estimate.spanA i := by decide +kernel
  obtain ⟨ha,hb⟩ := hv i hi
  have h := tile hn (a:=A79N04.Estimate.bottomA) (b:=A79N04.Estimate.topA i) (w:=Article169.A79N04.Estimate.spanA i) (m:=Article169.A79N04.Estimate.upperA i) (S:=zone N i)
    (by rfl) rfl hb ((Article169.A79N04.Estimate.massA hn hi).2.2.1) (fun p hp => Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp)) (fun p hp => Article169.A79N04.Estimate.rangeA hn hi hp)
  have h' := mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr ha)
  conv_rhs at h' => rw [mul_sum]
  unfold highRealized
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.A79N04.Estimate.wtA; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.A79N04.Estimate.gapA
  ring

private theorem highPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) :
    Article169.A79N04.Estimate.X N * Z13.a q * (highFull i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := Article169.A79N04.Estimate.idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      (Article169.A79N04.Estimate.subset hn i hp) (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn (Article169.A79N04.Estimate.subset hn i hp),Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.A79N04.Estimate.rangeA hn hi hp
  obtain ⟨hq₁,hq₂⟩ := Article169.A79N04.Estimate.range_gap hi hq
  have hf := highFullLine hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 1 ≤ Article169.A79N04.Estimate.L i := by decide +kernel
  have hl : 1 ≤ (Article169.A79N04.Estimate.L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (Article169.A79N04.Estimate.L i : ℝ) + (Article169.A79N04.Estimate.gapA N i p + Article169.A79N04.Estimate.gap N i q) * 11.49)
    (by unfold Article169.A79N04.Estimate.L Article169.A79N04.Estimate.gap Article169.A79N04.Estimate.gapA; push_cast; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (Article169.A79N04.Estimate.subset hn i hp)).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.A79N04.Estimate.x0 he))
    (mul_nonneg (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp)) (Article169.A79N04.Estimate.ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.A79N04.Estimate.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem highIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Z13.a q * (Article169.A79N04.Estimate.wtA N i * (highPF i (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) + (highRealized i:ℝ))) ≤
    Article169.A79N04.Estimate.pairsAt N i q + Article169.A79N04.Estimate.lossAt N i q := by
  have hm := (Article169.A79N04.Estimate.massA hn hi).2.2.2
  refine le_trans (b := Article169.A79N04.Estimate.X N * Z13.a q * ∑ p ∈ zone N i,
    highFull i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.A79N04.Estimate.x0 he) (Article169.A79N04.Estimate.ap hq))
    rw [mul_add]
    simp only [highFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (highInterior hn hi)
    have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ Article169.A79N04.Estimate.F1 i ∧ Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i ≤ Article169.A79N04.Estimate.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.A79N04.Estimate.range_gap hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : highPF i y (Article169.A79N04.Estimate.gap N i q) = highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * y := by unfold highPF Article169.A79N04.Estimate.pf; ring
    simp_rw [show ∀ p, highPF i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) = highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * Article169.A79N04.Estimate.gapA N i p from fun p ↦ eq _]
    rw [eq (Article169.A79N04.Estimate.avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.A79N04.Estimate.wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.A79N04.Estimate.pairsAt,Article169.A79N04.Estimate.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (highPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def highConst (i : ℕ) := Article169.A79N04.Estimate.intercept i + highRealized i
private def highMean (i : ℕ) := (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * (highConst i + Article169.A79N04.Estimate.slope i * Article169.A79N04.Estimate.avg i)

private theorem highComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Article169.A79N04.Estimate.wtA N i * Z13.a q * ((highConst i : ℝ) + (Article169.A79N04.Estimate.slope i : ℝ) * Article169.A79N04.Estimate.gap N i q + highTerm i (Article169.A79N04.Estimate.gap N i q)) ≤
      (Article169.A79N04.Estimate.pairsAt N i q - Article169.A79N04.Estimate.triplesAt N i q) + (Article169.A79N04.Estimate.lossAt N i q + Article169.A79N04.Estimate.errAt N i q) := by
  unfold highConst Article169.A79N04.Estimate.intercept Article169.A79N04.Estimate.slope
  push_cast
  have h₁ := highIntegral hn he hi hq
  have h₂ := Article169.A79N04.Estimate.triple_integral hn he hi hq
  unfold highPF Article169.A79N04.Estimate.pf at h₁
  unfold Article169.A79N04.Estimate.tf at h₂
  linarith only [h₁,h₂]

private def highValue (i : ℕ) : ℚ :=
  Article169.A79N04.Estimate.lo i * (highMean i + Article169.A79N04.Estimate.floorPay i * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i)) +
    (Article169.A79N04.Estimate.slope i - Article169.A79N04.Estimate.floorPay i * highBend i) * defect i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i)
private def highCoeff (i : ℕ) : ℚ := 12.9023389317 * Article169.A79N04.Estimate.lowerA i * highValue i

private theorem highChecks (hi : i ∈ Article169.A79N04.Estimate.ids) :
    0 ≤ minWt i ∧ 0 ≤ spread i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i) ∧
      0.01 ≤ Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i - spread i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i) ∧ 0 ≤ highValue i := by
  have ht : ∀ j ∈ Article169.A79N04.Estimate.ids, 0 ≤ minWt j ∧ 0 ≤ spread j (Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j) ∧
      0.01 ≤ Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j - spread j (Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j) ∧ 0 ≤ highValue j :=
    by decide +kernel
  exact ht i hi

private theorem highTangent (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highValue i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      pay N q * ((highConst i : ℝ) + (Article169.A79N04.Estimate.slope i : ℝ) * Article169.A79N04.Estimate.gap N i q +
        highTerm i (Article169.A79N04.Estimate.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := highChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.A79N04.Estimate.mass hn hi
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids,
      0 ≤ Article169.A79N04.Estimate.slope i - Article169.A79N04.Estimate.floorPay i * highBend i ∧
      0 ≤ highMean i + Article169.A79N04.Estimate.floorPay i * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧
      0 ≤ highConst i + Article169.A79N04.Estimate.slope i * (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) +
        Article169.A79N04.Estimate.floorPay i * highBend i * (Article169.A79N04.Estimate.width i - 2*Article169.A79N04.Estimate.avg i) ∧ 0 ≤ highBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact weighted hn (Article169.A79N04.Estimate.small hi) (highConst i) (Article169.A79N04.Estimate.slope i) (Article169.A79N04.Estimate.floorPay i) (Article169.A79N04.Estimate.avg i) (Article169.A79N04.Estimate.edge (i+1)) (Article169.A79N04.Estimate.lo i)
    (highBend i) (Article169.A79N04.Estimate.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.A79N04.Estimate.ap hq) (fun _ hq => (Article169.A79N04.Estimate.range_gap hi hq).2)
    (fun _ hq => (Article169.A79N04.Estimate.payment hi hq).1)

private theorem highNumeric : 0.00400125812126 ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, highCoeff i := by decide +kernel

private theorem highRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.0991875 * Article169.A79N04.Estimate.rowErr N i ≤
      Article169.A79N04.Estimate.netRow N i := by
  have hm := Article169.A79N04.Estimate.massA hn hi
  have h₀ : 0 ≤ Article169.A79N04.Estimate.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A79N04.Estimate.x0 he))
    (highTangent hn hi) (Rat.cast_nonneg.mpr (highChecks hi).2.2.2) (mul_nonneg (Article169.A79N04.Estimate.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.0991875 * Article169.A79N04.Estimate.rowErr N i))) ?_
  · unfold highCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A79N04.Estimate.netRow,Article169.A79N04.Estimate.rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (highComparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ Article169.A79N04.Estimate.lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.A79N04.Estimate.errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(Article169.A79N04.Estimate.payment hi hq).1]
    have c : ∀ i ∈ Article169.A79N04.Estimate.ids, Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (Article169.A79N04.Estimate.range_gap hi hq).2).trans e
  unfold Article169.A79N04.Estimate.X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.00400125812126 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * newFee N ≤ signedPick N := by
  have h := sum_le_sum (s := Article169.A79N04.Estimate.ids) fun i hi ↦ highRow hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr highNumeric
  push_cast at ht
  have hc : (0.00400125812126 : ℝ) ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, (highCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A79N04.Estimate.collect hn))

end Higher

section Lower
open private Article169.R66A14.small Article169.R66A14.avg
  Article169.R66A14.edge Article169.R66A14.lo
  Article169.R66A14.floorPay Article169.R66A14.gap
  Article169.R66A14.mass Article169.R66A14.wt
  Article169.R66A14.idx Article169.R66A14.x0
  Article169.R66A14.X Article169.R66A14.lossAt
  Article169.R66A14.errAt Article169.R66A14.payment
  Article169.R66A14.range_gap Article169.R66A14.ids from R66A14
open private Article169.A77N04.sign Article169.A77N04.c
  Article169.A77N04.d Article169.A77N04.mu
  Article169.A77N04.rowErr Article169.A77N04.netRow
  Article169.A77N04.affine Article169.A77N04.tailFee from A77N04

open private Article169.R66A14.pf Article169.R66A14.tf Article169.R66A14.L
  Article169.R66A14.B Article169.R66A14.E1 Article169.R66A14.F1
  Article169.R66A14.ap Article169.R66A14.lower_line Article169.R66A14.posw
  Article169.R66A14.pairsAt Article169.R66A14.triplesAt Article169.R66A14.triple_integral
  Article169.R66A14.width Article169.R66A14.slope Article169.R66A14.intercept from R66A14

private def lowBend (i : ℕ) : ℚ :=
  (Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.width 0) / (0.499899 - 100/1149 - Article169.R66A14.edge i)

private def lowTerm (i : ℕ) (y : ℝ) : ℝ :=
  (lowBend i : ℝ) * y * ((Article169.R66A14.width i : ℝ) - y)

private def lowPF (i : ℕ) (x y : ℝ) := Article169.R66A14.pf i x y + lowTerm i y

private theorem lowLine (hi : i ∈ Article169.R66A14.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.R66A14.width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.R66A14.width i : ℝ)) :
    lowPF i x y ≤ buchstabf cBuchstab ((Article169.R66A14.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.R66A14.ids, 2 ≤ Article169.R66A14.L i ∧ 0 ≤ lowBend i ∧ 0 ≤ Article169.R66A14.F1 i ∧
      lowBend i * (Article169.R66A14.L i + (Article169.R66A14.width 0 + Article169.R66A14.width i)*11.49) ≤
        11.49 * (Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.width 0) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.R66A14.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.R66A14.posw (Article169.R66A14.idx hi).2
  have eq (z : ℝ) : (Article169.R66A14.L i : ℝ) + (x+z)*11.49 = (Article169.R66A14.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold lowPF lowTerm
  refine strong_chord (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.R66A14.pf i x) (by unfold Article169.R66A14.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.R66A14.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.R66A14.lower_line hi hx hz'
  · have hh : (lowBend i:ℝ) * ((Article169.R66A14.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.R66A14.E1 i:ℝ) - Article169.R66A14.F1 i*x) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.R66A14.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]


/-- The anchor contribution is constant on the second coordinate, so
integrating it commutes with the existing collision bound. -/
private def lowAnchor (i : ℕ) : ℚ :=
  (Article169.R66A14.B i - Article169.R66A14.F1 i * Article169.R66A14.width i) / (0.499899 - 100/1149 - Article169.R66A14.edge i)

private def lowRealized (i : ℕ) : ℚ :=
  lowAnchor i * (0.1498 * (Article169.R66A14.width 0)^2)

private def lowFull (i : ℕ) (x y : ℝ) :=
  lowPF i x y + (lowAnchor i:ℝ) * (x * ((Article169.R66A14.width 0:ℝ)-x))

private theorem lowFullLine (hi : i ∈ Article169.R66A14.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.R66A14.width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.R66A14.width i : ℝ)) :
    lowFull i x y ≤ buchstabf cBuchstab ((Article169.R66A14.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.R66A14.ids, 2 ≤ Article169.R66A14.L i ∧ 0 ≤ lowAnchor i ∧ 0 ≤ Article169.R66A14.F1 i ∧ 0 < Article169.R66A14.width 0 ∧
      lowAnchor i * (Article169.R66A14.L i + (Article169.R66A14.width 0 + Article169.R66A14.width i)*11.49) ≤
        11.49 * (Article169.R66A14.B i - Article169.R66A14.F1 i * Article169.R66A14.width i) := by decide +kernel
  obtain ⟨h1,h2,h3,h0,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.R66A14.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := (Rat.cast_pos (K:=ℝ)).mpr h0
  have eq (z : ℝ) : (Article169.R66A14.L i : ℝ) + (z+y)*11.49 = (Article169.R66A14.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  unfold lowFull
  rw [← mul_assoc]
  refine strong_chord (by linarith only [h1',hy.1]) hw hx.1 hx.2 (fun z => lowPF i z y)
    (by unfold lowPF Article169.R66A14.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.R66A14.width 0 : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact lowLine hi hz' hy
  · have hh : (lowAnchor i:ℝ) * ((Article169.R66A14.L i:ℝ)+y*11.49+x*11.49) ≤ 11.49*((Article169.R66A14.B i:ℝ) - Article169.R66A14.F1 i*y) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h3)]
    unfold lowPF Article169.R66A14.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private theorem lowInterior (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    Article169.R66A14.wt N 0 * (lowRealized i:ℝ) ≤ ∑ p ∈ J12a.band N 0,
      (lowAnchor i:ℝ) * (Article169.R66A14.gap N 0 p * ((Article169.R66A14.width 0:ℝ) - Article169.R66A14.gap N 0 p)) * Z13.a p := by
  have hv : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowAnchor i ∧ 0 < Article169.R66A14.width 0 ∧ 0.01 ≤ Article169.R66A14.edge 0 ∧
      Article169.R66A14.edge 1 ≤ 1 ∧ 0.04 ≤ BL09.width 0 ∧ 0.90 * (BL09.width 0) * (Article169.R66A14.edge 1) ≤ Article169.R66A14.width 0 := by decide +kernel
  obtain ⟨ha,hb⟩ := hv i hi
  have h := tile hn (a:=Article169.R66A14.edge 0) (b:=Article169.R66A14.edge 1) (w:=Article169.R66A14.width 0) (m:=BL09.width 0) (S:=J12a.band N 0)
    (by exact BD11.band_eq hn (by decide : 0 < 16)) rfl hb ((Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1) (fun p hp => Article169.R66A14.ap hp) (fun p hp => Article169.R66A14.range_gap (by decide : 0 < 8) hp)
  have h' := mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr ha)
  conv_rhs at h' => rw [mul_sum]
  unfold lowRealized
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.R66A14.wt; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.R66A14.gap
  ring

private theorem lowPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) :
    Article169.R66A14.X N * Z13.a q * (lowFull i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := Article169.R66A14.idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      hp (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.R66A14.range_gap (by decide) hp
  obtain ⟨hq₁,hq₂⟩ := Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq
  have hf := lowFullLine hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ Article169.R66A14.ids, 1 ≤ Article169.R66A14.L i := by decide +kernel
  have hl : 1 ≤ (Article169.R66A14.L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (Article169.R66A14.L i : ℝ) + (Article169.R66A14.gap N 0 p + Article169.R66A14.gap N i q) * 11.49)
    (by unfold Article169.R66A14.L Article169.R66A14.gap; push_cast; rw [show (Article169.R66A14.edge (0+1) : ℝ) = 0.105 by
          norm_num [Article169.R66A14.edge,Tables.edges,List.getD]]; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.R66A14.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem lowIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * (lowPF i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) + (lowRealized i:ℝ))) ≤
    Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q := by
  have hm := (Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.2
  refine le_trans (b := Article169.R66A14.X N * Z13.a q * ∑ p ∈ J12a.band N 0,
    lowFull i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq))
    rw [mul_add]
    simp only [lowFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (lowInterior hn hi)
    have tab : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.R66A14.F1 i ∧ Article169.R66A14.F1 i * Article169.R66A14.width i ≤ Article169.R66A14.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : lowPF i y (Article169.R66A14.gap N i q) = lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * y := by unfold lowPF Article169.R66A14.pf; ring
    simp_rw [show ∀ p, lowPF i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) = lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * Article169.R66A14.gap N 0 p from fun p ↦ eq _]
    rw [eq (Article169.R66A14.avg 0)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.R66A14.pairsAt,Article169.R66A14.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (lowPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def lowConst (i : ℕ) := Article169.A77N04.c i + lowRealized i
private def lowMean (i : ℕ) := (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * (lowConst i + Article169.A77N04.d i * Article169.R66A14.avg i)

private theorem lowComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Article169.R66A14.wt N 0 * Z13.a q * ((lowConst i : ℝ) + (Article169.A77N04.d i : ℝ) * Article169.R66A14.gap N i q + lowTerm i (Article169.R66A14.gap N i q)) ≤
      (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q) + (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q) := by
  unfold lowConst Article169.A77N04.c Article169.A77N04.d Article169.R66A14.intercept Article169.R66A14.slope
  push_cast
  have h₁ := lowIntegral hn he hi hq
  have h₂ := Article169.R66A14.triple_integral hn he hi hq
  unfold lowPF Article169.R66A14.pf at h₁
  unfold Article169.R66A14.tf at h₂
  linarith only [h₁,h₂]

private def lowValue (i : ℕ) : ℚ :=
  Article169.R66A14.lo i * (lowMean i + Article169.R66A14.floorPay i * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i)) +
    (Article169.A77N04.d i - Article169.R66A14.floorPay i * lowBend i) * defect i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i)
private def lowCoeff (i : ℕ) : ℚ := 12.9023389317 * Article169.R66A14.lo 0 * lowValue i

private theorem lowChecks (hi : i ∈ Article169.R66A14.ids) :
    0 ≤ minWt i ∧ 0 ≤ spread i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i) ∧
      0.01 ≤ Article169.R66A14.edge (i+1) - Article169.R66A14.avg i - spread i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i) ∧ 0 ≤ lowValue i := by
  have ht : ∀ j ∈ Article169.R66A14.ids, 0 ≤ minWt j ∧ 0 ≤ spread j (Article169.R66A14.edge (j+1) - Article169.R66A14.avg j) ∧
      0.01 ≤ Article169.R66A14.edge (j+1) - Article169.R66A14.avg j - spread j (Article169.R66A14.edge (j+1) - Article169.R66A14.avg j) ∧ 0 ≤ lowValue j :=
    by decide +kernel
  exact ht i hi

private theorem lowTangent (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    (lowValue i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      pay N q * ((lowConst i : ℝ) + (Article169.A77N04.d i : ℝ) * Article169.R66A14.gap N i q +
        lowTerm i (Article169.R66A14.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := lowChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  have hv : ∀ i ∈ Article169.R66A14.ids,
      0 ≤ Article169.A77N04.d i - Article169.R66A14.floorPay i * lowBend i ∧
      0 ≤ lowMean i + Article169.R66A14.floorPay i * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧
      0 ≤ lowConst i + Article169.A77N04.d i * (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) +
        Article169.R66A14.floorPay i * lowBend i * (Article169.R66A14.width i - 2*Article169.R66A14.avg i) ∧ 0 ≤ lowBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact weighted hn (Article169.R66A14.small hi) (lowConst i) (Article169.A77N04.d i) (Article169.R66A14.floorPay i) (Article169.R66A14.avg i) (Article169.R66A14.edge (i+1)) (Article169.R66A14.lo i)
    (lowBend i) (Article169.R66A14.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.R66A14.ap hq) (fun _ hq => (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2)
    (fun _ hq => (Article169.R66A14.payment hi hq).1)

private theorem lowNumeric : 0.06248322043442 ≤ ∑ i ∈ Article169.R66A14.ids, lowCoeff i := by decide +kernel

private theorem lowRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (lowCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.16 * Article169.A77N04.rowErr N i ≤
      Article169.A77N04.netRow N i := by
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have h₀ : 0 ≤ Article169.R66A14.wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he))
    (lowTangent hn hi) (Rat.cast_nonneg.mpr (lowChecks hi).2.2.2) (mul_nonneg (Article169.R66A14.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.16 * Article169.A77N04.rowErr N i))) ?_
  · unfold lowCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A77N04.netRow,Article169.A77N04.rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (lowComparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ Article169.R66A14.lossAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.R66A14.errAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.16 := by
    rw [(Article169.R66A14.payment hi hq).1]
    exact (add_le_add le_rfl (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2).trans (Article169.A77N04.sign hi).2.2.2
  unfold Article169.R66A14.X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]


theorem gain_rows (hn : threshold ≤ N) (he : Even N) :
    0.06248322043442 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.16 * Article169.A77N04.tailFee N ≤ A77N04.gain N := by
  have h := sum_le_sum (s := Article169.R66A14.ids) fun i hi ↦ lowRow hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr lowNumeric
  push_cast at ht
  have hc : (0.06248322043442 : ℝ) ≤ ∑ i ∈ Article169.R66A14.ids, (lowCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans (A77N04.collect N))

end Lower

#print axioms signed_rows
#print axioms gain_rows

/- Preserve all of the layers, maxima and fees in Window79. -/
section Combined
open private Article169.A77N04.tailFee Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee from Next75A17
open private Article169.A77N16.exact0 from A77N16
open A79N16 (raw_split orient lower_error settle fee_nn)
open Filter
section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9896373352784999766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Layers79.joint hn he,signed_rows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9564512889689310906 * H N + 0.98963733527751033925 * (H N / Real.log N) +
      0.356 * A78N17.plus00 N + 0.178 * Window79.extra N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Window79.extra A79N13.gain
  rcases max_choice ((500/89) * (0.045 * (Next75A17.tripleErr N - A79N13.anchorErr N)))
    (0.02608133544911825 * H N - A79N13.shift N) with h|h <;> rw [h] <;> unfold A79N13.returned
  · linarith only [net_lower hn he,A79N04.reserve_identity hn,A79N13.original_fine hn he,hh]
  unfold A79N13.shift
  linarith only [net_lower hn he,A79N04.reserve_identity hn,A79N13.upper_fine hn he,hp,hh]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45230205927485463 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N + Window79.extra N - (OffDiagonal.count N:ℝ) +
      Window79.pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Window78.cost Window78.credit Window78.shortCredit A78N16.saved
  rw [Window79.pairGain,add_max]
  apply max_lt
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N16.pair_price hn he,hp,hh]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N08.pair_price hn he,hp,hh,fee_nn N 2]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19886365058948533 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N + Window79.extra N + Window79.pairGain N +
      Window79.offGain N < (Article169.D b170 N:ℝ) := by
  rw [Window79.offGain,add_max]
  apply max_lt
  · linarith only [combined hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined hn he,A79N19.finite hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19893169199406533 * H N + 6.19033945742329664 * (H N / Real.log N) -
      Window78.cost N + Window78.credit N + Window79.extra N + orient N + A79N08.returned N + A79N08.choice N +
      A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A79N19.additive]
    with N hn hb ho he
  have h := combined hn he
  unfold Window79.pairGain at h
  linarith only [h,le_max_right (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N),ho he,Band55.small_error hn hb,P13.hpos (above hn)]

end Combined
#print axioms net_lower
#print axioms combined
#print axioms effective
#print axioms eventual

/- Ordered rows have one anchor. At level eleven an anchor below
the selection cutoff has already earned its side payment. -/
section Ordered
open Tables
open A79N20 (region)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.A79N20.large_level Article169.A79N20.ordered_surv from A79N20
open private Article169.BP03.shape from Route59.P03
open private Article169.R70A01.unique from R70A01
open private Article169.A79N04.Estimate.subset from A79N04
open private Article169.BP11.cut_iff from Route59.P11

def booked (N : ℕ) (z : ℕ × ℕ) : Prop :=
  level N z.2 = 11 ∧ z.1 ∈ zone N 11

def freePay (N : ℕ) (z : ℕ × ℕ) : ℝ := if booked N z then 0 else pay N z.2

def ordered (N : ℕ) := ∑ z ∈ region N, freePay N z * BP03.orderedActual N z
def shared (N : ℕ) := ∑ z ∈ region N with booked N z, pay N z.2 * BP03.orderedActual N z

theorem cut_split (N : ℕ) : ordered N + shared N = A79N20.ordered N := by
  rw [ordered,shared,A79N20.ordered,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold freePay
  split <;> simp

theorem booked_iff (hn : threshold ≤ N) (hz : z ∈ region N) :
    booked N z ↔ V04.size N z.2 < 0.22975 ∧ V04.size N z.1 < 0.09155 := by
  have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).1
  have hp := (Prime55.facts hn (mem_filter.mp hr).1).1
  have hl := le_of_not_gt (mem_filter.mp hz).2.1
  have hm : 11 ≤ level N z.2 := (V18.le_level_iff (by decide : 1 ≤ 11) (by decide)).mpr
    (by unfold V04.size at hl; norm_num [edges,List.getD]; linarith only [hl])
  have eq : level N z.2 = 11 ↔ V04.size N z.2 < 0.22975 := by
    have hc := V18.le_level_iff (N:=N) (q:=z.2) (by decide : 1 ≤ 12) (by decide)
    unfold V04.size
    norm_num [edges,List.getD] at hc ⊢
    constructor
    · intro h
      exact lt_of_not_ge fun hu => (show ¬ 12 ≤ level N z.2 by omega) (hc.mpr hu)
    · intro h
      have h' : ¬12 ≤ level N z.2 := fun h' => h.not_ge (hc.mp h')
      omega
  have ha : (A79N04.Estimate.topA 11:ℝ) = 0.09155 := by
    norm_num [A79N04.Estimate.topA,A79N04.Estimate.ids,List.getD]
  rw [booked,eq]
  refine and_congr_right fun _ => ?_
  rw [zone,ha]
  constructor
  · intro h
    exact (Article169.BP11.cut_iff hn hp).mp
      (mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1)
  intro h
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Article169.BP11.cut_iff hn hp).mpr h),hp⟩,?_⟩,(mem_filter.mp (mem_filter.mp hr).1).2⟩
  intro ho
  have hu := (Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp ho).1)
  rw [show (A79N04.Estimate.bottomA:ℝ) = ordinary by
    norm_num [A79N04.Estimate.bottomA,ordinary]] at hu
  exact hu.not_ge (BM19.band_size hr).1

private theorem no_pick (hn : threshold ≤ N) (hz : z ∈ region N)
    (hh : p ∈ BP03.orderedHits N z) (ha : z.1 ∉ zone N 11) :
    hitsA N 11 p = 0 := by
  have hs := (Article169.BP03.shape (mem_filter.mp (mem_filter.mp hz).1).1 hh).2
  rw [hitsA,card_eq_zero]
  refine eq_empty_of_forall_notMem fun r h => ?_
  have hr : r ∈ start N p := mem_filter.mpr
    ⟨Article169.A79N04.Estimate.subset hn _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [hs,mem_singleton] at hr
  exact ha (hr ▸ (mem_filter.mp h).1)

theorem offset (hn : threshold ≤ N) (hz : z ∈ region N) (hh : p ∈ BP03.orderedHits N z) :
    freePay N z ≤ reserveAt N p := by
  rw [freePay]
  split
  · exact A79N04.Estimate.reserveAt_nonneg N p
  next hb =>
    by_cases ht : 0 < pay N z.2
    · have hx := (mem_filter.mp (mem_filter.mp hz).1).1
      have hu := V04.mem_band.mp (mem_product.mp (mem_filter.mp hx).1).2
      have hp := (mem_filter.mp hu.1).2
      have hl := le_of_not_gt (mem_filter.mp hz).2.1
      have hq : z.2 ∈ G19.late N := by
        refine mem_filter.mpr ⟨F18.mem_late.mpr ⟨hp,?_,(BG01.pay_pos_iff hn).mp ht⟩,hu.2.1⟩
        exact (Article169.F18.cut_iff (above hn) hp ordinary).mpr
          (le_trans (by norm_num [ordinary]) hl)
      have hd := (mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).2
      rw [modulus,prod_pair (mem_filter.mp hx).2] at hd
      have hh' : pay N z.2 ≤ rowPay N p (level N z.2) :=
        single_le_sum (f:=pay N) (fun _ _ => BG01.pay_nonneg _ _)
          (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,rfl⟩,dvd_trans (dvd_mul_left _ _) hd⟩)
      have hlev := mem_Ico.mp (Article169.A79N20.large_level hn hq hl)
      have hpos (i : ℕ) : 0 ≤ rowPay N p i := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
      have hpos' (i : ℕ) : 0 ≤ rowPay N p i * unused (hitsA N i p) := by
        refine mul_nonneg (hpos i) ?_
        unfold unused
        split <;> positivity
      rw [reserveAt,(A79N20.ordered_shape hz hh).1,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      by_cases he : level N z.2 = 11
      · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => hpos _)
        have ha : z.1 ∉ zone N 11 := fun h => hb ⟨he,h⟩
        have hv := single_le_sum (f:=fun i => rowPay N p i * unused (hitsA N i p))
          (fun _ _ => hpos' _) (by decide : 11 ∈ A79N04.Estimate.ids)
        rw [no_pick hn hz hh ha,unused,ite_eq_left rfl,mul_one] at hv
        rw [he] at hh'
        exact hh'.trans hv
      refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => hpos' _) ?_
      exact hh'.trans (single_le_sum (f:=rowPay N p) (fun _ _ => hpos _)
        (mem_Ico.mpr (by omega)))
    exact (le_of_not_gt ht).trans (A79N04.Estimate.reserveAt_nonneg N p)

theorem ordered_le (hn : threshold ≤ N) : ordered N ≤ A79N04.reserve N := by
  have eq : ordered N = ∑ p ∈ V20.survivors N, ∑ z ∈ region N,
      if p ∈ BP03.orderedHits N z then freePay N z else 0 := by
    rw [ordered,sum_comm (s := V20.survivors N)]
    refine sum_congr rfl fun z _ => ?_
    have hs : BP03.orderedHits N z ⊆ V20.survivors N := fun _ h => Article169.A79N20.ordered_surv h
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [eq,A79N04.reserve]
  refine sum_le_sum fun p hp => ?_
  by_cases ho : ∃ z ∈ region N, p ∈ BP03.orderedHits N z
  · obtain ⟨z,hz,hh⟩ := ho
    rw [sum_eq_single_of_mem _ hz,ite_eq_left hh]
    · exact offset hn hz hh
    exact fun y hy hne => ite_eq_right fun h =>
      hne (Article169.R70A01.unique (mem_filter.mp hy).1 h (mem_filter.mp hz).1 hh)
  rw [sum_eq_zero fun z hz => ite_eq_right fun h => ho ⟨z,hz,h⟩]
  exact A79N04.Estimate.reserveAt_nonneg N p

#print axioms booked_iff
#print axioms ordered_le

/-- The part of the former ordered credit still available after
the selected-anchor inclusion-exclusion. -/
def price (N : ℕ) (z : ℕ × ℕ) := Panel74.residue N z - (500/89) * freePay N z

theorem low (hn : threshold ≤ N) (hz : z ∈ region N)
    (ha : 0.09155 ≤ V04.size N z.1) (hq : V04.size N z.2 ≤ 0.223) :
    price N z ≤ -0.0012 := by
  have hb : ¬ booked N z := fun h => ha.not_gt ((booked_iff hn hz).mp h).2
  rw [price,freePay,ite_eq_right hb]
  linarith only [A79N20.clear hz hq]

theorem corner (hn : threshold ≤ N) (hz : z ∈ region N)
    (ha : V04.size N z.1 < 0.09155) (hq : V04.size N z.2 < 0.22975) :
    price N z = Panel74.residue N z := by
  rw [price,freePay,ite_eq_left ((booked_iff hn hz).mpr ⟨hq,ha⟩),mul_zero,sub_zero]

def positive (N : ℕ) := (region N).filter fun z => 0 < price N z
def cleared (N : ℕ) := (region N).filter fun z => ¬ 0 < price N z
def lowHits (N : ℕ) := ∑ z ∈ region N with
    0.09155 ≤ V04.size N z.1 ∧ V04.size N z.2 ≤ 0.223, BP03.orderedActual N z
def charge (N : ℕ) := ∑ z ∈ positive N, price N z * BP03.orderedActual N z
def change (N : ℕ) := ∑ z ∈ cleared N, (-price N z) * BP03.orderedActual N z

theorem decompose (N : ℕ) :
    charge N - change N = A79N20.oldOrdered N - (500/89)*ordered N := by
  have h : A79N20.oldOrdered N - (500/89)*ordered N =
      ∑ z ∈ region N, price N z * BP03.orderedActual N z := by
    simp only [A79N20.oldOrdered,ordered,price,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  rw [h,← sum_filter_add_sum_filter_not (region N) (fun z => 0 < price N z)]
  simp only [charge,change,positive,cleared,neg_mul,sum_neg_distrib,sub_neg_eq_add]


/-- Sloped, disjoint extension to the old constant cut. -/
theorem tilted (hn : threshold ≤ N) (hz : z ∈ region N)
    (ha : 0.09155 ≤ V04.size N z.1)
    (hv : V04.size N z.2 ≤ 0.22313 + 0.23 * (0.105 - V04.size N z.1)) :
    price N z ≤ -0.000024 := by
  have hu := (BM19.band_size
    (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).1).2
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [ha]
  have hq : V04.size N z.2 ≤ 0.2945 := by linarith only [hv,ha]
  have hx : 0.07137 - 0.23*(0.105 - V04.size N z.1) ≤ pay N z.2 := by
    unfold pay y
    linarith only [hv,le_max_right (0:ℝ) (0.2945 - V04.size N z.2)]
  have hb : ¬ booked N z := fun h => ha.not_gt ((booked_iff hn hz).mp h).2
  rw [price,freePay,ite_eq_right hb,sub_le_iff_le_add]
  unfold Panel74.residue R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price
  rw [max_eq_left (sub_nonpos.mpr hq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
      sub_zero,← sub_div]
  refine max_le (by linarith only [hx,ha]) ((div_le_iff₀ hd).mpr ?_)
  linarith only [hu,hx,mul_le_mul_of_nonneg_right hx hd.le,sq_nonneg (0.105 - V04.size N z.1)]

def wedgeHits (N : ℕ) := ∑ z ∈ region N with 0.09155 ≤ V04.size N z.1 ∧
    0.223 < V04.size N z.2 ∧ V04.size N z.2 ≤ 0.22313 + 0.23 * (0.105 - V04.size N z.1),
    BP03.orderedActual N z

theorem change_strong (hn : threshold ≤ N) :
    0.0012 * lowHits N + 0.000024 * wedgeHits N ≤ change N := by
  unfold lowHits wedgeHits change cleared
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have nn : 0 ≤ BP03.orderedActual N z := Nat.cast_nonneg _
  split
  next h =>
    have h1 := low hn hz h.1 h.2
    rw [ite_eq_left (by linarith only [h1] : ¬ 0 < price N z)]
    simp only [h.2.not_gt,false_and,and_false,ite_false,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) nn
  next =>
    rw [mul_zero,zero_add]
    split
    next h =>
      have h1 := tilted hn hz h.1 h.2.2
      rw [ite_eq_left (by linarith only [h1] : ¬ 0 < price N z)]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) nn
    next =>
      rw [mul_zero]
      split
      next h => exact mul_nonneg (neg_nonneg.mpr (le_of_not_gt h)) nn
      exact le_rfl

#print axioms tilted
#print axioms change_strong

def remainder (N : ℕ) := A79N04.reserve N - ordered N

theorem remainder_nn (hn : threshold ≤ N) : 0 ≤ remainder N :=
  sub_nonneg.mpr (ordered_le hn)

def otherCredit (N : ℕ) :=
  A79N13.returned N + A79N13.anchorErr N + A79N13.gain N + (500/89) * (0.0788125 * newFee N)

/-- This is an equality. The selected part of the ordered slice has
not been charged to the reserve a second time. -/
theorem cost_identity (N : ℕ) :
    Window78.cost N - Window79.extra N =
      A79N20.outside N + charge N - change N - otherCredit N +
      (500/89) * (Balance78.charge N - Balance78.rebate N - remainder N) := by
  rw [Window78.cost,A79N20.old_split,Window79.extra]
  unfold otherCredit remainder
  linarith only [decompose N]

theorem cost_upper (hn : threshold ≤ N) :
    Window78.cost N - Window79.extra N ≤
      A79N20.outside N + charge N - 0.0012 * lowHits N - 0.000024 * wedgeHits N - otherCredit N +
      (500/89) * (Balance78.charge N - Balance78.rebate N) := by
  linarith only [cost_identity N,change_strong hn,remainder_nn hn]

#print axioms cost_identity
#print axioms cost_upper
end Ordered

end Article169.A80N20
