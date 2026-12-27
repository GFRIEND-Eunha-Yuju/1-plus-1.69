import Region81
import A81N11
import A81N12

/-! A switching rectangle for the nonprincipal primitive characters.
The same width is used at both heights, including the equality case
in the discarded branch. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.B81N09

open Real A80N05 A81N05 Page81
open A78N12 (node)
open DirichletCharacter (LFunction)
open LeanLab.PNTPort.DirichletZF
open private Article169.A81N11.log_four Article169.A81N11.save
  Article169.A81N11.width_small from A81N11

variable {N k : ℕ} {p r : Pair} {X β : ℝ} {z s : ℂ}

def L (X : ℝ) : ℝ := 100 * log (log X)
def w (X : ℝ) : ℝ := A81N11.width (L X)
def T (X : ℝ) : ℝ := (log X)^40
def b (X : ℝ) : ℝ := 1 + (log X)⁻¹
def ε (X : ℝ) : ℝ := ((log X)^16)⁻¹

def Near (N : ℕ) (p : Pair) (X : ℝ) (z : ℂ) : Prop :=
  Candidate N p z ∧ 1 - 3*w X/4 < z.re

def a (N : ℕ) (p : Pair) (X : ℝ) : ℝ :=
  if ∃ z, Near N p X z then 1 - w X else 1 - w X/2

theorem node_size (hn : threshold ≤ N) (hk : k ≠ 0) :
    3 < (node N k:ℝ) ∧ 10^38 ≤ log (node N k) := by
  have hx : (9:ℝ) ≤ node N k := by exact_mod_cast Power79.node_large hn hk
  exact ⟨by linarith only [hx],(Small80.at_node hn hk).2.1⟩

private theorem log_min (hy : 10^38 ≤ log X) : 1 ≤ log (log X) := by
  rw [le_log_iff_exp_le (by linarith)]
  linarith only [hy,exp_one_lt_d9]

theorem L_min (hy : 10^38 ≤ log X) : 1 ≤ L X := by
  unfold L
  linarith only [log_min hy]

theorem widths (hy : 10^38 ≤ log X) : 0 < w X ∧ w X ≤ 1/6 :=
  Article169.A81N11.width_small (L_min hy)

theorem height_min (hy : 10^38 ≤ log X) : 3 < T X := by
  have hl : 1 ≤ log X := by linarith
  unfold T
  linarith only [hy,le_self_pow₀ hl (by decide : 40 ≠ 0)]

theorem sides (hy : 10^38 ≤ log X) :
    1 < b X ∧ b X ≤ 2 ∧ 0 < ε X ∧ ε X ≤ 1/2 := by
  have h : 1 < log X := by linarith
  have h0 : 0 < log X := by linarith
  unfold b ε
  refine ⟨lt_add_of_pos_right _ (by positivity),by linarith [inv_lt_one_of_one_lt₀ h],
    by positivity,?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by linarith : 2 ≤ log X).trans (le_self_pow₀ h.le (by decide : 16 ≠ 0)))

theorem bounds (N : ℕ) (p : Pair) (hy : 10^38 ≤ log X) :
    1 - w X ≤ a N p X ∧ a N p X ≤ 1 - w X/2 ∧ 5/6 ≤ a N p X ∧ a N p X < 1 := by
  obtain ⟨hp,hu⟩ := widths hy
  unfold a
  split <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The narrower shift still wins the full square of the height. -/
theorem save_half (hx : 3 < X) (hy : 10^38 ≤ log X) :
    X ^ (1-w X/2) ≤ X / T X ^ 2 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < log X := by linarith
  have hl := log_pos (by linarith : 1 < log X)
  rw [rpow_sub hx0, rpow_one]
  apply div_le_div_of_nonneg_left hx0.le (by unfold T; positivity)
  rw [rpow_def_of_pos hx0, ← log_le_iff_le_exp (by unfold T; positivity),
    T,log_pow,log_pow,w,L,A81N11.width,← div_mul_eq_div_div,← div_eq_mul_one_div,
    le_div_iff₀ (by positivity)]
  norm_num
  linarith only [Article169.A81N11.log_four hy,sq_nonneg (log (log X))]

theorem save (N : ℕ) (p : Pair) (hx : 3 < X) (hy : 10^38 ≤ log X) :
    X ^ a N p X ≤ X / T X ^ 2 := by
  unfold a
  split
  · exact Article169.A81N11.save hx hy
  · exact save_half hx hy

theorem far_power (hx : 3 < X) (hy : 10^38 ≤ log X)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1-3*w X/4) :
    X^β / β ≤ 0.001 * X / log X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hy1 : 1 ≤ log X := by linarith
  have h0 : 0 < log X := by linarith
  have hp : 0 < β := by linarith
  have h1 := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
    (show β ≤ 1-w X/2 by linarith only [hu,(widths hy).1])
  have h2 : 2000 ≤ log X ^ 66 := (by linarith : 2000 ≤ log X).trans
    (le_self_pow₀ hy1 (by decide))
  refine le_trans (div_le_div_of_nonneg_right (h1.trans (save_half hx hy)) hp.le) ?_
  unfold T
  rw [← pow_mul,show 40 * 2 = (14:ℕ) + 66 by decide,pow_add]
  field_simp
  nlinarith only [hβ,h2,mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ log X ^ 66)]

theorem far (hn : threshold ≤ N) (hx : 3 < X) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) (h : ¬ Near N p X z) :
    X ^ z.re / z.re ≤ 0.01 * X / log X ^ 14 := by
  have hh := (real_box hn hz.1 hz.2.1 hz.2.2).2.1
  refine (far_power hx hy hh.le (le_of_not_gt fun e ↦ h ⟨hz,e⟩)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by linarith)) (pow_nonneg (by linarith) _)

#print axioms save
#print axioms far

theorem branch (hn : threshold ≤ N) (hz : Candidate N p z) (X : ℝ) :
    (∃ s, Near N p X s) ↔ 1 - 3*w X/4 < z.re := by
  constructor
  · rintro ⟨s,hs,ht⟩
    rwa [(Page81.unique hn hs hz).2] at ht
  · exact fun h ↦ ⟨z,hz,h⟩

theorem near_side (h : Near N p X z) :
    a N p X = 1-w X ∧ a N p X + w X/4 < z.re := by
  rw [a,ite_eq_left (show ∃ s, Near N p X s from ⟨z,h⟩)]
  exact ⟨rfl,by linarith only [h.2]⟩

theorem far_side (hn : threshold ≤ N) (hz : Candidate N p z) (h : ¬ Near N p X z) :
    a N p X = 1-w X/2 ∧ z.re + w X/4 ≤ a N p X := by
  have ht : z.re ≤ 1-3*w X/4 := le_of_not_gt fun hh ↦ h ⟨hz,hh⟩
  rw [a,ite_eq_right (mt (branch hn hz X).mp ht.not_gt)]
  exact ⟨rfl,by linarith only [ht]⟩

/-- The equality case in the cutoff lies outside the rectangle.
Each candidate misses each of the three infinite lines by w/4. -/
theorem gaps (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Candidate N p z) :
    w X/4 ≤ |a N p X-z.re| ∧ w X/4 ≤ |T X-z.im| ∧ w X/4 ≤ |-T X-z.im| := by
  have hi := (real_box hn hz.1 hz.2.1 hz.2.2).1
  have hu : w X/4 ≤ T X := by linarith only [(widths hy).2,height_min hy]
  rw [hi,sub_zero,sub_zero,abs_neg]
  refine ⟨?_,hu.trans (le_abs_self _),hu.trans (le_abs_self _)⟩
  by_cases h : Near N p X z
  · rw [abs_sub_comm]
    exact le_trans (by linarith only [(near_side h).2]) (le_abs_self _)
  exact le_trans (by linarith only [(far_side hn hz h).2]) (le_abs_self _)

def OnLine (N : ℕ) (p : Pair) (X : ℝ) (s : ℂ) : Prop :=
  s.re = a N p X ∨ |s.im| = T X

theorem distance (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Candidate N p z)
    (hs : OnLine N p X s) : w X/4 ≤ ‖s-z‖ := by
  obtain ⟨hl,ht,hb⟩ := gaps hn hy hz
  rcases hs with h|h
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rwa [Complex.sub_re,h]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im]
  rcases le_total 0 s.im with h0|h0
  · rw [abs_of_nonneg h0] at h
    rwa [h]
  rw [abs_of_nonpos h0] at h
  rwa [show s.im = -T X by linarith only [h]]

theorem left_gap (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) (t : ℝ) :
    w X/4 ≤ ‖(a N p X : ℂ) + t * Complex.I - z‖ :=
  distance hn hy hz (.inl (by simp))

theorem horizontal_gap (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) (σ : ℝ) :
    w X/4 ≤ ‖(σ : ℂ) + T X * Complex.I - z‖ ∧
    w X/4 ≤ ‖(σ : ℂ) - T X * Complex.I - z‖ := by
  have h : 0 ≤ T X := by linarith only [height_min hy]
  exact ⟨distance hn hy hz (.inr (by simp [abs_of_nonneg h])),
    distance hn hy hz (.inr (by simp [abs_of_nonneg h]))⟩

theorem inside (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Near N p X z) :
    a N p X + w X/4 < z.re ∧ z.re < 1 ∧ z.re < b X ∧ |z.im| < T X := by
  obtain ⟨hi,_,hu⟩ := real_box hn hz.1.1 hz.1.2.1 hz.1.2.2
  exact ⟨(near_side hz).2,hu,hu.trans (sides hy).1,by rw [hi,abs_zero]; linarith [height_min hy]⟩

#print axioms gaps
#print axioms distance
#print axioms inside

/- Relate the height in Region81 to the contour parameter, keeping
one additional unit for the local partial-fraction disks. -/
theorem node_scale (hn : threshold ≤ N) (hk : k ≠ 0) :
    log N ≤ 2*log (node N k) := by
  linarith only [A80N05.node_log hn hk,log_natCast_nonneg N]

theorem low_node (hn : threshold ≤ N) (hk : k ≠ 0)
    (hp : p ∈ low N (node N k)) : p ∈ low N N := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  have hm : (node N k:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have hx : 0 < (node N k:ℝ) := by linarith only [(node_size hn hk).1]
  exact Finset.mem_filter.mpr ⟨ha,hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) (log_le_log hx hm) 7) (by norm_num))⟩

private theorem size_cutoff (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X) :
    cutoff N ≤ log X ^ 8 := by
  unfold cutoff
  have hx : 0 < log X := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg N) hu 7)
      (by norm_num : (0:ℝ) ≤ 10^30)).trans ?_
  rw [mul_pow,← mul_assoc,pow_succ (log X) 7]
  rw [mul_comm (log X ^ 7)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)

private theorem height_upper (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hu : log N ≤ 2*log X) :
    log (18 * cutoff N ^ 2 * (T X + 4)) ≤ L X := by
  have h := cutoff_ge hn
  have hy1 : 1 ≤ log X := by linarith
  have hy0 : 0 < log X := by linarith
  have ht := height_min hy
  have hc := size_cutoff hy hu
  have hu' : T X + 4 ≤ 3 * log X ^ 40 := by unfold T at *; linarith only [ht]
  have hpow : 18 * cutoff N ^ 2 * (T X + 4) ≤ log X ^ 100 := by
    calc
      _ ≤ 18 * (log X ^ 8)^2 * (3 * log X ^ 40) := by gcongr
      _ = 54 * log X ^ 56 := by ring
      _ ≤ log X ^ 44 * log X ^ 56 := mul_le_mul_of_nonneg_right
        ((by linarith : 54 ≤ log X).trans (le_self_pow₀ hy1 (by decide))) (by positivity)
      _ = _ := by ring
  have h0 : 0 < cutoff N := by linarith
  have ht0 : 0 < T X := by linarith
  have hh := log_le_log (by positivity) hpow
  rw [log_pow,Nat.cast_ofNat] at hh
  exact hh

theorem height_bound (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hu : log N ≤ 2*log X) : Region81.height N (T X+1) ≤ L X := by
  have hh := height_upper hn hy hu
  have hq := cutoff_ge hn
  have hq0 : 0 < cutoff N := by linarith
  have ht : 0 < T X := by linarith only [height_min hy]
  refine max_le ((log_le_log (by positivity) (le_mul_of_one_le_right
    (by positivity) (by linarith : 1 ≤ T X+4))).trans hh) ?_
  refine (log_le_log (by positivity) ?_).trans hh
  rw [show T X + 1 + 3 = T X + 4 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hq]) (by positivity)

theorem wide (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X) :
    3*w X ≤ Region81.width N (T X+1) := by
  have ht := height_bound hn hy hu
  have hh : 0 < Region81.height N (T X+1) := (Region81.positive hn).trans_le (le_max_left _ _)
  have hl := hh.trans_le ht
  rw [w,A81N11.width,Region81.width,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht,hl]

/-- A closed strip wider than the whole rectangle. No evenness needed. -/
theorem classify (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) (hz : Root p z) (ht : |z.im| ≤ T X+1)
    (hl : 1-2*w X ≤ z.re) : Candidate N p z := by
  exact Region81.strip hn hp hz ht
    (by linarith only [hl,wide hn hy hu,(widths hy).1])

theorem zero_iff (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) :
    (Root p z ∧ a N p X ≤ z.re ∧ |z.im| ≤ T X) ↔ Near N p X z := by
  have hw := (widths hy).1
  constructor
  · rintro ⟨hz,hl,ht⟩
    have hc := classify hn hy hu hp hz (by linarith only [ht])
      (by linarith only [hl,(bounds N p hy).1,hw])
    by_contra h
    linarith only [(far_side hn hc h).2,hl,hw]
  · intro h
    exact ⟨h.1.2.1,by linarith only [(near_side h).2,hw],(inside hn hy h).2.2.2.le⟩

theorem rectangle (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    (LFunction p.2 z = 0 ∧ a N p X ≤ z.re ∧ z.re ≤ b X ∧ |z.im| ≤ T X) ↔
      Near N p X z := by
  constructor
  · rintro ⟨hz,hl,_,ht⟩
    exact (zero_iff hn hy hu hp).mp ⟨⟨inferInstance,hz⟩,hl,ht⟩
  intro h
  obtain ⟨⟨_,hz⟩,hl,ht⟩ := (zero_iff hn hy hu hp).mpr h
  exact ⟨hz,hl,(inside hn hy h).2.2.1.le,ht⟩

theorem regular (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z)
    (hl : a N p X ≤ s.re) (ht : |s.im| ≤ T X) : LFunction p.2 s ≠ 0 :=
  fun hz ↦ h ⟨s,(zero_iff hn hy hu hp).mp ⟨⟨inferInstance,hz⟩,hl,ht⟩⟩

theorem except_one (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hz : Near N p X z) (hr : r ∈ low N N) [NeZero r.1]
    (hl : a N r X ≤ s.re) (ht : |s.im| ≤ T X) (hne : r ≠ p ∨ s ≠ z) :
    LFunction r.2 s ≠ 0 := by
  intro hs
  have ht' := (zero_iff hn hy hu hr).mp ⟨⟨inferInstance,hs⟩,hl,ht⟩
  have he := Page81.unique hn ht'.1 hz.1
  exact hne.elim (fun h ↦ h he.1) (fun h ↦ h he.2)

theorem simple [NeZero p.1] (hn : threshold ≤ N) (hz : Near N p X z) :
    LFunction p.2 z = 0 ∧ analyticOrderNatAt (LFunction p.2) z = 1 := by
  obtain ⟨_,he⟩ := hz.1.2.1
  exact ⟨he,simple_box hn hz.1.1 he hz.1.2.2⟩

#print axioms wide
#print axioms rectangle
#print axioms except_one
#print axioms simple

/-- The only possible zero that can approach the contour is the retained
candidate. All other zeros below height T+1 have a real gap on the full strip. -/
theorem gap_or_near (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) (hz : Root p z) (ht : |z.im| ≤ T X+1) :
    z.re + w X/4 ≤ a N p X ∨ Near N p X z := by
  by_cases h : 1-2*w X ≤ z.re
  · have hc := classify hn hy hu hp hz ht h
    exact or_iff_not_imp_right.mpr fun he ↦ (far_side hn hc he).2
  exact .inl (by linarith only [h,(widths hy).1,(bounds N p hy).1])

theorem all_distance (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hu : log N ≤ 2*log X) (hp : p ∈ low N N) (hz : Root p z)
    (hl : a N p X ≤ s.re) (ht : |s.im| ≤ T X) (hs : OnLine N p X s) :
    w X/4 ≤ ‖s-z‖ := by
  by_cases hv : |z.im| ≤ T X+1
  · rcases gap_or_near hn hy hu hp hz hv with hg|he
    · refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re]
      linarith only [hg,hl]
    exact distance hn hy he.1 hs
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,abs_sub_comm]
  exact le_trans (by linarith only [hv,ht,(widths hy).2]) (abs_sub_abs_le_abs_sub _ _)

theorem right_distance (hp : p ∈ low N N)
    (hz : Root p z) (hs : s.re = b X) : (log X)⁻¹ ≤ ‖s-z‖ := by
  obtain ⟨_,hz⟩ := hz
  have hr : z.re < 1 := lt_of_not_ge fun h ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re p.2
      (Or.inl (Page81.principal_excluded (Finset.mem_filter.mp hp).1)) h hz
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re,hs,b]
  linarith only [hr]

theorem margin (hy : 10^38 ≤ log X) : (log X)⁻¹ ≤ w X/4 := by
  have hl := log_min hy
  have hl0 : 0 < log (log X) := by linarith
  rw [w,A81N11.width,L,← div_mul_eq_div_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [hl,Article169.A81N11.log_four hy]

private theorem freq (hn : threshold ≤ N) (hy : 10^38 ≤ log X)
    (hu : log N ≤ 2*log X) (hp : p ∈ low N N) [NeZero p.1]
    {t : ℝ} (ht : |t| ≤ T X) : log (Bt p.1 t) ≤ L X := by
  have hq := cutoff_ge hn
  have hq0 : 0 < cutoff N := by linarith
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (le_trans (by decide) (above hn) : 1 ≤ N)
  refine (log_control hn hn1 le_rfl hp t).1.trans ?_
  unfold heightLog
  exact (log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (by linarith only [ht] : |t| + 3 ≤ T X + 4) (by positivity))).trans (height_upper hn hy hu)

private theorem price (hy : 10^38 ≤ log X) :
    16000*(L X)^2 + 10*L X*log X ≤ log X ^ 2 := by
  have hl := log_min hy
  have h0 : 0 < log X := by linarith
  have h1 : 100 * L X ≤ log X := by
    unfold L
    nlinarith only [hl,Article169.A81N11.log_four hy]
  have h2 : 16000*(L X)^2 ≤ 16000 * log X := by
    unfold L
    linarith only [Article169.A81N11.log_four hy,sq_nonneg (log (log X))]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 h0.le,mul_le_mul_of_nonneg_right hy h0.le,h0]

private theorem derivative_bound (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (hl : 5/6 ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ T X)
    (hd : ∀ ρ : ℂ, LFunction p.2 ρ = 0 → (log X)⁻¹ ≤ ‖s-ρ‖) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log X ^ 2 := by
  have hχ := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  have hc : ‖s - (3/2 + Complex.I*s.im)‖ ≤ 2/3 := by
    rw [show s - (3/2 + Complex.I*s.im) = ((s.re-3/2:ℝ):ℂ) by
      apply Complex.ext <;> simp,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hl,hr]
  have hy0 : 0 < log X := by linarith
  have hg : 0 < (log X)⁻¹ := by positivity
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hd s hz
    rw [sub_self,norm_zero] at h
    exact hg.not_ge h
  refine ⟨hne,(logDeriv_le_of_dist hχ s.im hc hne hg (fun ρ hz _ ↦ hd ρ hz)).trans ?_⟩
  have hY := freq hn hy hu hp ht
  have hB := one_le_log_Bt (N:=p.1) s.im
  have hy' := L_min hy
  have h109 : 1/10 ≤ log (10/9) := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 : K0 * log (Bt p.1 s.im) ≤ 16000 * L X ^ 2 :=
    mul_le_mul K0_le (hY.trans (by nlinarith only [hy'])) (by linarith only [hB]) (by norm_num)
  have h2 : log (Bt p.1 s.im) / log (10/9) ≤ 10 * L X := by
    rw [div_le_iff₀ (by linarith only [h109])]
    linarith only [hY,mul_le_mul_of_nonneg_left h109 (by linarith only [hy'] : 0 ≤ L X)]
  have h3 := div_le_div_of_nonneg_right h2 hg.le
  simp only [div_inv_eq_mul] at h3 ⊢
  linarith only [h1,h3,price hy]

/-- Nonvanishing and a common bound for the logarithmic derivative on
all four sides, including when the enclosed simple root is present. -/
theorem perimeter (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (hl : a N p X ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ T X) (hs : OnLine N p X s ∨ s.re = b X) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log X ^ 2 := by
  have hd (ρ : ℂ) (hz : LFunction p.2 ρ = 0) : (log X)⁻¹ ≤ ‖s-ρ‖ := by
    have hρ : Root p ρ := ⟨inferInstance,hz⟩
    rcases hs with h|h
    · exact (margin hy).trans (all_distance hn hy hu hp hρ hl ht h)
    exact right_distance hp hρ h
  exact derivative_bound hn hy hu hp ((bounds N p hy).2.2.1.trans hl) hr ht hd

#print axioms all_distance
#print axioms perimeter

/-- The single estimate needed for the vertical and both horizontal
segments, also valid on the right hand vertical segment. -/
theorem node_perimeter (hn : threshold ≤ N) (hk : k ≠ 0)
    (hp : p ∈ low N (node N k)) [NeZero p.1]
    (hl : a N p (node N k) ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ T (node N k)) (hs : OnLine N p (node N k) s ∨ s.re = b (node N k)) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log (node N k) ^ 2 :=
  perimeter hn (node_size hn hk).2 (node_scale hn hk) (low_node hn hk hp) hl hr ht hs

theorem node_rectangle (hn : threshold ≤ N) (hk : k ≠ 0)
    (hp : p ∈ low N (node N k)) [NeZero p.1] :
    (LFunction p.2 z = 0 ∧ a N p (node N k) ≤ z.re ∧ z.re ≤ b (node N k) ∧
      |z.im| ≤ T (node N k)) ↔ Near N p (node N k) z :=
  rectangle hn (node_size hn hk).2 (node_scale hn hk) (low_node hn hk hp)

theorem node_save (hn : threshold ≤ N) (hk : k ≠ 0) (p : Pair) :
    (node N k:ℝ) ^ a N p (node N k) ≤ (node N k:ℝ) / T (node N k) ^ 2 :=
  save N p (node_size hn hk).1 (node_size hn hk).2

theorem node_far (hn : threshold ≤ N) (hk : k ≠ 0)
    (hz : Candidate N p z) (h : ¬ Near N p (node N k) z) :
    (node N k:ℝ) ^ z.re / z.re ≤ 0.01 * node N k / log (node N k) ^ 14 :=
  far hn (node_size hn hk).1 (node_size hn hk).2 hz h

#print axioms node_perimeter
#print axioms node_rectangle
#print axioms node_save
#print axioms node_far

/- A simple real zero contributes the same Mellin factor as the
principal pole, at the rescaled smoothing parameter εβ, divided by β. -/
open LeanLab.PNTPort.PsiChi
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.supp Article169.A81N11.rho_err from A81N11

def kernel (δ : ℝ) (z : ℂ) :=
  mellin (fun x ↦ (Smooth1 Article169.A81N11.bump δ x : ℂ)) z

theorem rescale {δ : ℝ} (he : 0 < δ) (hb : 0 < β) :
    kernel δ (β:ℂ) = (β:ℂ)⁻¹ * kernel (δ*β) 1 := by
  unfold kernel
  rw [MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp he
       (by simpa using hb : 0 < (β:ℂ).re),
      MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp
        (mul_pos he hb) (by simp : 0 < (1:ℂ).re)]
  rw [inv_one,one_mul,mul_one,Complex.ofReal_mul]

theorem kernel_error {δ : ℝ} (he : 0 < δ) (hu : δ ≤ 1/2) (hb : 0 < β) (hb' : β ≤ 1) :
    ‖kernel δ (β:ℂ) - (β:ℂ)⁻¹‖ ≤ 2*δ := by
  have h : ‖kernel (δ*β) 1 - 1‖ ≤ 2*(δ*β) :=
    Article169.A81N11.rho_err (mul_pos he hb) ((mul_le_of_le_one_right he.le hb').trans hu)
  rw [rescale he hb,← mul_sub_one,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β⁻¹)).trans_eq (by field_simp)

/-- Unsigned smoothed contribution, before the minus sign from -L'/L. -/
def smoothTerm (X : ℝ) (z : ℂ) : ℂ := kernel (ε X) z * (X:ℂ)^z

theorem smooth_error (hn : threshold ≤ N) (hx : 3 < X) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) :
    ‖smoothTerm X z - ((X ^ z.re / z.re : ℝ):ℂ)‖ ≤ 2*ε X*X := by
  obtain ⟨hi,hb,hu⟩ := real_box hn hz.1 hz.2.1 hz.2.2
  have hx0 : 0 < X := by linarith
  have hb0 : 0 < z.re := by linarith
  have he := (sides hy).2.2
  have heq : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  have he' : smoothTerm X z = kernel (ε X) (z.re:ℂ) * (X:ℂ)^(z.re:ℂ) := by
    rw [heq]; rfl
  rw [he',Complex.ofReal_div,Complex.ofReal_cpow hx0.le,div_eq_inv_mul,← sub_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.ofReal_re]
  exact mul_le_mul (kernel_error he.1 he.2 hb0 hu.le)
    (rpow_le_self_of_one_le (by linarith) hu.le) (by positivity) (by have := he.1; positivity)

private theorem tiny (hx : 3 < X) (hy : 10^38 ≤ log X) :
    2*ε X*X ≤ 0.001*X/log X^14 := by
  have hl : 0 < log X := by linarith
  have hp : 0 < X := by linarith
  unfold ε
  field_simp
  nlinarith only [hy]

/-- Uniform in the branch choice: crossing a simple pole and discarding
a more distant real root both have the same explicit error bound. -/
theorem correction (hn : threshold ≤ N) (hx : 3 < X) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) :
    ‖(if Near N p X z then smoothTerm X z else 0) - ((X^z.re / z.re : ℝ):ℂ)‖ ≤
      0.001 * X / log X ^ 14 := by
  split
  · exact (smooth_error hn hx hy hz).trans (tiny hx hy)
  next h =>
    have hb := (real_box hn hz.1 hz.2.1 hz.2.2).2.1
    have hx0 : 0 < X := by linarith
    have hb0 : 0 < z.re := by linarith
    rw [zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact far_power hx hy hb.le (le_of_not_gt fun e ↦ h ⟨hz,e⟩)

theorem node_correction (hn : threshold ≤ N) (hk : k ≠ 0) (hz : Candidate N p z) :
    ‖(if Near N p (node N k) z then smoothTerm (node N k) z else 0) -
        (((node N k:ℝ)^z.re / z.re : ℝ):ℂ)‖ ≤ 0.001 * node N k / log (node N k)^14 :=
  correction hn (node_size hn hk).1 (node_size hn hk).2 hz

#print axioms rescale
#print axioms smooth_error
#print axioms correction
#print axioms node_correction

/- Global consequence: only the decaying branch can switch from a
retained root to a discarded one as the node varies. -/
theorem w_mono {Y : ℝ} (hy : 10^38 ≤ log X) (hX : 0 < X) (hXY : X ≤ Y) : w Y ≤ w X := by
  have hl := log_le_log hX hXY
  have h : L X ≤ L Y := mul_le_mul_of_nonneg_left
    (log_le_log (by linarith only [hy]) hl) (by norm_num)
  have hx : 0 < L X := by linarith only [L_min hy]
  unfold w A81N11.width
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem near_mono {Y : ℝ} (hy : 10^38 ≤ log X) (hX : 0 < X) (hXY : X ≤ Y)
    (h : Near N p Y z) : Near N p X z :=
  ⟨h.1, by linarith only [h.2,w_mono hy hX hXY]⟩

theorem log_saving (hy : 10^38 ≤ log X) (hu : β ≤ 1 - 3 * w X / 4) :
    375 * log (log X) ≤ (1 - β) * log X := by
  have hy0 : 0 < log X := by linarith
  have hl0 : 0 < log (log X) := by linarith only [log_min hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 3*w X/4 ≤ 1-β by linarith only [hu]) hy0.le)
  unfold w A81N11.width L
  field_simp
  linarith only [Article169.A81N11.log_four hy]

private theorem huge (hn : threshold ≤ N) : 10^38 ≤ log N := by
  linarith only [K15.huge hn]

theorem discarded (hn : threshold ≤ N) (hz : Candidate N p z) (hf : ¬ Near N p N z) :
    375 * log (log N) ≤ (1-z.re) * log N ∧ Decay79.Decays N p.1 z.re := by
  have hl := huge hn
  have h := log_saving hl (le_of_not_gt fun e ↦ hf ⟨hz,e⟩)
  refine ⟨h,le_trans ?_ h⟩
  have hp : 0 < p.1 := lt_of_lt_of_le (by decide) (Page81.large hn hz)
  have hφ : 1 ≤ (p.1.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hφ' := zero_lt_one.trans_le hφ
  have hp0 : 0 < log N := by linarith only [hl]
  have hh : log 10000 ≤ log (log N) :=
    log_le_log (by norm_num) (by linarith only [hl])
  rw [log_div (by positivity) hφ'.ne',log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat]
  linarith only [hh,log_min hl,log_nonneg hφ]

theorem uniform_far (hn : threshold ≤ N) (hk : k ≠ 0)
    (hz : Candidate N p z) (hf : ¬ Near N p N z) :
    (node N k : ℝ)^z.re ≤ (node N k:ℝ)/log N ^ 374 := by
  have hn0 : 0 < log N := by linarith only [huge hn]
  have hx0 : 0 < (node N k:ℝ) := by linarith only [(node_size hn hk).1]
  have hz1 := (real_box hn hz.1 hz.2.1 hz.2.2).2.2
  have h := mul_le_mul_of_nonneg_left (A80N05.node_log hn hk) (sub_nonneg.mpr hz1.le)
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hx0,
    log_div hx0.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [h,(discarded hn hz hf).1,log_min (huge hn)]

theorem nondecay_near (hn : threshold ≤ N) (hk : k ≠ 0)
    (hz : Candidate N p z) (hd : ¬ Decay79.Decays N p.1 z.re) : Near N p (node N k) z := by
  have hnz : Near N p N z := by
    by_contra h
    exact hd (discarded hn hz h).2
  have hm : (node N k:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  exact near_mono (node_size hn hk).2 (by linarith only [(node_size hn hk).1]) hm hnz

open private Article169.A81N12.phi_sq from A81N12

theorem conductor (hn : threshold ≤ N) (he : Even N) (hz : Candidate N p z)
    (hd : ¬ Decay79.Decays N p.1 z.re) :
    (p.1:ℝ) < (10000 * log N ^ 2)^2 := by
  obtain ⟨hp,hs,hc,_,_,_,h1,_⟩ := Region81.isolate hn he hz
  have hp0 : 0 < p.1 := lt_of_lt_of_le (by decide) hp
  have hφ : 0 < (p.1.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp0)
  have h : 1 < 10000 * log N ^ 2 / p.1.totient := by
    by_contra! h
    exact hd ((log_nonpos (by positivity) h).trans
      (mul_nonneg (sub_nonneg.mpr h1.le) (log_natCast_nonneg N)))
  exact (Article169.A81N12.phi_sq he hs hc).trans_lt
    (pow_lt_pow_left₀ ((one_lt_div hφ).mp h) hφ.le (by decide : 2 ≠ 0))

/-- A non-decaying candidate is low at every nonzero node and actually
crossed in its contour shift. -/
theorem nondecay_node (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hz : Candidate N p z) (hd : ¬ Decay79.Decays N p.1 z.re) :
    p ∈ low N (node N k) ∧ Near N p (node N k) z ∧
    a N p (node N k) = 1-w (node N k) := by
  have hh := nondecay_near hn hk hz hd
  refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz.1).1).1,
    (conductor hn he hz hd).le.trans ?_⟩,hh,(near_side hh).1⟩
  have hl : 1 ≤ log (node N k) := by linarith only [(node_size hn hk).2]
  have hn0 := log_natCast_nonneg N
  have hs := node_scale hn hk
  calc
    _ ≤ (10000 * (2 * log (node N k))^2)^2 := by gcongr
    _ = 1600000000 * log (node N k)^4 := by ring
    _ ≤ 10^30 * log (node N k)^7 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide)) (by positivity) (by norm_num)

#print axioms discarded
#print axioms uniform_far
#print axioms nondecay_node

/- Simultaneous version when all characters use one contour. The
choice is independent of the character and agrees with the local
choice at every candidate, by the Page uniqueness theorem. -/
def common (N : ℕ) (X : ℝ) : ℝ :=
  if ∃ p z, Near N p X z then 1-w X else 1-w X/2

theorem common_eq (hn : threshold ≤ N) (hz : Candidate N p z) (X : ℝ) :
    common N X = a N p X := by
  have e : (∃ r s, Near N r X s) ↔ ∃ s, Near N p X s := by
    constructor
    · rintro ⟨r,s,h⟩
      obtain ⟨rfl,rfl⟩ := Page81.unique hn hz h.1
      exact ⟨_,h⟩
    · exact fun ⟨s,h⟩ ↦ ⟨p,s,h⟩
  simp only [common,a,e]

theorem common_save (N : ℕ) (hx : 3 < X) (hy : 10^38 ≤ log X) :
    X ^ common N X ≤ X / T X ^ 2 := by
  unfold common
  split
  · exact Article169.A81N11.save hx hy
  · exact save_half hx hy

theorem common_gaps (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Candidate N p z) :
    w X/4 ≤ |common N X-z.re| ∧ w X/4 ≤ |T X-z.im| ∧ w X/4 ≤ |-T X-z.im| := by
  rw [common_eq hn hz]
  exact gaps hn hy hz

private theorem common_lower (N : ℕ) (hy : 10^38 ≤ log X) : 1-w X ≤ common N X := by
  unfold common
  split <;> linarith only [(widths hy).1]

theorem common_iff (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    (LFunction p.2 z = 0 ∧ common N X ≤ z.re ∧ z.re ≤ b X ∧ |z.im| ≤ T X) ↔
      Near N p X z := by
  by_cases hc : Candidate N p z
  · rw [common_eq hn hc]
    exact rectangle hn hy hu hp
  refine ⟨fun ⟨h,hl,_,ht⟩ ↦ ?_,fun h ↦ (hc h.1).elim⟩
  exact (hc (classify hn hy hu hp ⟨inferInstance,h⟩ (by linarith only [ht])
    (by linarith only [hl,common_lower N hy,(widths hy).1]))).elim

theorem common_perimeter (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (hl : common N X ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ T X) (hs : s.re = common N X ∨ |s.im| = T X ∨ s.re = b X) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log X ^ 2 := by
  have hw := widths hy
  have hm := (common_lower N hy).trans hl
  refine derivative_bound hn hy hu hp (by linarith only [hw.2,hm]) hr ht ?_
  intro z hz
  have h : Root p z := ⟨inferInstance,hz⟩
  by_cases hc : Candidate N p z
  · rw [common_eq hn hc] at hs hl
    rcases hs with he|he|he
    · exact (margin hy).trans (distance hn hy hc (.inl he))
    · exact (margin hy).trans (distance hn hy hc (.inr he))
    exact right_distance hp h he
  refine (margin hy).trans ?_
  by_cases hv : |z.im| ≤ T X+1
  · have hu' : ¬ 1-2*w X ≤ z.re := fun hh ↦ hc (classify hn hy hu hp h hv hh)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re]
    linarith only [hu',hm,hw.1]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,abs_sub_comm]
  exact le_trans (by linarith only [hv,ht,hw.2]) (abs_sub_abs_le_abs_sub _ _)

#print axioms common_save
#print axioms common_gaps
#print axioms common_iff
#print axioms common_perimeter

/- Set-level statements in the rectangle convention used for the
contour integral. The right hand margin is y⁻¹ rather than w/4. -/
open Set Filter MeasureTheory LeanLab.PNTPort
open Complex hiding log

def box (u X : ℝ) := Rectangle ((u:ℂ) - I * T X) ((b X:ℂ) + I * T X)

theorem mem_box {u : ℝ} (hy : 10^38 ≤ log X) (hu : u ≤ 1) :
    s ∈ box u X ↔ u ≤ s.re ∧ s.re ≤ b X ∧ |s.im| ≤ T X := by
  have hub := hu.trans (sides hy).1.le
  have ht : -T X ≤ T X := by linarith only [height_min hy]
  simp only [box,Rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Set.uIcc_of_le hub,Set.uIcc_of_le ht,Set.mem_Icc,abs_le,and_assoc]

theorem in_box (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    (z ∈ box (a N p X) X ∧ LFunction p.2 z = 0) ↔ Near N p X z := by
  rw [mem_box hy (bounds N p hy).2.2.2.le,and_comm]
  exact rectangle hn hy hu hp

theorem disk_inside (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Near N p X z) :
    Metric.closedBall z (log X)⁻¹ ⊆ box (a N p X) X := by
  intro t ht
  have hd : ‖t-z‖ ≤ (log X)⁻¹ := by simpa [Metric.mem_closedBall,dist_eq_norm] using ht
  obtain ⟨hl,hu,_,_⟩ := inside hn hy hz
  have hx := (Complex.abs_re_le_norm (t-z)).trans hd
  have him := (Complex.abs_im_le_norm (t-z)).trans hd
  rw [Complex.sub_re,abs_le] at hx
  rw [Complex.sub_im,(real_box hn hz.1.1 hz.1.2.1 hz.1.2.2).1,sub_zero] at him
  refine (mem_box hy (bounds N p hy).2.2.2.le).mpr ⟨?_,?_,?_⟩
  · linarith only [hl,hx.1,margin hy]
  · unfold b
    linarith only [hu,hx.2]
  · linarith only [him,margin hy,(widths hy).2,height_min hy]

theorem interior_near (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hz : Near N p X z) :
    z ∈ interior (box (a N p X) X) := by
  have hl : 0 < log X := by linarith only [hy]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.closedBall_mem_nhds z (inv_pos.mpr hl)) (disk_inside hn hy hz))

theorem ordinary_box (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    ∀ s ∈ box (a N p X) X, LFunction p.2 s ≠ 0 :=
  fun s hs h0 ↦ h ⟨s,(in_box hn hy hu hp).mp ⟨hs,h0⟩⟩

theorem exceptional_box (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    [NeZero p.1] (hz : Near N p X z) :
    z ∈ interior (box (a N p X) X) ∧ LFunction p.2 z = 0 ∧
    analyticOrderNatAt (LFunction p.2) z = 1 ∧
    ∀ s ∈ box (a N p X) X, s ≠ z → LFunction p.2 s ≠ 0 := by
  refine ⟨interior_near hn hy hz,(simple hn hz).1,(simple hn hz).2,?_⟩
  intro s hs hne hs0
  have hp := (Finset.mem_filter.mp hz.1.1).1
  exact hne (Page81.unique hn ((in_box hn hy hu hp).mp ⟨hs,hs0⟩).1 hz.1).2

#print axioms in_box
#print axioms disk_inside
#print axioms ordinary_box
#print axioms exceptional_box

/- The right line is unbounded in the original Perron formula. Majorize
the absolutely convergent series there by the real-axis pole bound. -/
open scoped LSeries.notation
open ArithmeticFunction (vonMangoldt)

theorem right_line {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hy : 10^38 ≤ log X) (hs : s.re = b X) :
    ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ log X + 6 := by
  have hl : 0 < log X := by linarith
  have hs1 : 1 < s.re := hs.symm ▸ (sides hy).1
  have hb : 1 < ((b X:ℝ):ℂ).re := (sides hy).1
  have e := LSeries_chi_vonMangoldt_eq χ hs1
  have hn : ‖deriv (LFunction χ) s / LFunction χ s‖ =
      ‖LSeries (↗χ * ↗vonMangoldt) s‖ := by rw [e,neg_div,norm_neg]
  rw [hn]
  have h1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have h2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hb
  have ht : ∀ n, ‖LSeries.term (↗χ * ↗vonMangoldt) s n‖ ≤
      (LSeries.term (↗vonMangoldt) (b X:ℂ) n).re := by
    intro n
    refine (LSeries.norm_term_le s (g := fun n ↦ (vonMangoldt n : ℂ)) ?_).trans_eq ?_
    · simp only [Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    · rcases eq_or_ne n 0 with rfl|h
      · simp
      have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,← ofReal_natCast,
        norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        norm_cpow_eq_rpow_re_of_pos hp,hs,← ofReal_cpow hp.le,← ofReal_div,ofReal_re]
  have hu : (LSeries (↗vonMangoldt) (b X:ℂ)).re ≤ log X + 6 := by
    simpa only [one_div,inv_inv,b] using A81N05.pole (inv_pos.mpr hl)
  refine le_trans ?_ hu
  rw [LSeries,LSeries,Complex.re_tsum h2]
  exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum ht (Complex.reCLM.summable h2))

#print axioms right_line

/-- Exactly the three logarithmic derivative inputs of the contour bound,
with the full right line and the same constant on both horizontal sides. -/
theorem edges (hn : threshold ≤ N) (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    (∀ t : ℝ, ‖deriv (LFunction p.2) ((b X:ℂ) + t*I) /
      LFunction p.2 ((b X:ℂ) + t*I)‖ ≤ log X + 6) ∧
    (∀ t : ℝ, |t| ≤ T X → ‖deriv (LFunction p.2) ((a N p X:ℂ) + t*I) /
      LFunction p.2 ((a N p X:ℂ) + t*I)‖ ≤ log X ^ 2) ∧
    (∀ σ : ℝ, a N p X ≤ σ → σ ≤ b X →
      ‖deriv (LFunction p.2) ((σ:ℂ) + T X*I) / LFunction p.2 ((σ:ℂ) + T X*I)‖ ≤ log X ^ 2 ∧
      ‖deriv (LFunction p.2) ((σ:ℂ) + (-T X:ℝ)*I) /
        LFunction p.2 ((σ:ℂ) + (-T X:ℝ)*I)‖ ≤ log X ^ 2) := by
  have ht0 : 0 ≤ T X := by linarith only [height_min hy]
  have ha2 : a N p X ≤ 2 := by linarith only [(bounds N p hy).2.2.2]
  refine ⟨fun t ↦ right_line p.2 hy (by simp),?_,?_⟩
  · intro t ht
    exact (perimeter hn hy hu hp (s:=(a N p X:ℂ) + t*I) (by simp) (by simpa)
      (by simpa) (.inl (.inl (by simp)))).2
  intro σ hl hr
  have h2 := hr.trans (sides hy).2.1
  constructor
  · exact (perimeter hn hy hu hp (s:=(σ:ℂ) + T X*I) (by simpa) (by simpa)
      (by simp [abs_of_nonneg ht0]) (.inl (.inr (by simp [abs_of_nonneg ht0])))).2
  exact (perimeter hn hy hu hp (s:=(σ:ℂ) + (-T X:ℝ)*I) (by simpa) (by simpa)
    (by simp [abs_of_nonneg ht0]) (.inl (.inr (by simp [abs_of_nonneg ht0])))).2

#print axioms edges

open private Article169.A81N11.bump_nn Article169.A81N11.bump_mass from A81N11

def integrand (p : Pair) [NeZero p.1] (X : ℝ) :=
  SmoothedChiIntegrand p.2 Article169.A81N11.bump (ε X) X

theorem differentiable_off (hn : threshold ≤ N) (hx : 3 < X)
    (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (hs : s ∈ box (a N p X) X) (h : ¬ Near N p X s) :
    DifferentiableAt ℂ (integrand p X) s := by
  have he := (sides hy).2.2
  have hl := ((mem_box hy (bounds N p hy).2.2.2.le).mp hs).1
  exact integrand_differentiableAt (Page81.principal_excluded (Finset.mem_filter.mp hp).1)
    Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp
    Article169.A81N11.bump_mass (by linarith only [hx]) he.1 (by linarith only [he.2])
    (by linarith only [hl,(bounds N p hy).2.2.1])
    (fun hh ↦ h ((in_box hn hy hu hp).mp ⟨hs,hh⟩))

theorem punctured (hn : threshold ≤ N) (hx : 3 < X)
    (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    [NeZero p.1] (hz : Near N p X z) :
    HolomorphicOn (integrand p X) (box (a N p X) X \ {z}) := by
  intro s hs
  have hp := (Finset.mem_filter.mp hz.1.1).1
  exact (differentiable_off hn hx hy hu hp hs.1
    (fun h ↦ hs.2 (Page81.unique hn h.1 hz.1).2)).differentiableWithinAt

/-- The actual finite shift in the branch where no pole is crossed. -/
theorem ordinary_shift (hn : threshold ≤ N) (hx : 3 < X)
    (hy : 10^38 ≤ log X) (hu : log N ≤ 2*log X)
    (hp : p ∈ low N N) [NeZero p.1] (h : ¬ ∃ z, Near N p X z) :
    VIntegral (integrand p X) (b X) (-T X) (T X) =
      VIntegral (integrand p X) (a N p X) (-T X) (T X) -
      HIntegral (integrand p X) (a N p X) (b X) (-T X) +
      HIntegral (integrand p X) (a N p X) (b X) (T X) := by
  have hh : HolomorphicOn (integrand p X)
      (Rectangle ((a N p X:ℂ) - I * T X) ((b X:ℂ) + I * T X)) := by
    intro s hs
    exact (differentiable_off hn hx hy hu hp hs (fun hz ↦ h ⟨s,hz⟩)).differentiableWithinAt
  have hrect := HolomorphicOn.vanishesOnRectangle hh Set.Subset.rfl
  simp only [RectangleIntegral,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,
    mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
    zero_sub] at hrect
  linear_combination hrect

#print axioms punctured
#print axioms ordinary_shift
end Article169.B81N09
