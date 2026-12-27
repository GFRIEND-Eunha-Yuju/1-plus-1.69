import Close85
import B81N12
import Near82
import B81N13

/-! A single exceptional pair on the full real interval of scales.
Only the height changes with X. The packet, Page radius and exceptional
pair are indexed by the original N throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 65536
open scoped Classical Real
namespace Article169.A86N02
open Real Finset A80N05 B81N09
open A81N05 (Root cutoff)
open Page81 (Candidate)
open DirichletCharacter (LFunction)
open LeanLab.PNTPort LeanLab.PNTPort.DirichletZF
open Complex (I Rectangle)
variable {N k : ℕ} {p r : Pair} {X Y y t : ℝ} {s z u : ℂ}

/-- The lower cut controls all contour estimates. The upper cut is
used to embed the local packet in the fixed packet of N. -/
structure Scale (N : ℕ) (X : ℝ) : Prop where
  pos : 0 < X
  lower : 0.41 * log N ≤ log X
  upper : log X ≤ log N

theorem tall (hn : threshold ≤ N) (h : 0.41 * log N ≤ y) : 10^38 ≤ y := by
  linarith only [h,Grid80.tall hn]

theorem Scale.size (h : Scale N X) (hn : threshold ≤ N) : 3 < X ∧ 10^38 ≤ log X := by
  have hy := tall hn h.lower
  exact ⟨by linarith only [hy,log_le_sub_one_of_pos h.pos],hy⟩

theorem Scale.low_sub (h : Scale N X) (hn : threshold ≤ N) : low N X ⊆ low N N := by
  intro r hr
  obtain ⟨hp,hp'⟩ := mem_filter.mp hr
  have hy : 0 ≤ log X := le_trans (by norm_num) (tall hn h.lower)
  exact mem_filter.mpr ⟨hp,hp'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy h.upper 7) (by norm_num))⟩

theorem node_scale (hn : threshold ≤ N) (hk : k ≠ 0) : Scale N (A78N12.node N k) := by
  have hp : 0 < (A78N12.node N k : ℝ) := by linarith only [(node_size hn hk).1]
  exact ⟨hp,by linarith only [A80N05.node_log hn hk,log_natCast_nonneg N],
    log_le_log hp (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _)))⟩

/-- This still controls the cutoff at N even at the lower endpoint. -/
theorem cutoff_bound (hy : 10^38 ≤ y) (h : 0.41 * log N ≤ y) :
    cutoff N ≤ y^8 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hN := log_natCast_nonneg N
  calc
    cutoff N ≤ 10^30 * (3*y)^7 := by unfold cutoff; gcongr; linarith only [h,hy0]
    _ = (10^30*3^7)*y^7 := by ring
    _ ≤ y*y^7 := by gcongr; linarith only [hy]
    _ = y^8 := by ring

/-- The margin of one covers the radius-3/4 disks. -/
theorem height_bound (hn : threshold ≤ N) (h : 0.41 * log N ≤ y) :
    Region81.height N (y^40+1) ≤ 49 * log y := by
  have hy := tall hn h
  have h1 : 1 ≤ y := by linarith only [hy]
  have h0 := zero_lt_one.trans_le h1
  have hc := cutoff_bound hy h
  have hq := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have h40 := one_le_pow₀ (n:=40) h1
  rw [show 49 * log y = log (y^49) by rw [log_pow]; norm_num]
  refine max_le (log_le_log (by positivity) ?_) (log_le_log (by positivity) ?_)
  · calc
      _ ≤ 18 * (y^8)^2 := by gcongr
      _ = 18 * y^16 := by ring
      _ ≤ y^33 * y^16 := by
        have hu := le_self_pow₀ h1 (show 33 ≠ 0 by decide)
        gcongr
        linarith only [hu,hy]
      _ = _ := by ring
  · calc
      _ ≤ 6 * y^8 * (5*y^40) := by gcongr; linarith only [h40]
      _ = 30 * y^48 := by ring
      _ ≤ y*y^48 := by gcongr; linarith only [hy]
      _ = _ := by ring

theorem width_margin (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X) :
    7.8 * w X < Region81.width N (T X + 1) := by
  have hr : 0 < Region81.height N (T X + 1) :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  have hl : 0 < L X := zero_lt_one.trans_le (L_min (tall hn h))
  have hL : Region81.height N (T X + 1) ≤ 0.49 * L X := by
    unfold T L
    linarith only [height_bound hn h]
  unfold w A81N11.width Region81.width
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hr,hL]

/-- A closed strip more than seven times as wide as the contour offset. -/
theorem classify (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) (hz : Root p z) (ht : |z.im| ≤ T X + 1)
    (hl : 1 - 7.8 * w X ≤ z.re) : Candidate N p z :=
  Region81.strip hn hp hz ht (by linarith only [hl,width_margin hn h])

theorem near_zero (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (hz : LFunction p.2 z = 0)
    (ht : |z.im| ≤ T X + 1) :
    z.re ≤ 1 - 3 * w X ∨ Candidate N p z := by
  by_cases hl : z.re ≤ 1 - 3 * w X
  · exact .inl hl
  exact .inr (classify hn h hp ⟨inferInstance,hz⟩ ht
    (by linarith only [hl,(widths (tall hn h)).1]))

/-- Distinct real scales and distinct local packets still refer to the
same pair and the very same complex zero. -/
theorem unique (hn : threshold ≤ N) (hx : Scale N X) (hy : Scale N Y)
    (hp : p ∈ low N X) (hr : r ∈ low N Y)
    (hz : Root p z) (hu : Root r u)
    (ht : |z.im| ≤ T X + 1) (ht' : |u.im| ≤ T Y + 1)
    (hl : 1 - 7.8*w X ≤ z.re) (hl' : 1 - 7.8*w Y ≤ u.re) :
    p = r ∧ z = u :=
  Page81.unique hn (classify hn hx.lower (hx.low_sub hn hp) hz ht hl)
    (classify hn hy.lower (hy.low_sub hn hr) hu ht' hl')

theorem zero_iff (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X) (hp : p ∈ low N N) :
    (Root p z ∧ a N p X ≤ z.re ∧ |z.im| ≤ T X) ↔ Near N p X z := by
  have hy := tall hn h
  have hw := (widths hy).1
  constructor
  · rintro ⟨hz,hl,ht⟩
    have hc := classify hn h hp hz (by linarith only [ht])
      (by linarith only [hl,(bounds N p hy).1,hw])
    by_contra hf
    linarith only [(far_side hn hc hf).2,hl,hw]
  · intro hz
    exact ⟨hz.1.2.1,by linarith only [(near_side hz).2,hw],(inside hn hy hz).2.2.2.le⟩

theorem rectangle (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] :
    (LFunction p.2 z = 0 ∧ a N p X ≤ z.re ∧ z.re ≤ b X ∧ |z.im| ≤ T X) ↔
      Near N p X z := by
  constructor
  · rintro ⟨hz,hl,_,ht⟩
    exact (zero_iff hn h hp).mp ⟨⟨inferInstance,hz⟩,hl,ht⟩
  intro hc
  obtain ⟨⟨_,hz⟩,hl,ht⟩ := (zero_iff hn h hp).mpr hc
  exact ⟨hz,hl,(inside hn (tall hn h) hc).2.2.1.le,ht⟩

theorem regular (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (h0 : ¬ ∃ z, Near N p X z)
    (hl : a N p X ≤ s.re) (ht : |s.im| ≤ T X) : LFunction p.2 s ≠ 0 :=
  fun hz => h0 ⟨s,(zero_iff hn h hp).mp ⟨⟨inferInstance,hz⟩,hl,ht⟩⟩

theorem except_one (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hz : Candidate N p z) (hr : r ∈ low N N) [NeZero r.1]
    (hl : a N r X ≤ s.re) (ht : |s.im| ≤ T X) (hne : r ≠ p ∨ s ≠ z) :
    LFunction r.2 s ≠ 0 := by
  intro hs
  have hc := (zero_iff hn h hr).mp ⟨⟨inferInstance,hs⟩,hl,ht⟩
  have e := Page81.unique hn hc.1 hz
  exact hne.elim (fun hh => hh e.1) (fun hh => hh e.2)

/-- At most one pole can occur in the union of all moving rectangles.
The same statement holds for every character in the fixed larger packet. -/
theorem simultaneous (hn : threshold ≤ N) :
    (∀ X : ℝ, Scale N X → ∀ p ∈ low N N, ∀ z : ℂ,
      a N p X ≤ z.re → |z.im| ≤ T X → ¬ Root p z) ∨
    ∃ p z, Candidate N p z ∧ 10^100 ≤ p.1 ∧ z.im = 0 ∧
      ∀ X : ℝ, Scale N X → ∀ r ∈ low N N, ∀ s : ℂ,
        (Root r s ∧ a N r X ≤ s.re ∧ |s.im| ≤ T X) ↔
          (r = p ∧ s = z ∧ 1-3*w X/4 < z.re) := by
  by_cases e : ∃ p z, Candidate N p z
  · obtain ⟨q,v,hv⟩ := e
    refine .inr ⟨q,v,hv,Page81.large hn hv,
      (A81N05.real_box hn hv.1 hv.2.1 hv.2.2).1,?_⟩
    intro X hx r hr s
    rw [zero_iff hn hx.lower hr]
    constructor
    · intro hu
      obtain ⟨rfl,rfl⟩ := Page81.unique hn hu.1 hv
      exact ⟨rfl,rfl,hu.2⟩
    rintro ⟨rfl,rfl,h⟩
    exact ⟨hv,h⟩
  exact .inl fun X hx q hq s hl ht hz =>
    e ⟨q,s,((zero_iff hn hx.lower hq).mp ⟨hz,hl,ht⟩).1⟩

/-- All non-candidates are separated even from the enlarged strip. -/
theorem other_distance (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) (hl : 1-2*w X ≤ s.re) (ht : |s.im| ≤ T X)
    (hz : Root p z) (hc : ¬ Candidate N p z) : 5.8 * w X ≤ ‖s-z‖ := by
  by_cases h' : |z.im| ≤ T X + 1
  · have hlt : z.re < 1-7.8*w X := lt_of_not_ge fun h0 => hc (classify hn h hp hz h' h0)
    refine le_trans ?_ (Complex.re_le_norm (s-z))
    rw [Complex.sub_re]
    linarith only [hl,hlt]
  refine le_trans ?_ (Complex.abs_im_le_norm (s-z))
  rw [Complex.sub_im,abs_sub_comm]
  linarith only [ht,h',abs_sub_abs_le_abs_sub z.im s.im,(widths (tall hn h)).2]

open private Article169.B81N05.disk Article169.B81N05.price from B81N05

theorem frequency (hn : threshold ≤ N) (h : 0.41 * log N ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] (ht : |t| ≤ y^40) :
    log (Bt p.1 t) ≤ 49 * log y := by
  have hc : (p.1:ℝ) ≤ cutoff N := (mem_filter.mp hp).2
  have hv := Z_pos
  have hh := A81N05.Z_le
  have h1 : |t| + 3 ≤ y^40 + 1 + 3 := by linarith only [ht]
  refine le_trans (b := log (6 * cutoff N * (y^40+1+3))) ?_
    ((le_max_right _ _).trans (height_bound hn h))
  apply log_le_log (zero_lt_one.trans (one_lt_Bt _))
  unfold Bt
  calc
    _ ≤ 2 * cutoff N * (y^40+1+3) * 3 := by
      have hq := A81N05.cutoff_ge hn
      gcongr
    _ = _ := by ring

/-- The entire strip outside the sole candidate disk, for real X.
No comparison with a nearby integer sample is used. -/
theorem derivative_wide (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (hl : 1-2*w X ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ T X)
    (hd : ∀ z : ℂ, Candidate N p z → w X/4 ≤ ‖s-z‖) :
    LFunction p.2 s ≠ 0 ∧ Line82.ratio p s ≤ log X / 10000 := by
  have hy := tall hn h
  have hw := (widths hy).1
  have hχ := Page81.principal_excluded (mem_filter.mp hp).1
  have hgap : ∀ z : ℂ, LFunction p.2 z = 0 → w X/4 ≤ ‖s-z‖ := by
    intro z hz
    by_cases hc : Candidate N p z
    · exact hd z hc
    exact le_trans (by linarith only [hw]) (other_distance hn h hp hl ht ⟨inferInstance,hz⟩ hc)
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have hd' := hgap s hz
    rw [sub_self,norm_zero] at hd'
    linarith only [hw,hd']
  refine ⟨hne,(logDeriv_le_of_dist hχ s.im (Article169.B81N05.disk hy hl hu) hne
    (by positivity : 0 < w X / 4) (fun z hz _ => hgap z hz)).trans ?_⟩
  have hB := frequency hn h hp ht
  exact Article169.B81N05.price hy (one_le_log_Bt _) (by linarith only [hB,one_le_log_Bt (N:=p.1) s.im])

theorem perimeter (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (hl : a N p X ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ T X)
    (hs : OnLine N p X s) :
    LFunction p.2 s ≠ 0 ∧ Line82.ratio p s ≤ log X / 10000 := by
  have hy := tall hn h
  exact derivative_wide hn h hp
    (by linarith only [hl,(bounds N p hy).1,(widths hy).1]) hu ht
    (fun _ hz => distance hn hy hz hs)

theorem left (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (t : ℝ) (ht : |t| ≤ T X) :
    Line82.ratio p ((a N p X:ℂ) + t*I) ≤ log X / 10000 := by
  have hu : a N p X ≤ 2 := by linarith only [(bounds N p (tall hn h)).2.2.2]
  exact (perimeter hn h hp (s:=(a N p X:ℂ) + t*I)
    (by simp) (by simpa) (by simpa) (.inl (by simp))).2

theorem horizontal (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) [NeZero p.1] (σ : ℝ) (hl : a N p X ≤ σ) (hu : σ ≤ b X) :
    Line82.ratio p ((σ:ℂ) + (T X:ℂ)*I) ≤ log X / 10000 ∧
    Line82.ratio p ((σ:ℂ) + -(T X:ℂ)*I) ≤ log X / 10000 := by
  have hy := tall hn h
  have ht : 0 ≤ T X := by linarith only [height_min hy]
  have hu' := hu.trans (sides hy).2.1
  constructor
  · exact (perimeter hn h hp (s:=(σ:ℂ) + T X*I) (by simpa) (by simpa)
      (by simp [abs_of_nonneg ht]) (.inr (by simp [abs_of_nonneg ht]))).2
  exact (perimeter hn h hp (s:=(σ:ℂ) + -(T X:ℂ)*I) (by simpa) (by simpa)
    (by simp [abs_of_nonneg ht]) (.inr (by simp [abs_of_nonneg ht]))).2


/-- Compatibility with the local (unclassified) near-zero predicate. -/
theorem candidate_of_near (hn : threshold ≤ N) (h : 0.41 * log N ≤ log X)
    (hp : p ∈ low N N) (hz : B81N12.Near X p z) : Candidate N p z := by
  have h' : 1-w X < z.re := hz.2.2
  exact classify hn h hp hz.1 (hz.2.1.trans (le_add_of_nonneg_right zero_le_one))
    (by linarith only [h',(widths (tall hn h)).1])

section Contour
open LeanLab.PNTPort.PsiChi
open ArithmeticFunction (vonMangoldt)
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass from A81N11
local notation "F" => Article169.A81N11.bump

/-- Balance the right truncation error with the cost of unsmoothing.
This changes neither T nor the criterion for including the pole. -/
def delta (X : ℝ) := 20 / (log X)^20

def smooth (p : Pair) (X : ℝ) := ∑' n : ℕ, p.2 (n : ZMod p.1) * vonMangoldt n *
  Smooth1 F (delta X) (n/X)

def residue (X : ℝ) (z : ℂ) :=
  mellin (fun x => (Smooth1 F (delta X) x : ℂ)) z * (X:ℂ)^z

theorem parameters (hx : 0 < X) (hy : 10^38 ≤ log X) :
    0 < delta X ∧ delta X ≤ 1/2 ∧ 2 ≤ X * delta X := by
  have hy0 : 0 < log X := by linarith only [hy]
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/21)
  have hp := pow_le_pow_left₀ hy0.le h 21
  rw [div_pow,← Real.rpow_mul_natCast hx.le] at hp
  norm_num at hp
  have hm := le_self_pow₀ (by linarith only [hy] : 1 ≤ log X) (by decide : 20 ≠ 0)
  unfold delta
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hm,hy]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ log X ^ 20 by positivity),hp,hx]

theorem unsmooth (hx : 3 < X) (hy : 10^38 ≤ log X) (q : Pair) :
    ‖BV.psiChi X q.2 - smooth q X‖ ≤ 105 * X / log X ^ 19 := by
  have hy0 : 0 < log X := by linarith only [hy]
  obtain ⟨he,hu,hw⟩ := parameters (by linarith only [hx] : 0 < X) hy
  refine (B81N01.unsmooth_sharp q.2 hx.le he hu hw).trans_eq ?_
  unfold delta
  field_simp
  ring

theorem residue_error (hn : threshold ≤ N) (hx : 3 < X) (hy : 10^38 ≤ log X)
    (hz : Candidate N p z) :
    ‖residue X z - (X:ℂ)^z / z‖ ≤ 40 * X / log X ^ 20 := by
  have hx0 : 0 < X := by linarith only [hx]
  have hy0 : 0 < log X := by linarith only [hy]
  obtain ⟨hi,hb,hu⟩ := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
  have hr : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  obtain ⟨he,he',_⟩ := parameters hx0 hy
  have hh := B81N03.beta_err he (show 0 < z.re by linarith only [hb])
    ((mul_le_of_le_one_right he.le hu.le).trans he')
  rw [hr] at hh
  unfold residue
  rw [show (X:ℂ)^z / z = 1 / z * (X:ℂ)^z by ring,← sub_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  refine (mul_le_mul hh (Real.rpow_le_self_of_one_le (by linarith only [hx] : 1 ≤ X) hu.le)
    (Real.rpow_nonneg hx0.le _) (by positivity)).trans_eq ?_
  unfold delta
  ring

theorem contour_price {d : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y)
    (hpow : X^d ≤ X / (y^40)^2) :
    1800 / (2 * π * (20/y^20)) *
      (2 * Real.exp 1 * (y+6) * X / y^40 + 4 * π * (y/10000) * X ^ d +
        3 * Real.exp 1 * (y/10000) * X / (y^40)^2) ≤ 91 * X / y^19 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hy1 : 1 ≤ y := by linarith only [hy]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hc : 1800 / (2 * π * (20/y^20)) ≤ 15 * y^20 := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [Real.pi_gt_three]
  let D := y^41*X/(y^40)^2
  have h1 : 2 * Real.exp 1 * (y+6) * X / y^40 ≤ 6.06 * D := by
    calc
      _ ≤ 2 * 3 * (1.01*y) * X / y^40 := by gcongr; linarith only [hy]
      _ = _ := by unfold D; field_simp; ring
  have hm : y/10000 ≤ y^41/10000 :=
    div_le_div_of_nonneg_right (le_self_pow₀ hy1 (by decide)) (by norm_num)
  have h2 : 4 * π * (y/10000) * X ^ d ≤ 0.0016 * D := by
    calc
      _ ≤ 4 * 4 * (y^41/10000) * (X / (y^40)^2) := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by unfold D; ring
  have h3 : 3 * Real.exp 1 * (y/10000) * X / (y^40)^2 ≤ 0.0009 * D := by
    calc
      _ ≤ 3 * 3 * (y^41/10000) * X / (y^40)^2 := by gcongr
      _ = _ := by unfold D; ring
  refine (mul_le_mul hc (add_le_add (add_le_add h1 h2) h3) (by positivity) (by positivity)).trans ?_
  calc
    _ = 90.9375 * X / y^19 := by unfold D; field_simp; ring
    _ ≤ _ := by gcongr; norm_num

def integrand (p : Pair) [NeZero p.1] (X : ℝ) :=
  SmoothedChiIntegrand p.2 F (delta X) X

def contour (N : ℕ) (p : Pair) [NeZero p.1] (X : ℝ) :=
  RectangleIntegral (integrand p X) ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X)

theorem regular_shift (hn : threshold ≤ N) (hx : Scale N X)
    (hp : p ∈ low N N) [NeZero p.1] (h0 : ¬ ∃ z, Near N p X z) :
    contour N p X = 0 := by
  have hy := tall hn hx.lower
  have hc := Page81.principal_excluded (mem_filter.mp hp).1
  obtain ⟨he,hu,_⟩ := parameters hx.pos hy
  have hh : HolomorphicOn (integrand p X)
      (Rectangle ((a N p X:ℂ) - I * T X) ((b X:ℂ) + I * T X)) := by
    intro s hs
    obtain ⟨hl,_,ht⟩ := Line82.box hy hs
    exact (integrand_differentiableAt hc Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass hx.pos he (by linarith only [hu])
      (by linarith only [hl,(bounds N p hy).2.2.1]) (regular hn hx.lower hp h0 hl ht)).differentiableWithinAt
  exact HolomorphicOn.vanishesOnRectangle hh Set.Subset.rfl

theorem shifted (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N)
    [NeZero p.1] (hz : Near N p X z) :
    contour N p X = -(2*π*I) * residue X z := by
  have hy := tall hn hx.lower
  have hc := Page81.principal_excluded (mem_filter.mp hp).1
  obtain ⟨hl,_,ha,_⟩ := inside hn hy hz
  have hr : (z.re : ℂ) = z := by
    have h := (A81N05.real_box hn hz.1.1 hz.1.2.1 hz.1.2.2).1
    apply Complex.ext <;> simp [h]
  have hU : ∀ s ∈ Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X),
      LFunction p.2 s = 0 → s = z.re := by
    intro s hs hs0
    rw [hr]
    obtain ⟨l,r,t⟩ := Line82.box hy hs
    exact (Page81.unique hn ((rectangle hn hx.lower hp).mp ⟨hs0,l,r,t⟩).1 hz.1).2
  obtain ⟨he,hu,_⟩ := parameters hx.pos hy
  have h2 : 0 < a N p X := lt_of_lt_of_le (by norm_num) (bounds N p hy).2.2.1
  have h3 : a N p X < z.re := by linarith only [hl,(widths hy).1]
  have h4 : 0 < T X := lt_trans (by norm_num) (height_min hy)
  have h := B81N07.rectangle hc hx.pos he (by linarith only [hu]) h2 h3 ha h4
    (by rw [hr]; exact (B81N09.simple hn hz).1)
    (by rw [hr]; exact B81N05.candidate_deriv_ne hn hz.1) hU
  rw [hr] at h
  exact h.trans (by unfold residue; ring)

theorem smooth_bound (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N)
    [NeZero p.1] {R : ℂ} (hrect : contour N p X = -(2*π*I)*R) :
    ‖smooth p X + R‖ ≤ 91 * X / log X ^ 19 := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  obtain ⟨he,hu,_⟩ := parameters hx.pos hy
  have hy0 : 0 < log X := by linarith only [hy]
  have hc := Page81.principal_excluded (mem_filter.mp hp).1
  have hb := bounds N p hy
  refine le_trans ?_ (contour_price hx.pos hy (save N p hx3 hy))
  exact B81N11.contour_bound hc hx3 he (by linarith only [hu])
    (by linarith only [hb.2.2.1] : 1/2 ≤ a N p X) hb.2.2.2
    (one_le_pow₀ (by linarith only [hy])) (by positivity) (by positivity) hrect
    (fun t => right_line p.2 hy (by simp [b])) (left hn hx.lower hp) (horizontal hn hx.lower hp)

end Contour

private theorem modulus_ge (hp : p ∈ low N N) : 2 ≤ p.1 :=
  (in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

theorem ordinary (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N)
    (h0 : ¬ ∃ z, Near N p X z) :
    ‖BV.psiChi X p.2‖ ≤ 196 * X / log X ^ 19 := by
  have hq := modulus_ge hp
  have : NeZero p.1 := ⟨by omega⟩
  obtain ⟨hx3,hy⟩ := hx.size hn
  have hs := smooth_bound hn hx hp (R:=0) (by rw [regular_shift hn hx hp h0,mul_zero])
  rw [add_zero] at hs
  exact (norm_le_norm_sub_add _ (smooth p X)).trans
    ((add_le_add (unsmooth hx3 hy p) hs).trans_eq (by ring))

theorem clean (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N)
    (h0 : ¬ ∃ z, Candidate N p z) :
    ‖BV.psiChi X p.2‖ ≤ 196 * X / log X ^ 19 :=
  ordinary hn hx hp (fun ⟨z,hz⟩ => h0 ⟨z,hz.1⟩)

theorem near (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N)
    (hz : Near N p X z) :
    ‖BV.psiChi X p.2 + (X:ℂ)^z / z‖ ≤
      196 * X / log X ^ 19 + 40 * X / log X ^ 20 := by
  have hq := modulus_ge hp
  have : NeZero p.1 := ⟨by omega⟩
  obtain ⟨hx3,hy⟩ := hx.size hn
  have aux (a b c d : ℂ) : ‖a+d‖ ≤ ‖a-b‖ + ‖b+c‖ + ‖c-d‖ := by
    rw [show a + d = (a-b) + (b+c) - (c-d) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (aux _ (smooth p X) (residue X z) _).trans ?_
  exact add_le_add ((add_le_add (unsmooth hx3 hy p)
    (smooth_bound hn hx hp (shifted hn hx hp hz))).trans_eq (by ring))
    (residue_error hn hx3 hy hz.1)

theorem far (hn : threshold ≤ N) (hx : Scale N X)
    (hz : Candidate N p z) (hf : ¬ Near N p X z) :
    ‖(X:ℂ)^z/z‖ ≤ 2 * X / log X ^ 80 := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  have hb := (A81N05.real_box hn hz.1 hz.2.1 hz.2.2).2.1
  have hl : z.re ≤ 1-3*w X/4 := le_of_not_gt fun hh => hf ⟨hz,hh⟩
  have hs := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx3] : 1 ≤ X)
    (show z.re ≤ 1-w X/2 by linarith only [hl,(widths hy).1])
  have h := hs.trans (save_half hx3 hy)
  rw [Prime82.match_power hn hz _ hx.pos.le,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hx.pos.le _) (by linarith only [hb]))]
  rw [div_le_iff₀ (by linarith only [hb] : 0 < z.re)]
  unfold T at h
  rw [← pow_mul,show (40:ℕ)*2 = 80 by decide] at h
  refine h.trans ?_
  have h0 : 0 ≤ X / log X ^ 80 := div_nonneg hx.pos.le (by positivity)
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hb.le h0]

/-- One correction works at every scale, including those for which
the moving contour leaves its pole outside. -/
theorem secondary (hn : threshold ≤ N) (hx : Scale N X) (hz : Candidate N p z) :
    ‖BV.psiChi X p.2 + (X:ℂ)^z / z‖ ≤ 197 * X / log X ^ 19 := by
  have hp := (mem_filter.mp hz.1).1
  have hy := tall hn hx.lower
  have hy0 : 0 < log X := by linarith only [hy]
  have hx0 := hx.pos
  have hcost : 196 * X / log X ^ 19 + 40 * X / log X ^ 20 ≤ 197 * X / log X ^ 19 := by
    field_simp
    linarith only [hy]
  by_cases h : Near N p X z
  · exact (near hn hx hp h).trans hcost
  have hs : ¬ ∃ v, Near N p X v := by
    rintro ⟨v,hv⟩
    obtain ⟨_,rfl⟩ := Page81.unique hn hz hv.1
    exact h hv
  refine (norm_add_le _ _).trans ((add_le_add (ordinary hn hx hp hs)
    ((far hn hx hz h).trans ?_)).trans hcost)
  exact (div_le_div_of_nonneg_right (by linarith only [hx0] : 2 * X ≤ 40 * X)
    (pow_nonneg hy0.le 80)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith only [hy]) (by decide)))

/-- Every nondecaying candidate is actually present in the local packet,
and is crossed at every positive real scale in the interval. -/
theorem nondecay (hn : threshold ≤ N) (he : Even N) (hx : Scale N X)
    (hz : Candidate N p z) (hd : ¬ Decay79.Decays N p.1 z.re) :
    p ∈ low N X ∧ Near N p X z ∧ a N p X = 1-w X := by
  have hy := tall hn hx.lower
  have hX : X ≤ N :=
    (log_le_log_iff hx.pos (Nat.cast_pos.mpr (lt_trans (by decide : 0 < 1) (above hn)))).mp hx.upper
  have hnz : Near N p N z := by
    by_contra h
    exact hd (discarded hn hz h).2
  have hh := near_mono hy hx.pos hX hnz
  refine ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz.1).1).1,
    (conductor hn he hz hd).le.trans ?_⟩,hh,(near_side hh).1⟩
  have hl : 1 ≤ log X := by linarith only [hy]
  have hn0 := log_natCast_nonneg N
  have hs : log N ≤ 3 * log X := by linarith only [hx.lower,hy]
  calc
    _ ≤ (10000 * (3 * log X)^2)^2 := by gcongr
    _ = 8100000000 * log X ^ 4 := by ring
    _ ≤ 10^30 * log X ^ 7 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide)) (by positivity) (by norm_num)

theorem uniform_far (hn : threshold ≤ N) (hx : Scale N X)
    (hz : Candidate N p z) (hf : ¬ Near N p N z) :
    X^z.re ≤ X/log N ^ 153 := by
  have hn0 : 0 < log N := by linarith only [Grid80.tall hn]
  have hx0 := hx.pos
  have hz1 := (A81N05.real_box hn hz.1 hz.2.1 hz.2.2).2.2
  have h := mul_le_mul_of_nonneg_left hx.lower (sub_nonneg.mpr hz1.le)
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hx0,
    log_div hx0.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [h,(discarded hn hz hf).1,log_nonneg (by linarith only [Grid80.tall hn] : 1 ≤ log N)]


/-- The near predicate defined using raw L-function zeros in B81N12
can also be used; its cutoff differs from the moving line. -/
theorem local_bound (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N) :
    B81N12.LocalBound X p := by
  have hy := tall hn hx.lower
  have hy0 : 0 < log X := by linarith only [hy]
  have hx0 := hx.pos
  have cost : 197 * X / log X ^ 19 ≤ X/log X^10 := by
    have h9 := le_self_pow₀ (by linarith only [hy] : 1 ≤ log X) (show 9 ≠ 0 by decide)
    field_simp
    linarith only [h9,hy]
  constructor
  · intro h0
    have hh : ¬ ∃ z, Near N p X z := by
      rintro ⟨v,hv⟩
      refine h0 ⟨v,hv.1.2.1,(inside hn hy hv).2.2.2.le,?_⟩
      change 1-w X < v.re
      linarith only [hv.2,(widths hy).1]
    exact (ordinary hn hx hp hh).trans ((div_le_div_of_nonneg_right
      (by linarith only [hx0] : 196*X ≤ 197*X) (by positivity)).trans cost)
  exact fun _ hz => (secondary hn hx (candidate_of_near hn hx.lower hp hz)).trans cost

/-- A real-argument correction. Its choice of zero depends only on N
and the primitive pair, even if the local cutoff has dropped the pair. -/
def correction (N : ℕ) (X : ℝ) (p : Pair) :=
  if h : ∃ z, Candidate N p z then
    -(p.2 N).re * (X ^ (Classical.choose h).re / (Classical.choose h).re)
  else 0

theorem correction_eq (hn : threshold ≤ N) (hz : Candidate N p z) (X : ℝ) :
    correction N X p = -(p.2 N).re * (X ^ z.re / z.re) := by
  have h : ∃ z, Candidate N p z := ⟨z,hz⟩
  rw [correction,dite_eq_left h,(Page81.unique hn (Classical.choose_spec h) hz).2]

theorem single_spike (hn : threshold ≤ N) (hz : Candidate N p z) (X : ℝ) :
    correction N X = spike p (-(p.2 N).re * (X ^ z.re / z.re)) := by
  funext q
  by_cases he : q = p
  · subst q
    rw [correction_eq hn hz,spike,ite_eq_left rfl]
  have h : ¬ ∃ v, Candidate N q v := fun ⟨_,hv⟩ => he (Page81.unique hn hv hz).1
  rw [correction,dite_eq_right h,spike,ite_eq_right he]

theorem correction_support (hp : p ∉ low N N) (X : ℝ) : correction N X p = 0 :=
  dite_eq_right (fun ⟨_,hv⟩ => hp (mem_filter.mp hv.1).1)

/-- The same real formula agrees at every integer with the fixed model,
including the conjugation and the sign. -/
theorem correction_nat (hn : threshold ≤ N) (he : Even N) {M : Choice81.Model}
    (hm : Choice81.Valid N M) (hp : p ∈ packet (Wider51.capN N)) (m : ℕ) :
    correction N m p = B81N12.main M m p := by
  by_cases h : ∃ z, Candidate N p z
  · obtain ⟨v,hv⟩ := h
    rw [correction_eq hn hv,B81N12.main_of_candidate hn hm hv]
  rw [correction,dite_eq_right h,B81N12.main,B81N13.no_correction he (in_packet.mp hp).2.2 hm h]

theorem projection (hn : threshold ≤ N) (hx : Scale N X) (hp : p ∈ low N N) :
    |proj X N p - correction N X p| ≤ 197 * X / log X^19 := by
  by_cases h : ∃ z, Candidate N p z
  · obtain ⟨v,hv⟩ := h
    have eq : proj X N p - correction N X p =
        ((starRingEnd ℂ) (p.2 N) * (BV.psiChi X p.2 + (X:ℂ)^v/v)).re := by
      rw [correction_eq hn hv,Prime82.match_power hn hv X hx.pos.le]
      simp only [proj,mul_add,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.conj_re]
      ring
    rw [eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans (secondary hn hx hv)
  rw [correction,dite_eq_right h,sub_zero]
  exact (abs_proj X N p).trans ((clean hn hx hp h).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx.pos.le)
      (pow_nonneg (le_trans (by norm_num) (tall hn hx.lower)) _)))

theorem project (hn : threshold ≤ N) (he : Even N) {M : Choice81.Model}
    (hm : Choice81.Valid N M) {m : ℕ} (hx : Scale N m) (hp : p ∈ low N N) :
    |proj m N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0)| ≤
      197 * m / log m^19 := by
  have h := projection hn hx hp
  rw [correction_nat hn he hm (mem_filter.mp (mem_filter.mp hp).1).1] at h
  exact h

theorem small (hn : threshold ≤ N) (he : Even N) (hx : Scale N X) :
    A80N05.small N X (correction N X) ≤ 10^32 * X / log X ^ 12 := by
  have hy := tall hn hx.lower
  have hy0 : 0 < log X := by linarith only [hy]
  have hx0 := hx.pos
  have hc : (∑ p ∈ low N X, (p.1.totient:ℝ)⁻¹) ≤ (10^30 * log X^7)/2 :=
    (low_weight he X).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 197 * X / log X^19)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (projection hn hx (hx.low_sub hn hp)) (by positivity)
  field_simp
  norm_num

/-- Uniform even for a choice of a different argument for each pair.
The larger fixed packet is summed before any restriction to local packets. -/
theorem family (hn : threshold ≤ N) (he : Even N) (x : Pair → ℝ)
    (hx : ∀ p ∈ low N N, Scale N (x p)) (hu : ∀ p ∈ low N N, x p ≤ Y) (hY : 0 ≤ Y) :
    (∑ p ∈ low N N, |proj (x p) N p - correction N (x p) p| / p.1.totient) ≤
      10^42 * Y / log N ^ 12 := by
  have hn0 : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : (∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹) ≤ (10^30 * log N^7)/2 :=
    (low_weight he N).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 197 * Y / (0.41 * log N)^19)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ((projection hn (hx p hp) hp).trans ?_) (by positivity)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu p hp) (by norm_num))
      (pow_nonneg ((by positivity : 0 ≤ 0.41 * log N).trans (hx p hp).lower) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (hx p hp).lower 19))
  rw [mul_pow]
  field_simp
  linarith only [hY]


section Progressions
open Wider51
variable {q m : ℕ} {M : Choice81.Model}

private theorem induction_point (hn : threshold ≤ N) (hx : Scale N X)
    (hq : q ∈ slice N) : BV.psiBad X q ≤ 4 * log X ^ 2 := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hl0 : 0 < log X := by linarith only [hy]
  have hd : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h5 : log q / log 2 ≤ 4 * log X := by
    rw [div_le_iff₀ hd]
    linarith only [h4,hx.lower,hl0,mul_le_mul_of_nonneg_left log_two_gt_d9.le hl0.le]
  refine (BV.psiBad_le (by linarith only [hx3] : 1 ≤ X) h1).trans ?_
  exact (mul_le_mul_of_nonneg_right h5 hl0.le).trans_eq (by ring)

theorem induction_error (hn : threshold ≤ N) (hx : Scale N X) (hq : q ∈ slice N) :
    BV.psiBad X q ≤ X / log X ^ 19 := by
  have hy := tall hn hx.lower
  have hy0 : 0 < log X := by linarith only [hy]
  have h := Real.log_le_rpow_div hx.pos.le (by norm_num : (0:ℝ)<1/22)
  have hp := pow_le_pow_left₀ hy0.le h 22
  rw [div_pow,← Real.rpow_mul_natCast hx.pos.le] at hp
  norm_num at hp
  refine (induction_point hn hx hq).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ log X ^ 21 by positivity),hp,hx.pos]

/-- In the low-modulus average the principal contribution retains
the full totient divisor. -/
theorem ap (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N M)
    (hx : Scale N m) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7) :
    Correct80.dist N M.b M.f m q ≤
      ((m:ℝ)/log m^14) / q.totient + 198 * m / log m^19 := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  obtain ⟨hx3,hy⟩ := hx.size hn
  have hc := B81N12.sum_bound (M:=M) (m:=m) hq fun p hp =>
    project hn he hm hx (B81N12.packet_low hq hb hp)
  have hp := A81N11.psi_fourteen (by linarith only [hx3] : 2 ≤ (m:ℝ)) hy
  have hc' : |Chebyshev.psi m - m + B81N12.residual N M m q| ≤
      (m:ℝ)/log m^14 + (q.totient:ℝ) * (197 * m / log m^19) := by
    refine (abs_add_le _ _).trans (add_le_add hp (hc.trans ?_))
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (div_nonneg (by positivity) (pow_nonneg (log_natCast_nonneg _) _))
  refine (B81N12.ap_signed hn he hm hq m).trans
    ((add_le_add (induction_error hn hx hq) (div_le_div_of_nonneg_right hc' ht.le)).trans_eq ?_)
  rw [add_div (a:=(m:ℝ)/log m^14),mul_div_cancel_left₀ _ ht.ne']
  ring

/-- At shorter X one must restrict the moduli to the available level,
but both the large and the small estimates use the same X. -/
def window (N : ℕ) (X : ℝ) := (slice N).filter fun q => q ≤ Large80.level X

def charged (N : ℕ) (X : ℝ) (p : Pair) :=
  if p.1 ≤ Large80.level X then |proj X N p - correction N X p| else 0

private theorem charged_nn (N : ℕ) (X : ℝ) (p : Pair) : 0 ≤ charged N X p :=
  ite_nonneg (abs_nonneg _) le_rfl

theorem fixed_low (hn : threshold ≤ N) (he : Even N) (hx : Scale N X) :
    (∑ p ∈ low N N, |proj X N p - correction N X p| / p.1.totient) ≤
      10^42 * X / log N ^ 12 :=
  family hn he (fun _ => X) (fun _ _ => hx) (fun _ _ => le_rfl) hx.pos.le

/-- The high estimate starts above the fixed cutoff. In particular
an exception with conductor between the local and fixed cutoffs is
handled by the corrected character bound, never by an uncorrected sum. -/
theorem mean_bound (hn : threshold ≤ N) (he : Even N) (hx : Scale N X) :
    (∑ p ∈ active N, charged N X p / p.1.totient) ≤
      10^42 * X / log N ^ 12 + 25000 * log X ^ 4 * (X / (10^27 * log X ^ 7)) := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  have ht : 0 < log X := by linarith only [hy]
  have hu : 1 ≤ 10^27 * log X^7 := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by linarith only [hy]))
  have hlarge := A81N12.high_bound (by linarith only [hx3] : 2 ≤ X) hy hu
    (mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^27 ≤ 10^30) (by positivity))
  rw [← sum_filter_add_sum_filter_not (active N) (fun p => (p.1:ℝ) ≤ 10^30 * log N ^ 7)]
  refine add_le_add (le_trans ?_ (fixed_low hn he hx)) (le_trans ?_ hlarge)
  · refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold charged
    split
    · exact le_rfl
    exact abs_nonneg _
  let S := (active N).filter fun p => ¬ (p.1:ℝ) ≤ 10^30 * log N ^ 7
  have hs : S.filter (fun p => p.1 ≤ Large80.level X) ⊆
      (BV.primSigma (Large80.level X)).filter (fun p => 10^27 * log X^7 < p.1) := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨ha,hh⟩ := mem_filter.mp hm
    obtain ⟨h1,_,h3⟩ := in_packet.mp (mem_filter.mp ha).1
    have hle := mul_le_mul (by norm_num : (10:ℝ)^27 ≤ 10^30)
      (pow_le_pow_left₀ ht.le hx.upper 7) (by positivity) (by norm_num)
    exact mem_filter.mpr ⟨(mem_filter.mp (in_packet.mpr
      ⟨h1,hd,h3⟩ : p ∈ packet (Large80.level X))).1,hle.trans_lt (lt_of_not_ge hh)⟩
  unfold A81N12.high
  rw [show ⌊√X / (1000 * (10^27 * log X ^ 7))⌋₊ = Large80.level X by
    unfold Large80.level Large80.bound
    rw [← mul_assoc,show (1000:ℝ)*10^27 = 10^30 by norm_num]]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun p : Pair => ‖BV.psiChi X p.2‖ / p.1.totient) hs (fun _ _ _ => by positivity))
  rw [sum_filter (s:=S)]
  refine sum_le_sum fun p hp => ?_
  have hnot : p ∉ low N N := fun h => (mem_filter.mp hp).2 (mem_filter.mp h).2
  unfold charged
  rw [correction_support hnot X,sub_zero]
  by_cases h : p.1 ≤ Large80.level X
  · rw [ite_eq_left h,ite_eq_left h]
    exact div_le_div_of_nonneg_right (abs_proj X N p) (Nat.cast_nonneg _)
  rw [ite_eq_right h,ite_eq_right h,zero_div]

private theorem induction_total (hn : threshold ≤ N) (hx : Scale N X) :
    (∑ q ∈ window N X, BV.psiBad X q) ≤ 1e-26 * X / log X ^ 2 := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  have hp : 0 < log X := by linarith only [hy]
  have hx0 := hx.pos
  have hc : (window N X).card ≤ Large80.level X := by
    refine le_trans (card_le_card (show window N X ⊆ Icc 1 (Large80.level X) from ?_)) ?_
    · intro q hq
      obtain ⟨hs,hl⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hs).1).1,hl⟩
    rw [Nat.card_Icc]; omega
  have hsqrt : √X ≤ X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_self_of_one_le (by linarith only [hx3]) (by norm_num)
  have hle : ((window N X).card:ℝ) ≤ X / (10^30 * log X ^ 7) :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (by unfold Large80.bound; positivity :
      0 ≤ √X / Large80.bound X)).trans (div_le_div_of_nonneg_right
        hsqrt (by unfold Large80.bound; positivity)))
  refine (sum_le_sum (s:=window N X) fun _ hq =>
    induction_point hn hx (mem_filter.mp hq).1).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 4*log X^2)).trans ?_
  have h3 := le_self_pow₀ (by linarith only [hy] : 1 ≤ log X) (show 3 ≠ 0 by decide)
  field_simp
  linarith only [hy,h3]

private theorem combine (hx : 0 < X) (hy : 10^38 ≤ y)
    {l : ℝ} (hl : 0.41*l ≤ y) (hu : y ≤ l) :
    1e-26*X/y^2 + (0.324021*l) *
      (X/y^14 + (10^42*X/l^12 + 25000*y^4*(X/(10^27*y^7)))) ≤
        2.01e-23 * X/y^2 := by
  have hp : 0 < y := by linarith only [hy]
  have hl0 := hp.trans_le hu
  have hy1 : 1 ≤ y := by linarith only [hy]
  have h1 : X/y^14 ≤ 1e-26 * X/y^3 := by
    have h11 := le_self_pow₀ hy1 (show 11 ≠ 0 by decide)
    field_simp
    linarith only [hy,h11]
  have h2 : 10^42 * X/l^12 ≤ 1e-26 * X/y^3 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hp.le hu 12)).trans ?_
    have h9 : 10^76 ≤ y^9 :=
      (show (10:ℝ)^76 ≤ y^2 by
        simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 2).trans
        (pow_le_pow_right₀ hy1 (by decide))
    field_simp
    linarith only [h9]
  have h3 : 0.324021*l ≤ 0.8*y := by linarith only [hl,hp]
  refine le_trans (add_le_add le_rfl (mul_le_mul h3 (add_le_add h1 (add_le_add h2 le_rfl))
    (by positivity) (by positivity))) ?_
  field_simp
  norm_num

/-- An unconditional signed distribution estimate for all real X on
the given scale. The local level is sqrt X / (10^30 * (log X)^7).
The correction uses the same pair at every X. -/
theorem distribution (hn : threshold ≤ N) (he : Even N) (hx : Scale N X) :
    (∑ q ∈ window N X, |F20.psiAP X q N - model N X (correction N X) q|) ≤
      2.01e-23 * X / log X ^ 2 := by
  obtain ⟨hx3,hy⟩ := hx.size hn
  have point (q : ℕ) (hq : q ∈ window N X) :
      |F20.psiAP X q N - model N X (correction N X) q| ≤ BV.psiBad X q +
      ((q.totient:ℝ)⁻¹ * |Chebyshev.psi X - X| +
       (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, charged N X p) := by
    obtain ⟨hm,hlev⟩ := mem_filter.mp hq
    obtain ⟨hh,ha⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hh
    have : NeZero q := ⟨by omega⟩
    refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 X ha.symm) ?_)
    rw [model,← add_div,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
      add_sub_add_comm,← sum_sub_distrib,div_eq_inv_mul,← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))) (by positivity)
    refine sum_le_sum fun p hp => ?_
    exact le_of_eq (ite_eq_left ((Nat.le_of_dvd h1 (mem_filter.mp hp).2).trans hlev)).symm
  have hsub : window N X ⊆ slice N := filter_subset _ _
  have hφ : (∑ q ∈ window N X, (q.totient:ℝ)⁻¹) ≤ 0.324021 * log N := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simpa [A76N12.multiples] using A78N12.multiple_phi hn he (by decide : 0 < 1)
  have hh := weight_sum hn he (charged N X) (charged_nn N X)
  have hl := log_natCast_nonneg N
  have hpsi := A81N11.psi_fourteen (by linarith only [hx3] : 2 ≤ X) hy
  refine (sum_le_sum point).trans (le_trans ?_ (combine hx.pos hy hx.lower hx.upper))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,mul_add (0.324021 * log N)]
  refine add_le_add (induction_total hn hx)
    (add_le_add (mul_le_mul hφ hpsi (abs_nonneg _) (by positivity)) ?_)
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans
    (hh.trans (mul_le_mul_of_nonneg_left (mean_bound hn he hx) (by positivity)))
  exact fun q _ _ => mul_nonneg (by positivity) (sum_nonneg fun p _ => charged_nn N X p)


private theorem logs (hn : threshold ≤ N) :
    10^10 * log (log N) ≤ 0.0001 * log N :=
  Level79.log_level hn (by norm_num) (by linarith only [Grid80.tall hn])

theorem coverage (hn : threshold ≤ N) (hx : Scale N X)
    (h : 0.999800000001 * log N ≤ log X) : capN N ≤ Large80.level X := by
  have hl := Grid80.tall hn
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hx0 := hx.pos
  have hx1 : 0 < log X := by linarith only [h,hl]
  unfold Large80.level Large80.bound
  apply Nat.floor_mono
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hN,
    log_div (by positivity) (by positivity),log_sqrt hx0.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_le_log hx1 hx.upper,hl,h,logs hn,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem full_tail (hn : threshold ≤ N) (he : Even N) (hx : Scale N X)
    (h : 0.999800000001 * log N ≤ log X) :
    A80N05.loss N X (correction N X) ≤ 2.02e-23 * X / log N ^ 2 := by
  have hw : window N X = slice N :=
    filter_true_of_mem (fun _ hq => (mem_Icc.mp (mem_filter.mp hq).1).2.trans (coverage hn hx h))
  have hd := distribution hn he hx
  rw [hw] at hd
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have ht : 0 < log X := by linarith only [h,hl]
  have hx0 := hx.pos
  refine hd.trans ?_
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hs
  field_simp
  linarith only [hs,sq_nonneg (log N)]

private theorem model_abs (hn : threshold ≤ N) (hx : 1 ≤ X) (q : ℕ) :
    |model N X (correction N X) q| ≤ 3 * X / q.totient := by
  have hx0 := zero_lt_one.trans_le hx
  have hs : |∑ p ∈ atMod (capN N) q, correction N X p| ≤ 2 * X := by
    by_cases hc : ∃ r z, Candidate N r z
    · obtain ⟨r,v,hv⟩ := hc
      have hb := (A81N05.real_box hn hv.1 hv.2.1 hv.2.2).2
      have hr : 0 < v.re := by linarith only [hb.1]
      rw [single_spike hn hv]
      simp only [spike,sum_ite_eq' _ r (fun _ => -(r.2 N).re * (X ^ v.re / v.re))]
      split
      · rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < X ^ v.re / v.re)]
        refine (mul_le_of_le_one_left (by positivity)
          ((Complex.abs_re_le_norm _).trans (r.2.norm_le_one _))).trans ?_
        rw [div_le_iff₀ hr]
        exact (Real.rpow_le_self_of_one_le hx hb.2.le).trans
          (by linarith only [mul_le_mul_of_nonneg_left hb.1.le hx0.le])
      rw [abs_zero]
      positivity
    rw [sum_eq_zero (fun p _ => show correction N X p = 0 from
      dite_eq_right (fun ⟨z,hz⟩ => hc ⟨p,z,hz⟩)),abs_zero]
    positivity
  rw [model,← add_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
  rw [abs_of_pos hx0]
  linarith only [hs]

theorem compare_prefix (hn : threshold ≤ N) (he : Even N) (hx : 1 ≤ X) (hxy : X ≤ Y) :
    A80N05.loss N X (correction N X) ≤ A80N05.loss N Y (correction N Y) + 2 * Y * log N := by
  have hy := hx.trans hxy
  have hy0 := zero_lt_one.trans_le hy
  have hp : ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ ≤ 0.324021 * log N := by
    simpa [A76N12.multiples] using A78N12.multiple_phi hn he (by decide : 0 < 1)
  have heach (q : ℕ) :
      |F20.psiAP X q N - model N X (correction N X) q| ≤
      |F20.psiAP Y q N - model N Y (correction N Y) q| + 6*Y*(q.totient:ℝ)⁻¹ := by
    have hm : F20.psiAP X q N ≤ F20.psiAP Y q N := by
      unfold F20.psiAP
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
        (Icc_subset_Icc le_rfl (Nat.floor_mono hxy))) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have ha : 0 ≤ F20.psiAP X q N := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h1 := (model_abs hn hx q).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxy (by norm_num)) (Nat.cast_nonneg _))
    have h2 := model_abs hn hy q
    rw [div_eq_mul_inv] at h1 h2
    have e := abs_le.mp h1
    have f := abs_le.mp h2
    have k := abs_le.mp (le_refl |F20.psiAP Y q N - model N Y (correction N Y) q|)
    exact abs_le.mpr ⟨by linarith only [ha,e.2,hm,k.2,f.2],by linarith only [hm,e.1,f.2,k.2]⟩
  refine (sum_le_sum (s:=slice N) (fun q _ => heach q)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine add_le_add le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_left hp hy0.le,
    mul_nonneg hy0.le (log_natCast_nonneg N)]

/-- All prefixes at the original modulus level. For small X we use
positivity at the first covered argument and pay an absolute tail. -/
theorem full (hn : threshold ≤ N) (he : Even N) (hx : 1 ≤ X) (hu : X ≤ N) :
    A80N05.loss N X (correction N X) ≤
      2.02e-23 * X / log N^2 + 3 * N / log N ^ 139 := by
  have hl := Grid80.tall hn
  have hl0 : 0 < log N := by linarith only [hl]
  have hx0 := zero_lt_one.trans_le hx
  have hn0 := hx0.trans_le hu
  by_cases h : 0.999800000001 * log N ≤ log X
  · exact (full_tail hn he ⟨hx0,by linarith only [hl,h],log_le_log hx0 hu⟩ h).trans
      (le_add_of_nonneg_right (by positivity))
  let Y := (N:ℝ) / log N ^ 140
  have hy : 0 < Y := by unfold Y; positivity
  have eq : log Y = log N - 140 * log (log N) := by
    rw [show Y = (N:ℝ) / log N ^ 140 from rfl,log_div hn0.ne' (by positivity),log_pow,Nat.cast_ofNat]
  have hly : 0.999800000001 * log N ≤ log Y := by linarith only [hl,eq,logs hn]
  have hxy : X ≤ Y := (log_le_log_iff hx0 hy).mp (by linarith only [h,hly])
  have hs : Scale N Y := ⟨hy,by linarith only [hly,hl],by
    linarith only [eq,log_nonneg (by linarith only [hl] : 1 ≤ log N)]⟩
  refine (compare_prefix hn he hx hxy).trans ((add_le_add (full_tail hn he hs hly) le_rfl).trans
    (le_trans ?_ (le_add_of_nonneg_left (by positivity))))
  unfold Y
  have h3 := le_self_pow₀ (by linarith only [hl] : 1 ≤ log N) (show 3 ≠ 0 by decide)
  field_simp
  linarith only [hl,h3]


theorem natural_eq (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M) (m : ℕ) :
    Modal79.discrepancy N M.b M.f m = A80N05.loss N m (correction N m) := by
  refine sum_congr rfl fun q _ => ?_
  have eq : (∑ p ∈ atMod (capN N) q, correction N m p) =
      Correct80.correction M.b (M.f m) q :=
    (sum_congr rfl (fun p hp => correction_nat hn he hv (mem_filter.mp hp).1 m)).trans
      (B81N12.main_sum hn he hv q m)
  rw [A80N05.model,eq,Modal79.target,Correct80.correction,Bias79.bias]
  split <;> simp

/-- Integer input for the Abel sums, without a special treatment of
indices close to the lower endpoint. -/
theorem discrepancy (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hm : 1 ≤ m) (hu : m ≤ N) :
    Modal79.discrepancy N M.b M.f m ≤
      2.02e-23 * m / log N^2 + 3 * N / log N ^ 139 := by
  rw [natural_eq hn he hv]
  exact full hn he (by exact_mod_cast hm : (1:ℝ) ≤ m) (Nat.cast_le.mpr hu)

open F20 Abel54 Pool54 Sift Charge55
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A77N12.cn from A77N12
open private Article169.Side75A12.large from Side75A12

private theorem total_price (hn : threshold ≤ N) :
    2 * (3 * (N:ℝ)/log N^139) + (2.02e-23/log N^2) * T09.X N ≤ 1e-61 * H N := by
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have h0 := Nat.cast_nonneg (α:=ℝ) N
  have hb : 10^80 * log N ^ 2 ≤ log N^139 := by
    have hs : (10:ℝ)^80 ≤ log N ^ 2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) hL 2
    rw [show 139 = 137 + (2:ℕ) by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (hs.trans (pow_le_pow_right₀
      (by linarith only [hL]) (by decide))) (sq_nonneg _)
  have hcoef : 2.02e-23 / log N ^ 2 ≤ 2.02e-63 / log N := by
    field_simp
    linarith only [hL]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * (N:ℝ)) (by positivity) hb)
      (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul hcoef (BL01.mass_le hn) ?_ (by positivity))).trans ?_
  · rw [← Sharp54.mass_eq (Article169.Side75A12.large hn)]
    exact sum_nonneg fun _ hm => mul_nonneg (Abel54.pos hm) (Nat.cast_nonneg _)
  unfold H
  field_simp
  linarith only [h0,Article169.A77N12.cn N,mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) h0]

/-- Full, untruncated Abel amplitude, with the canonical model for N. -/
theorem integrated (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M) :
    Bias79.error N M.b (Modal79.amplitude N M.f) ≤ 1.01e-61 * H N := by
  have hs : (∑ m ∈ cuts N, diff N m * Modal79.discrepancy N M.b M.f m) ≤ 1e-61 * H N := by
    refine le_trans (b := ∑ m ∈ cuts N, (diff N m * (3 * (N:ℝ)/log N^139) +
      (2.02e-23/log N^2) * (diff N m * m))) ?_ ?_
    · refine sum_le_sum fun m hm => ?_
      obtain ⟨ha,hb⟩ := cut_bounds hm
      exact (mul_le_mul_of_nonneg_left (discrepancy hn he hv (by omega : 1 ≤ m)
        (hb.trans (Nat.sub_le _ _))) (Abel54.pos hm)).trans_eq (by ring)
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    have ht := total_price hn
    rw [← Sharp54.mass_eq (Article169.Side75A12.large hn)] at ht
    have hL := log_natCast_nonneg N
    exact (add_le_add (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))
      le_rfl).trans ht
  linarith only [Modal79.transfer hn M.b M.f,hs,P13.hpos (above hn)]

theorem canonical (hn : threshold ≤ N) (he : Even N) :
    ∃ M, Choice81.Valid N M ∧
      Bias79.error N M.b (Modal79.amplitude N M.f) ≤ 1.01e-61 * H N ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ N → Modal79.discrepancy N M.b M.f m ≤
        2.02e-23 * m / log N^2 + 3 * N / log N ^ 139 := by
  obtain ⟨M,hm,_⟩ := Choice81.canonical hn
  exact ⟨M,hm,integrated hn he hm,fun _ hh hu => discrepancy hn he hm hh hu⟩

#print axioms canonical
#print axioms integrated
#print axioms near_zero
#print axioms unique
#print axioms simultaneous
#print axioms rectangle
#print axioms derivative_wide
#print axioms ordinary
#print axioms secondary
#print axioms nondecay
#print axioms local_bound
#print axioms project
#print axioms family
#print axioms ap
#print axioms distribution
#print axioms full
#print axioms discrepancy
end Progressions
end Article169.A86N02
