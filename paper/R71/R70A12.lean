import Coupled69

/-! Single-prime charges. Increase the radius on all sixteen half-open bands
within the original progression slice. Separate the support of the ordinary root,
retain the actual base correction, and avoid rounding the Euler product twice. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R70A12
open Finset Real Sift Tables Thin Kernel53 Ideal53 Ux17 Prime55 Charge55
open BD15 (rate)
open private Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
open private Article169.BD10.cutoff from Route55.D10
variable {N d : ℕ} {radii : ℕ → ℝ}

/-- Retain only the moduli with a factor outside the ordinary primorial. -/
def marked (N : ℕ) :=
  (Wider51.slice N).filter fun m ↦ ¬ m ∣ modulus (small N ordinary)

def markedErr (N : ℕ) := ∑ m ∈ marked N, |Ux17.E N m|

theorem marked_le (N : ℕ) : markedErr N ≤ totalErr N :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

private theorem outside (hn : threshold ≤ N) (hd : d ∈ G19.late N) :
    ¬ d ∣ modulus (small N ordinary) := by
  intro h
  have hc := (Prime55.coprime hn hd h).gcd_eq_one
  rw [Nat.gcd_self] at hc
  exact (facts hn hd).1.ne_one hc

open GoldbachBelowTwo.Sieve
open private Article169.R64A08.pre from R64A08
open private Article169.BP08.c_lower from Route59.P08
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- The presieve uses strictly less than the reserved 10⁻¹² in the exponent. -/
private theorem pre_bound (hn : threshold ≤ N) :
    T17.pre N ordinary ≤ (N:ℝ) ^ (0.000000000001:ℝ) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  refine le_trans ?_ ((Article169.R64A08.pre hn).trans
    (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  unfold T17.pre
  refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun p _ ↦ Nat.cast_nonneg _)
    (fun p hp _ ↦ by exact_mod_cast (Sift.is_prime N _ p (mem_filter.mp hp).1).one_le)
  intro p hp
  obtain ⟨h,hs⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,hd⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpr, hl.trans_le (by norm_num [ordinary]), hd⟩, hs⟩

def wide (N q : ℕ) : ℝ := (N:ℝ)^(0.499899999999:ℝ) / q

private theorem level_formula {q : ℕ} (hn : threshold ≤ N) (hq : q ∈ G19.late N)
    {t : ℝ} (ht : 0.49 ≤ t) :
    Kernel53.level N ordinary ((N:ℝ)^t / q) = (N:ℝ)^t / q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast (facts hn hq).1.pos
  apply max_eq_right
  rw [Core53.z,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (facts hn hq).2.2.2.le (by positivity)).trans ?_
  rw [← rpow_add h0]
  exact rpow_le_rpow_of_exponent_le hN.le (by unfold ordinary; linarith only [ht])

theorem supported (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ G19.late N) :
    (q:ℝ) * T04.width N ordinary (wide N q) ≤ (N:ℝ)^(0.4999:ℝ) := by
  have h0 : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast (facts hn hq).1.pos
  change (q:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (wide N q)) ≤ _
  rw [wide,level_formula hn hq (by norm_num), mul_left_comm, mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add h0]
  norm_num

private theorem exact_factor {q : ℕ} (hn : threshold ≤ N) (hq : q ∈ G19.late N)
    {t : ℝ} (ht : 0.49 ≤ t) :
    Kernel53.factor true N ordinary ((N:ℝ)^t / q) =
      buchstabF cBuchstab ((t - log q / log N) * 11.49) + 25000 * Mertens52.eps := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp : (0:ℝ) < q := by exact_mod_cast (facts hn hq).1.pos
  simp only [Kernel53.factor, ite_true, level_formula hn hq ht, Core53.z,
    log_div (rpow_pos_of_pos h0 _).ne' hp.ne', log_rpow h0]
  congr 2
  unfold ordinary
  field_simp
  ring

-- Each upper argument is the left endpoint of its original band. Max with
-- three implements the zero delayed term on the short reciprocal branch.
private def baseArg (i : ℕ) := (0.499899 - edges.getD i 0) * 11.49
private def topArg (i : ℕ) := (0.4999 - edges.getD i 0) * 11.49
private def endpoint (i : ℕ) := max 3 (topArg i)
private def height (i : ℕ) : ℚ :=
  (([10093624082,9311403290,8632257639,7877507473,7436755952,6932689233,6031642111,4901514790,
     4052720063,3825092949,3567061436,1979680923,989612340,0,0,0] :
    List ℕ).getD i 0 : ℚ) / 10^10
private def delay (i : ℕ) := 3.5621452 * height i / (endpoint i - 1)
private def floorF (i : ℕ) := max 1 (3.5621447 / baseArg i)
def gain (i : ℕ) : ℚ :=
  (([95978,157878,230735,335722,410090,508090,721075,1065226,
     1445629,1575366,1728396,2815711,3627798,4634125,5200910,5512475] :
    List ℕ).getD i 0 : ℚ) / 10^12
private def poly (x : ℚ) := ∑ j ∈ range 15, x^j / (j.factorial : ℚ)

private theorem caps : ∀ i ∈ range 16,
    0 < gain i ∧ 0 ≤ height i ∧ endpoint i ≤ 5 ∧ endpoint i - 2 ≤ poly (height i) ∧
    0 < baseArg i ∧ gain i * topArg i ≤ 0.000000999999 * 11.49 * (floorF i - delay i) := by
  decide +kernel

-- Adapt the delay estimate in BN15 to the full ordinary singleton radius.
private theorem delay_le {i : ℕ} (hi : i < 16) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ topArg i) :
    buchstabf cBuchstab (t-1) ≤ (delay i:ℝ) := by
  obtain ⟨_,hy,he,hl,_⟩ := caps i (mem_range.mpr hi)
  have h3 : (3:ℝ) ≤ endpoint i := by exact_mod_cast (le_max_left 3 (topArg i))
  have h5 : (endpoint i:ℝ) ≤ 5 := by exact_mod_cast he
  have hv : t ≤ (endpoint i:ℝ) := hu.trans (Rat.cast_le.mpr (le_max_right 3 (topArg i)))
  have hz : (0:ℝ) ≤ height i := by exact_mod_cast hy
  have h := (Rat.cast_le (K := ℝ)).mpr hl
  unfold poly at h
  push_cast at h
  have hlog := (log_le_iff_le_exp (show (0:ℝ) < (endpoint i:ℝ)-2 by linarith)).mpr
    (h.trans (sum_le_exp_of_nonneg hz 15))
  refine (buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr (sub_nonneg.mpr ht))
    (Set.mem_Ici.mpr (sub_nonneg.mpr (ht.trans hv))) (sub_le_sub_right hv 1)).trans ?_
  rw [buchstabf_eq_on_2_4 _ (by linarith) (by linarith),
    show (endpoint i:ℝ)-1-1 = (endpoint i:ℝ)-2 by ring]
  unfold delay
  push_cast
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hlog cBuchstab_pos.le).trans
    (mul_le_mul_of_nonneg_right BP15.constant_upper hz)) (by linarith)

private theorem normalized_lower {s : ℝ} (hs : 1 ≤ s) :
    3.5621447 ≤ s * buchstabF cBuchstab s := by
  refine Article169.BP08.c_lower.trans ?_
  rcases le_total s 3 with h | h
  · have hp := zero_lt_one.trans_le hs
    rw [buchstabF_on_zero_three _ hp h, mul_div_cancel₀ _ hp.ne']
  · have h₁ := (buchstabF_sandwich cBuchstab_pos (by norm_num : (2:ℝ) ≤ 3) h).1
    rw [buchstabF_on_zero_three _ (by norm_num) le_rfl,
      mul_div_cancel₀ _ (by norm_num)] at h₁
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
      (buchstabf_nonneg cBuchstab_pos.le _))).trans h₁

private theorem decrease {i : ℕ} (hi : i < 16) {s t : ℝ} (hs : 2 ≤ s)
    (hs' : s ≤ baseArg i) (ht : t ≤ topArg i) (hd : t-s = 0.000000999999 * 11.49) :
    buchstabF cBuchstab t + (gain i:ℝ) ≤ buchstabF cBuchstab s := by
  obtain ⟨hk,_,_,_,hb,hc⟩ := caps i (mem_range.mpr hi)
  have hb' : (0:ℝ) < baseArg i := by exact_mod_cast hb
  have hk' : (0:ℝ) < gain i := by exact_mod_cast hk
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  have hst : s ≤ t := by linarith only [hd]
  have hs1 : 1 ≤ s := by linarith only [hs]
  have ht0 := (zero_lt_one.trans_le hs1).trans_le hst
  have hf : 1 ≤ buchstabF cBuchstab s := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs1 0
  have hf' : (floorF i:ℝ) ≤ buchstabF cBuchstab s := by
    unfold floorF
    push_cast
    refine max_le hf ?_
    rw [div_le_iff₀ hb', mul_comm]
    exact (normalized_lower hs1).trans (mul_le_mul_of_nonneg_right hs' (zero_le_one.trans hf))
  have hdiff := (buchstabF_sandwich cBuchstab_pos hs hst).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (delay_le hi (hs1.trans hst) ht)
      (sub_nonneg.mpr hst)))
  have hgap := mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr hst)
  rw [← hd] at hc'
  apply le_of_mul_le_mul_left _ ht0
  linarith only [hdiff, hgap, hc', mul_le_mul_of_nonneg_left ht hk'.le]

def mult (N q : ℕ) := Kernel53.factor true N ordinary (wide N q)

theorem factor_gain {q i : ℕ} (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    mult N q + (gain i:ℝ) ≤ BD19.multiplier N q := by
  have hq' : q ∈ G19.late N := (mem_filter.mp hq).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := (facts hn hq').1
  have hq0 : Cut.z N (Range52.edge i) ≤ q := le_of_not_gt fun h ↦
    (mem_sdiff.mp (BL09.band_subset hn hi hq)).2 (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
  have hlo : Range52.edge i ≤ log q / log N := by
    rw [le_div_iff₀ (log_pos hN), ← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq0)
  have hx := (I17.late_range hn (mem_filter.mp hq').1).2
  let s := (0.499899 - log q / log N)*11.49
  let t := (0.499899999999 - log q / log N)*11.49
  have hs : 2 ≤ s := by unfold s; linarith only [hx]
  have hd : t - s = 0.000000999999 * 11.49 := by unfold s t; ring
  unfold mult wide BD19.multiplier BL18.radius
  rw [exact_factor hn hq' (by norm_num),exact_factor hn hq' (by norm_num),add_right_comm]
  apply add_le_add_left
  unfold Range52.edge at hlo
  apply decrease hi hs _ _ hd
  · unfold baseArg s
    push_cast
    linarith only [hlo]
  · unfold topArg t
    push_cast
    linarith only [hlo]

theorem endpoint_saving :
    (0.000012352545:ℝ) ≤
      ∑ i ∈ range 16, rate i * ((gain i:ℝ) * ((BL09.width i:ℝ) - 2/10^9)) := by
  have h : (12352545/10^12 : ℚ) ≤ ∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 *
      (gain i * (BL09.width i - 2/10^9)) := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact le_trans (by norm_num) h'

/-- Compare every prime at its new radius before invoking the earlier mesh bound. -/
theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i *
      ∑ q ∈ J12a.band N i, mult N q / ((q:ℝ)-1)) ≤ 13.674564456348 := by
  have h : (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, mult N q / ((q:ℝ)-1)) +
      (∑ i ∈ range 16, rate i * ((gain i:ℝ) * ((BL09.width i:ℝ) - 2/10^9))) ≤
      13.674576808893 := by
    refine le_trans ?_ (R66A03.integrated hn)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (BD19.rate_nonneg i)
    have hg : 0 ≤ (gain i:ℝ) := by exact_mod_cast (caps i hi).1.le
    refine le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (BD11.band_numeric hn (mem_range.mp hi)) hg)) ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hp := (facts hn (mem_filter.mp hq).1).1
    rw [← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (factor_gain hn (mem_range.mp hi) hq)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  linarith only [endpoint_saving,h]

theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (scalar N (wide N q) / ((q:ℝ)-1))) ≤
      13.674564456348 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := integrated hn
  rw [Article169.BE15.by_level hn (fun q ↦ mult N q / ((q:ℝ)-1))] at h
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ ↦ le_of_eq ?_
  unfold scalar mult
  ring

-- Refine Charge55.tails at the injective image, before summing over the slice.
theorem marked_tails (hn : threshold ≤ N) (hu : ∀ q ∈ G19.late N,
    (q:ℝ) * T04.width N ordinary (radii q) ≤ (N:ℝ)^(0.4999:ℝ)) (up : Bool) :
    (∑ d ∈ G19.late N, |test up N d ordinary (radii d) (realAP N) -
      center up N d ordinary (radii d)|) ≤ markedErr N := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff up N ordinary (radii x.1) x.2
  let F := fun x : ℕ × ℕ ↦ Nat.lcm x.1 x.2
  let R := (pairs N).filter fun x ↦ w x ≠ 0
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := (inj hn).mono (filter_subset _ _)
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ marked N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hc,_,_⟩ := facts hn ht
    have hq' := (Nat.mem_divisors.mp hq).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left hq' hpc
    change Nat.lcm d q ∈ _
    refine mem_filter.mpr ⟨?_, fun h ↦ outside hn ht (dvd_trans (Nat.dvd_lcm_left d q) h)⟩
    rw [(Prime55.coprime hn ht hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd.pos (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hc.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := radii d) hn ho up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu d ht)
  calc
    _ ≤ ∑ x ∈ G19.late N ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun d hd ↦ ?_
      rw [test_eq (facts hn hd).2.2.1]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx ↦ ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne ↦ hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hi]
      refine sum_le_sum fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := radii x.1) hn ho up
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem excess_le (hn : threshold ≤ N) (he : Even N) (hu : ∀ q ∈ G19.late N,
    (q:ℝ) * T04.width N ordinary (radii q) ≤ (N:ℝ)^(0.4999:ℝ)) :
    ∑ d ∈ G19.late N, excess N radii d ≤ (1 + 2.9 / 10^10001) * markedErr N := by
  have hs : (∑ d ∈ G19.late N, |Ux17.E N d|) ≤ markedErr N := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    exact fun d hd ↦ mem_filter.mpr ⟨inside hn hd, outside hn hd⟩
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (marked_tails hn hu true)
    (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2.9 / 10^10001)))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (BL04.beta_small hn he le_rfl _) (abs_nonneg _)

private theorem small_coeff :
    14.8301887 * (1 + 2.9 / 10^10001 : ℝ) ≤ 14.830188700001 := by
  have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.9)
    (by positivity : (0:ℝ) < 10^15) (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10001))
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    (by norm_num : (0:ℝ) ≤ 14.8301887)).trans (by norm_num)

theorem singles_marked (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.674564456348 * (T09.X N * Q11.density (small N ordinary)) +
      14.830188700001 * markedErr N := by
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  have herr : (∑ q ∈ G19.late N, rate (level N q) * excess N (wide N) q) ≤
      14.830188700001 * markedErr N := by
    have h := mul_le_mul_of_nonneg_left (excess_le hn he (fun _ hq ↦ supported hn hq))
      (by norm_num : (0:ℝ) ≤ 14.8301887)
    rw [mul_sum, ← mul_assoc] at h
    refine le_trans (sum_le_sum fun q _ ↦ ?_) (h.trans (mul_le_mul_of_nonneg_right
      small_coeff (sum_nonneg fun _ _ ↦ abs_nonneg _)))
    exact mul_le_mul_of_nonneg_right (Article169.BE15.rate_upper _) (abs_nonneg _)
  refine le_trans ?_ (add_le_add (main_upper hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pointwise hn he hq _) (BD19.rate_nonneg _)

/-- Keep the strict integer cutoff and use the Euler comparison before rounding. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 12.902339439024 * CN N / log N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn'
  let n := Cut.z N ordinary
  have hz : ordinary * log N ≤ log n := by
    rw [← log_rpow hp]
    exact log_le_log (rpow_pos_of_pos hp _) (Nat.le_ceil _)
  have hl : 10^22 ≤ log n := by
    unfold ordinary at hz
    linarith only [hz,K15.huge hn]
  have hpos : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), log_zero] at hl
    norm_num at hl
  have hq : 100000000 ≤ n - 1 := by
    have h : (100000001:ℝ) ≤ n := by linarith only [hl, log_le_sub_one_of_pos hpos]
    have hn'' : 100000001 ≤ n := by exact_mod_cast h
    omega
  have hh := BL10.density_euler hn' he hq
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at hh
  change 0.99999999 * (Q11.density ((primes n).filter fun p ↦ ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at hh
  rw [← Article169.BD10.cutoff hn (by norm_num [ordinary] : ordinary ≤ 1)] at hh
  have h := mul_le_mul_of_nonneg_left (hz.trans (BD10.mertens hl))
    (positive_density he ordinary).le
  rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
  unfold ordinary at h hh ⊢
  linarith only [h,hh,Sector.cn N]

theorem singles_upper_H (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 176.433872296792 * H N + 14.830188700001 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  refine (singles_marked hn he).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (marked_le N) (by norm_num)))
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13.674564456348)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (13.674564456348:ℝ) * 1.000000000001 * 12.902339439024 ≤ 176.433872296792)
    (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

/-- The two simultaneous savings are relative to R66A03.singles_upper_H. -/
theorem singles_saving (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + 0.000160754797 * H N + 29.660377399999 * totalErr N ≤
      176.434033051589 * H N + 44.4905661 * totalErr N := by
  linarith only [singles_upper_H hn he]

open private Article169.R66A01.level_eq from R66A01

/-- Every supported ordinary root modulus divides the primorial. This keeps
the entire complement available to the single-prime tests, including q = 1. -/
theorem root_tail (hn : threshold ≤ N) :
    |test false N 1 ordinary (R66A01.radius N) (realAP N) -
      center false N 1 ordinary (R66A01.radius N)| ≤ totalErr N - markedErr N := by
  let P := (modulus (small N ordinary)).divisors
  let w := Kernel53.coeff false N ordinary (R66A01.radius N)
  let R := P.filter fun q ↦ w q ≠ 0
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs : Ideal53.separated N 1 ordinary := fun _ _ ↦ Nat.coprime_one_left _
  have hw : (↑(1:ℕ):ℝ) * Kernel53.level N ordinary (R66A01.radius N) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one, one_mul, Article169.R66A01.level_eq hn]
    exact le_rfl
  have hb := Ux17.width_le hn hw
  rw [Nat.cast_one, one_mul] at hb
  have hsub : R ⊆ Wider51.slice N \ marked N := by
    intro q hq
    obtain ⟨hp, hw'⟩ := mem_filter.mp hq
    have hd := (Nat.mem_divisors.mp hp).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hle := (T17.coeff_bounds (D := R66A01.radius N) hn ho false hp).2 hw'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,
      Nat.le_floor (hle.le.trans hb)⟩, Nat.Coprime.of_dvd_left hd hpc⟩,
      fun h ↦ (mem_filter.mp h).2 hd⟩
  rw [test_eq hs, totalErr, markedErr, ← sum_sdiff_eq_sub
    (show marked N ⊆ Wider51.slice N from filter_subset _ _)]
  simp only [Nat.lcm_one_left]
  calc
    _ ≤ ∑ q ∈ P, |w q * Ux17.E N q| := abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ R, |w q * Ux17.E N q| := by
      symm
      refine sum_subset (filter_subset _ _) fun q h hq ↦ ?_
      rw [show w q = 0 from not_ne_iff.mp (fun ne ↦ hq (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul, abs_zero]
    _ ≤ ∑ q ∈ R, |Ux17.E N q| := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := R66A01.radius N) hn ho false (mem_filter.mp hq).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem root_complement (hn : threshold ≤ N) (he : Even N) :
    0.9997788899 * (T09.X N * Q11.density (small N ordinary)) + markedErr N -
      1.00000000000001 * totalErr N ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ totalErr N :=
    single_le_sum (f := fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N ordinary (R66A01.radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h := (abs_le.mp (root_tail hn)).1
  rw [center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (R66A01.factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (R66A01.radius N)]

/-- Subtract first, then use the lower bound on the one common positive mass.
In particular, no upper normalization of the single-prime rows is needed here. -/
theorem root_singles (hn : threshold ≤ N) (he : Even N) :
    55.756884337294 * H N + 232.190749692 * (H N / log N) -
      18.00000000000018 * totalErr N + 3.169811299999 * markedErr N <
      18 * Book52.sift N ordinary - Duo55.singles N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  linarith only [hq, hp, R66A01.base_lower hn he, root_complement hn he, singles_marked hn he]

/-- Substitution into the signed ledger, preserving the third moment. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) :
    63.891096500435 * H N + 232.190749692 * (H N / log N) +
      5.3207547 * Third58.refund N - 318.11076990000018 * totalErr N -
      16.4389292 * Base58.triples N + 3.169811299999 * markedErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [root_singles hn he, Coupled69.net hn he]

open Base59 Finish67

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.6 * (63.891096500435 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.604024235911909 * H N - charge N) -
      3396.457655940000108 * totalErr N + 1.9018867799994 * markedErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card:ℝ) := by
  unfold Budget64.S
  linarith only [Coupled69.short_raw hn he,sieve hn he]

def cost (N : ℕ) :=
  0.6 * Peak66.pending N + 16.4389292 * charge N + 3396.457655940000108 * totalErr N -
    1.9018867799994 * markedErr N

theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (48.264075867785 * H N - cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,joint hn he,mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

/-- Pointwise improvement over the R69 residual, even if the error sum is zero. -/
theorem residual_gain (hn : threshold ≤ N) :
    48.26397524965460 * H N - Coupled69.cost N <
      48.264075867785 * H N - cost N := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold cost Coupled69.cost
  linarith only [P13.hpos (above hn), ht, hm]

#print axioms supported
#print axioms factor_gain
#print axioms endpoint_saving
#print axioms integrated
#print axioms excess_le
#print axioms singles_upper_H
#print axioms singles_saving
#print axioms root_singles
#print axioms sieve
#print axioms balance
#print axioms residual_gain
end Article169.R70A12
