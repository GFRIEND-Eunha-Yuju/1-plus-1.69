import Count75
import Route57.G07
import Route60.Q12
import Route57.G10
import Route57.G19
import Route59.P12

/-! Pay the actual rank-three rows with no label below 16 by positive deficits
of their prime factors below N^0.369. Each marked progression has its own
radius. All marks share one distribution error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A76N01
open Finset Filter Real Sift Angle Pricing Tables Charge55 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b : ℝ}

/-- Rank-three rows with all three factors at least N^0.2945. -/
def large (N : ℕ) := (Base57.trios N).filter fun p => V20.low N (N-p) = []

private def window (N : ℕ) := V04.band N 0.2945 0.369
private def wt (N q : ℕ) : ℝ := 0.369 - V04.size N q
private def major (N : ℕ) := ∑ q ∈ window N, wt N q * S14.count N q

private theorem clean (hp : p ∈ Base57.trios N) : p ∈ Base57.clean N := by
  have h := (mem_filter.mp hp).1
  exact mem_inter.mpr ⟨F01.core_subset_survivors N (F01.live_subset_core N h),
    (mem_filter.mp h).1⟩

private theorem facts (hq : q ∈ window N) :
    q.Prime ∧ q.Coprime N ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.369 := by
  obtain ⟨hm,hd,hl,hu⟩ := V04.mem_band.mp hq
  have h := (mem_filter.mp hm).2
  exact ⟨h,h.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem rows (hp : p ∈ large N) :
    0.107 ≤ ∑ q ∈ window N with q ∣ N-p, wt N q := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean ht)
  have hr := (mem_filter.mp hv).2
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size, div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  obtain ⟨hk,hs⟩ := BG19.clean_sizes (clean ht)
  rw [(mem_filter.mp ht).2] at hk
  have hsum : 0.107 ≤ ∑ q ∈ (N-p).primeFactors, wt N q := by
    rw [show (∑ q ∈ (N-p).primeFactors, wt N q) =
        (∑ _q ∈ (N-p).primeFactors, (0.369:ℝ)) - V04.size N (N-p) by
        unfold wt; rw [sum_sub_distrib,hs],sum_const,nsmul_eq_mul,hk]
    norm_num
    linarith only [hb]
  refine hsum.trans ?_
  let T := (N-p).primeFactors.filter fun q => V04.size N q < 0.369
  have sub : T ⊆ (window N).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hq',hu⟩ := mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hq'
    have hd := Nat.dvd_of_mem_primeFactors hq'
    have hh : 16 ≤ level N q := by
      by_contra! h
      have hi : level N q ∈ V20.low N (N-p) := List.mem_filter.mpr ⟨by
        rw [marks,List.mem_insertionSort]
        exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq'),rfl⟩,decide_eq_true h⟩
      simp [hl] at hi
    have hx : 0.2945 ≤ V04.size N q := by
      have h := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp hh
      norm_num [edges,List.getD] at h
      unfold V04.size; linarith only [h]
    exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hm),pr⟩,
      F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd,hx,hu⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun q h _ =>
    sub_nonneg.mpr (facts (mem_filter.mp h).1).2.2.2.le)
  unfold T
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · exact sub_nonpos.mpr (by order)

theorem project (N : ℕ) : 0.107 * ((large N).card:ℝ) ≤ major N := by
  have h := sum_le_sum (s := large N) fun _ hp => rows hp
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  have hi : large N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (clean (mem_filter.mp hp).1)).1
  refine h.trans ((sum_le_sum_of_subset_of_nonneg hi ?_).trans_eq ?_)
  · intro p _ _
    exact sum_nonneg fun _ hq => sub_nonneg.mpr (facts (mem_filter.mp hq).1).2.2.2.le
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

-- Variable-level discrepancy proof adapted from R70A03.shared_error_at.
open Kernel53 in
/-- The two large marks need not belong to a table key. Separation makes
the enlarged LCM determine the entire base modulus, even for variable radii. -/
private theorem shared_error_at (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ)
    (hβ : ∀ d ∈ S, |T04.beta true N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * level N c (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ideal53.price true N d c (L d) (T09.X N)|) ≤ (1+B) * totalErr N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N c (L x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))
  have ht : (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ux17.center true N d c (L d)|) ≤ totalErr N := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (hf d hd).2.2]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ level N c (L d) :=
      (one_le_rpow hN hc.le).trans (le_max_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        ((hs d hd).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))))⟩,(hf d hd).2.1⟩
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center true N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)

private theorem shared_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (L : ℕ → ℝ)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary)
    (hs : ∀ d ∈ S, (d:ℝ) * Kernel53.level N ordinary (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, excess N L d) ≤ 1.000001 * totalErr N := by
  rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
  refine shared_error_at hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num) S L ?_ hf hs
  intro d _
  refine (BL04.beta_small hn he le_rfl _).trans ?_
  have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)

private def cap (x : ℝ) := (3.562588/11.49) / (0.499899-x) + 1/10^6
private def rate (x : ℝ) := (0.369-x) * cap x
private def chargeAt (N q : ℕ) := rate (V04.size N q) / ((q:ℝ)-1)

private theorem scalar_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    scalar N (BL18.radius N q) ≤ 12.902353 * H N * cap (V04.size N q) := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hd : (N:ℝ)^(0.499899 - V04.size N q) ≤ BL18.radius N q := by
    rw [BL18.radius,rpow_sub h0,show (N:ℝ) ^ V04.size N q = q by
      rw [rpow_def_of_pos h0,V04.size,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]]
  have h : 0 < (0.499899-V04.size N q)*11.49 := by linarith only [hu]
  have hh : 0 < 0.499899 - V04.size N q := by linarith only [hu]
  refine Reprice56.scalar_cap hn he ?_ (by unfold cap; positivity)
  unfold cap
  rw [div_div, mul_comm (11.49:ℝ)]
  refine BL07.ordinary_le hn hd h (by unfold ordinary; exact le_of_eq (by ring)) ?_
  rw [buchstabF_on_zero_three _ h (by linarith only [hl])]
  exact div_le_div_of_nonneg_right BD07.constant_upper h.le

private theorem progression (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    wt N q * S14.count N q ≤ 12.902353 * H N * chargeAt N q +
      0.0745 * excess N (BL18.radius N) q := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hh : S14.count N q ≤ scalar N (BL18.radius N q) / ((q:ℝ)-1) +
      excess N (BL18.radius N) q := by
    rw [Prime55.count_eq]
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (BL18.radius N q)).2.trans ?_
    have hv := (abs_le.mp (le_refl (excess N (BL18.radius N) q))).2
    unfold excess at *
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      div_mul_eq_mul_div] at hv ⊢
    unfold scalar
    linarith only [hv]
  have hw : 0 ≤ wt N q := sub_nonneg.mpr hu.le
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold wt; linarith only [hl]) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (scalar_le hn he hq)
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))) hw).trans_eq ?_
  unfold chargeAt rate wt
  ring

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    major N ≤ 12.902353 * H N * (∑ q ∈ window N, chargeAt N q) +
      0.0745 * (1.000001 * totalErr N) := by
  have h := shared_error hn he (window N) (BL18.radius N) (by
    intro q hq
    obtain ⟨hp,hc,hl,_⟩ := facts hq
    exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩)
    (by
      intro q hq
      exact BL18.fits_radius hn (facts hq).1.pos (by unfold ordinary; linarith only [(facts hq).2.2.2]))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.0745)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hq => progression hn he hq

-- A nonpositive discriminant verifies each affine majorant on the entire interval.
private def intercept (h : ℝ) := h - 0.369/10^6
private def grad (m : ℝ) := m - 1/10^6
private def cert (h m : ℝ) : Prop :=
  (intercept h + grad m * 0.499899 - 3.562588/11.49)^2 ≤
  4 * grad m * (intercept h * 0.499899 - (3.562588/11.49)*0.369)

private theorem tangent {x h m : ℝ} (hx : x < 0.369) (hm : 1/10^6 < m)
    (hc : cert h m) : rate x ≤ h - m*x := by
  unfold rate cap
  rw [mul_add,← mul_div_assoc,← le_sub_iff_add_le,
    div_le_iff₀ (by linarith : 0 < 0.499899-x)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * grad m from mul_pos (by norm_num) (sub_pos.mpr hm))
  have hs := sq_nonneg (2 * grad m * x - (intercept h + grad m * 0.499899 - 3.562588/11.49))
  unfold cert at hc
  unfold intercept grad at hs hc
  unfold grad
  linarith only [hs,hc]

private def block (N : ℕ) (a b : ℝ) := ∑ q ∈ V04.band N a b, chargeAt N q

private theorem split (N : ℕ) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    block N a c = block N a b + block N b c := by
  unfold block
  rw [← sum_filter_add_sum_filter_not _ (fun q => V04.size N q < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le hbc⟩,h.2.2.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1,hab.trans h.2.2.1,h.2.2.2⟩,h.2.2.1⟩⟩

private theorem cell (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.369)
    (h m w : ℝ) (hm : 1/10^6 < m) (hy : m*b ≤ h) (hc : cert h m)
    (hw : log (b/a) + 1/10^12 ≤ w) :
    block N a b ≤ h*w - m*(b-a-1/10^12) := by
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (t : ℝ) :
      q < Cut.z N t ↔ V04.size N q < t := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  have sub : V04.band N a b ⊆ T := by
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr b).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr a).mp (mem_range.mp (mem_filter.mp e).1))⟩
  have mp : 0 ≤ m := by linarith only [hm]
  have hh : 0 ≤ h := (mul_nonneg mp (by linarith only [ha,hab])).trans hy
  refine le_trans (b := ∑ q ∈ T, (h - m * V04.size N q)/((q:ℝ)-1)) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,_,_,hu⟩ := V04.mem_band.mp hq
      exact div_le_div_of_nonneg_right (tangent (hu.trans_le hb) hm hc)
        (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.one_le))
    · intro q hq _
      obtain ⟨hu,hp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
      exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
        ((cut q hp b).mp (mem_range.mp hu)).le mp).trans hy))
        (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left ((BL09.interval_sharp hn ha hab).trans hw) hh)
      (mul_le_mul_of_nonneg_left (BG10.moment_lower hn ha hab) mp))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun _ _ => le_of_eq ?_
    ring

-- Intervals, affine coefficients and logarithmic caps are verified in Lean.

private theorem panel0 (hn : threshold ≤ N) :
    block N 0.2945 0.29915625 ≤ 0.001728741122 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.40231931296 0.9841493888 0.01568700907 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel1 (hn : threshold ≤ N) :
    block N 0.29915625 0.3038125 ≤ 0.001629603723 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.4163004821 1.0308814547 0.01544472267 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel2 (hn : threshold ≤ N) :
    block N 0.3038125 0.30846875 ≤ 0.001530053668 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.43153515684 1.0810228641 0.01520980683 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel3 (hn : threshold ≤ N) :
    block N 0.30846875 0.313125 ≤ 0.001429860038 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.44815994557 1.1349135046 0.01498193024 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel4 (hn : threshold ≤ N) :
    block N 0.313125 0.31778125 ≤ 0.001328780737 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.46632980765 1.1929367 0.01476078117 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel5 (hn : threshold ≤ N) :
    block N 0.31778125 0.3224375 ≤ 0.001226560134 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.48622103485 1.255526045 0.01454606603 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel6 (hn : threshold ≤ N) :
    block N 0.3224375 0.32709375 ≤ 0.001122926411 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.50803480764 1.3231735293 0.01433750807 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel7 (hn : threshold ≤ N) :
    block N 0.32709375 0.33175 ≤ 0.001017588549 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.53200145565 1.3964392358 0.01413484617 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel8 (hn : threshold ≤ N) :
    block N 0.33175 0.33640625 ≤ 0.0009102329 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.55838558505 1.4759629709 0.0139378338 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel9 (hn : threshold ≤ N) :
    block N 0.33640625 0.3410625 ≤ 0.000800519182 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.58749227926 1.56247828 0.01374623796 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel10 (hn : threshold ≤ N) :
    block N 0.3410625 0.34571875 ≤ 0.000688075862 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.61967463622 1.6568294243 0.0135598383 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel11 (hn : threshold ≤ N) :
    block N 0.34571875 0.350375 ≤ 0.000572494723 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.65534297996 1.7599920565 0.01337842626 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel12 (hn : threshold ≤ N) :
    block N 0.350375 0.35503125 ≤ 0.000453324459 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.69497618238 1.8730985443 0.0132018043 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel13 (hn : threshold ≤ N) :
    block N 0.35503125 0.3596875 ≤ 0.000330063052 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.73913566405 1.9974691775 0.01302978516 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel14 (hn : threshold ≤ N) :
    block N 0.3596875 0.36434375 ≤ 0.000202148676 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.78848281897 2.1346508728 0.01286219123 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel15 (hn : threshold ≤ N) :
    block N 0.36434375 0.369 ≤ 0.000068948712 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.84380085013 2.2864655088 0.01269885392 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

theorem integral (hn : threshold ≤ N) : block N 0.2945 0.369 ≤ 0.015039923 := by
  rw [split N (b := 0.29915625) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3038125) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30846875) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.313125) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31778125) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3224375) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32709375) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33175) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33640625) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3410625) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34571875) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.350375) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35503125) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3596875) (c := 0.369) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36434375) (c := 0.369) (by norm_num) (by norm_num)]
  linarith only [panel0 hn, panel1 hn, panel2 hn, panel3 hn, panel4 hn, panel5 hn, panel6 hn, panel7 hn, panel8 hn, panel9 hn, panel10 hn, panel11 hn, panel12 hn, panel13 hn, panel14 hn, panel15 hn]

theorem large_card (hn : threshold ≤ N) (he : Even N) :
    ((large N).card : ℝ) ≤ 1.8135551 * H N + 0.696263 * totalErr N := by
  have hm : (∑ q ∈ window N, chargeAt N q) ≤ 0.015039923 := integral hn
  linarith only [project N,sieve hn he,mul_le_mul_of_nonneg_right hm (P13.hpos (above hn)).le,
    P13.hpos (above hn),Band55.total_nonneg N]

theorem large_price (hp : p ∈ large N) : U20.residual N (N-p) = 18 := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  have hr := (mem_filter.mp (mem_filter.mp ht).1).2.1
  have hz : 15 ∉ marks N (N-p) := by
    intro h
    have hh : 15 ∈ V20.low N (N-p) := List.mem_filter.mpr ⟨h,by decide⟩
    rw [hl] at hh
    contradiction
  rw [U20.residual,Z16.pay_eq_zero_of_no15 hz,W,ite_eq_left hr,V20.units_low,hl,
    show units [] = 180000000 by decide +kernel]
  norm_num

theorem slice (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ large N, U20.residual N (N-p)) ≤
      32.6439918 * H N + 12.532734 * totalErr N := by
  rw [sum_congr rfl (g := fun _ => (18:ℝ)) (fun _ hp => large_price hp),
    sum_const,nsmul_eq_mul]
  linarith only [large_card hn he]

open private Article169.BG12.words Article169.BG12.mem_words Article169.BG12.fast
  Article169.BG12.high_of_all from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.BQ12.single Article169.BQ12.labels Article169.BQ12.cost from Route60.Q12
private def fee (i : ℕ) : ℕ :=
  [0,7924529,15849057,0,0,0,0,0,0,0,0,0,9056603,16981132,24905660,55471698].getD i 0

private theorem short :
    ∀ n : Fin 3, ∀ s ∈ Article169.BG12.words 16 n.val,
      max (Article169.BG12.fast (s.map BG12.bin)) 0 ≤
       31698113 + ((s.map fee).sum:ℤ) + (if Duo55.hits s = 0 then 38490566 else 0) +
       (if ∀ i ∈ s.map BG12.bin, 6 ≤ i then 22641510 else 0) +
       (if s = [] then 87169811 else 0) := by decide +kernel

private theorem support (hn : threshold ≤ N) (hq : q ∈ Base57.trios N) :
    (V20.low N (N-q)).length ≤ 2 := by
  have hr := (mem_filter.mp (mem_filter.mp hq).1).2.1
  have h := (F09.low_perm hn hr).length_eq
  rw [List.length_map,length_toList] at h
  rw [h]
  refine le_trans (card_le_card ?_) (BG19.two_low hn hq)
  intro r hr'
  obtain ⟨hm,hl⟩ := mem_filter.mp hr'
  exact mem_filter.mpr ⟨hm,(F09.level_iff_late hn hr hm).mpr hl⟩

private def dues (N p : ℕ) := Article169.BQ12.single fee (Article169.BQ12.labels N p)

private theorem debit (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, dues N p) ≤
      12.902353 * H N * 1.4438262635 + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, fee j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * BE15.budget i) ≤
      14438262635 / 10^10 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  exact Article169.BQ12.cost hn he fee (by norm_num : (0:ℝ) ≤ 1.4438262635)
    (fun i hi => ha ⟨i,hi⟩) (hr.trans (by norm_num))

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.trios N) :
    U20.residual N (N-p) ≤ 3.1698113 + dues N p +
      (if Duo55.hits (V20.low N (N-p)) = 0 then 3.8490566 else 0) +
      (if p ∈ K05.base N (Cut.high N) then 2.2641510 else 0) +
      (if V20.low N (N-p) = [] then 8.7169811 else 0) := by
  let s := V20.low N (N-p)
  have hl : s.length ≤ 2 := support hn hp
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have ht : ∀ i ∈ s, i < 16 := fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hu := short ⟨s.length,Nat.lt_succ_of_le hl⟩ s
    (Article169.BG12.mem_words (by decide) hs rfl ht)
  have hv := (mem_filter.mp hp).1
  have hx : (if ∀ i ∈ s.map BG12.bin, 6 ≤ i then (22641510:ℤ) else 0) ≤
      (if p ∈ K05.base N (Cut.high N) then 22641510 else 0) := by
    split
    · rename_i h
      rw [ite_eq_left (Article169.BG12.high_of_all hn hv h)]
    · split <;> norm_num
  have hv' := hu.trans (add_le_add (add_le_add le_rfl hx) le_rfl)
  have hw := (Int.cast_le (R := ℝ)).mpr ((Article169.BP12.envelope hs ht).trans
    ((le_max_left _ _).trans hv'))
  have hz := (Int.cast_le (R := ℝ)).mpr ((le_max_right _ _).trans hv')
  have hpay : 0 ≤ Angle.pay (Pricing.charge N) (N-p) :=
    sum_nonneg fun i _ => Pricing.charge_nonneg _ _ _
  rw [U20.residual,W,ite_eq_left (mem_filter.mp hv).2.1,V20.units_low]
  change max ((units s:ℝ) / 10^7 - _) 0 ≤ 3.1698113 + ((s.map fee).sum:ℝ)/10^7 +
    (if Duo55.hits s = 0 then 3.8490566 else 0) +
    (if p ∈ K05.base N (Cut.high N) then 2.2641510 else 0) +
    (if s = [] then 8.7169811 else 0)
  generalize (s.map fee).sum = k at hw hz ⊢
  split_ifs at hw hz ⊢ <;> push_cast at hw hz <;> apply max_le <;> linarith only [hw,hz,hpay]

private theorem ordinary_card (hn : threshold ≤ N) (he : Even N) :
    ((V20.survivors N).card:ℝ) ≤ 1.00201 * (12.902353 * H N) + 3 * totalErr N := by
  have h := BE11.ordinary_upper hn he
  rw [Book52.sift,J11a.rough_eq hn] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num)) le_rfl)

private theorem account (hn : threshold ≤ N) :
    reduced N (Pricing.charge N) 3 ≤ 3.1698113 * (V20.survivors N).card +
      (∑ p ∈ V20.survivors N, dues N p) + 3.8490566 * Book52.sift N 0.1345 +
      2.2641510 * (K05.base N (Cut.high N)).card + 8.7169811 * (large N).card := by
  have hi : Base57.trios N ⊆ V20.survivors N := fun _ hp => (mem_inter.mp (clean hp)).1
  have hz : ((Base57.trios N).filter fun p => Duo55.hits (V20.low N (N-p)) = 0) ⊆
      ((V20.survivors N).filter fun p => Duo55.hits (V20.low N (N-p)) = 0) :=
    filter_subset_filter _ hi
  have hk : ((Base57.trios N).filter fun p => p ∈ K05.base N (Cut.high N)) ⊆
      K05.base N (Cut.high N) := fun _ hp => (mem_filter.mp hp).2
  refine le_trans (sum_le_sum (s := Base57.trios N) fun _ hp => point hn hp) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    ← sum_filter,← sum_filter,← BG07.zero_eq N]
  simp only [sum_const,nsmul_eq_mul]
  unfold large
  have hd : (∑ p ∈ Base57.trios N, dues N p) ≤ ∑ p ∈ V20.survivors N, dues N p :=
    sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => by
      unfold dues Article169.BQ12.single
      positivity
  linarith only [hd,Nat.cast_le (α := ℝ) |>.mpr (card_le_card hi),
    Nat.cast_le (α := ℝ) |>.mpr (card_le_card hz),Nat.cast_le (α := ℝ) |>.mpr (card_le_card hk)]

/-- Unrestricted bound on the whole rank-three summand of Next75A10.low. -/
theorem rank_three (hn : threshold ≤ N) (he : Even N) :
    reduced N (Pricing.charge N) 3 ≤ 127.054513402 * H N + 752.85422 * totalErr N := by
  linarith only [account hn,ordinary_card hn he,debit hn he,BG07.zero_upper hn he,
    BE02.high_upper_sharp hn he,large_card hn he,P13.hpos (above hn),Band55.total_nonneg N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    reduced N (Pricing.charge N) 3 < 127.054513403 * H N ∧
      (∑ p ∈ large N, U20.residual N (N-p)) < 32.643991801 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  constructor
  · linarith only [rank_three hn he,hb,P13.hpos (above hn)]
  · linarith only [slice hn he,hb,P13.hpos (above hn)]

#print axioms large_card
#print axioms slice
#print axioms rank_three
#print axioms eventual
end Article169.A76N01
