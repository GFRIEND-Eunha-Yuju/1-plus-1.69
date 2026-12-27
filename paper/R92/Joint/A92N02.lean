import B90N02
import Close91

/-! Simultaneous short upper tests for all remaining odd products. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N02
open Finset Real Sift Kernel53 Ideal53 Charge55 A85N12
open A90N02 (live live_usable)
open B90N02 (fringe fringe_bounds rate data_mem prime_live)
open V04 (size)
open Bias79 (rest)
open private Article169.A88N12.full_model from A88N12
open private Article169.A90N02.estimate43 Article169.A90N02.base43 from A90N02
open private Article169.A85N11.Shift.injective_sum from A85N11
attribute [local irreducible] Mertens52.eps Mertens52.start
variable {N d : ℕ} {c : ℝ} {t : Finset ℕ}

/- Adapt the A90N02 conductor estimate and the two A88N12 amplitude
branches at the smallest needed cutoff, uniformly in all families. -/

theorem short_conductor (hn : threshold ≤ N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) : p.1.primeFactors ⊆ small N 0.009899 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp (mem_filter.mp hc.1).1
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have hu : (p.1:ℝ) < exp (0.009899 * log N) := by
    refine lt_of_le_of_lt hq ?_
    refine lt_of_lt_of_le ?_ (pow_div_factorial_le_exp (0.009899 * log N) (by positivity) 8)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ log N ^ 7 by positivity),
      show 0 < log N ^ 7 by positivity]
  intro q hq'
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq'
  have hlt : (q:ℝ) < exp (0.009899 * log N) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)) hu
  have hs : log q < 0.009899 * log N := (log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)).mpr hlt
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hqn : q < N := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp.pos) hN).mp
    (by linarith only [hs,hl]))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hp⟩,(div_lt_iff₀ hl).mpr hs,
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd (mem_filter.mp ha).2)⟩


private theorem short_package (hn : threshold ≤ N) (he : Even N) {ε : ℝ}
    (hu : ε ≤ 0.000186)
    (h0 : (¬ ∃ p z, Page81.Candidate N p z) → Bias79.error N (modulus ∅) 0 ≤ ε * H N)
    (h1 : ∀ {p z}, Page81.Candidate N p z →
       ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N p.1 Y ≤ ε * H N) :
    ∃ a : Account N, a.B ⊆ small N 0.009899 ∧ Bias79.error N (modulus a.B) a.Y ≤ ε * H N := by
  have hl := mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := h1 hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
    have hs := short_conductor hn hc
    have hlrg : 10^100 ≤ modulus p.1.primeFactors := hq.symm ▸ Page81.large hn hc
    have h20 : 10^20 ≤ modulus p.1.primeFactors := le_trans (by norm_num) hlrg
    have Hm : Bias79.Model N p.1.primeFactors Y :=
      ⟨hs.trans (U09.small_mono N (by norm_num [ordinary])),h20,hy⟩
    have hu' : Bias79.error N (modulus p.1.primeFactors) Y ≤ ε * H N := by rwa [hq]
    exact ⟨⟨_,Y,hs.trans (U09.small_mono N (by norm_num)),Or.inr ⟨Hm,hlrg⟩,hu'.trans hl⟩,hs,hu'⟩
  exact ⟨⟨∅,0,empty_subset _,Or.inl rfl,(h0 h).trans hl⟩,empty_subset _,h0 h⟩


theorem short_account (hn : threshold ≤ N) (he : Even N) :
    ∃ a : Account N, a.B ⊆ small N 0.009899 ∧ Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N := by
  apply short_package hn he (by norm_num)
  · intro h
    have hb := A86N02.integrated hn he (M:=Choice81.plain) (Or.inl ⟨h,rfl⟩)
    have hz : Modal79.amplitude N Choice81.plain.f = 0 := by
      simp [Modal79.amplitude,Choice81.plain]
    rw [hz] at hb
    rw [show modulus ∅ = 1 by simp [modulus]]
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)
  intro p z hc
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hz : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  exact Article169.A88N12.full_model (β:=z.re) (σ:= -(p.2 N).re) hn he hm rfl rfl hl.le hu.le hz



theorem short_density (hn : threshold ≤ N) (he : Even N)
    (hl : 0.009899 ≤ c) (hc : c ≤ 0.043) :
    Q11.density (small N c) * log N ≤ 1.12291902 / c * CN N := by
  have h := BD10.density_scaled hn he (le_trans (by norm_num) hl) (by linarith only [hc])
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hl] : 0 < c),
    mul_assoc, mul_comm (log _)]
  exact h

theorem short_scale (hn : threshold ≤ N) (he : Even N)
    (hl : 0.009899 ≤ c) (hc : c ≤ 0.043) :
    T09.X N * Q11.density (small N c) ≤ 1.12292015 / c * H N := by
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hd := (le_div_iff₀ hL).mpr (short_density hn he hl hc)
  have h := mul_le_mul (BL01.mass_le hn) hd (positive_density he c).le
    ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine h.trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / c * CN N / log N) =
      (1.000001 * 1.12291902)/c * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
    (by linarith only [hl])) (P13.hpos (above hn)).le

theorem short_beta (hn : threshold ≤ N) (he : Even N)
    (hl : 0.009899 ≤ c) (hc : c ≤ 0.043) (up : Bool) (D : ℝ) :
    |T04.beta up N c D| ≤ 1 := by
  have ho : 0 < c := by linarith only [hl]
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hs : 100000 ≤ √(log N) := by
    rw [Real.le_sqrt (by norm_num) hL.le]
    linarith only [K15.huge hn]
  have hv : Q11.density (small N c) * log N ≤ 114 * CN N :=
    (short_density hn he hl hc).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ ho).mpr (by linarith only [hl])) (by linarith only [Sector.cn N]))
  have h := hv.trans (mul_le_mul_of_nonneg_left (K03.cn_sqrt hn) (by norm_num))
  refine (Ux06.beta_density hn ho up D).trans ?_
  apply le_of_mul_le_mul_right _ hL
  have ht := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (log N))
  rw [Real.mul_self_sqrt hL.le] at ht
  linarith only [h,ht,Real.sqrt_nonneg (log N)]

theorem fringe_facts (ht : t ∈ fringe N) (hc : c ≤ 0.043) :
    0 < modulus t ∧ (modulus t).Coprime N ∧ separated N (modulus t) c := by
  have hs := (data_mem (mem_filter.mp ht).1).1
  refine ⟨prod_pos (fun q hq ↦ (prime_live (hs hq)).pos),
    Nat.coprime_prod_left_iff.mpr (fun q hq ↦ (live_usable (hs hq)).2.1),?_⟩
  exact Ideal53.shrink (fun a ha ↦ Nat.coprime_prod_left_iff.mpr (fun q hq ↦
      (live_usable (hs hq)).2.2.1 a ha)) hc

def valuation (N d : ℕ) (c : ℝ) :=
  price true N d c (BL18.radius N d) (T09.X N)

def sample (N d : ℕ) (c : ℝ) :=
  test true N d c (BL18.radius N d) (realAP N)

def harmonic (s : Finset (Finset ℕ)) (N : ℕ) :=
  ∑ t ∈ s, rate N t / (modulus t).totient

/-- One exceptional amplitude handles every reduced test. We retain the
actual weighted reciprocal sum, rather than bounding each rank separately. -/
theorem shared (hn : threshold ≤ N) (he : Even N) (hl : 0.009899 ≤ c) (hc : c ≤ 0.043)
    (s : Finset (Finset ℕ)) (hs : s ⊆ fringe N)
    (hf : ∀ t ∈ s, BL18.Fits N (modulus t) c (BL18.radius N (modulus t))) :
    (∑ t ∈ s, rate N t * |sample N (modulus t) c - valuation N (modulus t) c|) ≤
      2.022e-61 * H N + 3.306e-12 * H N * harmonic s N := by
  obtain ⟨A,hsub,hA⟩ := short_account hn he
  have sub := hsub.trans (U09.small_mono N hl)
  have ho : 0 < c := by linarith only [hl]
  have hi := B90N02.inject (s:=s) (fun t ht ↦ (data_mem (mem_filter.mp (hs ht)).1).1)
  have hh : ∀ d ∈ s.image modulus, 0 < d ∧ d.Coprime N ∧ separated N d c := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact fringe_facts (hs ht) hc
  have hf' : ∀ d ∈ s.image modulus, BL18.Fits N d c (BL18.radius N d) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact hf t ht
  obtain ⟨hx,hsl⟩ := Article169.A85N11.Shift.injective_sum hn c ho
    (modulus A.B) A.Y true (s.image modulus) (BL18.radius N) hh hf'
  let x (d : ℕ) := |A85N12.change A c true (BL18.radius N d) d|
  let y (d : ℕ) := |rest N (modulus A.B) A.Y d|
  have hy : (∑ d ∈ s.image modulus, y d) ≤ Bias79.error N (modulus A.B) A.Y :=
    sum_le_sum_of_subset_of_nonneg hsl fun _ _ _ ↦ abs_nonneg _
  change (∑ d ∈ s.image modulus, x d) ≤ _ at hx
  rw [sum_image hi] at hx hy
  have scale : 29/10^15 * (T09.X N * Q11.density (small N c)) ≤ 3.306e-12 * H N := by
    have hv : 1.12292015 / c ≤ 114 := (div_le_iff₀ ho).mpr (by linarith only [hl])
    linarith only [short_scale hn he hl hc,mul_le_mul_of_nonneg_right hv (P13.hpos (above hn)).le]
  have aux (d : ℕ) (hd : separated N d c) :
      |sample N d c - valuation N d c| ≤ x d + y d + 3.306e-12 * H N * (1/d.totient) := by
    have h := Article169.A90N02.estimate43 A sub hn he ho hd true (BL18.radius N d)
    have hz : rest N (modulus A.B) A.Y d = Ux17.E N d := by
      rcases A.spec with h|⟨h,_⟩
      · simp [rest,Bias79.bias,h]
      exact Article169.A90N02.base43 h sub hd
    unfold sample valuation
    refine (abs_sub_le _ (Ux17.center true N d c (BL18.radius N d)) _).trans ?_
    rw [add_right_comm (x d)]
    refine add_le_add (h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right scale (by positivity)))) ?_
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    unfold y
    rw [hz]
    exact mul_le_of_le_one_left (abs_nonneg _) (short_beta hn he hl hc true _)
  have pt (t : Finset ℕ) (ht : t ∈ s) :
      rate N t * |sample N (modulus t) c - valuation N (modulus t) c| ≤
        x (modulus t) + y (modulus t) + 3.306e-12 * H N * (rate N t / (modulus t).totient) := by
    obtain ⟨_,_,hr,hu⟩ := fringe_bounds (hs ht)
    refine (mul_le_mul_of_nonneg_left (aux _ (fringe_facts (hs ht) hc).2.2) hr).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith only [hu])) (le_of_eq (by ring))
  have h := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  refine h.trans (add_le_add ?_ le_rfl)
  linarith only [hx,hy,hA]

#print axioms short_account
#print axioms short_scale
#print axioms shared

def shortMain (N : ℕ) :=
  ∑ t ∈ fringe N, rate N t * valuation N (modulus t) 0.009899

theorem tests_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ fringe N, rate N t * |B90N02.shortTest N (modulus t) -
      valuation N (modulus t) 0.009899|) ≤ 2.328e-12 * H N := by
  have h := shared hn he (c:=0.009899) le_rfl (by norm_num) (fringe N) (Subset.refl _)
    (fun _ ht ↦ B90N02.reduced_fits hn ht)
  refine h.trans ?_
  unfold harmonic
  linarith only [mul_le_mul_of_nonneg_left (B90N02.outer_mass hn) (P13.hpos (above hn)).le,
    P13.hpos (above hn)]

theorem outer_paid (hn : threshold ≤ N) (he : Even N) :
    B90N02.outerCost N ≤ shortMain N + 2.329e-12 * H N := by
  have h : (∑ t ∈ fringe N, rate N t * B90N02.shortTest N (modulus t)) -
      shortMain N ≤ 2.328e-12 * H N := by
    rw [shortMain,← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) (tests_paid hn he)
    intro t ht
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (fringe_bounds ht).2.2.1
  linarith only [B90N02.outer_sieve hn he,h,P13.hpos (above hn)]

open A90N09.Coupled (pairWave)
def core (N : ℕ) := pairWave N 4 / 8 +
    (C89N08.mainRate * H N - A90N02.exactPrice false N 1 + A90N02.firstMain N -
      B90N02.higherMain N) - A90N07.credit N

/-- All AP errors from ranks two to five are paid here. -/
theorem ledger (hn : threshold ≤ N) (he : Even N) :
    Ledger90.cost N ≤ core N + shortMain N + 8.64e-12 * H N := by
  have hx := B90N02.floor_bound hn he
  unfold B90N02.floor at hx
  unfold Ledger90.cost core
  linarith only [hx,outer_paid hn he]

#print axioms tests_paid
#print axioms outer_paid
#print axioms ledger


open GoldbachBelowTwo.Sieve
def room (N d : ℕ) := 0.499899 - size N d

theorem log_ratio (hn : threshold ≤ N) (hd : 0 < d) (hc : 0 < c)
    (h : c ≤ room N d) :
    log (level N c (BL18.radius N d)) / log (Core53.z N c) = room N d / c := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hm : Core53.z N c ≤ BL18.radius N d := by
    rw [Core53.z,BL18.radius,← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) hD.ne',log_rpow hN,log_rpow hN]
    have hs : size N d ≤ 0.499899 - c := by unfold room at h; linarith only [h]
    linarith only [(div_le_iff₀ hL).mp hs]
  rw [level,max_eq_right hm,BL18.radius,Core53.z,log_div (by positivity) hD.ne',
    log_rpow hN,log_rpow hN,room,size]
  field_simp

theorem small_eps : 25000 * Mertens52.eps ≤ 1/10^20 := by
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 20 ≤ 9995))

/-- Two fixed sieving limits suffice to stay on the first Buchstab branch.
The reciprocal kernel uses the actual logarithmic position of each product. -/
theorem rational_price (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (hl : 0.009899 ≤ c) (hc : c ≤ 0.043)
    (h1 : c ≤ room N d) (h3 : room N d ≤ 3*c) :
    valuation N d c ≤ (4.000005 / room N d * H N) / d.totient := by
  have hp : 0 < c := by linarith only [hl]
  have hr := hp.trans_le h1
  have hs := div_pos hr hp
  have hu := (div_le_iff₀ hp).mpr h3
  have hf : Kernel53.factor true N c (BL18.radius N d) ≤ 3.56214521 / (room N d / c) := by
    simp only [Kernel53.factor,ite_true,log_ratio hn hd hp h1]
    rw [buchstabF_on_zero_three _ hs hu,le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    linarith only [BP15.constant_upper,mul_le_mul small_eps hu hs.le (by positivity)]
  have hm := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he c).le)).trans
      (mul_le_mul_of_nonneg_right (short_scale hn he hl hc) (by positivity))
  rw [valuation,price,div_mul_eq_mul_div,← mul_assoc]
  refine div_le_div_of_nonneg_right (hm.trans ?_) (Nat.cast_nonneg _)
  rw [show 1.12292015 / c * H N * (3.56214521 / (room N d / c)) =
    (1.12292015 * 3.56214521) / room N d * H N by field_simp]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hr.le)
    (P13.hpos (above hn)).le

open A90N02 (siftAP rows row_info in_pool sift_sum factor_card tiny_log small_log)

/- Use the same small-window argument as B90N02.outer_point for the
second, larger cutoff as well. -/

theorem reduced_ap (hn : threshold ≤ N) (he : Even N) (ht : t ∈ fringe N) (hpos : 0 < c) (hcut : c ≤ 0.043) :
    siftAP N (modulus t) ≤ sample N (modulus t) c +
      H N / 10^150 / (modulus t).totient := by
  let d := modulus t
  let S := (pool N).filter fun p ↦ Sift.cut c N (N-p)
  have heq : V04.restricted N c (fun _ ↦ 1) d =
      (((S.filter fun p ↦ d ∣ N-p).card):ℝ) := by
    unfold S
    rw [V04.restricted,ap,← sum_boole,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    simp only [indicator,Nat.modEq_iff_dvd' h.le,← root_iff hp]
    split_ifs <;> norm_num
  have hu := (Test53.tests hn he hpos d (BL18.radius N d)).2
  rw [heq] at hu
  have hsub : ((rows N).filter fun p ↦ d ∣ N-p) ⊆
      (S.filter fun p ↦ d ∣ N-p) ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    by_cases hx : p ∣ N
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨(row_info hr).2.1,hx,(show N ≠ 0 by have := above hn; omega)⟩)
    obtain ⟨hpool,hm,hc⟩ := mem_filter.mp (in_pool hr hx)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpool,hm,
      fun q hq ↦ le_trans hcut (hc q hq)⟩,hd⟩)
  rw [sift_sum,sum_boole]
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine add_le_add hu ?_
  have hd : 0 < d := prod_pos fun _ hq ↦
    (prime_live ((data_mem (mem_filter.mp ht).1).1 hq)).pos
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : 2 * log N * d ≤ Sector.tiny N := by
    have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
    rw [← log_le_log_iff (by positivity) (tiny_log hn).1,
      log_mul (by positivity) hp.ne',log_mul (by norm_num) hl.ne']
    have h1 := log_le_log hl (show log N ≤ 1 + log N by linarith)
    have h2 : size N d < 0.490 := (fringe_bounds ht).2.1
    linarith only [h1,(div_lt_iff₀ hl).mp h2,Real.log_two_lt_d9,K15.huge hn,
      (tiny_log hn).2,small_log hn]
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have h := (factor_card hn hN le_rfl).trans ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
    (hs.trans (Sector.tiny_bound hn)))
  exact h.trans (div_le_div_of_nonneg_left (div_nonneg (P13.hpos (above hn)).le (by positivity))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)) (Nat.cast_le.mpr (Nat.totient_le d)))

def kernel (N : ℕ) (t : Finset ℕ) :=
  rate N t / (modulus t).totient * (4.000005 / room N (modulus t))

theorem section_price (hn : threshold ≤ N) (he : Even N)
    (hl : 0.009899 ≤ c) (hc : c ≤ 0.043) (s : Finset (Finset ℕ)) (hs : s ⊆ fringe N)
    (h : ∀ t ∈ s, c ≤ room N (modulus t) ∧ room N (modulus t) ≤ 3*c) :
    (∑ t ∈ s, rate N t * siftAP N (modulus t)) ≤ (∑ t ∈ s, kernel N t) * H N +
      (2.022e-61 * H N + 3.307e-12 * H N * harmonic s N) := by
  have fit (t : Finset ℕ) (ht : t ∈ s) :
      BL18.Fits N (modulus t) c (BL18.radius N (modulus t)) := by
    apply BL18.fits_radius hn (fringe_facts (hs ht) hc).1
    have ha := (h t ht).1
    unfold room at ha
    linarith only [ha]
  have hx := shared hn he hl hc s hs fit
  have pt (t : Finset ℕ) (ht : t ∈ s) :
      rate N t * siftAP N (modulus t) ≤ kernel N t * H N +
        rate N t * |sample N (modulus t) c - valuation N (modulus t) c| +
        H N / 10^150 * (rate N t / (modulus t).totient) := by
    have hr := (fringe_bounds (hs ht)).2.2.1
    have hp := rational_price hn he (fringe_facts (hs ht) hc).1 hl hc (h t ht).1 (h t ht).2
    have ha := reduced_ap hn he (hs ht) (show 0 < c by linarith only [hl]) hc
    have hd := le_abs_self (sample N (modulus t) c - valuation N (modulus t) c)
    have hmul := mul_le_mul_of_nonneg_left
      (show siftAP N (modulus t) ≤ (4.000005 / room N (modulus t) * H N) /
          (modulus t).totient + |sample N (modulus t) c - valuation N (modulus t) c| +
          H N / 10^150 / (modulus t).totient by linarith only [hp,ha,hd]) hr
    exact hmul.trans_eq (by unfold kernel; ring)
  have hu := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum] at hu
  have hh : 0 ≤ H N * harmonic s N := mul_nonneg (P13.hpos (above hn)).le
    (sum_nonneg fun t ht ↦ div_nonneg (fringe_bounds (hs ht)).2.2.1 (Nat.cast_nonneg _))
  unfold harmonic at *
  linarith only [hx,hu,hh]

def geometry (N : ℕ) := ∑ t ∈ fringe N, kernel N t

theorem two_cutoffs (hn : threshold ≤ N) (he : Even N) :
    B90N02.outerCost N ≤ geometry N * H N + 2.329e-12 * H N := by
  let P (t : Finset ℕ) := 0.020 ≤ room N (modulus t)
  have h1 := section_price hn he (c:=0.020) (by norm_num) (by norm_num)
    ((fringe N).filter P) (filter_subset _ _) (by
      intro t ht
      obtain ⟨hf,hp⟩ := mem_filter.mp ht
      refine ⟨hp,?_⟩
      unfold room
      linarith only [(fringe_bounds hf).1])
  have h2 := section_price hn he (c:=0.009899) le_rfl (by norm_num)
    ((fringe N).filter fun t ↦ ¬ P t) (filter_subset _ _) (by
      intro t ht
      obtain ⟨hf,hp⟩ := mem_filter.mp ht
      unfold P room at hp
      unfold room
      constructor <;> linarith only [hp,(fringe_bounds hf).2.1])
  have hu := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not] at hu
  rw [B90N02.outerCost,geometry,← sum_filter_add_sum_filter_not (fringe N) P (kernel N)]
  have hm := B90N02.outer_mass hn
  rw [← sum_filter_add_sum_filter_not (fringe N) P] at hm
  unfold harmonic at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hm (P13.hpos (above hn)).le,P13.hpos (above hn)]

theorem ledger_rational (hn : threshold ≤ N) (he : Even N) :
    Ledger90.cost N ≤ core N + (geometry N + 8.64e-12) * H N := by
  have hx := B90N02.floor_bound hn he
  unfold B90N02.floor at hx
  unfold Ledger90.cost core
  linarith only [hx,two_cutoffs hn he]

#print axioms rational_price
#print axioms two_cutoffs
#print axioms ledger_rational


open private Article169.BD10.cutoff from Route55.D10

/-- Recover the leading scale for the positive and negative terms together. -/
def scale (N : ℕ) := T09.X N * Q11.density (small N 0.043)

theorem scale_bounds (hn : threshold ≤ N) (he : Even N) :
    26.1143943 * H N ≤ scale N ∧ scale N ≤ 26.1144221 * H N := by
  have hH := P13.hpos (above hn)
  have h0 : (0.043:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h1 : ordinary ≤ 1 := by norm_num [ordinary]
  let s := small N ordinary \ small N 0.043
  have hs : s = (primes (Cut.z N ordinary) \ primes (Cut.z N 0.043)).filter
      (fun p ↦ ¬ p ∣ N) := by
    unfold s
    rw [Article169.BD10.cutoff hn h1,Article169.BD10.cutoff hn (by norm_num)]
    ext p
    simp only [mem_sdiff,mem_filter]
    tauto
  have hx : log (ordinary/0.043) - 2/10^12 ≤ ∑ p ∈ s, 1/((p:ℝ)-1) := by
    rw [hs]
    exact BD11.interval_lower hn (by norm_num) h0 h1
  have hp : Q11.density s ≤ exp (-(∑ p ∈ s, 1/((p:ℝ)-1))) := by
    rw [Q11.density,← sum_neg_distrib,exp_sum]
    refine prod_le_prod₀ ?_ ?_
    · intro p hh
      have h : (2:ℝ) ≤ p := by exact_mod_cast (is_prime N ordinary p (mem_sdiff.mp hh).1).two_le
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
    intro p _
    simpa only [sub_eq_add_neg,add_comm] using add_one_le_exp (-(1 / ((p:ℝ)-1)))
  have hk : Q11.density s ≤ 0.494070000002 := by
    refine hp.trans ((exp_le_exp.mpr (neg_le_neg hx)).trans ?_)
    rw [neg_sub,sub_eq_add_neg,exp_add,exp_neg,exp_log (by norm_num [ordinary])]
    have hb := add_one_le_exp (-(2/10^12:ℝ))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hb
    unfold ordinary
    norm_num
    linarith only [hb]
  have prod : Q11.density s * Q11.density (small N 0.043) = Q11.density (small N ordinary) :=
    prod_sdiff (U09.small_mono N h0)
  have hh : 12.9023388 * H N ≤ 0.494070000002 * scale N := by
    refine (BG08.base_lower hn he).trans ?_
    rw [← prod,scale,mul_left_comm]
    exact mul_le_mul_of_nonneg_right hk (mul_nonneg (BL01.mass_nonneg N)
      (positive_density he _).le)
  constructor
  · linarith only [hh,hH]
  unfold scale
  linarith only [short_scale hn he (c:=0.043) (by norm_num) le_rfl,hH]

#print axioms scale_bounds


open A90N02 (exactPrice oriented portion)
open B90N02 (regular weight)

def profile (up : Bool) (N d : ℕ) :=
  (if up then buchstabF cBuchstab (room N d / 0.043) + 25000*Mertens52.eps
   else buchstabf cBuchstab (room N d / 0.043) - 25000*Mertens52.eps) / (d.totient:ℝ)

theorem price_identity (hn : threshold ≤ N) (hd : 0 < d) (hu : 0.043 ≤ room N d)
    (up : Bool) : exactPrice up N d = scale N * profile up N d := by
  unfold exactPrice price Kernel53.factor scale profile
  simp only [log_ratio hn hd (by norm_num : (0:ℝ) < 0.043) hu]
  cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

def principal (N : ℕ) :=
  profile false N 1 - (∑ q ∈ live N, portion N q * profile true N q) +
    ∑ t ∈ regular N, weight N t * (if 0 ≤ weight N t then profile false N (modulus t)
                                  else profile true N (modulus t))

theorem common_scale (hn : threshold ≤ N) :
    exactPrice false N 1 - A90N02.firstMain N + B90N02.higherMain N =
      scale N * principal N := by
  unfold principal A90N02.firstMain B90N02.higherMain
  rw [mul_add,mul_sub,mul_sum,mul_sum,price_identity hn (d:=1) (by decide)
    (by norm_num [room,size]) false]
  refine congrArg₂ (· + ·) (congrArg (scale N * profile false N 1 - ·) ?_) ?_
  · refine sum_congr rfl fun q hq ↦ ?_
    have h := live_usable hq
    have hu : 0.043 ≤ room N q := by unfold room; linarith only [h.2.2.2]
    rw [price_identity hn h.1 hu,mul_left_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  have h := B90N02.available (data_mem (mem_filter.mp ht).1).1 (mem_filter.mp ht).2
  have hu : 0.043 ≤ room N (modulus t) := by unfold room; linarith only [h.2.2.2]
  rw [oriented,price_identity hn h.1 hu,price_identity hn h.1 hu,← mul_ite,mul_left_comm]

def net (N : ℕ) :=
  min (26.1143943 * principal N) (26.1144221 * principal N) - geometry N


open B90N02 (support inside packet higherMain outerCost)
def mass (s : Finset (Finset ℕ)) := ∑ t ∈ s, (1:ℝ)/(modulus t).totient

theorem separate (N : ℕ) :
    mass (regular N) + mass (fringe N) ≤ mass (support N) := by
  have hd : Disjoint (regular N) (fringe N) := disjoint_left.mpr fun t ht hu ↦
    (mem_filter.mp hu).2.1 (mem_filter.mp ht).2
  unfold mass
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ _ _ ↦ by positivity)


/-- Remove both the empty set and all singleton terms before charging the common error. -/
theorem mass_trimmed (hn : threshold ≤ N) : mass (support N) ≤ 4.719 := by
  let s := (live N).image (fun q ↦ ({q} : Finset ℕ))
  let x := ∑ q ∈ live N, Z13.a q
  let u := log (0.334/0.043) + 1/10^12
  have hsub : insert (∅ : Finset ℕ) (s ∪ support N) ⊆ (live N).powerset := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · simp
    rcases mem_union.mp h with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr (singleton_subset_iff.mpr hq)
    exact (mem_filter.mp h).1
  have hdis : Disjoint s (support N) := by
    refine disjoint_left.mpr fun t ht hh ↦ ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have hbad := (data_mem hh).2.1
    simp at hbad
  have h0 : (∅ : Finset ℕ) ∉ s ∪ support N := by simp [s,support]
  have hs : mass s = x := by
    unfold mass s x
    rw [sum_image (by intro q _ r _ h; simpa using h)]
    refine sum_congr rfl fun q hq ↦ ?_
    have pr := prime_live hq
    rw [show modulus ({q} : Finset ℕ) = q by simp [modulus],
        Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    rfl
  have hsum : 1 + (x + mass (support N)) ≤ mass (live N).powerset := by
    have hh := sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun t ↦ (1:ℝ)/(modulus t).totient) (fun _ _ _ ↦ by positivity)
    rw [sum_insert h0,show modulus (∅ : Finset ℕ) = 1 by simp [modulus],
      Nat.totient_one,Nat.cast_one,div_one,sum_union hdis] at hh
    rw [← hs]
    exact hh
  have hx : mass (live N).powerset ≤ exp x := by
    unfold x mass
    rw [exp_sum]
    refine le_trans (b:=∏ q ∈ live N, (1 + Z13.a q)) (le_of_eq ?_)
      (prod_le_prod₀ (fun _ hq ↦ add_nonneg zero_le_one (B90N02.eta_nn hq))
        (fun q _ ↦ by rw [add_comm]; exact add_one_le_exp _))
    rw [prod_one_add]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← Z13.rho_eq (fun q hq ↦ prime_live (mem_powerset.mp ht hq)),Y05.rho]
  have hu : 2.049 ≤ u := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2^3/(0.334/0.043))
    rw [log_div (by norm_num) (by norm_num),log_pow] at h
    push_cast at h
    unfold u
    linarith only [h,Real.log_two_gt_d9]
  have he : exp u ≤ 7.768 := by
    unfold u
    rw [exp_add,exp_log (by norm_num)]
    have h := Real.add_one_le_exp (-((1:ℝ)/10^12))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
    linarith only [h]
  have h1 : 1 ≤ exp x := Real.one_le_exp_iff.mpr (sum_nonneg fun q hq ↦ B90N02.eta_nn hq)
  have ht : 0 ≤ u - x := sub_nonneg.mpr (B90N02.eta hn)
  have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (u-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at hm
  linarith only [hm,hsum,hx,hu,he,mul_le_mul_of_nonneg_left h1 ht]

#print axioms mass_trimmed
theorem fringe_fee (hn : threshold ≤ N) (he : Even N) :
    B90N02.outerCost N ≤ geometry N * H N + (4.044e-61 * H N + 3.307e-12 * H N * harmonic (fringe N) N) := by
  let P (t : Finset ℕ) := 0.020 ≤ room N (modulus t)
  have h1 := section_price hn he (c:=0.020) (by norm_num) (by norm_num)
    ((fringe N).filter P) (filter_subset _ _) (by
      intro t ht
      obtain ⟨hf,hp⟩ := mem_filter.mp ht
      refine ⟨hp,?_⟩
      unfold room
      linarith only [(fringe_bounds hf).1])
  have h2 := section_price hn he (c:=0.009899) le_rfl (by norm_num)
    ((fringe N).filter fun t ↦ ¬ P t) (filter_subset _ _) (by
      intro t ht
      obtain ⟨hf,hp⟩ := mem_filter.mp ht
      unfold P room at hp
      unfold room
      constructor <;> linarith only [hp,(fringe_bounds hf).2.1])
  have hu := add_le_add h1 h2
  rw [sum_filter_add_sum_filter_not] at hu
  rw [B90N02.outerCost,geometry,← sum_filter_add_sum_filter_not (fringe N) P (kernel N)]
  rw [harmonic,← sum_filter_add_sum_filter_not (fringe N) P (fun t ↦ rate N t / (modulus t).totient)]
  unfold harmonic at hu
  linarith only [hu]

theorem regular_fee (hn : threshold ≤ N) (he : Even N) :
    higherMain N - outerCost N - (2.024e-61 * H N + 8.121e-13 * H N * mass (regular N)) ≤
      packet N := by
  let W (d : ℕ) := weight N d.primeFactors
  have hs (t : Finset ℕ) (ht : t ∈ regular N) := (data_mem (mem_filter.mp ht).1).1
  have eq (t : Finset ℕ) (ht : t ∈ regular N) : W (modulus t) = weight N t := by
    unfold W
    rw [show (modulus t).primeFactors = t from Nat.primeFactors_prod
      (fun q hq ↦ prime_live (hs t ht hq))]
  have ha := A90N02.signed_family hn he ((regular N).image modulus) W (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact B90N02.available (hs t ht) (mem_filter.mp ht).2) (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    rw [eq t ht]
    exact B90N02.bounded (mem_filter.mp ht).1)
  rw [sum_image (B90N02.inject hs),sum_image (B90N02.inject hs),sum_image (B90N02.inject hs)] at ha
  have hr : higherMain N - (∑ t ∈ regular N, weight N t * siftAP N (modulus t)) ≤
      2.024e-61 * H N + 8.121e-13 * H N * mass (regular N) := by
    refine le_trans (le_of_eq ?_) ha
    congr 1
    · exact sum_congr rfl fun t ht ↦ by rw [eq t ht]
    exact sum_congr rfl fun t ht ↦ by rw [eq t ht]
  let f := fun t ↦ B90N02.weight N t * siftAP N (modulus t)
  have heq : packet N = (∑ t ∈ regular N, f t) +
      ∑ t ∈ support N with ¬inside N t, f t :=
    (sum_filter_add_sum_filter_not (support N) (inside N) f).symm
  have hout : -outerCost N ≤ ∑ t ∈ support N with ¬inside N t, f t := by
    rw [outerCost,fringe,← filter_filter,← sum_neg_distrib,sum_filter]
    refine sum_le_sum fun t _ ↦ ?_
    dsimp only [f,B90N02.weight]
    split
    · rw [neg_mul]
    unfold rate siftAP
    positivity
  change higherMain N - (∑ t ∈ regular N, f t) ≤ _ at hr
  linarith only [heq,hout,hr]

theorem joint_fee (hn : threshold ≤ N) (he : Even N) :
    higherMain N - geometry N * H N - 3.833e-12 * H N ≤ A90N02.high N / 1000000000 := by
  have hr := regular_fee hn he
  have hf := fringe_fee hn he
  have hm : harmonic (fringe N) N ≤ 0.090543849 * mass (fringe N) := by
    rw [harmonic,mass,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (fringe_bounds ht).2.2.2 (by positivity)
  have hp := (P13.hpos (above hn)).le
  have hz : 0 ≤ H N * mass (fringe N) := mul_nonneg hp
    (sum_nonneg fun t _ ↦ by positivity)
  linarith only [hr,hf,hz,hp,mul_le_mul_of_nonneg_left hm hp,
    mul_le_mul_of_nonneg_left ((separate N).trans (mass_trimmed hn)) hp,B90N02.high_bound hn]

theorem ledger_joint (hn : threshold ≤ N) (he : Even N) :
    Ledger90.cost N ≤ core N + (geometry N + 3.833e-12) * H N := by
  unfold Ledger90.cost core A90N02.linearFloor
  linarith only [joint_fee hn he]

#print axioms joint_fee
#print axioms ledger_joint

theorem normalized (hn : threshold ≤ N) (he : Even N) :
    Ledger90.cost N ≤ pairWave N 4 / 8 - A90N07.credit N +
      (4.305426596057833 - net N) * H N := by
  have hm : (net N + geometry N) * H N ≤ scale N * principal N := by
    rw [net,sub_add_cancel]
    rcases le_total 0 (principal N) with h|h
    · rw [min_eq_left (mul_le_mul_of_nonneg_right (by norm_num) h),mul_right_comm]
      exact mul_le_mul_of_nonneg_right (scale_bounds hn he).1 h
    rw [min_eq_right (mul_le_mul_of_nonpos_right (by norm_num) h),mul_right_comm]
    exact mul_le_mul_of_nonpos_right (scale_bounds hn he).2 h
  have h := ledger_joint hn he
  unfold core at h
  rw [C89N08.model_arithmetic.1] at h
  linarith only [h,hm,common_scale hn]

theorem count_bound (hn : threshold ≤ N) (he : Even N) :
    (net N - 4.004640605624445326) * H N + A90N07.credit N - pairWave N 4 / 8 ≤
      (D b170 N : ℝ) := by
  linarith only [B90N15.signed hn he,normalized hn he]

#print axioms common_scale
#print axioms normalized
#print axioms count_bound


open B90N02 (cap word charge outerBook)
theorem cap_check : ∀ z ∈ outerBook,
    z.2 * 4000005 + 12621355000 * (1000 * (z.1.map cap).sum) ≤ 12621355000 * 499899 ∧
    (z.1.length = 3 →
    z.2 * 4000005 + 8398759000 * (1000 * (z.1.map cap).sum) ≤ 8398759000 * 499899) := by
  decide +kernel

theorem cap_kernel (ht : t ∈ fringe N) :
    kernel N t ≤ (if t.card = 3 then (8.398759 : ℝ) else 12.621355) / (modulus t).totient := by
  have h := cap_check _ (B90N02.outer_entry ht)
  have hu := B90N02.upper_word (mem_filter.mp ht).1
  have hp : 0 < room N (modulus t) := by unfold room; linarith only [(fringe_bounds ht).2.1]
  rw [kernel,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ hp,room,rate]
  split
  next h3 =>
      have hh := h.2 (by rw [B90N02.word_len]; exact h3)
      have hr := (Nat.cast_le (α:=ℝ)).mpr hh
      push_cast at hr hu
      linarith only [hr,hu]
  · have hr := (Nat.cast_le (α:=ℝ)).mpr h.1
    push_cast at hr hu
    linarith only [hr,hu]

theorem geometry_cap (N : ℕ) :
    geometry N ≤ ∑ t ∈ fringe N,
      (if t.card = 3 then (8.398759 : ℝ) else 12.621355) / (modulus t).totient :=
  sum_le_sum fun _ ht ↦ cap_kernel ht

#print axioms geometry_cap

end Article169.A92N02
