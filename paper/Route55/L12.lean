import Route54.T12
import Route54.U17
import Route54.U06

/-! Upper linear sieves for the shared high sector and the first moment of late marks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.BL12
open Finset Real Filter Sift Thin Kernel53 GoldbachBelowTwo.Sieve
variable {N q i : ℕ} {c s F : ℝ}
attribute [local irreducible] Mertens52.eps

private theorem large (hn : threshold ≤ N) : 1 < (N:ℝ) := by
  exact_mod_cast (show 1 < N from above hn)

private theorem cut_iff (hn : threshold ≤ N) (hp : q.Prime) :
    q < Cut.z N c ↔ log q / log N < c := by
  have h := large hn
  rw [Cut.z,Nat.lt_ceil,div_lt_iff₀ (log_pos h),← log_rpow (zero_lt_one.trans h),
    log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans h) _)]

/-- The odd-prime correction is bounded by the corresponding product in CN. -/
theorem density_upper (hn : threshold ≤ N) (he : Even N)
    (hc : 0.01 ≤ c) (hc' : c ≤ 1) :
    Q11.density (small N c) * log N ≤ 1.173 / c * CN N := by
  let z := Cut.z N c
  have hN := large hn
  have h0 : 0 < c := by linarith
  have hz : 3 ≤ z := R51.three_le_z hn hc
  have hle : z ≤ N := Nat.ceil_le.mpr ((rpow_le_rpow_of_exponent_le hN.le hc').trans_eq
    (rpow_one _))
  have ho : U01.oddSieve N c = (primes z).erase 2 := by
    ext p
    simp only [U01.oddSieve,mem_filter,primes,mem_range,mem_erase]
    by_cases hp : p.Prime
    · have h := cut_iff (c:=c) hn hp
      change p < z ↔ _ at h
      have := hp.two_le
      simp only [hp,and_true,← h]
      omega
    · simp [hp]
  let f := fun p : ℕ => ((p:ℝ)-1)/(p-2)
  let S := (primes z).erase 2
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p := by
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h,lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  have sub : S.filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p hp).1,hd,
      (zero_lt_one.trans (show 1 < N from above hn)).ne'⟩,(hs p hp).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hprod := prod_le_prod_of_subset_of_one_le₀ sub
    (fun p hp => zero_le_one.trans (hf p (sub hp))) (fun p hp _ => hf p hp)
  have heq : (∏ p ∈ S, ((p:ℝ)-2)/(p-1)) = Q11.density S := by
    refine prod_congr rfl fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
    rw [div_eq_iff (by linarith : (p:ℝ)-1 ≠ 0), sub_mul,div_mul_cancel₀ _ (by linarith)]
    ring
  rw [U01.density_small he,ho,heq,mul_right_comm]
  have hpos : 0 ≤ ∏ p ∈ S with p ∣ N, f p :=
    prod_nonneg fun p hp => zero_le_one.trans (hf p (sub hp))
  refine (mul_le_mul (F16.density_bound_div hn hz hc (R51.log_z hn hc).1) hprod
    hpos (by positivity)).trans ?_
  change 0.774 / c * (∏ p ∈ X02.divisors N, f p) ≤
    1.173 / c * (C2 * ∏ p ∈ X02.divisors N, f p)
  rw [← mul_assoc,div_mul_eq_mul_div (1.173:ℝ) c C2]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [G13.c2_lower]) h0.le) (hpos.trans hprod)

private theorem mass_nonneg (N : ℕ) : 0 ≤ T09.X N :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (log_natCast_nonneg _)

/-- Discard at most N / log² N initial summands before bounding the kernel. -/
theorem mass_upper (hn : threshold ≤ N) : T09.X N ≤ 1.00001 * N / log N := by
  have hN := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hb := Sector.at_tower hn
  let k := ⌊(N:ℝ) / (log N)^2⌋₊
  have h (i : ℕ) : T09.kernel i ≤
      1.000009 / log N + (if i < k then (2:ℝ) else 0) := by
    let t := max 2 (i+1)
    have ht : (2:ℝ) ≤ t := by exact_mod_cast (le_max_left 2 (i+1))
    have hp : 0 < log t := log_pos (by linarith)
    change (log t)⁻¹ ≤ _
    rw [← one_div]
    split
    · have ht' := log_le_log (by norm_num : (0:ℝ)<2) ht
      exact le_add_of_nonneg_of_le (by positivity)
        ((div_le_iff₀ hp).mpr (by linarith only [ht',log_two_gt_d9]))
    · rename_i hi
      have ht' : (N:ℝ) / (log N)^2 < t :=
        (Nat.lt_floor_add_one _).trans_le (by
          rw [← Nat.cast_add_one]
          exact_mod_cast (show k+1 ≤ t from (Nat.succ_le_succ (not_lt.mp hi)).trans (le_max_right _ _)))
      have hx := log_lt_log (by positivity) ht'
      rw [log_div hN.ne' (by positivity),log_pow,Nat.cast_ofNat] at hx
      rw [add_zero,div_le_div_iff₀ hp hl]
      linarith only [hx,Sector.log_cut hb,log_le_log hl (show log N ≤ 1 + log N by linarith),hb]
  have hs := sum_le_sum (s:=range (N-2)) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter,
    sum_const,nsmul_eq_mul] at hs
  have hk : (((range (N-2)).filter fun i => i < k).card:ℝ) ≤ (N:ℝ)/(log N)^2 := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show ((range (N-2)).filter fun i => i < k).card ≤ k from
      (card_le_card fun _ h => mem_range.mpr (mem_filter.mp h).2).trans_eq (card_range k))
  refine hs.trans ?_
  have hcast : ((N-2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
  refine (add_le_add (mul_le_mul_of_nonneg_right hcast (by positivity))
    (mul_le_mul_of_nonneg_right hk (by norm_num))).trans ?_
  field_simp
  nlinarith only [hb,mul_le_mul_of_nonneg_left hb hN.le,hN]

private theorem buchstab_constant : cBuchstab ≤ 3.564 := by
  have h : harmonic 2048 ≤ (820209/100000:ℚ) := by decide +kernel
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at hh
  have hg := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  rw [eulerMascheroniSeq',ite_eq_right (by decide : (2048:ℕ) ≠ 0),
    show ((2048:ℕ):ℝ) = 2^11 by norm_num, log_pow, Nat.cast_ofNat] at hg
  have he : eulerMascheroniConstant ≤ 0.5775 := by linarith only [hh,hg,log_two_gt_d9]
  have hu := (exp_le_exp.mpr he).trans (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 9))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

private theorem sieve_factor (hn : threshold ≤ N) (hc : 0 < c)
    (hs : 1 ≤ s) (hs' : s ≤ 3) (hf : 3.564/s + 1/10^6 ≤ F) :
    Kernel53.factor true N c (Core53.z N (s*c)) ≤ F := by
  have hp := zero_lt_one.trans (large hn)
  have hlog := log_pos ((S10.z_gt_one_iff hn).mpr hc)
  have hu : s ≤ log (Kernel53.level N c (Core53.z N (s*c))) / log (Core53.z N c) := by
    rw [le_div_iff₀ hlog]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (s*c)) (le_max_right _ _))
    simp only [Core53.z,log_rpow hp,mul_assoc,le_refl]
  have h := buchstabF_antitoneOn_one cBuchstab_pos (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (hs.trans hu)) hu
  rw [buchstabF_on_zero_three _ (by linarith) hs'] at h
  have he : 25000 * Mertens52.eps ≤ 1 / 10^6 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  simp only [Kernel53.factor,ite_true]
  exact (add_le_add (h.trans (div_le_div_of_nonneg_right buchstab_constant (by linarith))) he).trans hf

private theorem upper_price (hn : threshold ≤ N) (he : Even N)
    (hc : 0.01 ≤ c) (hc' : c ≤ 1) (hs : 1 ≤ s) (hs' : s ≤ 3) (hF : 0 ≤ F)
    (hf : 3.564/s + 1/10^6 ≤ F) (d : ℕ) :
    Ideal53.price true N d c (Core53.z N (s*c)) (T09.X N) ≤
      (1.00001 * (1.173/c) * F) * H N / d.totient := by
  have hl := log_pos (large hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hc0 : 0 < c := by linarith
  have hd := (le_div_iff₀ hl).mpr (density_upper hn he hc hc')
  have hp := mass_nonneg N
  unfold Ideal53.price
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sieve_factor hn hc0 hs hs' hf) (positive_density he c).le) (by positivity)).trans ?_
  refine (mul_le_mul (div_le_div_of_nonneg_right (mass_upper hn) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hd hF) (mul_nonneg (positive_density he c).le hF)
    (by positivity)).trans_eq ?_
  unfold H
  ring

/-- Absolute discrepancy on the actual reduced slice. -/
def error (N : ℕ) := ∑ m ∈ Wider51.slice N, |Ux17.E N m|

private theorem err_nonneg (N : ℕ) : 0 ≤ error N := sum_nonneg fun _ _ => abs_nonneg _

private theorem center_le (hn : threshold ≤ N) (hc : 0 < c) (D : ℝ) (d : ℕ) :
    Ux17.center true N d c D ≤ Ideal53.price true N d c D (T09.X N) + 2.9 * |Ux17.E N d| := by
  unfold Ux17.center T04.center
  exact add_le_add le_rfl ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Ux06.beta_abs hn hc true D) (abs_nonneg _)))

private theorem base_le (hn : threshold ≤ N) :
    ((K05.base N (Cut.high N)).card:ℝ) ≤ V04.restricted N 0.16 (fun _ => 1) 1 := by
  rw [K05.base,← sum_boole,← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [V04.mark, one_dvd, ite_true, mul_one, indicator]
  split
  · rename_i ha
    rw [ite_eq_left]
    intro r hr
    have h := (mem_filter.mp hr).2.1
    exact ha r (mem_filter.mpr ⟨mem_range.mpr ((cut_iff hn (is_prime _ _ _ hr)).mpr h),
      is_prime _ _ _ hr⟩)
  · split <;> norm_num

theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card:ℝ) ≤ 8.71 * H N + 3.9 * error N := by
  let D := Core53.z N (3*0.16)
  have hN := large hn
  have hc : (0:ℝ) < 0.16 := by norm_num
  have hw : (↑(1:ℕ):ℝ) * Kernel53.level N 0.16 D ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hN.le (by norm_num))
      (rpow_le_rpow_of_exponent_le hN.le (by norm_num : (3:ℝ)*0.16 ≤ 0.499899))
  have hs : Ideal53.separated N 1 0.16 := fun _ _ => Nat.coprime_one_left _
  have ht := (abs_le.mp (T04.test_bound hn he hc (by decide : 0 < (1:ℕ))
    (Nat.coprime_one_left _) hs (Ux17.width_le hn hw) true (realAP N) (T09.X N))).2
  have ho : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN.le (by norm_num)
  have hE : |Ux17.E N 1| ≤ error N := single_le_sum (f:=fun m => |Ux17.E N m|) (fun _ _ => abs_nonneg _) ho
  have hm := upper_price hn he (c:=0.16) (s:=3) (F:=1.18801)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  rw [Nat.totient_one,Nat.cast_one,div_one] at hm
  have ht' : test true N 1 0.16 D (realAP N) - Ux17.center true N 1 0.16 D ≤ error N := by
    rw [Ux17.center,T04.center,← sub_sub]
    exact ht
  refine (base_le hn).trans ((Test53.tests hn he hc 1 D).2.trans ?_)
  unfold D at *
  linarith only [ht',hm,center_le hn hc (Core53.z N (3*0.16)) 1,hE,P13.hpos (above hn)]

private def front (N : ℕ) := F11.eligible N (L12.primeBand N 0.2387)
private def param (N q : ℕ) : ℝ := if q ∈ front N then 3 else 2.359
private def radius (N q : ℕ) := Core53.z N (param N q * ordinary)
private def rate (N q : ℕ) : ℝ := if q ∈ front N then 16.02 else 20.38
private def cost (N q : ℕ) := rate N q * (1 / ((q:ℝ)-1))

private theorem front_sub (hn : threshold ≤ N) : front N ⊆ G19.late N := by
  intro p hp
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  obtain ⟨h,hl⟩ := mem_sdiff.mp h
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  have hz : Cut.z N 0.2387 ≤ highStart N :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le (large hn).le (by norm_num : (0.2387:ℝ) ≤ 0.2945))
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hm).trans_le hz),hp⟩,hl⟩,hd⟩

private theorem price_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, cost N q) ≤ 20.4451 := by
  have h₁ : 1.0088 ≤ ∑ q ∈ front N, Z13.a q := by
    refine le_trans ?_ (L12.prefix_lower hn (by norm_num [ordinary] : ordinary ≤ 0.2387) (by norm_num))
    have hx := sum_range_le_log_div (by norm_num [ordinary] : (0:ℝ) ≤ (0.2387-ordinary)/(0.2387+ordinary))
      (by norm_num [ordinary]) 10
    norm_num [ordinary,sum_range_succ] at hx ⊢
    linarith only [hx]
  have h₂ : (∑ q ∈ G19.late N, Z13.a q) ≤ 1.21901 := by
    refine le_trans ?_ (G10.late_mass_lt hn).le
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hp).1.one_le))
  have h₃ : (∑ q ∈ G19.late N, cost N q) =
      20.38 * (∑ q ∈ G19.late N, Z13.a q) - 4.36 * (∑ q ∈ front N, Z13.a q) := by
    have eq : (∑ q ∈ front N, Z13.a q) =
        ∑ q ∈ G19.late N, if q ∈ front N then Z13.a q else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (front_sub hn)]
    rw [eq,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold cost rate Z13.a
    split <;> ring
  linarith only [h₁,h₂,h₃]

private theorem support (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    (q:ℝ) * Kernel53.level N ordinary (radius N q) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN := large hn
  have h0 := zero_lt_one.trans hN
  have hb : log q / log N + param N q * ordinary ≤ 0.499899 := by
    unfold param
    split
    · rename_i h
      have hq' : q < Cut.z N 0.2387 :=
        mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
      have hm := (cut_iff hn (F18.mem_late.mp hq).1).mp hq'
      unfold ordinary
      linarith only [hm]
    · have hu := (I17.late_range hn hq).2
      unfold ordinary
      linarith only [hu]
  have hp : 0 < (q:ℝ) := by exact_mod_cast (F18.mem_late.mp hq).1.pos
  have hle : Core53.z N ordinary ≤ radius N q :=
    rpow_le_rpow_of_exponent_le hN.le (le_mul_of_one_le_left (by norm_num [ordinary])
      (by unfold param; split <;> norm_num))
  rw [Kernel53.level,max_eq_right hle,radius,Core53.z]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (by positivity),log_rpow h0,log_rpow h0]
  linarith only [(div_le_iff₀ (log_pos hN)).mp (le_sub_iff_add_le.mpr hb)]

private theorem late_main (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    Ideal53.price true N q ordinary (radius N q) (T09.X N) ≤ cost N q * H N := by
  have hp := (F18.mem_late.mp hq).1
  have hu (s F r : ℝ) (h : 1 ≤ s) (h' : s ≤ 3) (hf : 0 ≤ F)
      (heq : 3.564/s + 1/10^6 ≤ F) (hr : 1.00001 * (1.173/ordinary) * F ≤ r) :
      Ideal53.price true N q ordinary (Core53.z N (s*ordinary)) (T09.X N) ≤
        r * (1 / ((q:ℝ)-1)) * H N := by
    have ht := upper_price hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary]) h h' hf heq q
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one] at ht
    refine ht.trans ?_
    rw [mul_one_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (P13.hpos (above hn)).le)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  unfold radius param cost rate
  split
  · apply hu _ 1.18801 <;> norm_num [ordinary]
  · apply hu _ 1.512 <;> norm_num [ordinary]

private theorem late_sub (hn : threshold ≤ N) : G19.late N ⊆ Wider51.slice N := by
  intro p hp
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  obtain ⟨hpr,_,hu⟩ := F18.mem_late.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor ((Nat.lt_ceil.mp hu).le.trans
    (rpow_le_rpow_of_exponent_le (large hn).le (by norm_num : (0.2945:ℝ) ≤ 0.4999)))⟩,
    hpr.coprime_iff_not_dvd.mpr hd⟩

private theorem singleton (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    ({q} : Finset ℕ) ∈ Scheme53.eligible N [Tables.level N q] := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hq
  obtain ⟨hp,_,hu⟩ := F18.mem_late.mp ha
  have hl := (F09.level_lt_iff hn).mpr hu
  have hm : highStart N ≤ N := Nat.ceil_le.mpr
    ((rpow_le_rpow_of_exponent_le (large hn).le (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq
      (rpow_one _))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hu.trans_le hm),hp⟩,hl⟩)),?_⟩,?_⟩,?_⟩
  · simp [Core53.labels, Core53.tag, show ¬100 ≤ Tables.level N q by omega]
  · simpa [V04.size] using (I17.late_range hn ha).1
  · simpa [modulus] using (hp.coprime_iff_not_dvd.mpr hd).symm

private def discrepancy (N q : ℕ) :=
  |test true N q ordinary (radius N q) (realAP N) - Ux17.center true N q ordinary (radius N q)|

private theorem band_error (hn : threshold ≤ N) (i : ℕ) :
    (∑ q ∈ G19.late N with Tables.level N q = i, discrepancy N q) ≤ error N := by
  let s := (G19.late N).filter fun q => Tables.level N q = i
  let f := fun q : ℕ => ({q} : Finset ℕ)
  let D := fun t : Finset ℕ => radius N (modulus t)
  have hf : Function.Injective f := fun a b h => by simpa [f] using h
  have hs : s.image f ⊆ Scheme53.eligible N [i] := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hi'⟩ := mem_filter.mp hq
    rw [← hi']
    exact singleton hn hq
  have hu : ∀ t ∈ s.image f, (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    simpa only [f,D,modulus,prod_singleton] using
      support hn (mem_filter.mp (mem_filter.mp hq).1).1
  have h := Ux17.marks_bound hn hs D hu true
  rw [sum_image hf.injOn] at h
  simpa only [error, discrepancy, D, s, f, modulus, prod_singleton] using h

private theorem all_errors (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, discrepancy N q) ≤ 16 * error N := by
  have hm : ∀ q ∈ G19.late N, Tables.level N q ∈ range 16 := fun q hq =>
    mem_range.mpr ((F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2)
  have h := sum_le_sum (s:=range 16) fun i _ => band_error hn i
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [← sum_fiberwise_of_maps_to (g:=Tables.level N) hm]
  exact h

private theorem count_eq (N q : ℕ) :
    S14.count N q = V04.restricted N ordinary (fun _ => 1) q := by
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),S14.count,V20.survivors,← sum_boole,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hr : Tables.rough N (N-p) ↔ ∀ r ∈ small N ordinary, ¬r ∣ N-p := root_iff hp ordinary
  simp only [indicator, V04.mark, ← hr, ite_mul,one_mul,zero_mul]

/-- One error budget per low label and a single correction on the marked moduli. -/
theorem late_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, S14.count N q) ≤ 20.4451 * H N + 18.9 * error N := by
  have eq : (∑ q ∈ latePrimes N, S14.count N q) = ∑ q ∈ G19.late N, S14.count N q := by
    symm
    refine sum_subset (filter_subset _ _) fun q hq hh => ?_
    have ht : ((V20.survivors N).filter fun p => q ∣ N-p) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact hh (mem_filter.mpr ⟨hq,F11.not_dvd_of_hit (mem_filter.mp hp).1
        (F18.mem_late.mp hq).1 hd⟩)
    simp [S14.count,ht]
  rw [eq]
  have he' : (∑ q ∈ G19.late N, |Ux17.E N q|) ≤ error N :=
    sum_le_sum_of_subset_of_nonneg (late_sub hn) fun _ _ _ => abs_nonneg _
  have bound (q : ℕ) (hq : q ∈ G19.late N) :
      S14.count N q ≤ cost N q * H N + 2.9 * |Ux17.E N q| + discrepancy N q := by
    rw [count_eq]
    have ho : 0 < ordinary := by norm_num [ordinary]
    refine (Test53.tests hn he ho q (radius N q)).2.trans ?_
    unfold discrepancy
    linarith only [le_abs_self (test true N q ordinary (radius N q) (realAP N) -
      Ux17.center true N q ordinary (radius N q)),center_le hn ho (radius N q) q,
      late_main hn he (mem_filter.mp hq).1]
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [he',all_errors hn,mul_le_mul_of_nonneg_right (price_mass hn) (P13.hpos (above hn)).le]

open Angle Pricing

/-- The high sector is paid once, including the off-diagonal contribution. -/
theorem aggregate (hn : threshold ≤ N) {c b : ℝ}
    (hc : (∑ q ∈ latePrimes N, S14.count N q) ≤ c * H N)
    (hb : ((K05.base N (Cut.high N)).card:ℝ) ≤ b * H N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      (8.2022*c + 18*b + 18/10^100) * H N := by
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [T12.aggregate hn,hc,hb,ho,R56.highB_le hn]

/-- A finite bound with the distribution error left explicit. -/
theorem active24 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      324.4748 * H N + 225.222 * error N := by
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [T12.aggregate hn,late_upper hn he,high_upper hn he,ho,R56.highB_le hn,
    P13.hpos (above hn),err_nonneg N]

/-- Unconditional bound for all sufficiently large even integers. -/
theorem active24_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 324.475 * H N := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N h hn he
  change error N ≤ H N / 10^149 at h
  linarith only [active24 hn he,h,P13.hpos (above hn)]

/-- The same bound in the original charge coordinates. -/
theorem active24_sum : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      18 * (OffDiagonal.count N : ℝ) ≤ 324.475 * H N := by
  filter_upwards [active24_eventually] with N h he
  rw [V19.payment_eq_three]
  have ht := Five.total_eq N
  unfold Five.total Five.fees at ht
  rw [sub_left_inj] at ht
  rw [ht]
  exact h he

end Article169.BL12
