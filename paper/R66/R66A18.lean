import Bridge65
import Finish64
import Route60.Q14
import Route56.E06

/-! A shared price for the actual live bills and the dead sector.  The nested
cubes use the same reciprocal comparison and separate sets of quadrature nodes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R66A18
open Finset Real Sift Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve Duo55
open private Article169.BP17.F Article169.BP17.c Article169.BP17.axis
  Article169.BP17.major Article169.BP17.size_bounds Article169.BP17.f_nonneg
  Article169.BP17.numericAll Article169.BP17.integrated from Route59.P17
open private Article169.BQ14.other_cover Article169.BQ14.integrated Article169.BQ14.value
  from Route60.Q14
open private Article169.BN17.actual Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BN05.covers from Route58.N05
open private Article169.BP12.sub from Route59.P12
variable {N p q r : ℕ} {S : Finset ℕ}

/-- Rescale the *whole* old positive kernel, allowing for its additive error. -/
private theorem factor (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤
      0.99987571 * Article169.BP17.F (V04.size N p) (V04.size N q) (V04.size N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let d := 0.499899 - (V04.size N p + V04.size N q + V04.size N r)
  obtain ⟨pl,pu⟩ := Article169.BP17.size_bounds hn hp
  obtain ⟨ql,qu⟩ := Article169.BP17.size_bounds hn hq
  obtain ⟨rl,ru⟩ := Article169.BP17.size_bounds hn hr
  have hd : 0 < d := by unfold d; linarith only [pu,qu,ru]
  have hD : d ≤ 3 * ordinary := by
    unfold d
    linarith only [pl,ql,rl,show (0.499899:ℝ) ≤ 6 * ordinary by norm_num [ordinary]]
  have exp_eq (t : ℕ) (ht : t ∈ early N) : (N:ℝ)^V04.size N t = t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (BD05.early_prime N _ ht).pos
    rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log ht']
  have hd' : (N:ℝ)^d ≤ BE07.radius N {p,q,r} := by
    unfold d
    rw [BE07.radius,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,rpow_sub h0,rpow_add h0,rpow_add h0,
      exp_eq p hp,exp_eq q hq,exp_eq r hr,mul_assoc]
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs := div_pos hd ho
  have hu := (div_le_iff₀ ho).mpr hD
  have hh := BL07.ordinary_le hn hd' hs (div_mul_cancel₀ _ ho.ne').le
    (buchstabF_on_zero_three _ hs hu).le
  refine hh.trans ?_
  change cBuchstab / (d / ordinary) + 1/10^6 ≤
    0.99987571 * (3.562588 * ordinary / d + 1/10^6)
  rw [← div_div_eq_mul_div]
  generalize d / ordinary = s at hs hu ⊢
  field_simp
  linarith only [BP15.constant_upper,hu]

private def cube (N : ℕ) (S : Finset ℕ) : ℝ :=
  Article169.BP17.axis N S (fun x ↦ Article169.BP17.axis N S
    (fun y ↦ Article169.BP17.axis N S (Article169.BP17.F x y)))

private theorem main_cube (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    {K : ℝ} (hk : cube N S ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      (0.99987571*K) * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hY : 0 ≤ 0.99987571 * X := by positivity
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ 0.99987571 * X * Article169.BP17.major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs ht)
    exact mul_nonneg hY (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.BP17.f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (BG17.main N)
    (fun z ↦ 0.99987571 * X * Article169.BP17.major N z) hw (by
      intro p hp q hq r hr hpq hpr hqr
      refine (BG17.price_le he (hs hp) (hs hq) (hs hr) hpq hpr hqr
        (factor hn (hs hp) (hs hq) (hs hr) hpq hpr hqr)).trans_eq ?_
      simp only [Article169.BP17.major,X]
      ring)
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.BP17.major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) hk
    simp only [sum_product,cube,Article169.BP17.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.BP17.major]
    ring
  rw [← mul_sum] at h
  change _ ≤ (0.99987571*K) * X
  linarith only [h,mul_le_mul_of_nonneg_left hi hY]

private theorem numeric_middle :
    Article169.BQ14.value (range 9 \ range 3) (range 9 \ range 3) ≤
      6 * 0.00557049374129 := by
  decide +kernel

private theorem middle_eq (N : ℕ) : BP12.middle N = Base60.other N := by
  ext p
  simp only [BP12.middle, Base60.other, early, J12a.band, mem_sdiff, mem_union, mem_filter]
  by_cases hp : p ∈ G19.late N
  · simp only [hp, true_and]
    omega
  · simp [hp]

private theorem transpose (hs : S ⊆ early N) :
    BP12.third N S = ∑ t ∈ S.powersetCard 3, V04.restricted N ordinary (fun _ ↦ 1) (modulus t) := by
  simp only [BP12.third, ← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := S.powersetCard 3)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ S) := BD05.early_prime N q (hs hq)
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    have hh : t ⊆ S := ht.trans (filter_subset _ _)
    exact ⟨⟨hh,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (hh hq))).mp
      (fun _ hq ↦ (mem_filter.mp (ht hq)).2)⟩
  · rintro ⟨⟨ht,hc⟩,hd⟩
    have hh := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (ht hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨ht hq, hh q hq⟩,hc⟩

/-- All early primes. -/
theorem all_triples (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324844505374 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  refine Article169.BN17.actual hn he (Subset.refl _) (by norm_num)
    (main_cube hn he (Subset.refl _) (K := 0.02518028205982) ?_) (by norm_num)
  refine (Article169.BP17.integrated hn (n := 9)
    ⟨le_rfl,Subset.refl _,fun _ hp ↦ Article169.BN05.covers hn hp⟩).trans ?_
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.BP17.numericAll
  norm_num at h ⊢
  exact h

/-- Integrate the smaller cube on nodes 3 through 8 in each coordinate. -/
theorem middle_triples (hn : threshold ≤ N) (he : Even N) :
    BP12.third N (BP12.middle N) ≤ 0.071863543061 * H N + 3 * totalErr N := by
  rw [transpose (Article169.BP12.sub N)]
  refine Article169.BN17.actual hn he (Article169.BP12.sub N) (by norm_num)
    (main_cube hn he (Article169.BP12.sub N) (K := 0.00557049374129) ?_) (by norm_num)
  rw [middle_eq]
  have hc := Article169.BQ14.other_cover hn
  refine (Article169.BQ14.integrated hn hc hc).trans ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numeric_middle
  norm_num at h ⊢
  exact h

/-! Use the exact left edge of band 6.  At this cutoff the shared upper sieve
is on the reciprocal branch even at the full admissible exponent 0.499899.
The support argument adapts G12 and the signed root test adapts E06 and E02. -/
open Kernel53 (realAP)
attribute [local irreducible] Mertens52.eps

def upperPool (N : ℕ) := K05.base N (Cut.z N 0.16675)

private theorem cut_le (hn : threshold ≤ N) : Cut.z N 0.16675 ≤ Thin.highStart N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.16675:ℝ) ≤ 0.2945))

private theorem high_of_all (hn : threshold ≤ N) (hq : q ∈ live N)
    (hall : ∀ i ∈ (V20.low N (N-q)).map BG12.bin, 6 ≤ i) :
    q ∈ upperPool N := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  have hp : q ∈ pool N := mem_filter.mpr
    ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  refine mem_filter.mpr ⟨hp,fun r hpr hd ↦ ?_⟩
  obtain ⟨hlt,hpr⟩ := mem_filter.mp hpr
  have hlt' : r < Cut.z N 0.16675 := mem_range.mp hlt
  have hm := hpr.mem_primeFactors hd (lt_trans Nat.zero_lt_one hr.1).ne'
  have hl := (F09.level_lt_iff hn).mpr (hlt'.trans_le (cut_le hn))
  have hm' : level N r ∈ V20.low N (N-q) := by
    rw [(F09.low_perm hn hr).mem_iff]
    exact List.mem_map.mpr ⟨r,mem_toList.mpr (mem_filter.mpr
      ⟨hm,(F09.level_iff_late hn hr hm).mp hl⟩),rfl⟩
  have hi := hall _ (List.mem_map.mpr ⟨_,hm',rfl⟩)
  have h6 : 5 < level N r := by unfold BG12.bin at hi; split_ifs at hi <;> omega
  have h := Top.edge_le (by decide : 5 < 24) h6
  change (((667:ℚ) / 4000 : ℚ) : ℝ) ≤ _ at h
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hx := Real.log_lt_log (by exact_mod_cast hpr.pos : (0:ℝ) < r)
    (Nat.lt_ceil.mp hlt' : (r:ℝ) < (N:ℝ) ^ (0.16675:ℝ))
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hx
  push_cast at h
  linarith only [(div_lt_iff₀ (Real.log_pos hN)).mpr hx,h]

private def radius (N : ℕ) := (N : ℝ) ^ (0.499899 : ℝ)

private theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.16675 (radius N) = radius N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.16675 : ℝ) ≤ 0.499899))

/-- At this level the upper function is in its explicit reciprocal range. -/
private theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16675 (radius N) ≤ 3.5621452 / (0.499899 / 0.16675) + 1 / 10^12 := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hs : log (Kernel53.level N 0.16675 (radius N)) / log (Core53.z N 0.16675) =
      0.499899 / 0.16675 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hlog.ne']
  simp only [Kernel53.factor, ite_true, hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  exact add_le_add (div_le_div_of_nonneg_right BP15.constant_upper (by norm_num))
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995)))

private theorem price_le (hn : threshold ≤ N) (he : Even N) :
    Ideal53.price true N 1 0.16675 (radius N) (T09.X N) ≤ 8.00162552253 * H N := by
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr
    (BD10.density_upper hn he (by norm_num : (0.01 : ℝ) ≤ 0.16675) (by norm_num))
  have hp := (positive_density he 0.16675).le
  let F : ℝ := 3.5621452 / (0.499899 / 0.16675) + 1 / 10^12
  have hf : 0 ≤ F := by unfold F; norm_num
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor_le hn) hp)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd hf)
    (mul_nonneg hp hf) (by positivity)).trans ?_
  calc
    _ = (1.000001 * (1.12291902 / 0.16675) * F) * H N := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold F; norm_num) (P13.hpos (above hn)).le

/-- Every prime tested by the sieve lies strictly below the rounded high cutoff. -/
private theorem base_le (hn : threshold ≤ N) :
    ((upperPool N).card : ℝ) ≤ V04.restricted N 0.16675 (fun _ ↦ 1) 1 := by
  rw [upperPool, K05.base, ← sum_boole, ← V04.sift_mark, expand _ _ _ (is_prime _ _)]
  refine sum_le_sum fun p _ ↦ ?_
  simp only [V04.mark, one_dvd, ite_true, mul_one, indicator]
  split
  · rename_i ha
    rw [ite_eq_left]
    intro q hq
    exact ha q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (S10.small_lt_z hn hq)),
      is_prime _ _ _ hq⟩)
  · split <;> norm_num

theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    ((upperPool N).card : ℝ) ≤
      8.00162552253 * H N + 1.000001 * Charge55.totalErr N := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hc : (0:ℝ) < 0.16675 := by norm_num
  have hw : (↑(1:ℕ):ℝ) * Kernel53.level N 0.16675 (radius N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.16675:ℝ) ≤ 0.499899))
      (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.499899:ℝ) ≤ 0.499899))
  have hs : Ideal53.separated N 1 0.16675 := fun _ _ ↦ Nat.coprime_one_left _
  have ht := (abs_le.mp (T04.test_bound hn he hc (by decide : 0 < (1:ℕ))
    (Nat.coprime_one_left _) hs (Ux17.width_le hn hw) true (realAP N) (T09.X N))).2
  have ho : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hE : |T04.err (realAP N) (T09.X N) 1| ≤ Charge55.totalErr N :=
    single_le_sum (f := fun m ↦ |Ux17.E N m|) (fun _ _ ↦ abs_nonneg _) ho
  have hb : |T04.beta true N 0.16675 (radius N)| ≤ 1 / 10^6 := by
    refine (BL04.beta_small hn he (by norm_num [ordinary]) _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^7)
      (pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ 10001))).trans (by norm_num)
  have hbE := mul_le_mul hb hE (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hbE
  change _ ≤ Charge55.totalErr N at ht
  refine (base_le hn).trans ((Test53.tests hn he hc 1 (radius N)).2.trans ?_)
  linarith only [ht, (abs_le.mp hbE).2, price_le hn he]

theorem covered (hn : threshold ≤ N) :
    (((live N).filter fun p ↦ p ∈ upperPool N).card : ℝ) + (Cut.dead N).card ≤
      (upperPool N).card := by
  have hv : (live N).filter (fun p ↦ p ∈ upperPool N) ∪ Cut.dead N ⊆ upperPool N :=
    union_subset (fun _ hp ↦ (mem_filter.mp hp).2)
      (BE06.dead_subset_base hn (by norm_num : (0.16675:ℝ) ≤ 0.41175))
  have hc := card_le_card hv
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  exact_mod_cast hc

open private Article169.BQ12.cost Article169.BQ12.total Article169.BQ12.bill
  Article169.BQ12.due Article169.BQ12.labels Article169.BQ12.pay_cap Article169.BQ12.high_bill
  Article169.BQ12.low_price Article169.BQ12.certified Article169.BQ12.incl from Route60.Q12

/-- Actual spare funds on a live prime after keeping the whole original Q12 credit. -/
def unspent (N p : ℕ) : ℝ :=
  let d := 2.4292453 + Article169.BQ12.due N p
  d + (if p ∈ upperPool N then 15.5707547 else 0) - Article169.BQ12.bill N p -
    max 0 (d - max (W N (N-p)) 4.7547168)

/-- The saving from replacing the uniform payment cap by the actual bill. -/
def capSaving (N p : ℕ) : ℝ :=
  max (W N (N-p)) 4.7547168 - Article169.BQ12.bill N p

theorem cap_nonneg (hp : p ∈ live N) : 0 ≤ capSaving N p := by
  apply sub_nonneg.mpr
  exact max_le (max_le (le_max_left _ _) (le_trans (by norm_num) (le_max_right _ _)))
    ((Article169.BQ12.pay_cap hp).trans (le_max_right _ _))

theorem cap_le (hn : threshold ≤ N) (hp : p ∈ live N) :
    capSaving N p ≤ unspent N p := by
  have hd : 0 ≤ Article169.BQ12.due N p := by unfold Article169.BQ12.due; positivity
  have hu : max (W N (N-p)) 4.7547168 ≤ 2.4292453 + Article169.BQ12.due N p +
      (if p ∈ upperPool N then 15.5707547 else 0) := by
    by_cases ha : ∀ i ∈ (V20.low N (N-p)).map BG12.bin, 6 ≤ i
    · rw [ite_eq_left (high_of_all hn hp ha)]
      have hw : W N (N-p) ≤ Article169.BQ12.bill N p :=
        (le_max_left _ _).trans (le_max_left _ _)
      exact max_le (by linarith only [hw,Article169.BQ12.high_bill hp ha,hd])
        (by linarith only [hd])
    · exact (Article169.BQ12.low_price Article169.BQ12.certified hp ha).trans
        (le_add_of_nonneg_right (by split <;> norm_num))
  have hh : (0:ℝ) ≤ if p ∈ upperPool N then 15.5707547 else 0 := by split <;> norm_num
  unfold unspent capSaving
  dsimp only
  rw [le_sub_iff_add_le,add_max]
  exact max_le (by linarith only [hu]) (by linarith only [hh])

/-- Price of unused places after both the angular and exclusion counts have been paid. -/
def unused (N : ℕ) : ℝ :=
  2.4292453 * (((V20.survivors N).card : ℝ) - ((live N).card + ((Cut.dead N).card : ℝ))) +
  15.5707547 * (((upperPool N).card : ℝ) -
    (((live N).filter fun p ↦ p ∈ upperPool N).card + ((Cut.dead N).card : ℝ)))

theorem unused_nonneg (hn : threshold ≤ N) : 0 ≤ unused N := by
  have hh : ((live N).card : ℝ) + (Cut.dead N).card ≤ (V20.survivors N).card := by
    exact_mod_cast Shared.union_le hn
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (covered hn)))

/-- Each term is retained once.  Outside the live set the full tariff is unused,
including the two nested triple payments. -/
def shared (N : ℕ) : ℝ :=
  (∑ p ∈ live N, unspent N p) + unused N +
  (∑ p ∈ V20.survivors N \ live N, Article169.BQ12.due N p) +
  18 * ((Sector.highB N : ℝ) - OffDiagonal.count N)

theorem shared_lower (hn : threshold ≤ N) :
    (∑ p ∈ live N, capSaving N p) + unused N +
      (∑ p ∈ V20.survivors N \ live N, Article169.BQ12.due N p) ≤ shared N := by
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  exact (add_le_add (add_le_add (sum_le_sum (fun _ h ↦ cap_le hn h)) le_rfl) le_rfl).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr ho)))

theorem shared_nonneg (hn : threshold ≤ N) : 0 ≤ shared N :=
  (add_nonneg (add_nonneg (sum_nonneg (fun _ hp ↦ cap_nonneg hp)) (unused_nonneg hn))
    (sum_nonneg (fun _ _ ↦ by unfold Article169.BQ12.due; positivity))).trans (shared_lower hn)

/-- Exact comparison with the two actual pools, before either sieve or any moment bound. -/
theorem account (hn : threshold ≤ N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BQ12.credit N + shared N =
      2.4292453 * ((V20.survivors N).card : ℝ) + 15.5707547 * ((upperPool N).card : ℝ) +
      (∑ p ∈ V20.survivors N, Article169.BQ12.due N p) +
      18 * ((Sector.highB N : ℝ) - (Cut.dead N).card) := by
  have hd := sum_sdiff (f := Article169.BQ12.due N) (Article169.BQ12.incl hn)
  have hb : (∑ p ∈ live N, Article169.BQ12.bill N p) = Top.total N :=
    (V17.total_eq_sum_max hn).symm
  have hs : (∑ p ∈ live N, unspent N p) =
      2.4292453 * ((live N).card : ℝ) + (∑ p ∈ live N, Article169.BQ12.due N p) +
      15.5707547 * (((live N).filter fun p ↦ p ∈ upperPool N).card : ℝ) -
      Top.total N - BQ12.credit N := by
    unfold unspent BQ12.credit
    dsimp only
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hb]
    ring
  unfold shared unused
  rw [hs, ← hd]
  ring

/-- Explicit discrepancy form. The nonnegative diagonal stays on the left. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BQ12.credit N + shared N +
      0.7539307 * R64A09.diagonal N ≤
      185.7206603655929 * H N + 760.26 * totalErr N := by
  have ha : ∀ j : Fin 16, (BQ12.fee ∘ BG12.bin) j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, ((BQ12.fee ∘ BG12.bin) i : ℚ) / 10^7 * BE15.budget i) ≤
      211230646852771 / 10^14 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := Article169.BQ12.cost hn he (BQ12.fee ∘ BG12.bin)
    (by norm_num : (0:ℝ) ≤ 2.11230646852771)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  have hh := BE11.ordinary_upper hn he
  rw [Book52.sift,J11a.rough_eq hn] at hh
  have hl := hh.trans (add_le_add (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num)) le_rfl)
  rw [account hn, Article169.BQ12.total]
  linarith only [h,hl,high_upper hn he,R56.highB_le hn,all_triples hn he,middle_triples hn he,
    R64A09.pair_bound hn he,Band55.total_nonneg N,P13.hpos (above hn)]

/-- The entire Q12 credit, additional actual surplus and the R64 diagonal coexist. -/
theorem main (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BQ12.credit N + shared N +
      0.7539307 * R64A09.diagonal N ≤ 185.720660365593 * H N := by
  linarith only [joint_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Same left hand side and hypotheses as R64A09.joint. -/
theorem joint (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BQ12.credit N ≤
      185.720660365593 * H N := by
  linarith only [main hn he hb,shared_nonneg hn,R64A09.diagonal_nonneg hn he]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BQ12.credit N + shared N +
      0.7539307 * R64A09.diagonal N ≤ 185.720660365593 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact main hn he hb

/-! An isolated label from bands 1 and 2 leaves a more specific saving.
Keep the Q12 envelope on all other lists. -/
open private Article169.BG12.fast Article169.BG12.cost Article169.BG12.mono
  Article169.BG12.cost_le from Route57.G12
open private Article169.BP12.envelope Article169.BP12.same from Route59.P12
open private Article169.BQ12.unitsDue Article169.BQ12.single from Route60.Q12

private def isolatedCheck (s : List ℕ) : Bool :=
  decide (s.count 1 + s.count 2 ≠ 1) ||
    decide (Article169.BG12.fast s ≤ ((21933963 + Article169.BQ12.unitsDue s : ℕ) : ℤ))

set_option maxHeartbeats 480000000 in
private theorem isolated_valid (n : ℕ) (h : n ≤ 7) :
    (X01.enum Article169.BG12.cost n 1149 0).all isolatedCheck = true := by
  interval_cases n <;> decide +kernel

open private Article169.Direct60.mark from Route60.Direct60

private def word (N p : ℕ) := (V20.low N (N-p)).map BG12.bin

private theorem b_eq (hp : p ∈ V20.survivors N) :
    Base60.b N p = (word N p).count 1 + (word N p).count 2 := by
  rw [BQ01.card hp,Base60.off,← middle_eq,BP12.middle,filter_union]
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ h k ↦ (by decide : (1:ℕ) ≠ 2)
      ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  rw [card_union_of_disjoint (disjoint_filter_filter hd),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16),
    word,Article169.BP12.same _ (by decide : 1 < 3),Article169.BP12.same _ (by decide : 2 < 3)]

private theorem isolated_due (hp : p ∈ V20.survivors N) (h : Base60.b N p = 1) :
    2.5613205 ≤ Article169.BQ12.due N p := by
  rw [b_eq hp] at h
  let t := word N p
  have ex : 1 ∈ t ∨ 2 ∈ t := by
    by_contra! hh
    change t.count 1 + t.count 2 = 1 at h
    simp [List.count_eq_zero_of_not_mem hh.1,List.count_eq_zero_of_not_mem hh.2] at h
  have lo : 25613205 ≤ (t.map BQ12.fee).sum := by
    rcases ex with ha|ha
    · exact (show 25613205 ≤ BQ12.fee 1 by decide).trans
        (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem ha))
    · exact (show 25613205 ≤ BQ12.fee 2 by decide).trans
        (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem ha))
  have h2 : (25613205:ℝ) ≤ Article169.BQ12.unitsDue t := by
    exact_mod_cast lo.trans (show (t.map BQ12.fee).sum ≤ Article169.BQ12.unitsDue t by
      unfold Article169.BQ12.unitsDue; omega)
  change _ ≤ (Article169.BQ12.unitsDue t : ℝ) / 10^7
  linarith only [h2]

theorem isolated_price (hn : threshold ≤ N) (hp : p ∈ live N) (h : Base60.b N p = 1) :
    max (W N (N-p)) 4.7547168 ≤ 2.1933963 + Article169.BQ12.due N p := by
  have hv := Article169.BQ12.incl hn hp
  have hf : 4.7547168 ≤ 2.1933963 + Article169.BQ12.due N p := by
    linarith only [isolated_due hv h]
  rw [b_eq hv] at h
  let s := V20.low N (N-p)
  let t := s.map BG12.bin
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hl) hpr.pos
  refine max_le ?_ hf
  by_cases hw : 0 < W N (N-p)
  · have hs : s.Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
    have hb : ∀ i ∈ s, i < 16 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hlen : t.length ≤ 7 := by
      rw [show t = s.map BG12.bin by rfl,List.length_map]
      exact (List.length_filter_le _ _).trans ((X08.budget hp).1.trans_le
        (Z19.rank_le_seven hp hw))
    have ht : t.Pairwise (· ≤ ·) := by
      rw [show t = s.map BG12.bin by rfl,List.pairwise_map]
      refine hs.imp fun {i j} hij ↦ ?_
      unfold BG12.bin
      split_ifs <;> omega
    have ht' : ∀ i ∈ t, 0 ≤ i ∧ i < 25 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      unfold BG12.bin
      split_ifs <;> omega
    have hm' := X01.mem_enum ht rfl ht' ((Article169.BG12.cost_le s hb).trans_lt
      (BD16.low_cost hm hr)) Article169.BG12.mono
    have hu := List.all_eq_true.mp (isolated_valid _ hlen) t hm'
    simp only [isolatedCheck,Bool.or_eq_true,decide_eq_true_eq] at hu
    have hx := (Article169.BP12.envelope hs hb).trans (hu.resolve_left (not_not.mpr h))
    have hx' : (units s:ℝ) ≤ 21933963 + (Article169.BQ12.unitsDue t:ℝ) := by exact_mod_cast hx
    rw [W,ite_eq_left hr,V20.units_low]
    change (units s:ℝ) / 10^7 ≤ 2.1933963 + (Article169.BQ12.unitsDue t:ℝ) / 10^7
    linarith only [hx']
  · exact (le_of_not_gt hw).trans ((by norm_num : (0:ℝ) ≤ 4.7547168).trans hf)

def singles (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (Base60.b N p : ℝ)

/-- A label paid back twice or more is compensated using unordered pairs.
On an isolated hit only the 0.235849 rebate is needed. -/
def netCredit (N : ℕ) :=
  BQ12.credit N + shared N + 0.471698 * Base60.sidePairs N - 0.235849 * singles N

theorem netCredit_lower (hn : threshold ≤ N) :
    (∑ p ∈ live N, capSaving N p) + unused N ≤ netCredit N := by
  let f (p : ℕ) : ℝ := if Base60.b N p = 1 then 1 else 0
  have hi : singles N ≤ (∑ p ∈ V20.survivors N, f p) + 2 * Base60.sidePairs N := by
    rw [singles,Base60.sidePairs,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ (Article169.Direct60.mark _).2
  have h₁ : 0.235849 * (∑ p ∈ live N, f p) ≤ BQ12.credit N := by
    rw [BQ12.credit,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    unfold f
    split
    · rename_i h
      exact le_trans (by linarith only [isolated_price hn hp h]) (le_max_right _ _)
    · rw [mul_zero]
      exact le_max_left _ _
  have h₂ : 0.235849 * (∑ p ∈ V20.survivors N \ live N, f p) ≤
      ∑ p ∈ V20.survivors N \ live N, Article169.BQ12.due N p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    unfold f
    split
    · rename_i h
      linarith only [isolated_due (mem_sdiff.mp hp).1 h]
    · rw [mul_zero]
      unfold Article169.BQ12.due
      positivity
  unfold netCredit
  linarith only [hi,h₁,h₂,sum_sdiff (f := f) (Article169.BQ12.incl hn),shared_lower hn]

theorem netCredit_nonneg (hn : threshold ≤ N) : 0 ≤ netCredit N :=
  (add_nonneg (sum_nonneg (fun _ hp ↦ cap_nonneg hp)) (unused_nonneg hn)).trans
    (netCredit_lower hn)

private def cheaper (i : ℕ) : ℕ :=
  if i = 1 ∨ i = 2 then BQ12.fee i - 2358490 else BQ12.fee i

private theorem sum_fees (s : List ℕ) :
    (s.map BQ12.fee).sum = (s.map cheaper).sum + 2358490 * (s.count 1 + s.count 2) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi : BQ12.fee i = cheaper i + (if i = 1 then 2358490 else 0) +
        (if i = 2 then 2358490 else 0) := by
      by_cases h : i = 1
      · subst i; decide
      by_cases k : i = 2
      · subst i; decide
      simp [cheaper,h,k]
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq]
    split_ifs at hi ⊢ <;> omega

private theorem reprice (N : ℕ) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (BQ12.fee ∘ BG12.bin)
      (Article169.BQ12.labels N p)) =
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (cheaper ∘ BG12.bin)
      (Article169.BQ12.labels N p)) + 0.235849 * singles N := by
  rw [singles,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [b_eq hp]
  unfold Article169.BQ12.single
  rw [← List.map_map,← List.map_map]
  change (((word N p).map BQ12.fee).sum : ℝ) / 10^7 =
    (((word N p).map cheaper).sum : ℝ) / 10^7 + _
  rw [sum_fees]
  push_cast
  ring

/-- A further reduction when part of the original fee credit is spent. -/
theorem net_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + netCredit N +
      0.7539307 * R64A09.diagonal N ≤ 185.18223946793 * H N + 769 * totalErr N := by
  have ha : ∀ j : Fin 16, (cheaper ∘ BG12.bin) j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, ((cheaper ∘ BG12.bin) i : ℚ) / 10^7 * BE15.budget i) ≤
      205336292197688 / 10^14 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := Article169.BQ12.cost hn he (cheaper ∘ BG12.bin)
    (by norm_num : (0:ℝ) ≤ 2.05336292197688)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  have hh := BE11.ordinary_upper hn he
  rw [Book52.sift,J11a.rough_eq hn] at hh
  have hl := hh.trans (add_le_add (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num)) le_rfl)
  have ht := account hn
  rw [Article169.BQ12.total,reprice] at ht
  unfold netCredit
  rw [BQ01.pairs]
  linarith only [ht,h,hl,high_upper hn he,R56.highB_le hn,all_triples hn he,middle_triples hn he,
    BQ05.explicit hn he,R64A09.pair_bound hn he,Band55.total_nonneg N,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + netCredit N +
      0.7539307 * R64A09.diagonal N ≤ 185.18223946794 * H N := by
  linarith only [net_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual_net : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 185.18223946794 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [net hn he hb,netCredit_nonneg hn,R64A09.diagonal_nonneg hn he]

#print axioms all_triples
#print axioms middle_triples
#print axioms high_upper
#print axioms covered
#print axioms cap_le
#print axioms shared_lower
#print axioms shared_nonneg
#print axioms account
#print axioms joint_error
#print axioms main
#print axioms joint
#print axioms eventual
#print axioms isolated_valid
#print axioms isolated_price
#print axioms netCredit_lower
#print axioms netCredit_nonneg
#print axioms net_error
#print axioms net
#print axioms eventual_net
end Article169.R66A18
