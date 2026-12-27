import B90N05
import B90N07
import Close91

/-! Reprice the third moment at the wide progression radius. The ordered
majorant uses the previous certified quadrature only through its integral.
All savings refer to the actual combined row sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A92N11
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BG17.fits from Route57.G17
open private Article169.R70A12.pre_bound from R70A12
open private Article169.B90N11.transport from B90N11
open private Article169.B90N06.Delay.ordinary_le from B90N06
open private Article169.R66A10.F Article169.R66A10.c Article169.R66A10.f_nonneg
  Article169.R66A10.axis Article169.R66A10.major Article169.R66A10.integrated
  Article169.R66A10.coverAll from R66A10
open private Article169.R71A11.numeric_refined from R71A11
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ} {t : Finset ℕ}
private def k : ℝ := 0.999995711
def rad (N : ℕ) (t : Finset ℕ) := R70A12.wide N (modulus t)
def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (rad N t) (T09.X N)
def err (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (rad N t) (Kernel53.realAP N) - main N t|

theorem support (hn : threshold ≤ N) (ht : t ∈ (early N).powersetCard 3) :
    (modulus t:ℝ) * T04.width N ordinary (rad N t) ≤ (N:ℝ)^(0.4999:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h =>
      (BD05.early_prime N p ((mem_powersetCard.mp ht).1 h)).pos)
  have he : Kernel53.level N ordinary (rad N t) = rad N t := by
    apply max_eq_right
    rw [rad,R70A12.wide,Core53.z,le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left (BG17.modulus_le hn ht) (by positivity)).trans ?_
    rw [← rpow_add (zero_lt_one.trans hN)]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])
  change (modulus t:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (rad N t)) ≤ _
  rw [he,rad,R70A12.wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

theorem error (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, err N t) ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ (early N).powersetCard 3) :
      |T04.beta true N ordinary (rad N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))

  have hh := Article169.B90N11.transport (s := (early N).powersetCard 3) (D := rad N)
    a hn he (fun _ ht => support hn ht)
    (fun _ ht => by rw [(mem_powersetCard.mp ht).2]; decide)
    (fun _ ht => by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn ht; exact ⟨l,hl⟩)
    (fun _ ht => (BG17.modulus_le hn ht).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 < N from above hn).le) (by norm_num)))
    (fun _ => true) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

private theorem factor (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (rad N {p,q,r}) ≤
      k * Article169.R66A10.F (V04.size N p) (V04.size N q) (V04.size N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let d := 0.499899999999 - (V04.size N p + V04.size N q + V04.size N r)
  obtain ⟨pl,pu⟩ := Article169.BP17.size_bounds hn hp
  obtain ⟨ql,qu⟩ := Article169.BP17.size_bounds hn hq
  obtain ⟨rl,ru⟩ := Article169.BP17.size_bounds hn hr
  have hd : 0 < d := by unfold d; linarith only [pu,qu,ru]
  have hD : d ≤ 3 * ordinary := by
    unfold d
    linarith only [pl,ql,rl,show (0.499899999999:ℝ) ≤ 6 * ordinary by norm_num [ordinary]]
  have exp_eq (t : ℕ) (ht : t ∈ early N) : (N:ℝ)^V04.size N t = t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (BD05.early_prime N _ ht).pos
    rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log ht']
  have hd' : (N:ℝ)^d ≤ rad N {p,q,r} := by
    unfold d
    rw [rad,R70A12.wide,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,rpow_sub h0,rpow_add h0,rpow_add h0,
      exp_eq p hp,exp_eq q hq,exp_eq r hr,mul_assoc]
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs := div_pos hd ho

  have hh : Kernel53.factor true N ordinary (rad N {p,q,r}) ≤
      3.56214483598042 * ordinary / d + 1 / 10^14 := by
    refine Article169.B90N06.Delay.ordinary_le hn hd' hs (div_mul_cancel₀ _ ho.ne').le ?_
    rw [buchstabF_on_zero_three _ hs ((div_le_iff₀ ho).mpr hD)]
    exact (div_le_div_of_nonneg_right A90N06.c_upper hs.le).trans_eq (div_div_eq_mul_div _ _ _)
  let e := 0.499899 - (V04.size N p + V04.size N q + V04.size N r)
  have he : 0 < e := by unfold e; linarith only [pu,qu,ru]
  have h1 : 3.56214483598042 * ordinary / d ≤ k * (3.5621452 * ordinary / e) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hd he]
    unfold d e k ordinary
    unfold ordinary at pl ql rl
    linarith only [pl,ql,rl]
  unfold Article169.R66A10.F Article169.R66A10.c
  unfold e k at h1
  unfold k
  linarith only [hh,h1]

theorem price_le (he : Even N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {u : ℝ} (hu : Kernel53.factor true N ordinary (rad N {p,q,r}) ≤ u) :
    main N {p,q,r} ≤ (T09.X N * Q11.density (small N ordinary)) *
      (u * Z13.a p * Z13.a q * Z13.a r) := by
  have h : ∀ x ∈ ({p,q,r} : Finset ℕ), x.Prime := by
    intro x hx
    apply BD05.early_prime N
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hv : (1:ℝ) / (modulus {p,q,r}).totient = Z13.a p * (Z13.a q * Z13.a r) := by
    rw [← Z13.rho_eq h,Y05.rho,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),prod_pair hqr]
  have hprice := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ha := mul_le_mul_of_nonneg_right hprice (mul_nonneg (Article169.BN17.ap_nonneg hp)
    (mul_nonneg (Article169.BN17.ap_nonneg hq) (Article169.BN17.ap_nonneg hr)))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold main Ideal53.price
  exact le_of_eq (by ring)


open private Article169.TripleGrid74.F Article169.TripleGrid74.c Article169.TripleGrid74.integrated Article169.TripleGrid74.cover000
  Article169.TripleGrid74.numeric000 Article169.TripleGrid74.axis from TripleGrid74Core
open private Article169.TripleGrid74.rows from TripleGrid74
open private Article169.BN17.first_sub from Route58.N17
private theorem lift_price (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ early N) {K : ℝ}
    (hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * K) :
    (∑ t ∈ S.powersetCard 3, main N t) ≤ k * K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hx : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hk : 0 ≤ k := by norm_num [k]
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * k * Article169.R66A10.major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs ht)
    exact mul_nonneg (mul_nonneg hx hk) (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.R66A10.f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (main N) (fun z => X * k * Article169.R66A10.major N z) hw
    (fun _ hp _ hq _ hr hpq hpr hqr => (price_le he (hs hp) (hs hq) (hs hr) hpq hpr hqr
      (factor hn (hs hp) (hs hq) (hs hr) hpq hpr hqr)).trans_eq (by unfold X Article169.R66A10.major; ring))
  rw [← mul_sum] at h
  change _ ≤ k * K * X
  linarith only [h,mul_le_mul_of_nonneg_left hi (mul_nonneg hx hk)]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      k * 0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) := by
  let S := early N
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * 0.025164090197377 := by
    have hn' := (Rat.cast_le (K := ℝ)).mpr Article169.R71A11.numeric_refined
    push_cast at hn'
    refine le_trans (le_of_eq ?_) ((Article169.R66A10.integrated hn
      (Article169.R66A10.coverAll hn)).trans (hn'.trans (by norm_num)))
    simp only [sum_product,Article169.R66A10.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major]
    ring
  exact lift_price hn he (Subset.refl _) hi

theorem first_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, main N t) ≤
      k * 0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) := by
  let S := J12a.band N 0
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * 0.00160891918284432 := by
    have hn' := (Rat.cast_le (K := ℝ)).mpr (Article169.TripleGrid74.numeric000 TripleGrid74.verifiedCost TripleGrid74.verifiedIndex Article169.TripleGrid74.rows)
    push_cast at hn'
    refine le_trans (le_of_eq ?_) ((Article169.TripleGrid74.integrated hn
      (Article169.TripleGrid74.cover000 hn)).trans (hn'.trans (by norm_num)))
    simp only [sum_product,Article169.TripleGrid74.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major,Article169.R66A10.F,Article169.R66A10.c,Article169.TripleGrid74.F,Article169.TripleGrid74.c]
    ring
  exact lift_price hn he (Article169.BN17.first_sub N) hi

theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.000001392528834973 * H N ≤ A78N06.tripleSlack N := by
  have hh : (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      k * 0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [BG17.moments_eq hn]
    refine le_trans ?_ (add_le_add (main_bound hn he) (error hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold k at hh
  unfold A78N06.tripleSlack
  linarith only [hh,ht,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]


/-- The all-zero triples carry an additional coefficient in splitSaving.
This bounds the separate layer without spending the same credit twice. -/
theorem pure_slack (hn : threshold ≤ N) (he : Even N) :
    15.5470187 * 0.000000089029679604 * H N ≤ A86N17.splitSaving N := by
  have hu : (∑ t ∈ (J12a.band N 0).powersetCard 3, err N t) ≤ 4.902e-12 * H N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) (error hn he)
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
  have hh : Base58.triples N ≤
      k * 0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [Base58.triples,BM17.anchor_eq]
    refine le_trans ?_ (add_le_add (first_bound hn he) hu)
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := P13.hpos (above hn)
  obtain ⟨hx,hy⟩ := Next75A17.pure_bounds hn he
  have hz : 0 ≤ Next75A17.pureErr N := (le_max_left _ _).trans hx
  unfold k at hh
  unfold A86N17.splitSaving Next75A17.cap
  linarith only [hh,hy,hz,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.000009580127295875 * H N + 23.3191542 * A78N17.plus00 N ≤ A86N17.saved N := by
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A86N17.saved
  linarith only [A86N17.rest_nn hn,hw,hs,A79N17.singleCredit_nonneg N,A86N17.pairCredit_nonneg N,
    slack hn he,A78N17.plus_nonneg N,pure_slack hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841546145623182611 * H N + 66.841536565540872863 * (H N / log N) +
      23.3191542 * A78N17.plus00 N < Budget64.S N := by
  linarith only [B90N11.signed hn he,saved hn he]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841546145623182611 * H N < Budget64.S N := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.528047395792079529 ∧ Budget64.rowFee N < 1.528047395792079529 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.528047395792079529 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩


section Clean
open A90N18 (Y marksAt M core wing)
open B90N05 (paid)
open B90N07 (cleanTwo)
open Clip90 (debit)
open Tables (W)
open Angle (live)
open Anchor57 (start)

/-- Retain both the clean restriction and the two-factor mark refund
in the clipped count of B90N05. -/
theorem clean_refined (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) + paid N y ≤
      2 * ((cleanTwo N).card : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p y) 2
  have h : (∑ p ∈ Base57.clean N, ((2 : ℝ) + (if Two (N-p) then (f p : ℝ) else 0))) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · simp only [ite_eq_left htwo,mul_one]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    simp only [ite_eq_right htwo,mul_zero,zero_add,add_zero]
    by_cases hf : f p < 2
    · have ht : p ∈ A90N18.tail N y := mem_filter.mpr ⟨hp, htwo, by unfold f at hf; omega⟩
      rcases (show f p = 0 ∨ f p = 1 by omega) with h0|h1
      · rw [ite_eq_left (show p ∈ core N y from mem_filter.mpr ⟨ht,by unfold f at h0; omega⟩),mul_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_left (show p ∈ wing N y from mem_filter.mpr ⟨ht,by unfold f at h1; omega⟩),h1]
      exact le_trans (by norm_num : (2:ℝ) ≤ ((1:ℕ):ℝ) + 1) (le_add_of_nonneg_right (by positivity))
    have hl : (2:ℝ) ≤ f p := by exact_mod_cast le_of_not_gt hf
    exact (hl.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hw : (Base57.clean N).filter (fun p => p ∈ wing N y) = wing N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  have hk : (Base57.clean N).filter (fun p => p ∈ core N y) = core N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,hw,hk] at h
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  change 2 * ((Base57.clean N).card:ℝ) + paid N y ≤ _ at h
  unfold cleanTwo
  linarith only [h, hm]

theorem chen_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) + paid N y ≤
      2 * ((cleanTwo N).card : ℝ) + debit N y + ((wing N y).card : ℝ) +
      2 * ((core N y).card : ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub

  linarith only [hcard,herr,clean_refined N y]




theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N + 2/3 * A78N17.plus00 N + paid N Y / 2 <
      ((cleanTwo N).card:ℝ) := by
  linarith only [chen_cut hn Y,Clip90.split N Y,B90N08.combined hn,
    B90N06.joint_lower hn he,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

def mark (N p : ℕ) : ℝ := ((min (marksAt N p Y) 2:ℕ):ℝ)
def back (N p : ℕ) : ℝ :=
  (if p ∈ Band59.short N then (14.8301887:ℝ) else 0) +
  (if p ∈ A76N18.short N then (13.245283:ℝ) else 0) +
  (if p ∈ Ledger77.lowerSide N then (0.7924528:ℝ) else 0)

theorem paid_eq (N : ℕ) : paid N Y = ∑ p ∈ cleanTwo N, mark N p := by
  rw [cleanTwo,sum_filter]
  rfl

theorem mark_le (hn : threshold ≤ N) (hp : p ∈ cleanTwo N) :
    mark N p ≤ if Fits b170 (N-p) then 1 else 0 := by
  obtain ⟨hc,ht⟩ := mem_filter.mp hp
  have hh := B90N07.short _ ht
  have hl := B90N07.miss_one hn hc (y:=Y) (by
    have h : ((N-p).primeFactorsList.length:ℝ) ≤ 2 := by exact_mod_cast hh
    unfold Y
    linarith only [h])
  unfold mark
  split
  · exact_mod_cast (show min (marksAt N p Y) 2 ≤ 1 by omega)
  rename_i hf
  obtain ⟨r,q,hr,hq,hle,hm,_,hrl⟩ := BG05.obstruction hn hc ht hf
  have hz : marksAt N p Y = 0 := by
    rw [marksAt,card_eq_zero,filter_eq_empty_iff]
    intro a ha
    have hpr := (Nat.mem_primeFactors.mp ha).1
    have hd := (Nat.mem_primeFactors.mp ha).2.1
    rw [hm] at hd
    have ht' : r ≤ a := by
      rcases hpr.dvd_mul.mp hd with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).ge
      · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hpr hq).mp h).ge
    have hl' : 0 < log N := by linarith only [K15.huge hn]
    have hm' := log_le_log (by exact_mod_cast hr.pos : (0:ℝ) < r) (Nat.cast_le.mpr ht')
    unfold V04.size Y
    exact not_lt.mpr ((le_div_iff₀ hl').mpr (by linarith only [hrl,hm',hl']))
  simp [hz]

theorem paid_le (hn : threshold ≤ N) :
    paid N Y ≤ (D b170 N:ℝ) ∧ paid N Y ≤ ((cleanTwo N).card:ℝ) := by
  rw [paid_eq]
  have h := sum_le_sum (s:=cleanTwo N) fun p hp => mark_le hn hp
  rw [sum_boole] at h
  refine ⟨h.trans (Nat.cast_le.mpr (card_le_card ?_)),h.trans (Nat.cast_le.mpr
    (card_le_card (filter_subset _ _)))⟩
  intro p hp
  obtain ⟨hm,hf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_filter.mp hm).1).2).1,hf⟩

/-- The first three debits are reimbursed by Ledger77. Among all
remaining one-mark rows the worst debit is exactly that of band 3. -/
theorem ticket (hn : threshold ≤ N) (hp : p ∈ cleanTwo N) :
    18 ≤ max (W N (N-p)) 0 + back N p + 12.1698113 * mark N p := by
  obtain ⟨hc,ht⟩ := mem_filter.mp hp
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hv).2
  have hl : (V20.low N (N-p)).length ≤ 1 := by
    by_contra! h
    have hcut := F05.two_lt_cut hn ht h
    rw [Cut.z,Nat.lt_ceil] at hcut
    exact (Exceptions.conditions he hr).2.2.2.1.not_ge (hcut.trans (F05.pow_lt_tiny hn)).le
  have hm : 0 ≤ mark N p := Nat.cast_nonneg _
  have ha : 0 ≤ back N p := by unfold back; split_ifs <;> norm_num
  have hs := B90N07.short _ ht
  match h : V20.low N (N-p) with
  | [] =>
    rw [F06.W_nil hr h]
    linarith only [le_max_left (18:ℝ) 0,ha,hm]
  | [i] =>
    have hi : i ∈ V20.low N (N-p) := by rw [h]; simp
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    have hz := BN01.card hn hv
    rw [h] at hz
    by_cases h0 : i = 0
    · subst i
      have hu : p ∈ Band59.short N := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hc,by simpa using hz⟩,by omega⟩
      have hw : max (W N (N-p)) 0 = 3.1698113 := Exchange77.anchor hn hu
      rw [hw,back,ite_eq_left hu]
      split_ifs <;> linarith only [hm]
    by_cases hi3 : i < 3
    · have hza : Base60.a N p = 0 := by
        rw [Base60.a,hz]
        simp [h0]
      have hzb : Base60.b N p = 1 := by
        rw [Base60.b,hza,Base60.h,h]
        simp [Duo55.hits,hi3]
      have hu : p ∈ A76N18.short N := mem_filter.mpr ⟨mem_inter.mpr
        ⟨mem_filter.mpr ⟨hv,hza,by omega,by omega⟩,hc⟩,by omega⟩
      have hw : max (W N (N-p)) 0 = if Base57.score N p < 0.003 then 3.9622642 else 4.754717 :=
        Exchange77.side hn hu
      rw [hw,back,ite_eq_left hu]
      simp only [Ledger77.lowerSide,mem_filter,hu,true_and]
      split_ifs <;> linarith only [hm]
    have hd : V20.debit i ≤ 12.1698113 := by
      have ht' : ∀ j ∈ range 16, 3 ≤ j → V20.debits.getD j 0 ≤ 121698113 := by decide +kernel
      have ht'' : (V20.debits.getD i 0:ℝ) ≤ 121698113 := by
        exact_mod_cast ht' i (mem_range.mpr hi') (by omega)
      unfold V20.debit
      linarith only [ht'']
    have hx : 1 ≤ mark N p := by
      have hmem := (List.mem_filter.mp hi).1
      rw [Tables.marks,List.mem_insertionSort] at hmem
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp hmem
      have hq' := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hq)
      have hq'' : V04.size N q < 0.2945 := lt_of_not_ge fun h' =>
        hi'.not_ge (eq ▸ V20.level_ge h')
      have hp' : 0 < marksAt N p Y := card_pos.mpr
        ⟨q,mem_filter.mpr ⟨hq',hq''.trans (by norm_num [Y])⟩⟩
      unfold mark
      exact_mod_cast (show 1 ≤ min (marksAt N p Y) 2 by omega)
    rw [F06.W_single hr h]
    linarith only [ha,hx,hd,le_max_left (18 - V20.debit i) 0]
  | _ :: _ :: _ => simp [h] at hl

theorem refund_le (N : ℕ) :
    ∑ p ∈ cleanTwo N, back N p ≤ Ledger77.refund N := by
  simp only [back,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Ledger77.refund]
  have h (s : Finset ℕ) : (((cleanTwo N).filter (· ∈ s)).card:ℝ) ≤ (s.card:ℝ) :=
    Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)
  linarith only [h (Band59.short N),h (A76N18.short N),h (Ledger77.lowerSide N)]

theorem outside (N : ℕ) :
    A85N05.other N + Ledger77.refund N +
      ∑ p ∈ pool N \ live N, max (W N (N-p)) 0 = Budget64.S N := by
  have hs : live N ⊆ pool N := by
    intro p hp
    obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  have he : (∑ p ∈ pool N \ live N, max (W N (N-p)) 0) =
      ∑ p ∈ pool N \ live N, (W N (N-p) + max (-W N (N-p)) 0) := by
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (W N (N-p)) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  rw [he,sum_add_distrib,sum_sdiff_eq_sub hs,Budget64.S,Joint.on_pool,A85N05.other]
  ring

theorem direct (hn : threshold ≤ N) :
    A85N05.other N + 18 * ((cleanTwo N).card:ℝ) ≤
      Budget64.S N + 12.1698113 * paid N Y := by
  have hs : cleanTwo N ⊆ pool N \ live N := by
    intro p hp
    obtain ⟨hc,ht⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_inter.mp hc).1).1,fun h => (mem_filter.mp h).2.2 ht⟩
  have ht := sum_le_sum (s:=cleanTwo N) fun p hp => ticket hn hp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← paid_eq] at ht
  have hu := sum_le_sum_of_subset_of_nonneg (f:=fun p => max (W N (N-p)) 0) hs
    (fun _ _ _ => le_max_right _ _)
  linarith only [ht,hu,refund_le N,outside N]

theorem other_upper (hn : threshold ≤ N) (he : Even N) :
    A85N05.other N + 8.911925038777391504 * H N + 7.7735849 * A78N17.plus00 N < Budget64.S N := by
  linarith only [direct hn,clean_lower hn he,(paid_le hn).2,A78N17.plus_nonneg N,P13.hpos (above hn)]

theorem fee_bound (hn : threshold ≤ N) (he : Even N) :
    A85N05.other N + 18 * Budget64.rowFee N * H N + 12 * A78N17.plus00 N <
      80.589155812392433066 * H N + 3.1698113 * (D b170 N:ℝ) := by
  have hid : 18 * Budget64.rowFee N * H N = R * H N - Budget64.S N := by
    unfold Budget64.rowFee
    field_simp [(P13.hpos (above hn)).ne']
  rw [hid]
  unfold R
  linarith only [direct hn,clean_lower hn he,(paid_le hn).1,P13.hpos (above hn)]


open A90N09.Coupled (pairWave)
open B90N16 (spare)
open A90N13 (leftover)

/-- Clean and removed rows are disjoint. Only clean rows with a small
factor earn the clipped mark, so both credits survive the split. -/
theorem clean_balance (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N + 2/3 * A78N17.plus00 N +
      paid N Y / 2 + ((spare N).card:ℝ) < (D b170 N:ℝ) + B b170 N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [P01.split b170,Nat.cast_add,Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  linarith only [h,clean_lower hn he]

def correction (N : ℕ) :=
  4 * B90N09.rank N 5 + B90N09.slack N

theorem correction_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ correction N := by
  rw [correction,← B90N09.spill_four hn]
  exact add_nonneg (mul_nonneg (by norm_num) (B90N09.spill_nn N 4))
    (sub_nonneg.mpr (B90N09.mass_bound hn he))

theorem wave_floor (hn : threshold ≤ N) (he : Even N) :
    Close91.limit N + 4 * paid N Y + 8 * ((spare N).card:ℝ) + correction N <
      pairWave N 4 + 8 * Close86.gap N := by
  have h := B90N09.corrected hn
  rw [B90N09.spill_four hn] at h
  unfold Close91.limit correction Close86.gap
  linarith only [clean_balance hn he,h]

/-- The amount available for the other rows after recovering rank five.
The correction is confined to the wave branch. -/
def returned (N : ℕ) :=
  B90N11.allowance N + 18 * ((leftover N).card:ℝ) +
    max (9 * A90N09.refund N A90N09.edge)
      (38.521202517252485604 * H N - 2.25 * (pairWave N 4 - correction N))

theorem dominates (hn : threshold ≤ N) (he : Even N) :
    B90N11.returns N ≤ returned N := by
  unfold B90N11.returns returned
  exact add_le_add le_rfl (max_le_max le_rfl (by linarith only [correction_nn hn he]))

theorem row_margin (hn : threshold ≤ N) (he : Even N) :
    15.479871302515239263 * H N + returned N < A85N05.other N + 18 * Close86.gap N := by
  have hc := B90N11.count_lower hn he
  rw [A85N05.bill_eq hn] at hc
  have hs := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at hs
  have hw := B90N09.corrected hn
  rw [B90N09.spill_four hn] at hw
  unfold returned correction
  rw [add_max,add_max,max_lt_iff]
  constructor
  · linarith only [hc,hs,A90N09.bad_bound hn he]
  · linarith only [hc,hs,hw]

/-- Every counterexample would have to occupy this strict interval
for the original signed ledger, with no fee witness chosen externally. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    15.479871302515239263 * H N + returned N < A85N05.other N ∧
    A85N05.other N + 13.757232555689309035 * H N + 12 * A78N17.plus00 N < Budget64.S N ∧
    Close91.limit N + 4 * paid N Y + 8 * ((spare N).card:ℝ) + correction N < pairWave N 4 := by
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [row_margin hn he,hg],
    by linarith only [direct hn,clean_lower hn he,(paid_le hn).1,hd,P13.hpos (above hn)],
    by linarith only [wave_floor hn he,hg]⟩

#print axioms clean_balance
#print axioms correction_nn
#print axioms dominates
#print axioms forced

end Clean

#print axioms clean_lower
#print axioms ticket
#print axioms direct
#print axioms other_upper
#print axioms fee_bound

#print axioms pure_slack
#print axioms slack
#print axioms signed
#print axioms positive
#print axioms rows
end Article169.A92N11
