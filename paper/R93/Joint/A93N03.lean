import Pooled92

/-! First-moment majorants for the wide-radius third moment.  The intercept
is integrated against the cube of the prime weight, separately for the
95-cell cover and its 36-cell prefix. The two layers have different
slopes. Their linear size terms use the telescoping log moment bounds.
The original ordered quadratures and AP transfer are reused.

Here x = 0.499899 - (log p + log q + log r) / log N. After clearing
positive denominators, the two certificates use (0.238803 - x)(x - z)^2
with z = 0.161057 and 0.209259, respectively. Rounding leaves a
polynomial with nonnegative coefficients. The extra linear term costs
3 M^2 T in the ordered sum, where M is the mass and T its first moment. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A93N03
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17

open private Article169.B90N06.Delay.ordinary_le from B90N06
open private Article169.R66A10.F Article169.R66A10.c Article169.R66A10.f_nonneg
  Article169.R66A10.axis Article169.R66A10.major Article169.R66A10.integrated
  Article169.R66A10.coverAll from R66A10
open private Article169.R71A11.numeric_refined from R71A11
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ}

open private Article169.TripleGrid74.F Article169.TripleGrid74.c Article169.TripleGrid74.integrated Article169.TripleGrid74.cover000
  Article169.TripleGrid74.numeric000 Article169.TripleGrid74.axis from TripleGrid74Core
open private Article169.TripleGrid74.rows from TripleGrid74
open private Article169.BN17.first_sub from Route58.N17

open A92N11 (main err rad price_le)
open private Article169.R66A10.Cover Article169.R66A10.cover000
  Article169.R66A10.width Article169.R66A10.tile Article169.R66A10.tile_nonneg
  Article169.R66A10.tile_upper from R66A10

private theorem mass {S : Finset ℕ} {n : ℕ} (hn : threshold ≤ N)
    (hs : Article169.R66A10.Cover N S n) :
    (∑ p ∈ S, Z13.a p) ≤ ((∑ i ∈ range n, Article169.R66A10.width i : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ Article169.R66A10.tile N i then Z13.a p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then Z13.a p else 0)
        (fun i _ ↦ ite_nonneg (Article169.BN17.ap_nonneg (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← sum_filter]
      refine le_trans ?_ (Article169.R66A10.tile_upper hn ((mem_range.mp hi).trans_le hs.1))
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun _ hp _ ↦ Article169.R66A10.tile_nonneg hp)

open private Article169.R66A10.edge Article169.R66A10.moment from R66A10

private def w (N p : ℕ) := V04.size N p * Z13.a p

private theorem w_nn (N p : ℕ) : 0 ≤ w N p := by
  unfold w V04.size Z13.a
  by_cases h : p = 0
  · simp [h]
  exact mul_nonneg (div_nonneg (log_natCast_nonneg p) (log_natCast_nonneg N))
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))

private theorem moment {S : Finset ℕ} {n : ℕ} (hn : threshold ≤ N)
    (hs : Article169.R66A10.Cover N S n) :
    (∑ p ∈ S, w N p) ≤
      ((Article169.R66A10.edge n - Article169.R66A10.edge 0 + n / 10^12 : ℚ) : ℝ) := by
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ Article169.R66A10.tile N i then w N p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then w N p else 0)
        (fun i _ ↦ ite_nonneg (w_nn N p) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ ∑ i ∈ range n, ((Article169.R66A10.edge (i+1):ℝ) - Article169.R66A10.edge i + 1/10^12) := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← sum_filter]
      have h := Article169.R66A10.moment hn ((mem_range.mp hi).trans_le hs.1)
      have hi' : (∑ p ∈ Article169.R66A10.tile N i, w N p) ≤
          (Article169.R66A10.edge (i+1):ℝ) - Article169.R66A10.edge i + 1/10^12 := by
        simp only [w,V04.size,Z13.a,mul_one_div]
        exact h
      refine le_trans ?_ hi'
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p _ _ ↦ w_nn N p)
    _ = _ := by
      rw [sum_add_distrib,sum_range_sub (fun i => (Article169.R66A10.edge i:ℝ)),sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring

private def Line (k b c : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 0.238803 →
    3.56214483598042 * ordinary / (x + 0.000000999999) + 1/10^14 ≤
      k * (3.5621452 * ordinary / x + 1/10^12) + (b + c * (0.499899 - x))

private theorem all_line : Line 0.99998329249663417 0.00000305386613678 0.00005004779063605 := by
  intro x hx hu
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.99998329249663417 * (3.5621452 * ordinary / x) + (0.00000305386613678 + 0.00005004779063605 * (0.499899 - x)) := by
    rw [← mul_div_assoc, div_add' _ _ _ hx.ne', div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x - 0.161057)), hx, sq_nonneg x]
  linarith only [h]

private theorem first_line : Line 0.99998615286429741 0.00000466708011784 0.00002964674868261 := by
  intro x hx hu
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.99998615286429741 * (3.5621452 * ordinary / x) + (0.00000466708011784 + 0.00002964674868261 * (0.499899 - x)) := by
    rw [← mul_div_assoc, div_add' _ _ _ hx.ne', div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x - 0.209259)), hx, sq_nonneg x]
  linarith only [h]

private theorem factor {k b c : ℝ} (hl : Line k b c) (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (rad N {p,q,r}) ≤
      k * Article169.R66A10.F (V04.size N p) (V04.size N q) (V04.size N r) + (b + c * (V04.size N p + V04.size N q + V04.size N r)) := by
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
  have eq : d = e + 0.000000999999 := by unfold d e; ring
  rw [eq] at hh
  have hu : e ≤ 0.238803 := by
    unfold e
    unfold ordinary at pl ql rl
    linarith only [pl,ql,rl]
  exact (hh.trans (hl e he hu)).trans_eq (by unfold e Article169.R66A10.F Article169.R66A10.c; ring)

private def weight (z : BG17.Triple) := Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

private theorem weight_sum (S : Finset ℕ) :
    (∑ z ∈ S ×ˢ S ×ˢ S, weight z) = (∑ p ∈ S, Z13.a p)^3 := by
  simp only [sum_product,weight,pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
  ring

private def wm (N : ℕ) (z : BG17.Triple) :=
  w N z.1 * Z13.a z.2.1 * Z13.a z.2.2 +
  Z13.a z.1 * w N z.2.1 * Z13.a z.2.2 +
  Z13.a z.1 * Z13.a z.2.1 * w N z.2.2

private theorem wm_sum (N : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S ×ˢ S ×ˢ S, wm N z) = 3 * (∑ p ∈ S, w N p) * (∑ p ∈ S, Z13.a p)^2 := by
  simp only [sum_product,wm,sum_add_distrib,← mul_sum,← sum_mul]
  ring

private theorem lift_price (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ early N) {K k b c m t : ℝ}
    (hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * K)
    (hm : (∑ p ∈ S, Z13.a p) ≤ m)
    (ht : (∑ p ∈ S, w N p) ≤ t)
    (hl : Line k b c) (hk : 0 ≤ k) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∑ t ∈ S.powersetCard 3, main N t) ≤
      (k * K + (b * m^3 + c * (3 * t * m^2)) / 6) * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hx : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S,
      0 ≤ X * (k * Article169.R66A10.major N z + (b * weight z + c * wm N z)) := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs ht)
    exact mul_nonneg hx (add_nonneg (mul_nonneg hk (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.R66A10.f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr)))
      (add_nonneg (mul_nonneg hb (mul_nonneg (mul_nonneg (a p hp) (a q hq)) (a r hr)))
        (mul_nonneg hc (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (w_nn N p) (a q hq)) (a r hr))
          (mul_nonneg (mul_nonneg (a p hp) (w_nn N q)) (a r hr)))
          (mul_nonneg (mul_nonneg (a p hp) (a q hq)) (w_nn N r))))))
  have h := BG17.ordered S (main N)
    (fun z => X * (k * Article169.R66A10.major N z + (b * weight z + c * wm N z))) hw
    (fun _ hp _ hq _ hr hpq hpr hqr => (price_le he (hs hp) (hs hq) (hs hr) hpq hpr hqr
      (factor hl hn (hs hp) (hs hq) (hs hr) hpq hpr hqr)).trans_eq
        (by unfold X Article169.R66A10.major weight wm w; ring))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,weight_sum,wm_sum] at h
  have hm3 := pow_le_pow_left₀ (sum_nonneg fun _ hp => Article169.BN17.ap_nonneg (hs hp)) hm 3
  have hm2 := pow_le_pow_left₀ (sum_nonneg fun _ hp => Article169.BN17.ap_nonneg (hs hp)) hm 2
  have hw0 := sum_nonneg (s := S) fun p _ => w_nn N p
  have ht0 := hw0.trans ht
  have hmt := mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)) hm2
    (sq_nonneg _) (by positivity)
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi hk)
      (add_le_add (mul_le_mul_of_nonneg_left hm3 hb) (mul_le_mul_of_nonneg_left hmt hc))) hx
  change _ ≤ _ * X
  linarith only [h,hu]

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, main N t) ≤
      0.0251639368090137895 * (T09.X N * Q11.density (small N ordinary)) := by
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
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.43528601247 := by
    have h : (∑ i ∈ range 95, Article169.R66A10.width i) ≤ 0.43528601247 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    exact (mass hn (Article169.R66A10.coverAll hn)).trans hu
  have ht : (∑ p ∈ S, w N p) ≤ 0.0474677981803 := by
    have h : Article169.R66A10.edge 95 - Article169.R66A10.edge 0 + (95:ℚ) / 10^12 ≤ 0.0474677981803 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    have hv := moment hn (Article169.R66A10.coverAll hn)
    push_cast at hv
    exact hv.trans hu
  refine (lift_price hn he (Article169.R66A10.coverAll hn).2.1 hi hm ht all_line
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

theorem first_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, main N t) ≤
      0.0016089114281264989 * (T09.X N * Q11.density (small N ordinary)) := by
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
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.18768216326 := by
    have h : (∑ i ∈ range 36, Article169.R66A10.width i) ≤ 0.18768216326 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    exact (mass hn (Article169.R66A10.cover000 hn)).trans hu
  have ht : (∑ p ∈ S, w N p) ≤ 0.0179677981213 := by
    have h : Article169.R66A10.edge 36 - Article169.R66A10.edge 0 + (36:ℚ) / 10^12 ≤ 0.0179677981213 := by decide +kernel
    have hu := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hu
    have hv := moment hn (Article169.R66A10.cover000 hn)
    push_cast at hv
    exact hv.trans hu
  refine (lift_price hn he (Article169.R66A10.cover000 hn).2.1 hi hm ht first_line
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

theorem slack (hn : threshold ≤ N) (he : Even N) :
    0.000001979063748422887 * H N + 0.000001979068650420908 * (H N/log N) ≤ A78N06.tripleSlack N := by
  have hh : (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.0251639368090137895 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [BG17.moments_eq hn]
    refine le_trans ?_ (add_le_add (main_bound hn he) (A92N11.error hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold A78N06.tripleSlack
  linarith only [hh,ht,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]


/-- The all-zero triples carry an additional coefficient in splitSaving.
This bounds the separate layer without spending the same credit twice. -/
theorem pure_slack (hn : threshold ≤ N) (he : Even N) :
    15.5470187 * (0.000000100049095652698 * H N + 0.000000100053997652598 * (H N/log N)) ≤ A86N17.splitSaving N := by
  have hu : (∑ t ∈ (J12a.band N 0).powersetCard 3, err N t) ≤ 4.902e-12 * H N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) (A92N11.error hn he)
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
  have hh : Base58.triples N ≤
      0.0016089114281264989 * (T09.X N * Q11.density (small N ordinary)) +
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
  unfold A86N17.splitSaving Next75A17.cap
  linarith only [hh,hy,hz,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.000013203604052443 * H N + 0.000013203709115526 * (H N/log N) + 23.3191542 * A78N17.plus00 N ≤ A86N17.saved N := by
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A86N17.saved
  linarith only [A86N17.rest_nn hn,hw,hs,A79N17.singleCredit_nonneg N,A86N17.pairCredit_nonneg N,
    slack hn he,A78N17.plus_nonneg N,pure_slack hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841549769099939179 * H N + 66.841549769249988389 * (H N / log N) +
      23.3191542 * A78N17.plus00 N < Budget64.S N := by
  linarith only [B90N11.signed hn he,saved hn he]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841549769099939179 * H N < Budget64.S N := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


open Angle Tables Pricing

/-- Increment relative to the entire R92 signed lower bound. -/
def gain (N : ℕ) :=
  0.000003623476756568 * H N + 0.000013203709115526 * (H N / log N)

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N := by
  have hp := P13.hpos (above hn)
  unfold gain
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed_gain (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Pooled92.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N := by
    unfold Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved gain
  linarith only [signed hn he,hp]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (Pooled92.fee N - gain N / H N / 18) ∧
      Budget64.rowFee N < Pooled92.fee N - gain N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : R - 18 * Pooled92.fee N < (Budget64.S N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [signed_gain hn he]
  rw [sub_div] at h
  have hs : Budget64.rowFee N < Pooled92.fee N - gain N / H N / 18 := by
    unfold Budget64.rowFee
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

/-- Keep the original edge fee and use the recovered mass exactly once. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Pooled92.cap N + gain N - Top.total N) / 18 <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (Pooled92.estimate_bounds hn he).2)
  unfold Pooled92.cap Pooled92.room
  linarith only [ht,signed_gain hn he,hu,Ledger65.balance hn false,hp]

theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      Pooled92.cap N + gain N < Top.total N := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith only [margin hn he,h])

#print axioms main_bound
#print axioms first_bound
#print axioms slack
#print axioms pure_slack
#print axioms signed
#print axioms positive
#print axioms gain_pos
#print axioms signed_gain
#print axioms rows
#print axioms margin
#print axioms obstruction
end Article169.A93N03
