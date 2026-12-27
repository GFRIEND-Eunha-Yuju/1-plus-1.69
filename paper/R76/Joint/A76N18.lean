import Count75
import Route60.Q16

/-! Two complementary labels outside the first-band anchor. Counts use
distinct prime divisors and the first occupied label wins ties. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6400000
open scoped Classical
namespace Article169.A76N18
open Finset Real Sift Filter Charge55 BQ16
open private Article169.BE11.lower_log Article169.BE11.band_error from Route56.E11
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.early from Route60.Q16
attribute [local irreducible] Mertens52.eps
variable {N i j p : ℕ}

section Singles
open Kernel53 Ideal53 Prime55 GoldbachBelowTwo.Sieve BE11
private theorem kernel (hn : threshold ≤ N) {s a b : ℝ}
    (hu : ordinary ≤ BD15.power i) (hs : BD15.power i = ordinary * s)
    (hl : 2 ≤ s) (ha : a ≤ log (s-1)) (ha' : 0 ≤ a)
    (hb : s * (b + 0.000001) ≤ 3.562144 * a) :
    b ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have ht : log (Kernel53.level N ordinary ((N:ℝ)^BD15.power i)) /
      log (Core53.z N ordinary) = s := by
    rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le hu),
      log_rpow hp,log_rpow hp,div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne',hs]
    ring
  have h := (mul_le_mul Article169.BG08.constant_lower ha ha' cBuchstab_pos.le).trans
    (Article169.BE11.lower_log hl)
  have h' : b + 0.000001 ≤ buchstabf cBuchstab s :=
    (mul_le_mul_iff_right₀ (by linarith only [hl] : 0 < s)).mp (hb.trans h)
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ht]
  linarith only [h',Positive54.eps_small]

private theorem one_factor (hn : threshold ≤ N) :
    0.990329 ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 1) := by
  have hl : 1.2151454 ≤ log (4.37078451 - 1) := by
    rw [le_log_iff_exp_le (by norm_num),show (1.2151454:ℝ) = (2:ℕ)*0.6075727 by norm_num,exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  exact kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
    (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
    (by norm_num) hl (by norm_num) (by norm_num)

private theorem two_factor (hn : threshold ≤ N) :
    0.986453 ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 2) := by
  have hl : 1.1626614 ≤ log (4.19843451 - 1) := by
    rw [le_log_iff_exp_le (by norm_num),show (1.1626614:ℝ) = (2:ℕ)*0.5813307 by norm_num,exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  exact kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
    (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
    (by norm_num) hl (by norm_num) (by norm_num)

private theorem single_lower (hn : threshold ≤ N) (he : Even N) (hi : i < 16)
    {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hf : c ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i))
    (hm : w ≤ ∑ p ∈ J12a.band N i, 1/((p:ℝ)-1)) :
    c * w * base N - 3 * totalErr N ≤ J12a.bandCount N i := by
  let D := fun d => if d ∈ J12a.band N i then (N:ℝ)^BD15.power i else (N:ℝ)^(0.20539:ℝ)
  have ha : admissible N D := by
    intro d hd
    unfold D
    split
    · exact BD15.support hn hi (by assumption)
    · exact admissible_fixed hn d hd
  let err := fun d => |test false N d ordinary (D d) (realAP N) -
      price false N d ordinary (D d) (T09.X N)|
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f:=err) hs
    (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he D ha)
  have hp := (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : c * w * base N ≤
      (base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i)) *
        (∑ d ∈ J12a.band N i, 1/((d:ℝ)-1)) := by
    rw [mul_comm _ (base N),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf hp) hm
      hw (mul_nonneg hp (hc.trans hf))
  rw [Band55.count_band]
  refine (sub_le_sub hx herr).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) d (D d)).1
  have pr := (facts hn (hs hd)).1
  have heq : price false N d ordinary (D d) (T09.X N) =
      base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power i) * (1/((d:ℝ)-1)) := by
    rw [price, Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,base,
      show D d = (N:ℝ)^BD15.power i from ite_eq_left hd]
    ring
  rw [← heq]
  unfold err
  linarith only [neg_le_abs (test false N d ordinary (D d) (realAP N) -
    price false N d ordinary (D d) (T09.X N))]

theorem label1 (hn : threshold ≤ N) (he : Even N) :
    0.990329 * 0.129356020 * base N - 3 * totalErr N ≤ J12a.bandCount N 1 :=
  single_lower hn he (by decide) (by norm_num) (by norm_num) (one_factor hn) (BD11.band1 hn)

theorem label2 (hn : threshold ≤ N) (he : Even N) :
    0.986453 * 0.118247826 * base N - 3 * totalErr N ≤ J12a.bandCount N 2 :=
  single_lower hn he (by decide) (by norm_num) (by norm_num) (two_factor hn) (BD11.band2 hn)
end Singles
#print axioms label1
#print axioms label2

open private Article169.BE07.cap_nonneg from Route56.E07

private def pairCost (i j : ℕ) : ℚ := BE07.cap i j * BL09.width i * BL09.width j

private theorem base_nn (N : ℕ) (he : Even N) : 0 ≤ BE11.base N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem upper (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ Duo55.duo N) {c : ℝ} (_hc : 0 ≤ c)
    (hf : ∀ t ∈ S, Kernel53.factor true N ordinary (BE07.radius N t) ≤ c) :
    (∑ t ∈ S, Article169.BQ16.acts N t) ≤ BE11.base N * c *
      (∑ t ∈ S, 1 / ((modulus t).totient:ℝ)) + 3 * totalErr N := by
  let err (t : Finset ℕ) :=
    |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have herr : (∑ t ∈ S, err t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht => BD08.fits_some hn (hs ht))
      (fun _ ht => BE07.support hn (hs ht)) true (by norm_num)
      (fun _ _ => BL04.beta hn he _)
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h : Article169.BQ16.acts N t ≤
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N) + err t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf t ht) (base_nn N he))
    (by positivity : 0 ≤ 1/((modulus t).totient:ℝ)))
  exact le_of_eq (by unfold Ideal53.price BE11.base; ring)

private theorem mass_nonneg (hn : threshold ≤ N) (_hi : i < 3) :
    0 ≤ Z10.mass (J12a.band N i) := by
  refine sum_nonneg fun q hq => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
  exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le

private theorem cross_upper (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    cross N i j ≤ (pairCost i j:ℝ) * BE11.base N + 3 * totalErr N := by
  rw [Article169.BQ16.cross_eq hi hj hne N]
  have hc := Article169.BE07.cap_nonneg hi hj
  refine le_trans (upper hn he ?_ hc ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact Article169.BQ16.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ16.early hj hq
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact BE07.factor hn hi hj hp hq (Article169.BQ16.apart hne hp hq)
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 : Z10.mass (J12a.band N j) ≤ (BL09.width j:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h := mul_le_mul h1 h2 (mass_nonneg hn hj) ((mass_nonneg hn hi).trans h1)
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h)
      (mul_nonneg (base_nn N he) hc)) (le_of_eq (by unfold pairCost; push_cast; ring))
    rw [← BD11.cross N hne]
    refine le_of_eq (sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_)
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]

private theorem diag_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    diag N i ≤ (pairCost i i:ℝ) / 2 * BE11.base N + 3 * totalErr N := by
  rw [Article169.BQ16.diag_eq N hi]
  have hc := Article169.BE07.cap_nonneg hi hi
  refine le_trans (upper hn he ?_ hc ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun p hp => Article169.BQ16.early hi (hs hp),hc'⟩
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc'
    exact BE07.factor hn hi hi (hs (mem_insert_self _ _))
      (hs (mem_insert_of_mem (mem_singleton_self _))) hpq
  · have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 := (BD11.layers (J12a.band N i) (fun q hq =>
      (Prime55.facts hn (mem_filter.mp hq).1).1)).2
    have hh : Z10.layer (J12a.band N i) 2 ≤ (BL09.width i:ℝ)^2 / 2 := by
      have h3 : 0 ≤ ∑ p ∈ J12a.band N i, (1/((p:ℝ)-1))^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      linarith only [h2,h3,pow_le_pow_left₀ (mass_nonneg hn hi) h1 2]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (base_nn N he) hc)).trans_eq
      (by unfold pairCost; push_cast; ring)

open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BN16.length_le from Route58.N16

/-- Count each occupied complement once, under its first label in {1,2}. -/
def rows (N i : ℕ) := (V20.survivors N).filter fun p =>
  countAt N p 0 = 0 ∧ (if i = 1 then 0 else countAt N p 1) = 0 ∧ 0 < countAt N p i

theorem rows_one (N p : ℕ) :
    p ∈ rows N 1 ↔ p ∈ V20.survivors N ∧
      (V20.low N (N-p)).count 0 = 0 ∧ 0 < (V20.low N (N-p)).count 1 := by
  simp only [rows,mem_filter,ite_true,true_and]
  apply and_congr_right
  intro hp
  rw [countAt,countAt,BN01.band_card hp (by decide),BN01.band_card hp (by decide)]

private theorem counts (N i : ℕ) :
    J12a.bandCount N i = ∑ p ∈ V20.survivors N, (countAt N p i:ℝ) := by
  rw [BL14.bandCount_eq]
  exact sum_congr rfl fun p _ => by rw [BL14.hits,sum_boole,countAt]

private theorem charge {z x y : ℕ} (hz : z + x ≤ 11) :
    (x:ℝ) + 0.2 * (x * ((z.choose 2):ℝ)) ≤
      (if z = 0 ∧ y = 0 ∧ 0 < x then (1:ℝ) else 0) +
      (x.choose 2:ℝ) + (z:ℝ)*x + (y:ℝ)*x := by
  by_cases h : x = 0
  · simp [h]
  have hx : 0 < x := Nat.pos_of_ne_zero h
  by_cases h0 : z = 0
  · subst z
    by_cases hy : y = 0
    · subst y
      have hk : x ≤ 1 + x.choose 2 := by
        cases x with
        | zero => omega
        | succ n => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega
      simpa [hx] using (show (x:ℝ) ≤ 1 + (x.choose 2:ℝ) by exact_mod_cast hk)
    · have hy' : (1:ℝ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
      simp [hy]
      nlinarith only [mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg x : (0:ℝ) ≤ x),
        (Nat.cast_nonneg (x.choose 2) : (0:ℝ) ≤ x.choose 2)]
  have h1 : 1 ≤ z := by omega
  have h2 : z ≤ 10 := by omega
  have hh : (1:ℝ) + 0.2*(z.choose 2:ℝ) ≤ z := by
    interval_cases z <;> norm_num [Nat.choose]
  rw [ite_eq_right (by simp [h0])]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg x : (0:ℝ) ≤ x),
    (Nat.cast_nonneg (x.choose 2) : (0:ℝ) ≤ x.choose 2),
    mul_nonneg (Nat.cast_nonneg y) (Nat.cast_nonneg x) (α := ℝ)]

private theorem rows_ineq (N i : ℕ) (hi : i = 1 ∨ i = 2) :
    J12a.bandCount N i + 0.2 * Fine66.tri N i 0 ≤
      ((rows N i).card:ℝ) + diag N i + cross N 0 i +
        (if i = 1 then 0 else cross N 1 i) := by
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      countAt N p 0 + countAt N p i ≤ 11 := by
    have ha := BQ07.a_add_b hp
    rw [Article169.BQ16.side_eq hp] at ha
    have hb : Base60.h N p ≤ 11 := (List.length_filter_le _ _).trans
      (Article169.BN16.length_le hp)
    change countAt N p 0 + (countAt N p 1 + countAt N p 2) = _ at ha
    rcases hi with rfl|rfl <;> omega
  have hw := sum_le_sum (s := V20.survivors N) fun p hp =>
    charge (y := if i = 1 then 0 else countAt N p 1) (h p hp)
  rw [counts]
  rcases hi with rfl|rfl <;>
    simpa only [rows,BQ16.diag,cross,Fine66.tri,ite_true,ite_false,show ¬ (2:ℕ) = 1 by decide,
      Nat.cast_zero,zero_mul,add_zero,sum_add_distrib,← mul_sum,sum_boole] using hw

private theorem missed (N : ℕ) :
    Base60.missed N = Fine66.tri N 1 0 + Fine66.tri N 2 0 := by
  rw [Base60.missed,Fine66.tri,Fine66.tri,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [Article169.BQ16.side_eq hp,Nat.cast_add,mul_add]
  change (↑((countAt N p 0).choose 2) : ℝ) * _ + (↑((countAt N p 0).choose 2) : ℝ) * _ = _
  ring

/-- The double zero-label hits give back one fifth of the mixed
triple incidence. No upper hypothesis on their multiplicities is used. -/
theorem one_raw (hn : threshold ≤ N) (he : Even N) :
    1.1691091633 * H N + 0.2 * Fine66.tri N 1 0 - 9 * totalErr N ≤
      ((rows N 1).card:ℝ) := by
  have h := rows_ineq N 1 (Or.inl rfl)
  rw [ite_eq_left rfl,add_zero] at h
  have hnum : (1.1691091633:ℚ) ≤
      12.9023388 * (0.990329 * 0.129356020 - pairCost 0 1 - pairCost 1 1 / 2) := by
    decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast at hc
  have hb : 12.9023388 * H N ≤ BE11.base N := BG08.base_lower hn he
  linarith only [h,label1 hn he,cross_upper hn he (by decide : 0 < 3)
    (by decide : 1 < 3) (by decide),diag_upper hn he (by decide : 1 < 3),
    mul_le_mul_of_nonneg_right hc (base_nn N he),hb]

theorem two_raw (hn : threshold ≤ N) (he : Even N) :
    0.7940757747 * H N + 0.2 * Fine66.tri N 2 0 - 12 * totalErr N ≤
      ((rows N 2).card:ℝ) := by
  have h := rows_ineq N 2 (Or.inr rfl)
  rw [ite_eq_right (by decide : (2:ℕ) ≠ 1)] at h
  have hnum : (0.7940757747:ℚ) ≤
      12.9023388 * (0.986453 * 0.118247826 - pairCost 0 2 - pairCost 2 2 / 2 - pairCost 1 2) := by
    decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast at hc
  have hb : 12.9023388 * H N ≤ BE11.base N := BG08.base_lower hn he
  linarith only [h,label2 hn he,cross_upper hn he (by decide : 0 < 3)
    (by decide : 2 < 3) (by decide),diag_upper hn he (by decide : 2 < 3),
    cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    mul_le_mul_of_nonneg_right hc (base_nn N he),hb]

theorem first (hn : threshold ≤ N) (he : Even N) :
    1.17098181274159 * H N - 9.6 * totalErr N ≤ ((rows N 1).card:ℝ) := by
  linarith only [one_raw hn he,Moment75.mixed_lower hn he]

theorem disjoint (N : ℕ) : Disjoint (rows N 1) (rows N 2) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h := (mem_filter.mp hp).2.2.2
  have h' := (mem_filter.mp hq).2.2.1
  rw [ite_eq_right (by decide : (2:ℕ) ≠ 1)] at h'
  exact h.ne' h'

def both (N : ℕ) := rows N 1 ∪ rows N 2

theorem projected (hn : threshold ≤ N) (he : Even N) :
    1.965641468 * H N - 21.6 * totalErr N ≤ ((both N).card:ℝ) := by
  rw [both,card_union_of_disjoint (disjoint N),Nat.cast_add]
  linarith only [one_raw hn he,two_raw hn he,missed N,R71A12.mixed_lower hn he]
#print axioms first
#print axioms projected

open private Article169.Next75A18.limits from Next75A18
/-- Keep only one or two hits in bands 1 and 2 together. Higher
multiplicities already have nonpositive second-order weight. -/
def narrow (N : ℕ) := (V20.survivors N).filter fun p =>
  Base60.a N p = 0 ∧ 1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2
def clean (N : ℕ) := narrow N ∩ Base57.clean N
def short (N : ℕ) := (clean N).filter fun p => (N-p).primeFactorsList.length < 3
def long (N : ℕ) := (clean N).filter fun p => 3 ≤ (N-p).primeFactorsList.length

theorem narrow_subset (N : ℕ) : narrow N ⊆ both N := by
  intro p hp
  obtain ⟨hv,ha,hb,_⟩ := mem_filter.mp hp
  rw [Article169.BQ16.side_eq hv] at hb
  by_cases h : 0 < countAt N p 1
  · exact mem_union_left _ (mem_filter.mpr ⟨hv,ha,by simp,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hv,ha,by simp; omega,by omega⟩)

def index : ℝ := 0.155401512

theorem structure_short (hn : threshold ≤ N) (hp : p ∈ short N) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ N-p = r*q ∧
      (r ∈ J12a.band N 1 ∨ r ∈ J12a.band N 2) ∧
      0.105 ≤ V04.size N r ∧ V04.size N r < 0.1345 ∧
      1 - 1 / 18384000 - 0.1345 < V04.size N q ∧
      Base57.score N p = V04.size N r - 0.1165 := by
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  obtain ⟨hm',hc⟩ := mem_inter.mp hs
  obtain ⟨hv,_,hb,_⟩ := mem_filter.mp hm'
  rw [Article169.BQ16.side_eq hv] at hb
  obtain ⟨i,hi,hh⟩ : ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ 0 < countAt N p i := by
    by_cases h : 0 < countAt N p 1
    · exact ⟨1,Or.inl rfl,h⟩
    exact ⟨2,Or.inr rfl,by omega⟩
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hband,hd⟩ := mem_filter.mp hr
  have hem : r ∈ J12a.band N 1 ∨ r ∈ J12a.band N 2 := by
    rcases hi with rfl|rfl
    · exact Or.inl hband
    · exact Or.inr hband
  have hu : 0.105 ≤ V04.size N r ∧ V04.size N r < 0.1345 := by
    have h := Article169.Next75A18.limits hn (show i < 16 by omega) hband
    rcases hi with rfl|rfl <;> norm_num [Range52.edge,Tables.edges,List.getD] at h <;>
      constructor <;> linarith only [h]
  have hg := Band59.cut hn hc
  have hfact := Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp hv).2
  have hm : r ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨(Prime55.facts hn (mem_filter.mp hband).1).1,hd,Nat.sub_ne_zero_of_lt hfact.2.1⟩
  have hsq := hfact.2.2.2.2
  obtain ⟨hcard,hlog⟩ := BG19.clean_sizes hc
  have hc2 : (N-p).primeFactors.card = 2 := by
    by_contra h
    have eq : (N-p).primeFactors = {r} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [card_singleton]; omega)).symm
    rw [eq,sum_singleton] at hlog
    linarith only [hg,hlog,hu.2]
  have he : ((N-p).primeFactors.erase r).card = 1 := by rw [card_erase_of_mem hm,hc2]
  obtain ⟨q,hq⟩ := card_eq_one.mp he
  have hq' := mem_erase.mp (show q ∈ (N-p).primeFactors.erase r by simp [hq])
  have eq : (N-p).primeFactors = {r,q} := by rw [← insert_erase hm,hq]
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [eq,prod_insert (by simp [hq'.1.symm]),prod_singleton] at hprod
  rw [eq,sum_insert (by simp [hq'.1.symm]),sum_singleton] at hlog
  have hbig : 1 - 1 / 18384000 - 0.1345 < V04.size N q := by linarith only [hlog,hu.2,hg]
  refine ⟨r,q,Nat.prime_of_mem_primeFactors hm,Nat.prime_of_mem_primeFactors hq'.2,
    hprod.symm,hem,hu.1,hu.2,hbig,?_⟩
  have hpay : Base57.pay N q = 0 := max_eq_left (by unfold Base57.y; linarith only [hbig])
  have hrpay : Base57.pay N r = 0.2945 - V04.size N r :=
    max_eq_right (by unfold Base57.y; linarith only [hu.2])
  rw [Base57.score,Base57.cost,eq,sum_insert (by simp [hq'.1.symm]),sum_singleton,hpay,hrpay]
  ring

private theorem fits (hn : threshold ≤ N) (hp : p ∈ short N) {b : ℝ} (hb : index ≤ b) :
    p ∈ (primes N).filter fun p => Fits b (N-p) := by
  obtain ⟨r,q,hpr,hpq,he,_,_,hr,hq,_⟩ := structure_short hn hp
  have hc := (mem_inter.mp (mem_filter.mp hp).1).2
  have hv := (mem_sdiff.mp (mem_inter.mp hc).2).1
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 : (0:ℝ) < r := by exact_mod_cast hpr.pos
  have h2 : (1:ℝ) ≤ q := by exact_mod_cast hpq.one_le
  have h3 := zero_lt_one.trans_le h2
  rw [V04.size,div_lt_iff₀ hl] at hr
  rw [V04.size,lt_div_iff₀ hl] at hq
  have hrq : (r:ℝ) < q := (log_lt_log_iff h1 h3).mp (by linarith only [hr,hq,hl])
  refine mem_filter.mpr ⟨hv,Or.inr ⟨r,q,hpr,hpq,by exact_mod_cast hrq.le,he,
    le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2 hb)⟩⟩
  apply (log_le_log_iff h1 (rpow_pos_of_pos h3 _)).mp
  rw [log_rpow h3,index]
  linarith only [hr,hq,hl]

theorem lower_count (hn : threshold ≤ N) {b : ℝ} (hb : index ≤ b) :
    (Band59.short N).card + (short N).card ≤ D b N := by
  have hd : Disjoint (Band59.short N) (short N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h1 : (Anchor57.start N p).card = 1 := (mem_filter.mp (mem_filter.mp hp).1).2
    have h0 : (Anchor57.start N p).card = 0 :=
      (mem_filter.mp (mem_inter.mp (mem_filter.mp hq).1).1).2.1
    omega
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  rcases mem_union.mp hp with h|h
  · have hv := (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp h).1).1).2).1
    obtain ⟨r,q,hpr,hpq,he,hrq,hi⟩ := Band59.strict hn h
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast hpq.one_le
    have he' : Band59.index ≤ b := le_trans (by norm_num [Band59.index,index]) hb
    exact mem_filter.mpr ⟨hv,Or.inr ⟨r,q,hpr,hpq,hrq.le,by omega,
      hi.le.trans (Real.rpow_le_rpow_of_exponent_le h1 he')⟩⟩
  · exact fits hn h hb
#print axioms lower_count

private theorem truncate {z x : ℕ} (hz : z + x ≤ 11) :
    (x:ℝ) + 0.2 * ((z.choose 2:ℝ) * x) ≤
      (if z = 0 ∧ 1 ≤ x ∧ x ≤ 2 then (1:ℝ) else 0) +
      (x.choose 2:ℝ) + (z:ℝ)*x := by
  by_cases ht : z = 0 ∧ 3 ≤ x
  · obtain ⟨rfl,hl⟩ := ht
    have hu : x ≤ 11 := by omega
    interval_cases x <;> norm_num [Nat.choose]
  have hh := charge (y := 0) hz
  simp only [show (z = 0 ∧ 1 ≤ x ∧ x ≤ 2) = (z = 0 ∧ 0 = (0:ℕ) ∧ 0 < x) by
    apply propext; omega]
  simpa only [Nat.cast_zero,zero_mul,add_zero,mul_comm (x:ℝ) (↑(z.choose 2):ℝ)] using hh

private theorem narrow_ineq (N : ℕ) :
    J12a.bandCount N 1 + J12a.bandCount N 2 + 0.2 * Base60.missed N ≤
      ((narrow N).card:ℝ) + Base60.sidePairs N + Base60.mixed N := by
  have h : J12a.bandCount N 1 + J12a.bandCount N 2 =
      ∑ p ∈ V20.survivors N, (Base60.b N p : ℝ) := by
    rw [counts,counts,← sum_add_distrib]
    exact sum_congr rfl fun p hp => by rw [Article169.BQ16.side_eq hp,Nat.cast_add]
  have ht (p : ℕ) (hp : p ∈ V20.survivors N) : Base60.a N p + Base60.b N p ≤ 11 := by
    rw [BQ07.a_add_b hp]
    exact (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  rw [h]
  have hw := sum_le_sum (s := V20.survivors N) fun p hp => truncate (ht p hp)
  simpa only [Base60.missed,Base60.sidePairs,Base60.mixed,narrow,
    sum_add_distrib,← mul_sum,sum_boole] using hw

theorem narrow_lower (hn : threshold ≤ N) (he : Even N) :
    1.965641468 * H N - 21.6 * totalErr N ≤ ((narrow N).card:ℝ) := by
  have h := narrow_ineq N
  rw [BQ16.sidePairs_eq,BQ16.mixed_eq] at h
  have hnum : (1.963184938:ℚ) ≤ 12.9023388 *
      (0.990329 * 0.129356020 + 0.986453 * 0.118247826 - pairCost 0 1 - pairCost 0 2 -
      pairCost 1 1 / 2 - pairCost 2 2 / 2 - pairCost 1 2) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast at hc
  have hb : 12.9023388 * H N ≤ BE11.base N := BG08.base_lower hn he
  linarith only [h,label1 hn he,label2 hn he,
    cross_upper hn he (by decide : 0 < 3) (by decide : 1 < 3) (by decide),
    cross_upper hn he (by decide : 0 < 3) (by decide : 2 < 3) (by decide),
    cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    diag_upper hn he (by decide : 1 < 3),diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (base_nn N he),hb,R71A12.mixed_lower hn he]

theorem short_lower (hn : threshold ≤ N) (he : Even N) :
    1.965641467999999 * H N - 21.6 * totalErr N - (long N).card ≤ ((short N).card:ℝ) := by
  have hs : narrow N ⊆ clean N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hc⟩)
  have h : (narrow N).card ≤ (clean N).card + (V20.survivors N \ Base57.clean N).card :=
    (card_le_card hs).trans (card_union_le _ _)
  have hu : (clean N).card ≤ (short N).card + (long N).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    rcases lt_or_ge (N-p).primeFactorsList.length 3 with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hi⟩)
  have hv : ((narrow N).card:ℝ) ≤ (short N).card + ((long N).card:ℝ) +
      ((V20.survivors N \ Base57.clean N).card:ℝ) := by exact_mod_cast (show
        (narrow N).card ≤ (short N).card + (long N).card +
          (V20.survivors N \ Base57.clean N).card by omega)
  linarith only [hv,narrow_lower hn he,BN09.exceptional_card hn,P13.hpos (above hn)]

#print axioms short_lower

/-- On the printed range, combine the two disjoint short sets
before invoking the integer count. The cost of long complements
is confined to clean zero-free rows with one or two 1/2 hits. -/
def pending (N : ℕ) := Count75.cost N + ((long N).card:ℝ)

theorem combined (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : index ≤ b) :
    2.5940844058743797 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 30.6) * totalErr N - pending N < (D b N:ℝ) := by
  have hs : ((Band59.short N).card:ℝ) + ((short N).card:ℝ) ≤ (D b N:ℝ) := by
    exact_mod_cast lower_count hn hb
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold pending Count75.cost
  linarith only [hs,short_lower hn he,Rank75.before hn he,
    R71A13.triples_with_log_finer hn he,hq]

/-- The same count also supports the smaller exponent, with no rank-zero debit. -/
theorem complementary (hn : threshold ≤ N) (he : Even N) :
    1.965641467999999 * H N - 21.6 * totalErr N - (long N).card ≤ (D index N:ℝ) := by
  refine (short_lower hn he).trans (Nat.cast_le.mpr ?_)
  exact (Nat.le_add_left _ _).trans (lower_count hn le_rfl)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    1.17098181274158 * H N < ((rows N 1).card:ℝ) ∧
    1.965641467999998 * H N < ((narrow N).card:ℝ) ∧
    2.5940844058743796 * H N - pending N < (D index N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  exact ⟨by linarith only [first hn he,hu,hp],
    by linarith only [narrow_lower hn he,hu,hp],
    by linarith only [combined hn he le_rfl,hu,hp,
      div_nonneg hp.le (Real.log_natCast_nonneg N)]⟩

def Budget (N : ℕ) : Prop :=
  pending N + (32426499581/1195675000 + 30.6) * totalErr N ≤
    2.5940809666163797 * H N + 0.628453822193705 * (H N / Real.log N)

theorem statement_of_budget (h : ∀ N : ℕ, Even N → threshold ≤ N → Budget N) :
    Statement312 := by
  intro N he hn
  have hb := h N he hn
  unfold Budget at hb
  linarith only [hb,combined hn he (by norm_num [index,b170] : index ≤ b170)]

#print axioms structure_short
#print axioms narrow_lower
#print axioms combined
#print axioms complementary
#print axioms eventual
#print axioms statement_of_budget
end Article169.A76N18
