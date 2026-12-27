import Coupled69
import Route60.Q01
import Route60.Q03
import Route60.Q13
import Route60.Q04

/-! Lower sieve on the full mixed family 00i, i = 1,2. Each unordered pair
of anchors receives one mark outside band zero. Count the same mark in
the discarded normalized rows, where it cannot belong to either active rank. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R70A15
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open Base60 (other off missed)
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.apart
  Article169.BQ14.support Article169.BQ14.missed_main Article169.BQ14.mainSum
  Article169.BQ14.missed_eq Article169.BQ14.transpose from Route60.Q14
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BG17.fits from Route57.G17
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.eps
variable {N p r : ℕ} {t : Finset ℕ}

private def family (N : ℕ) :=
  (Article169.BQ14.rows (other N) (J12a.band N 0)).image Article169.BQ14.pack

private theorem subset (N : ℕ) : family N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support (Article169.BQ14.side_sub N) (Article169.BQ14.first N)
    (Article169.BQ14.apart N).symm

private theorem reciprocal (hn : threshold ≤ N) :
    0.00436087244933 ≤ ∑ t ∈ family N, 1 / ((modulus t).totient : ℝ) := by
  have hd := (Article169.BQ14.apart N).symm
  have hm : 0.247603846 ≤ Z10.mass (other N) := by
    have dis : Disjoint (J12a.band N 1) (J12a.band N 2) := by
      refine disjoint_left.mpr fun q h₁ h₂ ↦ ?_
      exact (by decide : (1:ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    rw [Article169.BQ01.other_eq,Z10.mass,sum_union dis]
    linarith only [BD11.band1 hn,BD11.band2 hn]
  refine le_trans (by norm_num : (0.00436087244933:ℝ) ≤ 0.247603846 * 0.0176122969)
    ((mul_le_mul hm (BD11.pair00 hn) (by norm_num) (by linarith only [hm])).trans_eq ?_)
  rw [family,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (mem_sdiff.mp hq).1
  have sub := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (sub h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (Article169.BQ14.first N (sub ha)))).mpr (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

/-- The marked prime costs at least 0.105 in the exponent. -/
private theorem level_range (hn : threshold ≤ N) (ht : t ∈ family N) :
    let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
    0 < s ∧ s ≤ 2.5374 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have lo : (N:ℝ) ^ (0.105 + ordinary * 2) ≤ (modulus t:ℝ) := by
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have nq : q ∉ u := fun h ↦ disjoint_left.mp (Article169.BQ14.apart N) (hs h) hq
    have ql : (N:ℝ) ^ (0.105:ℝ) ≤ q := by
      obtain ⟨he,hnq⟩ := mem_sdiff.mp hq
      have hv : Tables.level N q ≠ 0 := fun e ↦ hnq (mem_filter.mpr ⟨(mem_filter.mp he).1,e⟩)
      rw [ne_eq,Q01.level_zero_iff] at hv
      change ¬ V04.size N q < 21/200 at hv
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast (BD05.early_prime N q he).pos
      rw [← log_le_log_iff (by positivity) hq0,log_rpow h0]
      exact (le_div_iff₀ (log_pos hN)).mp (by norm_num [V04.size] at hv ⊢; exact hv)
    change _ ≤ (modulus (insert q u):ℝ)
    rw [modulus,prod_insert nq,Nat.cast_mul,rpow_add h0]
    refine mul_le_mul ql ?_ (by positivity) (by positivity)
    rw [show (2:ℝ) = (u.card:ℝ) by rw [hc]; norm_num,
      Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    exact Nat.ceil_le.mp (F18.mem_late.mp (mem_filter.mp (mem_filter.mp (hs hq)).1).1).2.1
  have hm : 0 < (modulus t:ℝ) := lt_of_lt_of_le (by positivity) lo
  have right : Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ) ^ (0.499899 - (0.105 + ordinary * 2)) := by
    apply le_of_mul_le_mul_left _ hm
    refine (BG17.support hn (subset N ht)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← rpow_add h0,add_sub_cancel]
  have hZ : 0 < ordinary * log N := mul_pos (by norm_num [ordinary]) (log_pos hN)
  have left : (N:ℝ) ^ ordinary ≤ Kernel53.level N ordinary (BE07.radius N t) := le_max_left _ _
  have ha := log_le_log (by positivity) left
  have hb := log_le_log (lt_of_lt_of_le (by positivity) left) right
  rw [log_rpow h0] at ha hb
  dsimp only [Core53.z]
  rw [log_rpow h0,div_le_iff₀ hZ]
  refine ⟨div_pos (hZ.trans_le ha) hZ,?_⟩
  unfold ordinary at hb hZ ⊢
  linarith only [hb,hZ]

private theorem chord {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 2.5374) :
    0.8 * s - 1.6 ≤ log (s-1) := by
  have he : 0.42992 ≤ log (1.5374:ℝ) := by
    let x := (0.5374:ℝ) / 2.5374
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 1.5374 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  let a := (s-2)/0.5374
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hb : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.5374)).mpr (by linarith only [hu])
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1.5374:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [show a * 1.5374 + (1-a) * 1 = s-1 by unfold a; ring] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he ha).trans h)
  unfold a
  exact le_of_eq (by ring)

private theorem dual {s : ℝ} (hs : 0 < s) (hu : s ≤ 2.5374) :
    2.8497152 ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps +
      1.6 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  rw [buchstabF_on_zero_three _ hs (by linarith only [hu])]
  suffices h : 2.8497152 ≤ buchstabf cBuchstab s + 1.6 * (cBuchstab / s) by
    linarith only [h,hp]
  by_cases hl : 2 ≤ s
  · rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),← mul_div_assoc,← add_div,
      le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left (chord hl hu) cBuchstab_pos.le,
      mul_le_mul_of_nonneg_right Article169.BG08.constant_lower hs.le]
  · rw [buchstabf_le_two _ (le_of_not_ge hl),zero_add,← mul_div_assoc,le_div_iff₀ hs]
    linarith only [hl,Article169.BG08.constant_lower]

private theorem prices (hn : threshold ≤ N) (he : Even N) :
    0.0122826318017 * H N ≤ ∑ t ∈ family N, Dual69.lowerPrice N t := by
  have hprice : 2.8497152 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ family N, 1 / ((modulus t).totient : ℝ)) ≤
      (∑ t ∈ family N, Dual69.lowerPrice N t) + 1.6 * ∑ t ∈ family N, BG17.main N t := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 2.8497152 ≤ Kernel53.factor false N ordinary (BE07.radius N t) +
        1.6 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      obtain ⟨hl,hu⟩ := level_range hn ht
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
      exact dual hl hu
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.8497152) hx)
  have hu : (∑ t ∈ family N, BG17.main N t) ≤ 0.092536179463 * H N :=
    Article169.BQ14.missed_main hn he
  linarith only [h,hprice,hu,BG08.base_lower hn he,P13.hpos (above hn)]

/-- Both mixed bands are summed before applying the single distribution error budget. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.0122826318017 * H N - 3 * totalErr N ≤ missed N := by
  have herr : (∑ t ∈ family N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (subset N ht)
    exact ⟨l,hl⟩
  rw [Article169.BQ14.missed_eq hn,Article169.BQ14.transpose (Article169.BQ14.side_sub N)
    (Article169.BQ14.first N) (Article169.BQ14.apart N).symm]
  refine le_trans (sub_le_sub (prices hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

#print axioms mixed_lower

open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ13.off_split from Route60.Q13

/-- The same off-band divisor pays in every anchor row. -/
private theorem paid_rows (hp : p ∈ V20.survivors N) (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + 0.56537 * (Base60.b N p:ℝ) ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) (hi' : i < 3) :
      0.56537 * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have ho : q ∈ off N p := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.symm ▸ hi'⟩,hq0⟩,hd⟩
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hu,BQ03.off_size ho]) (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 3, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 3 ≤ 16)) (fun i _ _ ↦ pos i))
  rw [BQ01.card hp,Article169.BQ13.off_split,Nat.cast_add,mul_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide) (by decide),side 2 (by decide) (by decide)]

open private Article169.BQ04.low_floor from Route60.Q04

private theorem budget (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * Base60.b N p ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have hl : Base60.h N p ≤ (V20.low N (N-p)).length := List.length_filter_le _ _
  have ha : (V20.low N (N-p)).count 0 ≤ (V20.low N (N-p)).length := List.count_le_length
  unfold Base60.b Base60.a
  omega

/-- c is the value of a mixed mark. d is the deduction from the pre-existing
0.6 credit for an unordered triple of anchors. -/
private def Fits (c d : ℝ) : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 100*k + 120*b ≤ 1148 →
    c * ((k.choose 2 : ℝ) * b) + (0.6-d) * (k.choose 3 : ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + 0.56537 * b)

private theorem policies :
    Fits 0.303415 0 ∧ Fits 0.326399 0.00862 ∧ Fits 0.470071 0.13177 := by
  have h (k b : ℕ) (hk : 2 ≤ k) (hc : 100*k + 120*b ≤ 1148) :
      let w := (k.choose 2:ℝ) * b
      let t := (k.choose 3:ℝ)
      let v := (k:ℝ) * ((k:ℝ) - 2 + 0.56537 * b)
      0.303415 * w + (0.6-0) * t ≤ v ∧
      0.326399 * w + (0.6-0.00862) * t ≤ v ∧
      0.470071 * w + (0.6-0.13177) * t ≤ v := by
    have hk' : k ≤ 11 := by omega
    have hu : (b:ℝ) ≤ (((1148-100*k)/120:ℕ):ℝ) := by
      exact_mod_cast (show b ≤ (1148-100*k)/120 by omega)
    have hl : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
    interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
      (try norm_num [hu])
    all_goals
      have hr := (Nat.cast_le (α := ℝ)).mpr hu
      push_cast at hr
      split_ands <;> linarith only [hl,hr]
  exact ⟨fun k b hk hc ↦ (h k b hk hc).1,fun k b hk hc ↦ (h k b hk hc).2.1,
    fun k b hk hc ↦ (h k b hk hc).2.2⟩

private theorem point {c d : ℝ} (fit : Fits c d) (hn : threshold ≤ N)
    (hp : p ∈ Base57.clean N) :
    c * (((start N p).card.choose 2:ℝ) * Base60.b N p) ≤
      Recovery67.extra N p + d * ((start N p).card.choose 3:ℝ) := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [fit _ _ hk (budget hv),hi,h]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (show (start N p).card < 3 by omega),Nat.cast_zero,zero_mul,
      mul_zero,mul_zero,add_zero]
    exact Recovery67.nonnegative hn hp

/-- The non-singleton complement is disjoint from both charged ranks. -/
def outside (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, Recovery67.extra N p

theorem outside_le_spill (hn : threshold ≤ N) : outside N ≤ Finish67.spill N := by
  have hs (j : ℕ) : active N j ⊆ single N := fun _ hp ↦
    (mem_filter.mp (R64A06.active_positive hp)).1
  exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (Subset.refl _)
    (union_subset (hs 3) (hs 4))) (fun _ hp _ ↦ Recovery67.nonnegative hn (mem_sdiff.mp hp).1)

/-- All clean complements with a pair of anchors and at least one mark in bands 1 or 2. -/
def marked (N : ℕ) := (Base57.clean N).filter fun p ↦
  2 ≤ (start N p).card ∧ 0 < Base60.b N p

def markedSpill (N : ℕ) := ∑ p ∈ marked N, Recovery67.extra N p

theorem marked_subset (N : ℕ) : marked N ⊆ Base57.clean N \ single N := by
  intro p hp
  obtain ⟨hc,hk,_⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨hc,fun hs ↦ by have h := (mem_filter.mp hs).2; omega⟩

theorem marked_le_outside (hn : threshold ≤ N) : markedSpill N ≤ outside N :=
  sum_le_sum_of_subset_of_nonneg (marked_subset N)
    (fun _ hp _ ↦ Recovery67.nonnegative hn (mem_sdiff.mp hp).1)

private def marks (N p : ℕ) := ((start N p).card.choose 2:ℝ) * Base60.b N p

private theorem at_most (hp : p ∈ V20.survivors N) : marks N p ≤ 72 := by
  have aux (k b : ℕ) (hb : 100*k + 120*b ≤ 1148) : k.choose 2 * b ≤ 72 := by
    have hu : k ≤ 11 := by omega
    interval_cases k <;> norm_num [Nat.choose] <;> omega
  unfold marks
  exact_mod_cast aux _ _ (budget hp)

theorem clean_marks (hn : threshold ≤ N) :
    missed N - 144 * (H N / 10^150) ≤ ∑ p ∈ marked N, marks N p := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed N - (∑ p ∈ Base57.clean N, marks N p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 72 := by
    change (∑ p ∈ V20.survivors N, marks N p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (72:ℝ)) (fun _ hp ↦ at_most (mem_sdiff.mp hp).1)) ?_
    simp only [sum_const,nsmul_eq_mul,le_refl]
  have hz : (∑ p ∈ marked N, marks N p) = ∑ p ∈ Base57.clean N, marks N p := by
    refine sum_subset (filter_subset _ _) fun p hp hn' ↦ ?_
    by_cases hk : 2 ≤ (start N p).card
    · have hb : Base60.b N p = 0 := Nat.eq_zero_of_not_pos
        (fun h ↦ hn' (mem_filter.mpr ⟨hp,hk,h⟩))
      simp [marks,hb]
    · simp [marks,Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
  rw [hz]
  linarith only [he,BN09.exceptional_card hn]

/-- Count distinct clean complements, not triples with multiplicity. -/
theorem marked_card (hn : threshold ≤ N) (he : Even N) :
    0.01228263180169 * H N - 3 * totalErr N < (marked N).card * (72:ℝ) := by
  have h := sum_le_sum (s := marked N) (g := fun _ ↦ (72:ℝ)) fun p hp ↦
    at_most (mem_inter.mp (mem_filter.mp hp).1).1
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,clean_marks hn,mixed_lower hn he,P13.hpos (above hn)]

private theorem trade {c d : ℝ} (fit : Fits c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : threshold ≤ N) :
    c * (missed N - 144 * (H N / 10^150)) ≤ markedSpill N + d * Base58.triples N := by
  have sub : marked N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  have ht : (∑ p ∈ marked N, ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (clean_marks hn) hc).trans (le_trans ?_
    (add_le_add (le_refl (markedSpill N)) (mul_le_mul_of_nonneg_left ht hd)))
  rw [markedSpill,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun p hp ↦ point fit hn (mem_filter.mp hp).1

theorem mixed_to_marked (hn : threshold ≤ N) :
    0.303415 * (missed N - 144 * (H N / 10^150)) ≤ markedSpill N ∧
    0.326399 * (missed N - 144 * (H N / 10^150)) ≤ markedSpill N + 0.00862 * Base58.triples N ∧
    0.470071 * (missed N - 144 * (H N / 10^150)) ≤ markedSpill N + 0.13177 * Base58.triples N := by
  refine ⟨?_,trade policies.2.1 (by norm_num) (by norm_num) hn,
    trade policies.2.2 (by norm_num) (by norm_num) hn⟩
  simpa only [zero_mul,add_zero] using trade policies.1 (by norm_num) le_rfl hn

#print axioms mixed_to_marked

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.0037267347281 * H N - 0.910245 * totalErr N < markedSpill N := by
  linarith only [mixed_lower hn he,(mixed_to_marked hn).1,P13.hpos (above hn)]

theorem marked_lower (hn : threshold ≤ N) (he : Even N) :
    0.00383009723009 * H N - 1.005057 * totalErr N < markedSpill N := by
  linarith only [mixed_lower hn he,(mixed_to_marked hn).2.1,R66A10.explicit000 hn he,
    P13.hpos (above hn)]

theorem outside_lower (hn : threshold ≤ N) (he : Even N) :
    0.00383009723009 * H N - 1.005057 * totalErr N < outside N :=
  lt_of_lt_of_le (marked_lower hn he) (marked_le_outside hn)

theorem spill_lower (hn : threshold ≤ N) (he : Even N) :
    0.00383009723009 * H N - 1.005057 * totalErr N < Finish67.spill N :=
  lt_of_lt_of_le (outside_lower hn he) (outside_le_spill hn)

/-- Both ranks remain at their original weights. No marked term is charged twice. -/
theorem short_with_remainder (hn : threshold ≤ N) (he : Even N) :
    0.61310720108111 * H N - 197.814903 * totalErr N +
      (Finish67.spill N - markedSpill N) -
      (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) < ((Band59.short N).card:ℝ) := by
  have h := Coupled69.short_raw hn he
  rw [Finish67.charge] at h
  linarith only [h,mixed_lower hn he,(mixed_to_marked hn).2.2,
    Dual69.triples hn he,P13.hpos (above hn)]

theorem short_joint (hn : threshold ≤ N) (he : Even N) :
    0.61310720108111 * H N - 197.814903 * totalErr N -
      (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) < ((Band59.short N).card:ℝ) := by
  linarith only [short_with_remainder hn he,marked_le_outside hn,outside_le_spill hn]

theorem eventual : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    0.00017059210835 * H N < ((marked N).card:ℝ) ∧
    0.00383009723008 * H N < markedSpill N ∧
    markedSpill N ≤ outside N ∧ outside N ≤ Finish67.spill N ∧
    0.61310720108110 * H N - (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) <
      (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, Filter.eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have herr := Band55.small_error hn hb
  refine ⟨by linarith only [marked_card hn he,hp,herr],
    by linarith only [marked_lower hn he,hp,herr],marked_le_outside hn,outside_le_spill hn,?_⟩
  exact lt_of_lt_of_le (by linarith only [short_joint hn he,hp,herr])
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))

#print axioms marked_card
#print axioms marked_lower
#print axioms short_with_remainder
#print axioms outside_lower
#print axioms spill_lower
#print axioms short_joint
#print axioms eventual
end Article169.R70A15
