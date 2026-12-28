import Score97
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A98N20
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 A76N15
open private Article169.BQ14.first from Route60.Q14
open private Article169.BG17.fits from Route57.G17
open private Article169.A76N15.scale Article169.A76N15.links Article169.A76N15.extend
  Article169.A76N15.support Article169.A76N15.prime0 Article169.A76N15.lower_factor
  Article169.A76N15.level4 Article169.A76N15.low_upper Article169.A76N15.scale_pos
  Article169.A76N15.value Article169.A76N15.local_eq Article169.A76N15.value_pos from A76N15
open private Article169.Mix97.eligible from Mix97
variable {N p : ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
theorem raw_bound (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.376 * Article169.A76N15.scale N * mass3 N - 1.00000000000001 * A85N12.fee a 3 ≤ raw N := by
  have herr := A85N12.localized a (s:=triples N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.A76N15.support hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (Article169.A76N15.support hn ht)).2)
    (fun _ ht ↦ BG17.support hn (Article169.A76N15.support hn ht)) false
  have hl : 0.376 * Article169.A76N15.scale N * mass3 N ≤ ∑ t ∈ triples N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price Article169.A76N15.scale
    convert mul_le_mul_of_nonneg_left (Article169.A76N15.lower_factor hn ht) hc using 1 <;> ring
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem link_sub (hn : threshold ≤ N) (hS : S ⊆ anchors N 0)
    (u : Finset ℕ) (hu : u ∈ (Article169.A76N15.links N S).image Article169.A76N15.extend) :
    u ⊆ early N ∧ u.card = 4 ∧ (modulus u:ℝ)*Kernel53.level N ordinary (BE07.radius N u) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨h,o⟩ := mem_filter.mp hx
  obtain ⟨ht,hr⟩ := mem_product.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (Article169.A76N15.support hn ht)
  have ho : r ∉ t := o
  refine ⟨insert_subset (Article169.BQ14.first N (hS hr)) hs,?_,(Article169.A76N15.level4 hn ht (hS hr) ho).1⟩
  rw [Article169.A76N15.extend,card_insert_of_notMem ho,hc]

private theorem mult (S : Finset ℕ) (u : Finset ℕ) :
    ((Article169.A76N15.links N S).filter fun x ↦ Article169.A76N15.extend x = u).card ≤ u.card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨t,r⟩ hx
    have e : insert r t = u := (mem_filter.mp hx).2
    rw [←e]
    exact mem_insert_self _ _
  rintro ⟨t,r⟩ hx ⟨v,s⟩ hy e
  change r = s at e
  subst s
  have he : insert r t = insert r v := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have ht : r ∉ t := (mem_filter.mp (mem_filter.mp hx).1).2
  have hv : r ∉ v := (mem_filter.mp (mem_filter.mp hy).1).2
  have eq := congrArg (fun w : Finset ℕ => w.erase r) he
  simp only [erase_insert ht,erase_insert hv] at eq
  exact Prod.ext eq rfl

private theorem charge (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N)
    (hS : S ⊆ anchors N 0) :
    extra N S ≤ (∑ x ∈ Article169.A76N15.links N S, BG17.main N (Article169.A76N15.extend x)) +
      4.00000000000004 * A85N12.fee a 4 := by
  let F := (Article169.A76N15.links N S).image Article169.A76N15.extend
  let e := fun t => |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have h := A85N12.localized a (s:=F) (k:=4) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun u hu ↦ Article169.Mix97.eligible hn (link_sub hn hS u hu).1)
    (fun u hu ↦ (link_sub hn hS u hu).2.1)
    (fun u hu ↦ (link_sub hn hS u hu).2.2) true
  have hf : (∑ x ∈ Article169.A76N15.links N S, e (Article169.A76N15.extend x)) ≤ 4 * (∑ u ∈ F, e u) := by
    rw [← sum_fiberwise_of_maps_to (g:=Article169.A76N15.extend) (t:=F) (fun x hx => mem_image_of_mem _ hx),mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [sum_congr rfl (fun _ hx => congrArg e (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast (mult (N:=N) S u).trans_eq (link_sub hn hS u hu).2.1
  rw [← sub_le_iff_le_add',extra,←sum_sub_distrib]
  apply le_trans (b:=∑ x ∈ Article169.A76N15.links N S, e (Article169.A76N15.extend x))
  · refine sum_le_sum fun x _ => ?_
    have h₁ := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (Article169.A76N15.extend x)) (BE07.radius N (Article169.A76N15.extend x))).2
    exact (sub_le_sub h₁ le_rfl).trans (le_abs_self _)
  change (∑ u ∈ F, e u) ≤ _ at h
  linarith only [hf,h]

theorem upper (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N)
    (hS : S ⊆ anchors N 0) :
    extra N S ≤ 3.32 * Article169.A76N15.scale N * mass3 N * Z10.mass S + 4.00000000000004 * A85N12.fee a 4 := by
  have hh := charge a hn he hS
  refine hh.trans (add_le_add ?_ le_rfl)
  rw [mass3,Z10.mass,Article169.A76N15.links,sum_filter,sum_product,mul_sum (a:=3.32 * Article169.A76N15.scale N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := Article169.A76N15.prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := Article169.A76N15.scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (Article169.A76N15.support hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have h := mul_le_mul_of_nonneg_left (Article169.A76N15.level4 hn ht (hS hr) ho).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,Article169.A76N15.scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring



theorem balance_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000079 * H N < balance N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_bound a hn he
  have h₂ := upper a hn he (Subset.refl (anchors N 0))
  have h₃ := upper a hn he (low_sub hn)
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂ h₃
  have hp := P13.hpos (above hn)
  have hm := mass_lower hn
  have hs := (mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he))
  change 12.9023388 * H N * 0.0000016823 ≤ Article169.A76N15.scale N * mass3 N at hs
  have ha0 : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * Article169.A76N15.scale N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he)) (by linarith only [hm])

  unfold balance
  linarith only [hp,hs,h₁,h₂,h₃,ha,hy 1,hy 2,hy 3,hy 4,A85N12.split_net a,
    mul_le_mul_of_nonneg_left ha0 hk,mul_le_mul_of_nonneg_left (Article169.A76N15.low_upper hn) hk]
#print axioms balance_lower
open A92N06.Extra (more pairAt)
open BQ16 (countAt)
open private Article169.Mix97.localCount Article169.Mix97.extra_ge Article169.Mix97.local_eq from Mix97
open private Article169.A96N06.occupancy Article169.A96N06.split_band from A96N06
def residual (N p : ℕ) : ℝ :=
  if (start N p).card = 1 then (2 * ((more N p + countAt N p 12 - 1 : ℕ):ℝ)) else 0
def gain (N : ℕ) := ∑ p ∈ V20.survivors N, residual N p
theorem split_value (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    Article169.A76N15.value N p / 2 ≤ residual N p +
      (if smallCount N p = 1 then Mix97.pay N p else 0) := by
  by_cases hv : 0 < Article169.A76N15.value N p
  · obtain ⟨⟨hs,ha,hj⟩,_⟩ := Article169.A76N15.value_pos hn hp hv
    have sub : smallCount N p ≤ (start N p).card :=
      card_le_card (filter_subset_filter _ (low_sub hn))
    have hb : sideCount N p ≤ more N p :=
      (show sideCount N p ≤ countAt N p 1 from
        card_le_card (filter_subset_filter _ (side_sub hn))).trans
        (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
          (show 0 ∈ range 11 by decide))
    have hu := Full96.budget hp
    rw [Article169.A96N06.split_band] at hu
    have hh : (sideCount N p).choose 2 ≤ 4 * (sideCount N p - 1) := by
      have h8 : sideCount N p ≤ 8 := by omega
      exact (show ∀ x ∈ range 9, x.choose 2 ≤ 4 * (x-1) by decide) _ (mem_range.mpr (by omega))
    rw [Article169.A76N15.value,Article169.A76N15.local_eq hn,ite_eq_left hs,hs,one_mul]
    rcases (by omega : (start N p).card = 1 ∨ (start N p).card = 2) with h|h
    · have h' : ((sideCount N p).choose 2:ℝ) ≤ 4 * ((more N p + countAt N p 12 - 1:ℕ):ℝ) := by
        exact_mod_cast (by omega : (sideCount N p).choose 2 ≤ 4 * (more N p + countAt N p 12 - 1))
      norm_num [residual,Mix97.pay,h]
      linarith only [h']
    · have h' : ((sideCount N p).choose 2:ℝ) ≤ 4 * (more N p:ℝ) := by
        exact_mod_cast (by omega : (sideCount N p).choose 2 ≤ 4 * more N p)
      norm_num [residual,Mix97.pay,h]
      linarith only [h']
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) (by norm_num)) ?_
    unfold residual Mix97.pay
    split_ifs <;> positivity

theorem narrow (hn : threshold ≤ N) (he : Even N) :
    0.00000113827 * H N < ∑ p ∈ V20.survivors N, (if smallCount N p = 1 then (0:ℝ) else Article169.Mix97.pay N p) := by
  have h : Article169.Mix97.raw N = ∑ p ∈ V20.survivors N, (Article169.Mix97.localCount N p:ℝ) := by
    simp only [Article169.Mix97.raw,Article169.Mix97.actual,← Prime55.count_eq,S14.count,Article169.Mix97.localCount,← sum_boole]
    rw [sum_comm]
  refine (Article169.Mix97.lower hn he).trans_le ((sub_le_sub h.le (Article169.Mix97.extra_ge hn)).trans ?_)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hx0 : smallCount N p = 1
  · simp [Article169.Mix97.local_eq hn,hx0]
  rw [ite_eq_right hx0]
  have sub : smallCount N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub hn))
  by_cases ha : (start N p).card = 2
  · have hs : sideCount N p ≤ countAt N p 1 :=
      card_le_card (filter_subset_filter _ (side_sub hn))
    have hb : sideCount N p ≤ more N p :=
      hs.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have ht : Article169.Mix97.localCount N p ≤ more N p := by
      rw [Article169.Mix97.local_eq hn]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simpa using hb
    simp [Article169.Mix97.pay,ha]
    exact ht
  · rw [Article169.Mix97.pay,ite_eq_right ha]
    by_cases hx : (start N p).card < 2
    · simp [Article169.Mix97.local_eq hn,Nat.choose_eq_zero_of_lt (sub.trans_lt hx)]
    have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Article169.Mix97.localCount N p))]
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.00000153327 * H N < Mix97.paid N + gain N := by
  have h := sum_le_sum fun p hp ↦ split_value hn hp
  rw [← sum_div,← balance_eq hn,sum_add_distrib] at h
  have hs := sum_add_distrib (s:=V20.survivors N)
    (f:=fun p ↦ if smallCount N p = 1 then Mix97.pay N p else 0)
    (g:=fun p ↦ if smallCount N p = 1 then (0:ℝ) else Mix97.pay N p)
  have hh : Mix97.paid N = _ := Eq.trans (b:=∑ p ∈ V20.survivors N,
    ((if smallCount N p = 1 then Mix97.pay N p else 0) +
    (if smallCount N p = 1 then (0:ℝ) else Mix97.pay N p))) (by
      unfold Mix97.paid
      exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp) hs
  unfold gain
  linarith only [h,hh,narrow hn he,balance_lower hn he]
#print axioms joint
open A90N18 (Y marksAt wing)
open Clip90 (saved)
open Tail90 (tailT)
open Union92 (extraAt liftAt liftSum crowded hit)
open Full96 (enlarged)
open Mix97 (pay paid)
theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + pay N p + residual N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases ha : (start N p).card = 1
  · by_cases hb : 2 ≤ more N p + countAt N p 12
    · have ho := Article169.A96N06.occupancy hn hp
      rw [Article169.A96N06.split_band] at ho
      have hw : p ∉ wing N Y := by
        intro hw
        have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
        omega
      have hx : more N p + countAt N p 12 ≤ Anchor90.excess N p + 1 := by
        unfold Anchor90.excess
        omega
      have hr := (Nat.cast_le (α:=ℝ)).mpr hx
      push_cast at hr
      norm_num [enlarged,pairAt,hit,pay,ha,hw,residual,Nat.cast_sub (by omega : 1 ≤ more N p + countAt N p 12),
        show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1]
      linarith only [hr]
    · simpa [residual,ha,show more N p + countAt N p 12 - 1 = 0 by omega] using Score97.multi_row hn hp
  · simpa [residual,ha] using Score97.multi_row hn hp
theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + Mix97.paid N + gain N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved Mix97.paid crowded gain
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  have heq' : ∑ p ∈ V20.survivors N, enlarged N p =
      A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12 := by
    rw [← heq]
    unfold enlarged
    simp only [sum_add_distrib,← mul_sum]
    rfl
  rw [heq'] at h
  exact h
#print axioms combined
end Article169.A98N20
