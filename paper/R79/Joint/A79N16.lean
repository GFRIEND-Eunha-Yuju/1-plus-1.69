import Close78

/-! The number of recovered large factors partitions the modulus error.
The lower anchor, oriented pairs, lower triples and the reduced-cutoff
fourth moment consume disjoint pieces, with multiplicities 1, 2, 3, 4. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.A79N16
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
variable {N k : ℕ} {c : ℝ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

def layer (N k : ℕ) := (Wider51.slice N).filter fun m =>
  (m.primeFactors.filter fun p => ordinary ≤ V04.size N p).card = k

def fee (N k : ℕ) := ∑ m ∈ layer N k, |Ux17.E N m|

theorem fee_nn (N k : ℕ) : 0 ≤ fee N k := sum_nonneg fun _ _ => abs_nonneg _

theorem split_error (N : ℕ) :
    fee N 1 + fee N 2 + fee N 3 + fee N 4 ≤ totalErr N := by
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (layer N i) (layer N j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have d3 := disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩
  have d4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 1 4 (by decide),hd 2 4 (by decide)⟩,hd 3 4 (by decide)⟩
  have hs (i) : layer N i ⊆ Wider51.slice N := filter_subset _ _
  unfold fee totalErr
  rw [← sum_union (hd 1 2 (by decide)),← sum_union d3,← sum_union d4]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (union_subset (hs 1) (hs 2)) (hs 3)) (hs 4))
    (fun _ _ _ => abs_nonneg _)

section Sieve
open Kernel53 Scheme53 Ideal53 Ux17
open private Article169.T10.sqrt_log from Route54.T10

private theorem beta_bound (hn : threshold ≤ N) (he : Even N)
    (hl : 0.079899 ≤ c) (hc : c ≤ ordinary) (up : Bool) (d : ℝ) :
    |T04.beta up N c d| ≤ 0.00000000000001 := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hs := sqrt_pos_of_pos hL
  have hv : Q11.density (small N c) * log N ≤ 15 * CN N := by
    refine (BD10.density_upper hn he (le_trans (by norm_num) hl)
      (hc.trans (by norm_num [ordinary]))).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ho).mpr (by linarith only [hl]))
      (by linarith only [Sector.cn N])
  have h : Q11.density (small N c) ≤ 1 / 10^16 := by
    apply le_of_mul_le_mul_right _ hL
    refine hv.trans ((mul_le_mul_of_nonneg_left (K03.cn_sqrt hn)
      (by norm_num : (0:ℝ) ≤ 15)).trans ?_)
    rw [← mul_assoc]
    conv_rhs => rw [← mul_self_sqrt hL.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (Article169.T10.sqrt_log (by decide : 5 ≤ 14000)
      (by decide : 20*2 ≤ 10^5) hn)
    norm_num
  exact (Ux06.beta_density hn ho up d).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))

private theorem extends_dvd (hc : c ≤ ordinary) {q : ℕ}
    (hq : q ∣ modulus (small N c)) : q ∣ modulus (small N ordinary) :=
  hq.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) (U09.small_mono N hc))

/-- Across different label lists, the large prime factors still determine the whole mark. -/
private theorem mixed_tail (hc : c ≤ ordinary) (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N c (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      center (up t) N (modulus t) c (D t)|) ≤ fee N k := by
  let P := (modulus (small N c)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N c (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := extends_dvd hc (Nat.mem_divisors.mp hq).1
    have hd' := extends_dvd hc (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have hsub : R.image F ⊆ layer N k := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := extends_dvd hc (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨?_,((congrArg Finset.card (T02.recover hte hq')).trans (hk t ht))⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨_,hte⟩ := hs t ht
      rw [test_eq (Ideal53.shrink (T02.eligible_separated hte) hc)]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _



private theorem mixed_base (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ fee N k := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ layer N k := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    have hr := T02.recover he (one_dvd (modulus (small N ordinary)))
    rw [mul_one] at hr
    refine mem_filter.mpr ⟨?_,(congrArg Finset.card hr).trans (hk t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N c (D t) :=
      (one_le_rpow hN ho.le).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _


theorem flagged (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) c (D t) (realAP N) -
      price (up t) N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * fee N k := by
  have ho : 0 < c := lt_of_lt_of_le (by norm_num) hl
  have hb := mixed_base ho hn hs hk hu
  have ht := mixed_tail hc ho hn hs hk D hu up
  rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num,add_mul,one_mul]
  refine le_trans ?_ (add_le_add ht (mul_le_mul_of_nonneg_left hb (by norm_num)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (beta_bound hn he hl hc (up t) _) (abs_nonneg _)

theorem localized (hn : threshold ≤ N) (he : Even N) (hl : 0.079899 ≤ c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l) (hk : ∀ t ∈ s, t.card = k)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) c (D t) (realAP N) -
      price up N (modulus t) c (D t) (T09.X N)|) ≤ 1.00000000000001 * fee N k := by
  exact flagged hn he hl hc hs hk hu (fun _ => up)

end Sieve

theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N +
      1.00000000000001 * fee N 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := localized (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  refine le_trans ?_ (add_le_add (QuarticEnvelope74.price hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

#print axioms fourth

section Anchors
open Anchor57 BM19
open private Article169.B76N04.err Article169.B76N04.point_lower from B76N04
open private Article169.R70A14.lowerSum from R70A14
open private Article169.BM15.discrepancy Article169.BM15.weighted from Route57.M15
open private Article169.R70A13.bag_label Article169.R70A13.compare_unit from R70A13
open private Article169.A76N04.combined_model from A76N04

private theorem one_error (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ J12a.band N 0, Article169.B76N04.err N r) ≤
      1.00000000000001 * fee N 1 := by
  let S := (J12a.band N 0).image fun r => ({r} : Finset ℕ)
  let D := fun t : Finset ℕ => BL18.radius N (modulus t)
  have h : (∑ t ∈ S, Article169.B76N04.err N (modulus t)) ≤
      1.00000000000001 * fee N 1 := by
    refine localized (s := S) (D := D) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ false
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      exact ⟨[0],(BL03.singleton_mem hn (by decide : 0 < 16)).mpr hr⟩
    · intro t ht
      obtain ⟨r,_,rfl⟩ := mem_image.mp ht
      exact card_singleton _
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      simpa only [D,modulus,prod_singleton] using BD19.admissible hn r (mem_filter.mp hr).1
  have hi : Set.InjOn (fun r => ({r} : Finset ℕ)) ↑(J12a.band N 0) :=
    fun _ _ _ _ e => singleton_injective e
  unfold S at h
  rw [sum_image hi] at h
  simpa only [modulus,prod_singleton] using h

theorem anchors (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.18684061607285451 - 1.00000000000001 * fee N 1 ≤
      J12a.bandCount N 0 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (Article169.R70A14.lowerSum hn) hb)
    (one_error hn he)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hr => Article169.B76N04.point_lower hn he hr

private theorem bag_card (hn : threshold ≤ N) {i : ℕ} (hi : i < 16)
    {t : Finset ℕ} (ht : t ∈ bag N i) : t.card = 2 :=
  S06.card_choices (mem_filter.mp (mem_filter.mp (BM06.eligible hn hi ht)).1).1

/-- Every nonzero band has only one orientation. The unused orientation
pays for all the intermediate strips. -/
def orient (N : ℕ) :=
  ∑ i ∈ range 16, if i = 0 then (0:ℝ) else ∑ t ∈ bag N i, Article169.BM15.discrepancy N t

theorem orient_nn (N : ℕ) : 0 ≤ orient N := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => abs_nonneg _

private theorem shared_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      2.00000000000002 * fee N 2 - orient N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      1.00000000000001 * fee N 2 := by
    refine localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact bag_card hn (mem_range.mp hi) ht
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  rw [le_sub_iff_add_le, orient, ← sum_add_distrib]
  refine le_trans (b := 2 * ∑ i ∈ range 16, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t)
    ?_ (by linarith only [h])
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [add_zero]
    exact Article169.BM15.weighted N i (Article169.BM15.discrepancy N) (fun _ => abs_nonneg _)
  · next hi =>
    rw [bag,sum_image (R70A01.pair_inj hi),two_mul]

theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139869777641510 + (2.00000000000002 * fee N 2 - orient N) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.R70A13.compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N04.combined_model hn) hb) (shared_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04697083843134451 * BE11.base N - 1.00000000000001 * fee N 1 - 2.00000000000002 * fee N 2 + orient N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) -
      1.00000000000001 * fee N 1 - 2.00000000000002 * fee N 2 + orient N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * fee N 1 - 2.00000000000002 * fee N 2 + orient N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * fee N 1 - 2.00000000000002 * fee N 2 + orient N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

end Anchors

#print axioms short_raw
section Panel
open R70A01 (panel)
open private Article169.BM04.price_pair from Route57.M04
open private Article169.BP11.rect_sub from Route59.P11
open private Article169.R70A01.low_subset Article169.R70A01.rect_cap from R70A01

private theorem side_error (hn : threshold ≤ N) (he : Even N) :
    Anchor57.loss N 1 ≤ 1.00000000000001 * fee N 2 := by
  have hi : 1 < 16 := by decide
  have h : (∑ t ∈ Anchor57.bag N 1, Anchor57.err N 1 t) ≤ 1.00000000000001 * fee N 2 :=
    localized (D := fun _ => Anchor57.levelD N 1) hn he (by norm_num [ordinary]) le_rfl
      (fun _ ht => ⟨[0,1],BM06.eligible hn hi ht⟩) (fun _ ht => bag_card hn hi ht)
      (fun _ ht => BM07.size hn hi ht) true
  rw [Anchor57.bag,sum_image (R70A01.pair_inj (by decide : 1 ≠ 0))] at h
  exact h

open Anchor57 in
private theorem injective_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 1) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.321936 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        1.00000000000001 * fee N 2 := by
  have hi : 1 < 16 := by decide
  have hcap : (BM10.cap 1 : ℝ) ≤ 1.18753034 := by
    have h : BM10.cap 1 ≤ (1.18753034:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 1 : ℝ) ≤ 15.321936 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := side_error hn he
  have hsub : (∑ x ∈ T, err N 1 {x.1,x.2}) ≤ Anchor57.loss N 1 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (hsub.trans herr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 1) (T09.X N) +
      err N 1 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 1)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

private theorem panel_strip (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * BP03.orderedActual N x) ≤
      0.000244380801652 * H N + (41/1698) * 1.00000000000001 * fee N 2 := by
  let T := (panel N).filter fun x => V04.size N x.2 < 0.1165
  have sub : T ⊆ Anchor57.pairs N 1 :=
    (Article169.R70A01.low_subset hn).trans (Article169.BP11.rect_sub hn)
  have hw : ∀ x ∈ T, 0 ≤ (1698/41) * Panel74.residue N x ∧
      (1698/41) * Panel74.residue N x ≤ 1 := by
    intro x hx
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    have hc := Article169.R70A01.rect_cap hn (Article169.R70A01.low_subset hn hx)
    linarith only [hc,Panel74.small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have h := injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (Next75A04.mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  refine le_trans (b := ∑ x ∈ T, Panel74.residue N x * Anchor57.actual N x) ?_ ?_
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)
  unfold T
  linarith only [h,hm]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N ≤ Reduction74.cost N +
      0.000244380801652 * H N + (41/1698) * 1.00000000000001 * fee N 2 := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Reduction74.cost Panel74.tail
  linarith only [h,panel_strip hn he]

end Panel

open private Article169.A77N16.loss_nn from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.first
  Article169.BQ14.side_sub Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.Next75A19.marked Article169.Next75A19.subset
  Article169.Next75A19.prices Article169.Next75A19.sub Article169.Next75A19.dis from Next75A19
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.raw
  Article169.A77N16.exact0 Article169.A77N16.shared_nn Article169.A77N16.separated
  Article169.A77N16.separate0 Article169.A77N16.join Article169.A77N16.Good
  Article169.A77N16.good3 Article169.A77N16.early_good from A77N16
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13

theorem lower011 (hn : threshold ≤ N) (he : Even N) :
    0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) -
      1.00000000000001 * fee N 3 < Fine66.tri N 0 1 := by
  have h := Article169.A77N16.early_good hn (Article169.Next75A19.subset N)
  have herr : (∑ t ∈ Article169.Next75A19.marked N, BG08.loss N (BE07.radius N) t) ≤
      1.00000000000001 * fee N 3 :=
    localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl h.1
      (fun _ ht => (mem_powersetCard.mp (Article169.Next75A19.subset N ht)).2) h.2 false
  change _ < Article169.BQ14.moment N (J12a.band N 0) (J12a.band N 1)
  rw [Article169.BQ14.transpose (Article169.BQ14.first N)
    ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N)) (Article169.Next75A19.dis N)]
  refine lt_of_lt_of_le ((sub_lt_sub_right (Article169.Next75A19.prices hn he)
    (1.00000000000001 * fee N 3)).trans_le (sub_le_sub_left herr _)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem card00i {i : ℕ} (hi : i ≠ 0) {t : Finset ℕ}
    (ht : t ∈ Article169.A76N13.family N i) : t.card = 3 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  have hq' : q ∉ u := fun hm => disjoint_left.mp (Article169.BQ13.bands_disjoint hi)
    hq ((mem_powersetCard.mp hu).1 hm)
  change (insert q u).card = 3
  rw [card_insert_of_notMem hq',(mem_powersetCard.mp hu).2]

theorem lower_error (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) ≤ 1.00000000000001 * fee N 3 := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  unfold Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0]
  refine localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl h.1 ?_ h.2 false
  intro t ht
  rcases mem_union.mp ht with ht | ht
  · rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht
      · rcases mem_union.mp ht with ht | ht
        · exact (mem_powersetCard.mp (Article169.R71A12.subset N ht)).2
        · exact card00i (by decide : 3 ≠ 0) ht
      · exact card00i (by decide : 4 ≠ 0) ht
    · exact card00i (by decide : 5 ≠ 0) ht
  · exact (mem_powersetCard.mp (Article169.Dual69.early ht)).2

def debit (N : ℕ) :=
  1.00000000000001 * fee N 1 + (2+41/1698) * 1.00000000000001 * fee N 2 +
    0.00003 * 1.00000000000001 * fee N 3 + 4.00000000000004 * fee N 4

theorem budget (N : ℕ) :
    debit N + 3.00000000000003 * fee N 3 ≤ 4.00000000000004 * totalErr N := by
  unfold debit
  linarith only [split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]

theorem raw_split (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N <
      ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,A78N16.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he,
    fourth hn he,priced hn he,P13.hpos (above hn),hq]

#print axioms raw_split
#print axioms lower_error


section Inner
open private Article169.BM04.price_pair from Route57.M04
open R70A01 (level)
private theorem second_error (hn : threshold ≤ N) (he : Even N) :
    Anchor57.loss N 2 ≤ 1.00000000000001 * fee N 2 := by
  have hi : 2 < 16 := by decide
  have h : (∑ t ∈ Anchor57.bag N 2, Anchor57.err N 2 t) ≤ 1.00000000000001 * fee N 2 :=
    localized (D := fun _ => Anchor57.levelD N 2) hn he (by norm_num [ordinary]) le_rfl
      (fun _ ht => ⟨[0,2],BM06.eligible hn hi ht⟩) (fun _ ht => bag_card hn hi ht)
      (fun _ ht => BM07.size hn hi ht) true
  rw [Anchor57.bag,sum_image (R70A01.pair_inj (by decide : 2 ≠ 0))] at h
  exact h

open Anchor57 in
private theorem second_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 2) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.363 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        1.00000000000001 * fee N 2 := by
  have hi : 2 < 16 := by decide
  have hcap : (BM10.cap 2 : ℝ) ≤ 1.19071171 := by
    have h : BM10.cap 2 ≤ (1.19071171:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 2 : ℝ) ≤ 15.363 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := second_error hn he
  have hsub : (∑ x ∈ T, err N 2 {x.1,x.2}) ≤ Anchor57.loss N 2 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (hsub.trans herr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 2) (T09.X N) +
      err N 2 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 2)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

open private Article169.Side75A01.live Article169.Side75A01.support Article169.Side75A01.point Article169.Side75A01.mass from Side75A01
open Side75A01 (strip) in
theorem strip_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.00057433 * H N + (59/1698) * 1.00000000000001 * fee N 2 := by
  have hsub : Article169.Side75A01.live N ⊆ Anchor57.pairs N 1 := fun _ hx => (Article169.Side75A01.support hn hx).1
  have hs := injective_sieve hn he hsub
    (fun x => (1698/59) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _), (Article169.Side75A01.point hx).1⟩)
  have eq : (∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * BP03.orderedActual N x) =
      ∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx ho
    have hv : level N x ≤ 161/750 := le_of_not_gt fun h => ho (mem_filter.mpr ⟨hx,h⟩)
    rw [Panel74.zero (mem_filter.mp hx).1 hv,zero_mul]
  rw [← eq]
  refine le_trans (b := ∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * Anchor57.actual N x)
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)) ?_
  have hm := mul_le_mul_of_nonneg_right (Article169.Side75A01.mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

open private Article169.Next75A01.rect Article169.Next75A01.pairs Article169.Next75A01.subset Article169.Next75A01.point Article169.Next75A01.mass Article169.Next75A01.split from Next75A01
open Next75A01 (strip missed joint)
variable {u : ℝ}
private theorem bound (hn : threshold ≤ N) (he : Even N) (hu : u ≤ 0.1345)
    {C : ℝ} (hmass : 15.363 * (∑ x ∈ Article169.Next75A01.rect N u,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ C) :
    (∑ x ∈ strip N u, Panel74.residue N x * BP03.orderedActual N x) + missed N u ≤
      C * H N + (149/1698) * 1.00000000000001 * fee N 2 := by
  have hs := second_sieve hn he (Article169.Next75A01.pairs hn hu)
    (fun x => (1698/149) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _),(Article169.Next75A01.point hn hu hx).1⟩)
  have hm := mul_le_mul_of_nonneg_right hmass (P13.hpos (above hn)).le
  unfold missed
  simp only [mul_sub,sum_sub_distrib]
  rw [add_comm,sub_add_cancel]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.Next75A01.subset hn u) ?_) ?_
  · exact fun x _ _ => mul_nonneg (le_max_left _ _)
      ((Nat.cast_nonneg _).trans (BP03.primeActual_le_actual N x))
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

theorem second_saved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) + missed N 0.1345 ≤
      0.01057771 * H N + (149/1698) * 1.00000000000001 * fee N 2 := by
  refine bound hn he (by norm_num) (Article169.Next75A01.mass hn (by norm_num) (by norm_num)
    (L := 0.118247827) (U := 0.118247828) ?_ ?_ (by norm_num) (by norm_num))
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]

theorem inner_price (hn : threshold ≤ N) (he : Even N) :
    joint N 0.1345 + missed N 0.1345 ≤
      0.01115204 * H N + (104/849) * 1.00000000000001 * fee N 2 := by
  rw [Article169.Next75A01.split N (by norm_num)]
  linarith only [strip_upper hn he,second_saved hn he]

end Inner

section Outer
open Anchor57
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R70A13.bag_label from R70A13
open private Article169.A76N03.err Article169.A76N03.ep Article169.A76N03.previous
  Article169.A76N03.raw from A76N03
open private Article169.A77N03.right_error from A77N03

private abbrev lossAt (N i : ℕ) := Article169.A76N03.err N i

private theorem errors (hn : threshold ≤ N) (_he : Even N) :
    lossAt N 3 + lossAt N 4 + lossAt N 5 + A76N11.bandError N +
      B76N03.bandError N + B76N08.error N ≤ orient N := by
  let S : Finset ℕ := {3,4,5,6,7,8,9,10}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have h : (∑ i ∈ S, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ≤ orient N := by
    unfold orient
    refine le_trans (b := ∑ i ∈ S, if i = 0 then (0:ℝ) else
      ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun i hj => (if_neg (hi i hj).2).symm)
    · refine sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (hi i h).1) ?_
      intro i _ _
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => abs_nonneg _
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (R70A01.pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_congr rfl heq] at h
  simp [S] at h
  rw [h6,h7]
  linarith only [h,Article169.A77N03.right_error hn]

private theorem full_budget (hn : threshold ≤ N) (he : Even N) :
    505/3396 * (Article169.A76N03.err N 3 + Article169.A76N03.err N 4) +
      685/3396 * Article169.A76N03.err N 5 + 889/3396 * A76N11.bandError N +
      (4111/13584 + 0.370396) * B76N03.bandError N + 409/566 * B76N08.error N ≤
        0.723 * orient N := by
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have ht := orient_nn N
  have h := errors hn he
  unfold lossAt at h
  linarith only [h,h6,h7,ht,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5]

open A78N03 (refund)
open Next75A18 (tailFrom)
open A77N03 (fifth_saving error)
private theorem outer (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45177782992097 * H N +
      0.723 * orient N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [benefit,A77N03.Seventh.shared hn he,A78N03.common hn he,hb,P13.hpos (above hn),full_budget hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46293004069097 * H N + 0.723 * orient N + 0.123 * fee N 2 := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  linarith only [h,hx,inner_price hn he,outer hn he,B76N05.corner hn he,fee_nn N 2]


end Outer

section Extension
open Anchor57 A77N08 Duo55
open A78N03 (refund)
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.A77N08.range_r Article169.A77N08.label from A77N08
open private Article169.B76N08.label from B76N08
variable {t : ℝ}
private theorem strip_error (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    A78N15.pairBudget N + (B76N08.error N + error N t) ≤ 1.00000000000001 * fee N 2 := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  let S := B76N08.strip N ∪ strip N t
  have hd : Disjoint (B76N08.strip N) (strip N t) := by
    exact disjoint_left.mpr fun x hx hy ↦
      (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  have size_bounds (z) (hz : z ∈ S) :
      V04.size N z.1 < 0.105 ∧ 0.1953125 ≤ V04.size N z.2 := by
    rcases mem_union.mp hz with h|h
    · exact ⟨(Article169.A77N08.range_r (mem_product.mp (B76N08.strip_sub hn h)).1).2,(mem_filter.mp h).2.1⟩
    · exact ⟨(Article169.A77N08.range_r (mem_product.mp (strip_sub hn ht h)).1).2,
        le_trans (by norm_num) (mem_filter.mp h).2.1⟩
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have h₁ : x.1 ∈ f y := eq ▸ (show x.1 ∈ f x by simp [f])
    have h₂ : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    refine Prod.ext ?_ ?_
    · rcases mem_insert.mp h₁ with h|h
      · exact h
      have ha := (size_bounds x hx).1
      rw [mem_singleton.mp h] at ha
      linarith only [ha,(size_bounds y hy).2]
    rcases mem_insert.mp h₂ with h|h
    · have ha := (size_bounds y hy).1
      rw [← h] at ha
      linarith only [ha,(size_bounds x hx).2]
    exact mem_singleton.mp h
  have hb : ∀ d ∈ S.image f, ∃ i, i < 16 ∧ d ∈ bag N i := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h' : ∃ i, i < 16 ∧ x ∈ pairs N i :=
      (mem_union.mp hx).elim (Article169.B76N08.label hn) (Article169.A77N08.label hn ht)
    obtain ⟨i,hi,hp⟩ := h'
    exact ⟨i,hi,mem_image.mpr ⟨x,hp,rfl⟩⟩
  have hw : Disjoint (duo N) (S.image f) := by
    refine disjoint_left.mpr fun d hd' hx ↦ ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hsub : f z ⊆ early N := by
      exact (mem_powersetCard.mp hd').1
    have hq := hsub (show z.2 ∈ f z by simp [f])
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hq0 : 0 < (z.2:ℝ) := by exact_mod_cast (BD05.early_prime N z.2 hq).pos
    have hh := Real.log_lt_log hq0 (BD06.label hn hq)
    rw [Real.log_rpow (zero_lt_one.trans hN)] at hh
    have hx' : V04.size N z.2 < 0.1345 := (div_lt_iff₀ (Real.log_pos hN)).mpr hh
    linarith only [hx',(size_bounds z hz).2]
  have hh : A78N15.pairBudget N + (∑ d ∈ S.image f, Article169.BM15.discrepancy N d) ≤
      1.00000000000001 * fee N 2 := by
    change (∑ d ∈ duo N, BG17.err N d) + (∑ d ∈ S.image f, BG17.err N d) ≤ _
    rw [← sum_union hw]
    refine localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro d h
      rcases mem_union.mp h with h|h
      · exact BD08.fits_some hn h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact ⟨[0,i],BM06.eligible hn hi h'⟩
    · intro d h
      rcases mem_union.mp h with h|h
      · exact (mem_powersetCard.mp h).2
      obtain ⟨i,hi,h'⟩ := hb d h
      exact bag_card hn hi h'
    · intro d h
      rcases mem_union.mp h with h|h
      · exact BE07.support hn h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact BM15.support hn hi h'
  rw [sum_image hi] at hh
  unfold S at hh
  rw [sum_union hd] at hh
  exact hh

theorem shared_middle (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    Middle76.charge N + 0.5 * A78N15.pairBudget N + 409/566 * B76N08.error N + A78N03.refund N (strip N t) ≤
      remaining N t + 0.999874663 * cost t * H N +
      (1.00000000000001 * jointFee t) * fee N 2 := by
  have h0 : 409/566 ≤ jointFee t := by
    rw [jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := mul_le_mul_of_nonneg_left (strip_error hn he ht)
    ((by norm_num : (0:ℝ) ≤ 409/566).trans h0)
  rw [split_middle hn ht,add_assoc (base N t),ordered_eq]
  change remaining N t + (amount N t false + amount N t true) + 0.5 * A78N15.pairBudget N + _ + A78N03.refund N (strip N t) ≤ _
  linarith only [A78N03.extension hn he ht,h,mul_le_mul_of_nonneg_right h0 hp,mul_le_mul_of_nonneg_right h0 (A78N15.pairBudget_nn N),A78N15.pairBudget_nn N]


end Extension

variable {t : ℝ}
theorem both_strips (hn : threshold ≤ N) (he : Even N) (ht : A77N08.Valid t) :
    Short76.cost N + 0.5 * A78N15.pairBudget N + A78N03.credit N t ≤
      A77N08.remaining N t - max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
      (409/566) * B76N08.error N + (0.46293004069097 + 0.999874663 * A77N08.cost t) * H N +
      0.723 * orient N + (0.123 + 1.00000000000001 * A77N08.jointFee t) * fee N 2 := by
  unfold A78N03.credit
  linarith only [reduce hn he,shared_middle hn he ht]

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + 0.5 * A78N15.pairBudget N + A78N03.credit N 0.222 ≤
      Pair77.rest N + 0.54347465400531 * H N + 0.723 * orient N + 0.868 * fee N 2 := by
  have h := both_strips hn he (show A77N08.Valid 0.222 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le
  unfold A77N08.jointFee at h
  unfold Pair77.rest
  linarith only [h,hc,P13.hpos (above hn),fee_nn N 2]

theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + 0.5 * A78N15.pairBudget N + A78N03.credit N 0.22808 ≤
      Strip77.rest N + 0.62809243463708 * H N + 0.723 * orient N + 0.889 * fee N 2 := by
  have h := both_strips hn he (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le
  unfold A77N08.jointFee at h
  unfold Strip77.rest
  linarith only [h,hc,P13.hpos (above hn),fee_nn N 2]


#print axioms strip_price
#print axioms pair_price

open Window78 (shortNet shortCredit cost credit)
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04

theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - 4.00000000000004 * totalErr N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N <
      ((Band59.short N).card:ℝ) := by
  linarith only [raw_split hn he,orient_nn N,budget N,fee_nn N 3]

theorem reserve (N : ℕ) :
    debit N + 1.612 * fee N 2 + 3.00000000000003 * fee N 3 ≤
      4.00000000000004 * totalErr N := by
  unfold debit
  linarith only [split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N < ((Band59.short N).card:ℝ) := by
  unfold shortNet shortCredit A78N16.saved
  linarith only [raw_split hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,lower_error hn he,strip_price hn he,reserve N,orient_nn N,fee_nn N 2,A78N15.pairBudget_nn N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]


/-- The layers used above all avoid the moduli of the unmarked root sieve. -/
theorem split_marked (N : ℕ) :
    fee N 1 + fee N 2 + fee N 3 + fee N 4 ≤ R70A12.markedErr N := by
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (layer N i) (layer N j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have d3 := disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩
  have d4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 1 4 (by decide),hd 2 4 (by decide)⟩,hd 3 4 (by decide)⟩
  have hs (i : ℕ) (hi : 0 < i) : layer N i ⊆ R70A12.marked N := by
    intro m hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hm,fun hd => ?_⟩
    have hp : 0 < modulus (small N ordinary) :=
      prod_pos fun p hp => (is_prime N ordinary p hp).pos
    have sub := Nat.primeFactors_mono hd hp.ne'
    rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
      Nat.primeFactors_prod (is_prime N ordinary)] at sub
    obtain ⟨p,hp⟩ := card_pos.mp (hi.trans_eq he.symm)
    exact (mem_filter.mp (sub (mem_filter.mp hp).1)).2.1.not_ge (mem_filter.mp hp).2
  unfold fee R70A12.markedErr
  rw [← sum_union (hd 1 2 (by decide)),← sum_union d3,← sum_union d4]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (union_subset (hs 1 (by decide)) (hs 2 (by decide)))
      (hs 3 (by decide))) (hs 4 (by decide))) (fun _ _ _ => abs_nonneg _)

section UpDown
open Kernel53 Scheme53 Ideal53
theorem first_three (hn : threshold ≤ N) (he : Even N)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hk : ∀ t ∈ s, 0 < t.card ∧ t.card ≤ 3)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      1.00000000000001 * (fee N 1 + fee N 2 + fee N 3) := by
  let S (i : ℕ) := s.filter fun t => t.card = i
  let f (t : Finset ℕ) := |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|
  have h (i : ℕ) : (∑ t ∈ S i, f t) ≤ 1.00000000000001 * fee N i :=
    flagged hn he (by norm_num [ordinary]) le_rfl (fun t ht => hs t (mem_filter.mp ht).1)
      (fun _ ht => (mem_filter.mp ht).2) (fun t ht => hu t (mem_filter.mp ht).1) up
  have hd (i j : ℕ) (h : i ≠ j) : Disjoint (S i) (S j) :=
    disjoint_left.mpr fun _ a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have hu' : S 1 ∪ S 2 ∪ S 3 = s := by
    ext t
    simp only [S,mem_union,mem_filter]
    constructor
    · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h
    intro ht
    have := hk t ht
    simp only [ht,true_and]
    omega
  have a := add_le_add (add_le_add (h 1) (h 2)) (h 3)
  rw [← sum_union (hd 1 2 (by decide)),← sum_union
    (disjoint_union_left.mpr ⟨hd 1 3 (by decide),hd 2 3 (by decide)⟩),hu',
    ← mul_add,← mul_add] at a
  exact a

end UpDown
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open A78N17 (singleCost)
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids
theorem joint_net (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A77N04.coreFee N + Next75A17.tripleErr N + Article169.A77N04.tailFee N) ≤ 1.00000000000001 * (fee N 1 + fee N 2 + fee N 3) := by
  let U := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have sz (t : Finset ℕ) (ht : t ∈ A ∪ U) : 0 < t.card ∧ t.card ≤ 3 := by
    refine ⟨(jointInfo t ht).1,?_⟩
    rcases mem_union.mp ht with ha|ha
    · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      simp
    rcases mem_union.mp ha with h|h
    · rcases mem_union.mp h with ht|ht <;> rw [(mem_powersetCard.mp ht).2] <;> decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]
  have h := first_three (s := A ∪ U) (D := BE07.radius N) hn he
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A77N04.levy N t) ≤
      1.00000000000001 * (fee N 1 + fee N 2 + fee N 3) := by
    refine le_trans ?_ h
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · rw [show flag t = Article169.A77N04.up t by simp [flag,nd t ht]]
        exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U at h
  rw [sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (le_of_eq ?_)) h
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = false by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      rfl
    · exact sum_congr rfl fun _ hi ↦ (Article169.A77N04.cell_sum N hi).symm


end Joint

section Balance
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9853616129494378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N -
      0.17800000000000178 * (totalErr N + (fee N 1 + fee N 2 + fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := A78N17.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint_net hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance

section Cover
open Balance78
open private Article169.A78N13.main_bounds Article169.A78N13.nn
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.debit
  Article169.A78N13.pair_debits Article169.A78N13.cube2_local
  Article169.A78N13.codeErr Article169.A78N13.code_nn Article169.A78N13.triple_debits
  Article169.A78N13.joint from A78N13
open private Article169.A77N04.tailFee Article169.A77N04.tail_nn from A77N04
variable {N p : ℕ}

theorem local_cover (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.033186046309568886 * H N + 0.0845 * A78N15.pairBudget N + 0.0115 * Next75A17.tripleErr N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have ht := Article169.A78N13.triple_debits N
  have ha := Article169.A78N13.code_nn N 3
  have hb := Article169.A78N13.code_nn N 2
  have hc := Article169.A78N13.code_nn N 1
  have hd := Article169.A78N13.code_nn N 0
  unfold Article169.A78N13.codeErr at ht ha hb hc hd
  change _ ≤ Next75A17.tripleErr N at ht
  have hpair := Article169.A78N13.pair_debits N
  change _ ≤ A78N15.pairBudget N at hpair
  rw [Balance78.spent_eq]
  linarith only [h1,h2,h3,hpair,Article169.A78N13.cube2_local hn he,
    ht,ha,hb,hc,hd,P13.hpos (above hn),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),
    Article169.A78N13.nn N (Article169.A78N13.same N 2)]

end Cover

theorem settle (N : ℕ) :
    debit N + 0.868 * fee N 2 + 2.00000000000002 * fee N 3 +
      1.00000000000001 * (totalErr N + (fee N 1 + fee N 2 + fee N 3)) -
      R70A12.markedErr N ≤ 4.00000000000005 * totalErr N := by
  unfold debit
  linarith only [split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 2,fee_nn N 3]

theorem combined_gain (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N - (OffDiagonal.count N:ℝ) +
      0.277 * orient N + 0.025 * A78N15.pairBudget N <
      (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold cost credit shortCredit A78N16.saved
  linarith only [net_lower hn he,Exact78.book hn,Balance78.separate hn,local_cover hn he,
    raw_split hn he,Article169.A77N16.exact0 hn he,lower_error hn he,settle N,
    pair_price hn he,A78N15.pairBudget_nn N,A78N15.tripleBudget_nn N,
    Article169.A77N04.tail_nn N,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N - (OffDiagonal.count N:ℝ) <
      (Article169.D b170 N:ℝ) := by
  linarith only [combined_gain hn he,orient_nn N,A78N15.pairBudget_nn N]

#print axioms split_marked
#print axioms joint_net
#print axioms net_lower
#print axioms local_cover
#print axioms combined_gain
#print axioms combined
#print axioms raw
#print axioms short
/-- Both original cost functions and all R78 credits are unchanged. -/
theorem short_gain (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N +
      0.277 * orient N + 0.5 * A78N15.pairBudget N + 0.723 * fee N 2 <
      ((Band59.short N).card:ℝ) := by
  unfold shortNet shortCredit A78N16.saved
  linarith only [raw_split hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,lower_error hn he,strip_price hn he,reserve N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.17484273862846230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N + A78N09.credit N - A78N09.net N +
      0.277 * orient N + 0.025 * A78N15.pairBudget N < (Article169.D b170 N:ℝ) := by
  linarith only [combined_gain hn he,A78N09.optimized hn he,P13.hpos (above hn)]

#print axioms short_gain
#print axioms effective
end Article169.A79N16
