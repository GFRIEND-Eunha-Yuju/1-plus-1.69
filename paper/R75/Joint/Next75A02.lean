import Side75A14
import Side75A16
import Route57.M06
import Route60.Q14

/-! The incidence surplus of multiple anchors on the late rows.
The box argument adapts Side75A13 to key [0,0,4], with two anchors below
0.0893, side in [0.14275,0.145), and level exponent 0.176299. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Next75A02
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BM06.facts from Route57.M06
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {t : Finset ℕ}

def side (N p : ℕ) := (J12a.band N 4).filter fun q => q ∣ N-p

def missed004 (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((Base60.a N p).choose 2 : ℝ) * (side N p).card

private def anchors (N : ℕ) :=
  (primes (Cut.z N 0.0893) \ primes (Cut.z N ordinary)).filter fun q => ¬ q ∣ N

private def markedSide (N : ℕ) :=
  (primes (Cut.z N 0.145) \ primes (Cut.z N 0.14275)).filter fun q => ¬ q ∣ N

private def family (N : ℕ) :=
  (Article169.BQ14.rows (markedSide N) (anchors N)).image Article169.BQ14.pack

private theorem sub (hn : threshold ≤ N) : anchors N ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : Cut.z N 0.0893 ≤ Cut.z N (Range52.edge (0+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN
      (by norm_num [Range52.edge,Tables.edges,List.getD]))
  have hz : Range52.edge 0 = ordinary := by norm_num [Range52.edge,Tables.edges,List.getD,ordinary]
  rw [hz]
  intro q hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hm
  obtain ⟨hx,hp⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hx).trans_le h),hp⟩,hl⟩,hd⟩

private theorem sub4 (hn : threshold ≤ N) : markedSide N ⊆ J12a.band N 4 := by
  rw [BD11.band_eq hn (by decide : 4 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : Cut.z N 0.145 ≤ Cut.z N (Range52.edge (4+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN
      (by norm_num [Range52.edge,Tables.edges,List.getD]))
  have hz : Range52.edge 4 = 0.14275 := by norm_num [Range52.edge,Tables.edges,List.getD]
  rw [hz]
  intro q hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hm
  obtain ⟨hx,hp⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hx).trans_le h),hp⟩,hl⟩,hd⟩

private theorem apart (hn : threshold ≤ N) : Disjoint (markedSide N) (anchors N) := by
  refine disjoint_left.mpr fun q hq h ↦ ?_
  exact (by decide : (4:ℕ) ≠ 0) ((mem_filter.mp (sub4 hn hq)).2.symm.trans (mem_filter.mp (sub hn h)).2)

private theorem prime {i : ℕ} (h : q ∈ J12a.band N i) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1

private theorem eligible (hn : threshold ≤ N) (ht : t ∈ family N) :
    t ∈ Scheme53.eligible N [0,0,4] := by
  obtain ⟨⟨r,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  have hx0 := sub hn (hs (mem_insert_self _ _))
  have hy0 := sub hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  have nr : r ∉ ({x,y} : Finset ℕ) := fun h => disjoint_left.mp (apart hn) hr (hs h)
  have hall (a : ℕ) (ha : a ∈ ({r,x,y} : Finset ℕ)) :
      a ∈ G19.late N ∧ Tables.level N a < 16 := by
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨(mem_filter.mp (sub4 hn hr)).1, (mem_filter.mp (sub4 hn hr)).2.trans_lt (by decide)⟩
    · exact ⟨(mem_filter.mp hx0).1, (mem_filter.mp hx0).2.trans_lt (by decide)⟩
    · exact ⟨(mem_filter.mp hy0).1, (mem_filter.mp hy0).2.trans_lt (by decide)⟩
  change ({r,x,y} : Finset ℕ) ∈ _
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun a ha => mem_filter.mpr ⟨(Article169.BM06.facts hn (hall a ha).1).1, (hall a ha).2⟩
  · have hl : ({r,x,y} : Finset ℕ).toList.Perm [r,x,y] := by
      simp only [mem_insert,mem_singleton,not_or] at nr
      refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hxy,nr.1,nr.2])).mpr ?_
      intro a
      simp
    have he : Core53.tag N [0,0,4] = Tables.level N := by funext a; simp [Core53.tag]
    rw [he]
    have hl' := hl.map (Tables.level N)
    simp only [List.map_cons,List.map_nil,(mem_filter.mp (sub4 hn hr)).2,(mem_filter.mp hx0).2,
      (mem_filter.mp hy0).2] at hl'
    refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by decide) ?_
    exact (List.perm_insertionSort (· ≤ ·) _).trans (hl'.trans (by decide))
  · exact fun a ha => (Article169.BM06.facts hn (hall a ha).1).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun a ha => (Article169.BM06.facts hn (hall a ha).1).2.2

private def radius (N : ℕ) := (N:ℝ)^(0.176299:ℝ)

private theorem lev (hn : threshold ≤ N) :
    Kernel53.level N ordinary (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 < N from above hn).le : (1:ℝ) ≤ N)
    (by norm_num [ordinary] : ordinary ≤ (0.176299:ℝ)))

private theorem support (hn : threshold ≤ N) (ht : t ∈ family N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (radius N) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  obtain ⟨⟨r,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have nr : r ∉ u := fun h => disjoint_left.mp (apart hn) hr (hs h)
  have hr' : (r:ℝ) ≤ (N:ℝ)^(0.145:ℝ) := by
    have hh : r < Cut.z N 0.145 :=
      mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1).1
    exact (Nat.lt_ceil.mp hh).le
  have hu' : (modulus u:ℝ) ≤ (N:ℝ)^(0.1786:ℝ) := by
    rw [modulus,Nat.cast_prod,show (0.1786:ℝ) = 0.0893 * (u.card:ℝ) by rw [hc]; norm_num,
      rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q hq => ?_
    have hh : q < Cut.z N 0.0893 :=
      mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hs hq)).1).1).1
    exact (Nat.lt_ceil.mp hh).le
  change (modulus (insert r u):ℝ) * _ ≤ _
  rw [show modulus (insert r u) = r * modulus u from prod_insert nr,Nat.cast_mul,lev hn,radius]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hr' hu' (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [← rpow_add hp,← rpow_add hp]
  norm_num

private theorem factor (hn : threshold ≤ N) :
    0.04458 ≤ Kernel53.factor false N ordinary (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hs : log (Kernel53.level N ordinary (radius N)) / log (Core53.z N ordinary) =
      2.02567551 := by
    rw [lev hn,radius,Core53.z,log_rpow hp,log_rpow hp,
      div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne']
    unfold ordinary
    ring
  have hl : 0.02535142 ≤ log (2.02567551 - 1) := by
    let x := (0.02567551:ℝ) / 2.02567551
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 3
    rw [show (1+x)/(1-x) = 2.02567551 - 1 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    norm_num
    linarith only [h]
  have h := mul_le_mul Article169.BG08.constant_lower hl (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  linarith only [h,he]

private theorem reciprocal (hn : threshold ≤ N) :
    0.000005174 ≤ ∑ t ∈ family N, 1 / ((modulus t).totient : ℝ) := by
  have h0 : 0.02572330 ≤ Z10.mass (anchors N) := by
    refine le_trans ?_ (BD11.interval_lower hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary] : ordinary ≤ 0.0893) (by norm_num))
    let x := (0.0893 - ordinary) / (0.0893 + ordinary)
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x,ordinary])
      (show x < 1 by norm_num [x,ordinary]) 3
    rw [show (1+x)/(1-x) = 0.0893 / ordinary by norm_num [x,ordinary]] at h
    norm_num [x,ordinary,sum_range_succ] at h ⊢
    linarith only [h]
  have h3 : 0.01563889 ≤ Z10.mass (markedSide N) := by
    refine le_trans ?_ (BD11.interval_lower hn (by norm_num : (0.01:ℝ) ≤ 0.14275)
      (by norm_num : (0.14275:ℝ) ≤ 0.145) (by norm_num))
    let x : ℝ := (0.145 - 0.14275) / (0.145 + 0.14275)
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 3
    rw [show (1+x)/(1-x) = 0.145 / 0.14275 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h ⊢
    linarith only [h]
  have h00 := BD11.pair_lower hn ((sub hn).trans (filter_subset _ _)) (by norm_num) h0
  refine le_trans (by norm_num : (0.000005174:ℝ) ≤
    0.01563889 * (0.02572330 * (0.02572330 - 1/10^20) / 2))
    ((mul_le_mul h3 h00 (by norm_num) (by linarith only [h3])).trans_eq ?_)
  have hd := apart hn
  rw [family,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pr := prime (sub4 hn hr)
  have hs := (mem_powersetCard.mp hu).1
  have nr : r ∉ u := fun h ↦ disjoint_left.mp hd hr (hs h)
  have co : Nat.Coprime r (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pr (prime (sub hn (hs ha)))).mpr (fun h ↦ nr (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert r u)).totient : ℝ)
  rw [show modulus (insert r u) = r * modulus u from prod_insert nr,
    Nat.totient_mul co,Nat.totient_prime pr,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

/-- Each triple is counted once. The full anchor pair set contains the truncated one. -/
private theorem count_le (hn : threshold ≤ N) :
    (∑ t ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤ missed004 N := by
  rw [family,sum_image (Article169.BQ14.unique (apart hn))]
  simp only [missed004,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := Article169.BQ14.rows _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [sum_boole]
  have hsub : (Article169.BQ14.rows (markedSide N) (anchors N)).filter
      (fun x => modulus (Article169.BQ14.pack x) ∣ N-p) ⊆
      side N p ×ˢ (Anchor57.start N p).powersetCard 2 := by
    rintro ⟨r,u⟩ hx
    obtain ⟨hm,hd⟩ := mem_filter.mp hx
    obtain ⟨hr,hu⟩ := mem_product.mp hm
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    change modulus (insert r u) ∣ N-p at hd
    have h (q : ℕ) (hq : q ∈ insert r u) : q ∣ N-p :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i : ℕ => i) hq) hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨sub4 hn hr,h r (mem_insert_self _ _)⟩,
      mem_powersetCard.mpr ⟨fun q hq => mem_filter.mpr
        ⟨sub hn (hs hq),h q (mem_insert_of_mem hq)⟩,hc⟩⟩
  have hh := card_le_card hsub
  rw [card_product,card_powersetCard,mul_comm] at hh
  unfold Base60.a
  exact_mod_cast hh

/-- The absolute error is charged once for the whole subfamily with key [0,0,4]. -/
theorem lower004 (hn : threshold ≤ N) (he : Even N) :
    0.00000297601 * H N - 3 * totalErr N ≤ missed004 N := by
  have herr : (∑ t ∈ family N, BG08.loss N (fun _ ↦ radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := fun _ ↦ radius N) hn
      (fun _ ht ↦ ⟨[0,0,4],eligible hn ht⟩) (fun _ ht ↦ support hn ht)
      false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  refine le_trans ?_ (count_le hn)
  refine le_trans (b := (∑ t ∈ family N, Ideal53.price false N (modulus t) ordinary
    (radius N) (T09.X N)) - ∑ t ∈ family N, BG08.loss N (fun _ ↦ radius N) t)
    (sub_le_sub ?_ herr) ?_
  swap
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun t _ ↦ le_trans ?_
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (radius N)).1
    rw [BG08.loss,sub_le_comm,abs_sub_comm]
    exact le_abs_self _
  · have hP := P13.hpos (above hn)
    have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    have h := mul_le_mul (BG08.base_lower hn he) (factor hn) (by norm_num) hX
    have hx := mul_le_mul h (reciprocal hn) (by norm_num)
      (mul_nonneg hX (le_trans (by norm_num) (factor hn)))
    refine le_trans (by linarith only [hP] : (0.00000297601:ℝ) * H N ≤
      12.9023388 * H N * 0.04458 * 0.000005174) (hx.trans ?_)
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun t _ ↦ ?_)
    unfold Ideal53.price
    ring

#print axioms lower004

open Filter Anchor57 Base59 R70A15
open Base60 (b missed off)
open private Article169.R70A15.budget from R70A15
open private Article169.Refund74.incidence from Refund74
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.BQ04.low_floor from Route60.Q04
variable {r : ℕ}
set_option maxHeartbeats 18000000

/-- The pair budget must include the new side as well as the two early bands. -/
theorem budget4 (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * (b N p + (side N p).card) ≤ 1148 := by
  have aux (s : List ℕ) : Duo55.hits s + s.count 4 ≤ s.length := by
    unfold Duo55.hits
    induction s with
    | nil => simp
    | cons i s ih =>
      by_cases h : i < 3
      · have h4 : i ≠ 4 := by omega
        simp [h,h4]
        omega
      · by_cases h4 : i = 4 <;> simp [h,h4] <;> omega
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have hl : Base60.h N p + (side N p).card ≤ (V20.low N (N-p)).length := by
    rw [side,BN01.band_card hp (by decide : 4 < 16)]
    exact aux _
  have ha : (V20.low N (N-p)).count 0 ≤ Base60.h N p := by
    have he : ((V20.low N (N-p)).filter (· < 3)).count 0 = (V20.low N (N-p)).count 0 := by
      simp [List.count_filter]
    rw [← he]
    exact List.count_le_length
  unfold b Base60.a
  omega

def lateRow (N p r : ℕ) : ℝ :=
  ∑ i ∈ range 16 \ range 4, ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0

def latePaid (N p : ℕ) := ∑ r ∈ start N p, lateRow N p r

open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ13.off_split from Route60.Q13


private theorem late_row_floor (hr : r ∈ start N p) :
    (571/1132:ℝ) * (side N p).card ≤ lateRow N p r := by
  unfold lateRow
  refine le_trans ?_ (single_le_sum (fun i _ ↦ sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q) (by decide : 4 ∈ range 16 \ range 4))
  rw [side,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun q hq ↦ ?_
  have hne : r ≠ q := fun h ↦ (by decide : (4:ℕ) ≠ 0)
    ((mem_filter.mp hq).2.symm.trans (mem_filter.mp (h ▸ (mem_filter.mp hr).1 :
      q ∈ J12a.band N 0)).2)
  by_cases hd : q ∣ N-p
  · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right (by decide : (4:ℕ) ≠ 0)]
    obtain ⟨hl,hu⟩ := BM19.start_size hr
    unfold ordinary at hl
    have he := (mem_filter.mp hq).2
    have h := Z18.below_next (N := N) (q := q) (show Tables.level N q < 24 by omega)
    rw [he] at h
    change V04.size N q < (((607:ℚ)/4000:ℚ):ℝ) at h
    norm_num at h
    rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
    unfold Base57.pay Base57.y
    exact le_trans (by linarith only [hu,h]) (le_max_right _ _)
  · simp only [hd,and_false,ite_false,le_refl]

theorem late_floor (N p : ℕ) :
    (571/1132:ℝ) * ((start N p).card * ((side N p).card:ℝ)) ≤ latePaid N p := by
  have h := sum_le_sum (s := start N p) fun _ hr ↦ late_row_floor hr
  rw [sum_const,nsmul_eq_mul] at h
  unfold latePaid
  linarith only [h]

/-- Restore all rows 4 through 15 in the paid-row inequality of Side75A16. -/
theorem paid_rows (hp : p ∈ V20.survivors N) (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (160/283:ℝ) * (Base60.b N p:ℝ) + lateRow N p r ≤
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
      (160/283:ℝ) * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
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
  change _ + (∑ i ∈ range 16 \ range 4, row i) ≤ ∑ i ∈ range 16, row i
  rw [← sum_sdiff (range_mono (by decide : 4 ≤ 16)),add_comm (∑ i ∈ range 16 \ range 4, row i)]
  refine add_le_add (le_trans (b := ∑ i ∈ range 3, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 3 ≤ 4)) (fun i _ _ ↦ pos i))) le_rfl
  rw [BQ01.card hp,Article169.BQ13.off_split,Nat.cast_add,mul_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide) (by decide),side 2 (by decide) (by decide)]


/-- A per-prime maximum keeps the entire late payment when there are exactly two anchors.
At higher multiplicities the second alternative uses the remaining cubic-quartic slack. -/
def bonus (N p : ℕ) : ℝ :=
  if 2 ≤ (start N p).card then max (latePaid N p)
    ((571/1698:ℝ) * (((start N p).card.choose 2:ℝ) * (side N p).card)) else 0

def gain (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, bonus N p

theorem two (hk : (start N p).card = 2) : bonus N p = latePaid N p := by
  have h := late_floor N p
  rw [bonus,ite_eq_left (by omega),max_eq_left]
  rw [hk] at h ⊢
  norm_num [Nat.choose] at h ⊢
  linarith only [h,Nat.cast_nonneg (α := ℝ) (side N p).card]

theorem fit4 {d a : ℝ} (fit : Side75A16.Fits d a 3 4)
    (ha : 571/1698 ≤ a) (hd : d - 571/1132 ≤ 2 * (a - 571/1698))
    (k j l : ℕ) (hk : 2 ≤ k) (hc : 100*k + 120*(j+l) ≤ 1148) :
    a * ((k.choose 2:ℝ) * j) + 3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) +
      (571/1698)*((k.choose 2:ℝ)*l) ≤
      (k:ℝ) * ((k:ℝ) - 2 + d*j) + (571/1132)*((k:ℝ)*l) := by
  by_cases h : k ≤ 4
  · have hi : (571/1698:ℝ) * (k.choose 2:ℝ) ≤ (571/1132) * k := by
      interval_cases k <;> norm_num [Nat.choose]
    linarith only [fit k j hk (by omega),mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) l)]
  · have hu : k ≤ 11 := by omega
    have hi : 2 * (k:ℝ) ≤ (k.choose 2:ℝ) := by
      have hx : 5 ≤ k := by omega
      interval_cases k <;> norm_num [Nat.choose]
    have hf := fit k (j+l) hk hc
    rw [Nat.cast_add] at hf
    have hm := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) k)
    have hr := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha)
    linarith only [hf,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) l)]


theorem point {a u f : ℝ} (fit : Side75A16.Fits (160/283 + u) a 3 4)
    (ha : 571/1698 ≤ a) (hd : 160/283 + u - 571/1132 ≤ 2 * (a - 571/1698))
    (hn : threshold ≤ N) (hp : p ∈ Base57.clean N)
    (hf : u * ((start N p).card * (b N p:ℝ)) ≤ f) (hf0 : 0 ≤ f) :
    a * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      bonus N p ≤ Recovery67.extra N p + f := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      sum_const,nsmul_eq_mul,← latePaid] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack,bonus,ite_eq_left hk,← le_sub_iff_add_le',
      max_le_iff]
    constructor
    · linarith only [fit _ _ hk (Article169.R70A15.budget hv),hi,h,hf]
    · linarith only [fit4 fit ha hd _ _ _ hk (budget4 hv),late_floor N p,hi,h,hf]
  · rw [bonus,ite_eq_right hk,Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) hf0

/-- Retain the full signed late sum while transporting the three existing moments.
This extends the clean-subset argument of Side75A16.aggregate. -/
theorem aggregate {a u : ℝ} (fit : Side75A16.Fits (160/283 + u) a 3 4) (ha : 571/1698 ≤ a)
    (hd : 160/283 + u - 571/1132 ≤ 2 * (a - 571/1698))
    (hn : threshold ≤ N) (f : ℕ → ℝ)
    (hf : ∀ p ∈ Base57.clean N, u * ((start N p).card * (b N p:ℝ)) ≤ f p)
    (hf0 : ∀ p, 0 ≤ f p) :
    a * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + gain N ≤ outside N + ∑ p ∈ Base57.clean N \ single N, f p := by
  let w (p : ℕ) := ((start N p).card.choose 2:ℝ) * Base60.b N p
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed N - (∑ p ∈ Base57.clean N, w p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    change (∑ p ∈ V20.survivors N, w p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ ?_) ?_
    · have hc := Article169.R70A15.budget (mem_sdiff.mp hp).1
      have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
      unfold w
      exact_mod_cast (show (start N p).card.choose 2 * Base60.b N p ≤ 605 from
        Nat.mul_le_mul ha (show Base60.b N p ≤ 11 by omega))
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have h0 : (∑ p ∈ single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ single N, w p := by
    rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]

  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have h3 := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h3
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point fit ha hd hn (mem_sdiff.mp hp).1 (hf p (mem_sdiff.mp hp).1) (hf0 p)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold w at hw
  unfold outside gain
  linarith only [mul_le_mul_of_nonneg_left hw (by linarith only [ha] : 0 ≤ a),h3,h4,hv]

theorem mixed (hn : threshold ≤ N) :
    (320/849) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + gain N ≤ outside N := by
  have h : Side75A16.Fits (160/283 + 0) (320/849) 3 4 := by rw [add_zero]; exact Side75A16.finite.1
  simpa using aggregate h (by norm_num) (by norm_num) hn (fun _ ↦ 0) (by simp) (by simp)

theorem mixed_panel (hn : threshold ≤ N) :
    (9443/16980) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + gain N ≤ outside N + Panel74.unused N := by
  have fit : Side75A16.Fits (160/283 + 589/1698) (9443/16980) 3 4 := by
    rw [show (160/283 + 589/1698:ℝ) = 1549/1698 by norm_num]
    exact Side75A16.finite.2
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨(mem_inter.mp (Finset.mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (Finset.mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  refine (aggregate fit (by norm_num) (by norm_num) hn
    (fun p ↦ Article169.R66A12.row N p (R70A04.price N))
    (fun _ hp ↦ Article169.Refund74.incidence (mem_inter.mp hp).1)
    (fun _ ↦ Article169.R66A12.row_nonneg _ _ _)).trans ?_
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _))


theorem gain_lower (hn : threshold ≤ N) :
    (571/1698) * (missed004 N - 1210 * (H N / 10^150)) ≤ gain N := by
  let w (p : ℕ) := ((start N p).card.choose 2:ℝ) * (side N p).card
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed004 N - (∑ p ∈ Base57.clean N, w p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    change (∑ p ∈ V20.survivors N, w p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ ?_) ?_
    · have hc := budget4 (mem_sdiff.mp hp).1
      have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
      unfold w
      exact_mod_cast (show (start N p).card.choose 2 * (side N p).card ≤ 605 from
        Nat.mul_le_mul ha (show (side N p).card ≤ 11 by omega))
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have h0 : (∑ p ∈ single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed004 N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ single N, w p := by
    rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 571/1698)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  unfold bonus w
  split
  · exact le_max_right _ _
  next hk => simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    0.000001000766613663 * H N - (571/566) * totalErr N < gain N := by
  linarith only [gain_lower hn,lower004 hn he,P13.hpos (above hn)]

theorem outside_lower (hn : threshold ≤ N) (he : Even N) :
    0.01537926016561382 * H N + 0.01799965738875 * (H N / Real.log N) -
      (70579/2830) * totalErr N < outside N := by
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [mixed hn,analytic hn he,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,R71A13.triples_with_log_finer hn he,hp,hq]


open private Article169.R66A11.exchange from R66A11

/-- All ordered anchor-side fees on the clean multiple-anchor support. -/
def multi (N : ℕ) := (Base57.clean N).filter fun p ↦ 2 ≤ (start N p).card
def pairRows (N : ℕ) := ∑ p ∈ multi N, latePaid N p

theorem pairRows_le (N : ℕ) : pairRows N ≤ gain N := by
  have hs : multi N ⊆ Base57.clean N \ single N := by
    intro p hp
    obtain ⟨hc,hk⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hc,fun h ↦ by have := (mem_filter.mp h).2; omega⟩
  refine le_trans (sum_le_sum (s := multi N) (g := bonus N) fun p hp ↦ ?_) ?_
  · rw [bonus,ite_eq_left (mem_filter.mp hp).2]
    exact le_max_left _ _
  · exact sum_le_sum_of_subset_of_nonneg hs fun p hp hx ↦ by
      have hk : ¬ 2 ≤ (start N p).card := fun h ↦ hx (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
      rw [bonus,ite_eq_right hk]

/-- The multi-anchor sum can also be computed by signed subtraction from all
twelve ordered debits. No third-moment approximation occurs in this identity. -/
theorem signed (N : ℕ) :
    pairRows N = (∑ i ∈ range 16 \ range 4, R66A11.debit N i) -
      (∑ p ∈ single N, latePaid N p) -
      (∑ p ∈ V20.survivors N \ Base57.clean N, latePaid N p) := by
  have hall : (∑ i ∈ range 16 \ range 4, R66A11.debit N i) =
      ∑ p ∈ V20.survivors N, latePaid N p := by
    simp only [Article169.R66A11.exchange,latePaid,lateRow]
    rw [sum_comm (s := range 16 \ range 4)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_comm (s := range 16 \ range 4)]
  have he : pairRows N = ∑ p ∈ Base57.clean N \ single N, latePaid N p := by
    unfold pairRows
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hc,hk⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨hc,fun h ↦ by have := (mem_filter.mp h).2; omega⟩
    · intro p hp hx
      obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
      have h1 : (start N p).card ≠ 1 := fun h ↦ hs (mem_filter.mpr ⟨hc,h⟩)
      have h2 : ¬ 2 ≤ (start N p).card := fun h ↦ hx (mem_filter.mpr ⟨hc,h⟩)
      rw [latePaid,card_eq_zero.mp (by omega : (start N p).card = 0),sum_empty]
  rw [he,hall,sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),
    sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)]
  ring

/-- The physical late payments alone cover at least one third of the bonus.
The factor three is needed only for the high-multiplicity alternative. -/
theorem gain_le_three (N : ℕ) : gain N ≤ 3 * pairRows N := by
  have aux (k j : ℕ) (hc : 100*k + 120*j ≤ 1148) :
      2 * (k.choose 2 * j) ≤ 9 * (k*j) := by
    have hu : k ≤ 11 := by omega
    interval_cases k <;> norm_num [Nat.choose] <;> omega
  have he : gain N = ∑ p ∈ multi N, bonus N p := by
    symm
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hc,hk⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨hc,fun h ↦ by have := (mem_filter.mp h).2; omega⟩
    · intro p hp hx
      have hk : ¬ 2 ≤ (start N p).card := fun h ↦ hx (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
      rw [bonus,ite_eq_right hk]
  rw [he,pairRows,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  have hb := budget4 (mem_inter.mp hc).1
  have hr : 2 * (((start N p).card.choose 2:ℝ) * (side N p).card) ≤
      9 * ((start N p).card * ((side N p).card:ℝ)) := by
    exact_mod_cast aux (start N p).card (side N p).card (by omega)
  rw [bonus,ite_eq_left hk,max_le_iff]
  have hn : 0 ≤ latePaid N p := le_trans (by positivity) (late_floor N p)
  constructor <;> linarith only [hn,hr,late_floor N p]

theorem pairRows_lower (hn : threshold ≤ N) (he : Even N) :
    0.000000333588871221 * H N - (571/1698) * totalErr N < pairRows N := by
  linarith only [analytic hn he,gain_le_three N]

/-- Exact two-anchor traffic is fully retained, irrespective of how many sides hit. -/
theorem two_le (N : ℕ) :
    (∑ p ∈ Base57.clean N with (start N p).card = 2, latePaid N p) ≤ gain N := by
  refine le_trans ?_ (pairRows_le N)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.ge⟩
  · intro p _ _
    exact le_trans (by positivity) (late_floor N p)

/-- The signed estimate and the sieve estimate are alternatives for the same money. -/
theorem outside_signed (hn : threshold ≤ N) (he : Even N) :
    (320/849) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N +
      max ((∑ i ∈ range 16 \ range 4, R66A11.debit N i) -
        (∑ p ∈ single N, latePaid N p) -
        (∑ p ∈ V20.survivors N \ Base57.clean N, latePaid N p))
        (0.000001000766613663 * H N - (571/566) * totalErr N) ≤ outside N := by
  rw [← signed N]
  exact le_trans (add_le_add le_rfl (max_le (pairRows_le N) (analytic hn he).le)) (mixed hn)

/-- Use the sharper anchor normalization of Side75A14 and retain the full panel surplus. -/
theorem ranks_panel (hn : threshold ≤ N) (he : Even N) :
    0.59734476474963448 * H N + 0.604150795148261 * (H N / Real.log N) +
      3 * Base58.triples N - (154799/5660) * totalErr N -
      Reduction74.cost N + Panel74.surplus N < ((Band59.short N).card:ℝ) := by
  have hd := Rank70.debit_le hn
  unfold Rank70.debit at hd
  unfold Reduction74.cost
  linarith only [Side75A14.short_raw hn he,mixed_panel hn,analytic hn he,
    R71A12.mixed_lower hn he,QuarticEnvelope74.bound hn he,hd,Panel74.priced hn he,
    P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {β : ℝ} (hb : Band59.index ≤ β) :
    0.61984433648580448 * H N + 0.626650366884206 * (H N / Real.log N) -
      (154799/5660 + 9) * totalErr N - Reduction74.cost N + Panel74.surplus N <
      (D β N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks_panel hn he,R71A13.triples_with_log_finer hn he,hq]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.65962139143503448 * H N + 0.604150795148261 * (H N / Real.log N) -
      (154799/5660 - 9) * totalErr N - Reduction74.cost N + Panel74.surplus N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks_panel hn he,hs]

#print axioms mixed
#print axioms mixed_panel
#print axioms analytic
#print axioms outside_lower
#print axioms two
#print axioms pairRows_lower
#print axioms two_le
#print axioms outside_signed
#print axioms floor_count
#print axioms joint
end Article169.Next75A02
