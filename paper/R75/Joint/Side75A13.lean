import R71A12
import Route57.M06
import Route60.Q14

/-! A positive lower sieve on the 003 mixed triples. Band 3 lies outside
Duo55.early. Use a box with both anchors below exponent 0.0914 and
side prime below 0.1389. This permits s = 2.04750651 throughout the box.
The final moment includes all of bands 0 and 3. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Side75A13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BM06.facts from Route57.M06
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {t : Finset ℕ}

def side (N p : ℕ) := (J12a.band N 3).filter fun q => q ∣ N-p

def missed003 (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((Base60.a N p).choose 2 : ℝ) * (side N p).card

private def anchors (N : ℕ) :=
  (primes (Cut.z N 0.0914) \ primes (Cut.z N ordinary)).filter fun q => ¬ q ∣ N

private def markedSide (N : ℕ) :=
  (primes (Cut.z N 0.1389) \ primes (Cut.z N 0.1345)).filter fun q => ¬ q ∣ N

private def family (N : ℕ) :=
  (Article169.BQ14.rows (markedSide N) (anchors N)).image Article169.BQ14.pack

private theorem sub (hn : threshold ≤ N) : anchors N ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : Cut.z N 0.0914 ≤ Cut.z N (Range52.edge (0+1)) :=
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

private theorem sub3 (hn : threshold ≤ N) : markedSide N ⊆ J12a.band N 3 := by
  rw [BD11.band_eq hn (by decide : 3 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : Cut.z N 0.1389 ≤ Cut.z N (Range52.edge (3+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN
      (by norm_num [Range52.edge,Tables.edges,List.getD]))
  have hz : Range52.edge 3 = 0.1345 := by norm_num [Range52.edge,Tables.edges,List.getD]
  rw [hz]
  intro q hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hm
  obtain ⟨hx,hp⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hx).trans_le h),hp⟩,hl⟩,hd⟩

private theorem apart (hn : threshold ≤ N) : Disjoint (markedSide N) (anchors N) := by
  refine disjoint_left.mpr fun q hq h ↦ ?_
  exact (by decide : (3:ℕ) ≠ 0) ((mem_filter.mp (sub3 hn hq)).2.symm.trans (mem_filter.mp (sub hn h)).2)

private theorem prime {i : ℕ} (h : q ∈ J12a.band N i) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1

private theorem eligible (hn : threshold ≤ N) (ht : t ∈ family N) :
    t ∈ Scheme53.eligible N [0,0,3] := by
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
    · exact ⟨(mem_filter.mp (sub3 hn hr)).1, (mem_filter.mp (sub3 hn hr)).2.trans_lt (by decide)⟩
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
    have he : Core53.tag N [0,0,3] = Tables.level N := by funext a; simp [Core53.tag]
    rw [he]
    have hl' := hl.map (Tables.level N)
    simp only [List.map_cons,List.map_nil,(mem_filter.mp (sub3 hn hr)).2,(mem_filter.mp hx0).2,
      (mem_filter.mp hy0).2] at hl'
    refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by decide) ?_
    exact (List.perm_insertionSort (· ≤ ·) _).trans (hl'.trans (by decide))
  · exact fun a ha => (Article169.BM06.facts hn (hall a ha).1).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun a ha => (Article169.BM06.facts hn (hall a ha).1).2.2

private def radius (N : ℕ) := (N:ℝ)^(0.178199:ℝ)

private theorem lev (hn : threshold ≤ N) :
    Kernel53.level N ordinary (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 < N from above hn).le : (1:ℝ) ≤ N)
    (by norm_num [ordinary] : ordinary ≤ (0.178199:ℝ)))

private theorem support (hn : threshold ≤ N) (ht : t ∈ family N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (radius N) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  obtain ⟨⟨r,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have nr : r ∉ u := fun h => disjoint_left.mp (apart hn) hr (hs h)
  have hr' : (r:ℝ) ≤ (N:ℝ)^(0.1389:ℝ) := by
    have hh : r < Cut.z N 0.1389 :=
      mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1).1
    exact (Nat.lt_ceil.mp hh).le
  have hu' : (modulus u:ℝ) ≤ (N:ℝ)^(0.1828:ℝ) := by
    rw [modulus,Nat.cast_prod,show (0.1828:ℝ) = 0.0914 * (u.card:ℝ) by rw [hc]; norm_num,
      rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q hq => ?_
    have hh : q < Cut.z N 0.0914 :=
      mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hs hq)).1).1).1
    exact (Nat.lt_ceil.mp hh).le
  change (modulus (insert r u):ℝ) * _ ≤ _
  rw [show modulus (insert r u) = r * modulus u from prod_insert nr,Nat.cast_mul,lev hn,radius]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hr' hu' (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [← rpow_add hp,← rpow_add hp]
  norm_num

private theorem factor (hn : threshold ≤ N) :
    0.0807461 ≤ Kernel53.factor false N ordinary (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hs : log (Kernel53.level N ordinary (radius N)) / log (Core53.z N ordinary) =
      2.04750651 := by
    rw [lev hn,radius,Core53.z,log_rpow hp,log_rpow hp,
      div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne']
    unfold ordinary
    ring
  have hl : 0.04641258 ≤ log (2.04750651 - 1) := by
    let x := (0.04750651:ℝ) / 2.04750651
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 3
    rw [show (1+x)/(1-x) = 2.04750651 - 1 by norm_num [x]] at h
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
    0.00003859257 ≤ ∑ t ∈ family N, 1 / ((modulus t).totient : ℝ) := by
  have h0 : 0.04896729 ≤ Z10.mass (anchors N) := by
    refine le_trans ?_ (BD11.interval_lower hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary] : ordinary ≤ 0.0914) (by norm_num))
    let x := (0.0914 - ordinary) / (0.0914 + ordinary)
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x,ordinary])
      (show x < 1 by norm_num [x,ordinary]) 3
    rw [show (1+x)/(1-x) = 0.0914 / ordinary by norm_num [x,ordinary]] at h
    norm_num [x,ordinary,sum_range_succ] at h ⊢
    linarith only [h]
  have h3 : 0.03219005 ≤ Z10.mass (markedSide N) := by
    refine le_trans ?_ (BD11.interval_lower hn (by norm_num : (0.01:ℝ) ≤ 0.1345)
      (by norm_num : (0.1345:ℝ) ≤ 0.1389) (by norm_num))
    let x : ℝ := (0.1389 - 0.1345) / (0.1389 + 0.1345)
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 3
    rw [show (1+x)/(1-x) = 0.1389 / 0.1345 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h ⊢
    linarith only [h]
  have h00 := BD11.pair_lower hn ((sub hn).trans (filter_subset _ _)) (by norm_num) h0
  refine le_trans (by norm_num : (0.00003859257:ℝ) ≤
    0.03219005 * (0.04896729 * (0.04896729 - 1/10^20) / 2))
    ((mul_le_mul h3 h00 (by norm_num) (by linarith only [h3])).trans_eq ?_)
  have hd := apart hn
  rw [family,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pr := prime (sub3 hn hr)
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
    (∑ t ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤ missed003 N := by
  rw [family,sum_image (Article169.BQ14.unique (apart hn))]
  simp only [missed003,← Prime55.count_eq,S14.count,← sum_boole]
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
    exact mem_product.mpr ⟨mem_filter.mpr ⟨sub3 hn hr,h r (mem_insert_self _ _)⟩,
      mem_powersetCard.mpr ⟨fun q hq => mem_filter.mpr
        ⟨sub hn (hs hq),h q (mem_insert_of_mem hq)⟩,hc⟩⟩
  have hh := card_le_card hsub
  rw [card_product,card_powersetCard,mul_comm] at hh
  unfold Base60.a
  exact_mod_cast hh

/-- The absolute error is charged once for the whole subfamily with key [0,0,3]. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00004020626 * H N - 3 * totalErr N ≤ missed003 N := by
  have herr : (∑ t ∈ family N, BG08.loss N (fun _ ↦ radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := fun _ ↦ radius N) hn
      (fun _ ht ↦ ⟨[0,0,3],eligible hn ht⟩) (fun _ ht ↦ support hn ht)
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
    refine le_trans (by linarith only [hP] : (0.00004020626:ℝ) * H N ≤
      12.9023388 * H N * 0.0807461 * 0.00003859257) (hx.trans ?_)
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun t _ ↦ ?_)
    unfold Ideal53.price
    ring

#print axioms mixed_lower
end Article169.Side75A13
