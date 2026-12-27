import R71A12
import R70A16
import R71A13

/-! The 011 moment has a single prime in band zero and an unordered
pair in band one. Keep the density common to both sides of the dual. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.Next75A19
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open Base60 (other)
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.apart
  Article169.BQ14.support Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BG17.fits from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
open private Article169.R71A13.mass_finer from R71A13
open private Article169.R70A16.cover Article169.R70A16.rectangle
  Article169.R70A16.num01 from R70A16
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}

private def marked (N : ℕ) :=
  (Article169.BQ14.rows (J12a.band N 0) (J12a.band N 1)).image Article169.BQ14.pack

private theorem sub (N : ℕ) : J12a.band N 1 ⊆ other N := by
  rw [Article169.BQ01.other_eq]
  exact subset_union_left

private theorem dis (N : ℕ) : Disjoint (J12a.band N 0) (J12a.band N 1) :=
  (Article169.BQ14.apart N).mono_right (sub N)

private theorem subset (N : ℕ) : marked N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support (Article169.BQ14.first N)
    ((sub N).trans (Article169.BQ14.side_sub N)) (dis N)

private theorem mass1 (hn : threshold ≤ N) :
    0.1293560212119 ≤ Z10.mass (J12a.band N 1) := by
  refine le_trans ?_ (BD11.band_lower hn (by decide : 1 < 16))
  rw [show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=11) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

private theorem reciprocal (hn : threshold ≤ N) :
    0.00157024096120148004 ≤ ∑ t ∈ marked N, 1 / ((modulus t).totient : ℝ) := by
  have hd := dis N
  have hm := Article169.R71A13.mass_finer hn
  have hp := BD11.pair_lower hn (filter_subset _ _) (by norm_num) (mass1 hn)
  refine le_trans (by norm_num :
    (0.00157024096120148004:ℝ) ≤ 0.187682163034 *
      (0.1293560212119 * (0.1293560212119 - 1/10^20) / 2))
    ((mul_le_mul hm hp (by norm_num) (by linarith only [hm])).trans_eq ?_)
  rw [marked,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (Article169.BQ14.first N hq)
  have sub := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (sub h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (Article169.BQ14.side_sub N (Article169.Next75A19.sub N (sub ha))))).mpr (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

/-- The product has exponent at least ordinary + 2 × 0.105.
Dividing the remaining level exponent by ordinary gives 2.33093951. -/
private theorem level_range (hn : threshold ≤ N) (ht : t ∈ marked N) :
    let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
    0 < s ∧ s ≤ 2.33093951 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have lo : (N:ℝ) ^ (ordinary + 0.105 * 2) ≤ (modulus t:ℝ) := by
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have nq : q ∉ u := fun h ↦ disjoint_left.mp (dis N) hq (hs h)
    have ql : (N:ℝ) ^ ordinary ≤ q :=
      Nat.ceil_le.mp (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.1
    change _ ≤ (modulus (insert q u):ℝ)
    rw [modulus,prod_insert nq,Nat.cast_mul,rpow_add h0]
    refine mul_le_mul ql ?_ (by positivity) (by positivity)
    rw [show (2:ℝ) = (u.card:ℝ) by rw [hc]; norm_num,
      Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    have he := Article169.BQ14.side_sub N (sub N (hs hq))
    have hv : Tables.level N q ≠ 0 := by rw [(mem_filter.mp (hs hq)).2]; decide
    rw [ne_eq,Q01.level_zero_iff] at hv
    change ¬ V04.size N q < 21/200 at hv
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (BD05.early_prime N q he).pos
    rw [← log_le_log_iff (by positivity) hq0,log_rpow h0]
    exact (le_div_iff₀ (log_pos hN)).mp (by norm_num [V04.size] at hv ⊢; exact hv)
  have hm : 0 < (modulus t:ℝ) := lt_of_lt_of_le (by positivity) lo
  have right : Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ) ^ (0.499899 - (ordinary + 0.105 * 2)) := by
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

private theorem chord {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 2.33093951) :
    0.86385905190927 * s - 1.72771810381854 ≤ log (s-1) := by
  have he : 0.2858850913479183782577 ≤ log (1.33093951:ℝ) := by
    let x := (0.33093951:ℝ) / 2.33093951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 9
    rw [show (1+x)/(1-x) = 1.33093951 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  let a := (s-2)/0.33093951
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hb : 0 ≤ 1-a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.33093951)).mpr (by linarith only [hu])
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1.33093951:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    ha hb (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
  rw [show a * 1.33093951 + (1-a) * 1 = s-1 by unfold a; ring] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he ha).trans h)
  unfold a
  exact le_of_eq (by ring)

private theorem dual {s : ℝ} (hs : 0 < s) (hu : s ≤ 2.33093951) :
    3.077190977859993 ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps +
      1.72771810381854 * (buchstabF cBuchstab s + 25000 * Mertens52.eps) := by
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  rw [buchstabF_on_zero_three _ hs (by linarith only [hu])]
  suffices h : 3.077190977859993 ≤ buchstabf cBuchstab s + 1.72771810381854 * (cBuchstab / s) by
    linarith only [h,hp]
  have hK : (3.077190977859993 : ℝ) ≤ 0.86385905190927 * 3.56214474 := by norm_num
  by_cases hl : 2 ≤ s
  · rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),← mul_div_assoc,← add_div,
      le_div_iff₀ hs]
    have hKs := mul_le_mul_of_nonneg_right hK hs.le
    linarith only [mul_le_mul_of_nonneg_left (chord hl hu) cBuchstab_pos.le,
      mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hs.le,hKs]
  · rw [buchstabf_le_two _ (le_of_not_ge hl),zero_add,← mul_div_assoc,le_div_iff₀ hs]
    have hsprime : s < 2 := lt_of_not_ge hl
    have hlt := mul_lt_mul_of_pos_left hsprime (by norm_num : (0:ℝ) < 3.077190977859993)
    have hc := mul_le_mul_of_nonneg_left Article169.R66A01.constant_lower
      (by norm_num : (0:ℝ) ≤ 1.72771810381854)
    have hK2 : (3.077190977859993 : ℝ) * 2 ≤ 1.72771810381854 * 3.56214474 := by norm_num
    linarith only [hlt,hc,hK2]

/-! On the high-exponent corner the sieve parameter drops below two.
Retain the resulting slack in successive disjoint intervals of its value. -/
open private Article169.BD11.inside from Route55.D11

private def strip (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun p => ¬ p ∣ N)

private def mass (a b : ℝ) := 2*((b-a)/(b+a)) - 2/10^12

private theorem strip_mass (hn : threshold ≤ N) {a b : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : mass a b ≤ Z10.mass (strip N a b) := by
  refine le_trans ?_ (BD11.interval_lower hn ha hab hb)
  refine sub_le_sub ?_ le_rfl
  let x := (b-a)/(b+a)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b+a := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) hb0.le
  have hy : x < 1 := (div_lt_iff₀ hb0).mpr (by linarith)
  have h := sum_range_le_log_div hx hy 1
  have eq : (1+x)/(1-x) = b/a := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) ha0.ne']
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [x] at h
  linarith only [h]

private theorem strip_sub (hn : threshold ≤ N) {a b : ℝ} {i : ℕ} (hi : i < 16)
    (ha : Range52.edge i ≤ a) (hb : b = Range52.edge (i+1)) :
    strip N a b ⊆ J12a.band N i := by
  rw [BD11.band_eq hn hi,← hb]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun h' ↦ g (hpr (hz ha) h')⟩,hd⟩

private def box (N : ℕ) (x y : ℝ) :=
  (Article169.BQ14.rows (strip N x 0.105) (strip N y 0.1195)).image Article169.BQ14.pack

private def gap (N : ℕ) (t : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N t) +
  1.72771810381854 * Kernel53.factor true N ordinary (BE07.radius N t) - 3.077190977859993

private theorem gap_nonneg (hn : threshold ≤ N) (ht : t ∈ marked N) : 0 ≤ gap N t := by
  obtain ⟨hl,hu⟩ := level_range hn ht
  unfold gap
  apply sub_nonneg.mpr
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
  exact dual hl hu

private def gain (N : ℕ) (u : ℝ) :=
  ∑ t ∈ marked N, min (gap N t) u * (1 / ((modulus t).totient : ℝ))

private theorem box_gap (hn : threshold ≤ N) {x y v : ℝ} (hv : 0.00001 ≤ v)
    (hxy : (3.077190977859993 + v) * ((0.499899 - (x + y * 2)) / ordinary) ≤
      1.72771810381854 * 3.56214474)
    (ht : t ∈ box N x y) (hmk : t ∈ marked N) : v ≤ gap N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have lo : (N:ℝ) ^ (x + y * 2) ≤ (modulus t:ℝ) := by
    obtain ⟨⟨q,u⟩,hx,he⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have nq : q ∉ u := by
      have h3 := (mem_powersetCard.mp (subset N hmk)).2
      rw [← he] at h3
      change (insert q u).card = 3 at h3
      intro h
      rw [insert_eq_of_mem h,hc] at h3
      contradiction
    have ql : (N:ℝ) ^ x ≤ q :=
      Nat.ceil_le.mp (Article169.BD11.inside (mem_filter.mp hq).1).2.1
    rw [← he]
    change _ ≤ (modulus (insert q u):ℝ)
    rw [modulus,prod_insert nq,Nat.cast_mul,rpow_add h0]
    refine mul_le_mul ql ?_ (by positivity) (by positivity)
    rw [show (2:ℝ) = (u.card:ℝ) by rw [hc]; norm_num,
      Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    exact Nat.ceil_le.mp (Article169.BD11.inside (mem_filter.mp (hs hq)).1).2.1
  have hm : 0 < (modulus t:ℝ) := lt_of_lt_of_le (by positivity) lo
  have right : Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ) ^ (0.499899 - (x + y * 2)) := by
    apply le_of_mul_le_mul_left _ hm
    refine (BG17.support hn (subset N hmk)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← rpow_add h0,add_sub_cancel]
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  obtain ⟨hl,hu⟩ := level_range hn hmk
  change 0 < s at hl
  change s ≤ 2.33093951 at hu
  have hs : s ≤ (0.499899 - (x + y * 2)) / ordinary := by
    have left : (N:ℝ) ^ ordinary ≤ Kernel53.level N ordinary (BE07.radius N t) := le_max_left _ _
    have hb := log_le_log (lt_of_lt_of_le (by positivity) left) right
    rw [log_rpow h0] at hb
    have ho : 0 < ordinary := by norm_num [ordinary]
    unfold s Core53.z
    rw [log_rpow h0,div_le_iff₀ (mul_pos ho (log_pos hN)),← mul_assoc,div_mul_cancel₀ _ ho.ne']
    exact hb
  have ha := (mul_le_mul_of_nonneg_left hs (by linarith only [hv] :
    0 ≤ 3.077190977859993 + v)).trans hxy
  have hb : 3.077190977859993 + v ≤ 1.72771810381854 * (cBuchstab/s) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    exact ha.trans (mul_le_mul_of_nonneg_left Article169.R66A01.constant_lower (by norm_num))
  have h2 : s ≤ 2 := by linarith only [ha,mul_le_mul_of_nonneg_right hv hl.le]
  have hp : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  unfold gap
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,ite_true]
  rw [buchstabf_le_two _ h2,buchstabF_on_zero_three _ hl (by linarith only [hu])]
  linarith only [hb,hp]

/-- Each box pays a different slice of the dual slack. On the box
both caps are attained, and elsewhere increasing the cap can only help.
This permits overlaps among the boxes without counting any slack twice. -/
private theorem step (hn : threshold ≤ N) (x y u v w : ℝ)
    (hx : ordinary ≤ x) (hx' : x ≤ 0.105) (hy : 0.105 ≤ y) (hy' : y ≤ 0.1195)
    (hm : 0 ≤ mass x 0.105) (hm' : 1/10^20 ≤ mass y 0.1195)
    (hu : u ≤ v) (hv : 0.00001 ≤ v)
    (hxy : (3.077190977859993 + v) * ((0.499899 - (x + y * 2)) / ordinary) ≤
      1.72771810381854 * 3.56214474)
    (hw : w ≤ (v-u) * (mass x 0.105 *
      (mass y 0.1195 * (mass y 0.1195 - 1/10^20) / 2))) :
    w ≤ gain N v - gain N u := by
  have hX : strip N x 0.105 ⊆ J12a.band N 0 := by
    apply strip_sub hn (by decide)
    · simpa [Range52.edge,Tables.edges,List.getD,ordinary] using hx
    · norm_num [Range52.edge,Tables.edges,List.getD]
  have hY : strip N y 0.1195 ⊆ J12a.band N 1 := by
    apply strip_sub hn (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hy ⊢
      exact hy
    · norm_num [Range52.edge,Tables.edges,List.getD]
  have hd := (dis N).mono hX hY
  have hs : box N x y ⊆ marked N := by
    apply image_mono
    refine product_subset_product hX ?_
    exact fun z hz ↦ mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hz).1.trans hY,(mem_powersetCard.mp hz).2⟩
  have h0 := strip_mass hn ((show (0.01:ℝ) ≤ ordinary by norm_num [ordinary]).trans hx)
    hx' (by norm_num)
  have h1 := strip_mass hn ((show (0.01:ℝ) ≤ 0.105 by norm_num).trans hy) hy' (by norm_num)
  have hp := BD11.pair_lower hn (hY.trans (filter_subset _ _)) hm' h1
  have he : Z10.mass (strip N x 0.105) * Z10.layer (strip N y 0.1195) 2 =
      ∑ t ∈ box N x y, 1 / ((modulus t).totient : ℝ) := by
    rw [box,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
      Z10.mass,Z10.layer,sum_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu ↦ ?_
    have pq := BD05.early_prime N q (Article169.BQ14.first N (hX hq))
    have sub := (mem_powersetCard.mp hu).1
    have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (sub h)
    have co : Nat.Coprime q (modulus u) := by
      refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
      exact (Nat.coprime_primes pq (BD05.early_prime N a
        (Article169.BQ14.side_sub N (Article169.Next75A19.sub N (hY (sub ha)))))).mpr (fun h ↦ nq (h.symm ▸ ha))
    change _ = 1 / ((modulus (insert q u)).totient : ℝ)
    rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
      Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
    simp only [one_div,mul_inv]

  have hpos : 0 ≤ mass y 0.1195 * (mass y 0.1195 - 1/10^20) / 2 :=
    div_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/10^20).trans hm')
      (sub_nonneg.mpr hm')) (by norm_num)
  refine hw.trans ((mul_le_mul_of_nonneg_left
    ((mul_le_mul h0 hp hpos (hm.trans h0)).trans_eq he) (sub_nonneg.mpr hu)).trans ?_)
  rw [gain,gain,← sum_sub_distrib,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun t _ _ ↦
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (min_le_min le_rfl hu) (by positivity)))
  refine sum_le_sum fun t ht ↦ ?_
  have hg := box_gap hn hv hxy ht (hs ht)
  rw [min_eq_right hg,min_eq_right (hu.trans hg),sub_mul]

/- The following rational endpoints are checked one interval at a time.
Only the lower endpoints of the two bands move, and the final caps telescope. -/
private theorem cut0 (hn : threshold ≤ N) :
    0.0000007463135446133 ≤ gain N 0.010277178 - gain N 0 := by
  apply step hn 0.099138 0.113638
  all_goals norm_num [mass,ordinary]

private theorem cut1 (hn : threshold ≤ N) :
    0.0000006772846050307 ≤ gain N 0.0206159983 - gain N 0.010277178 := by
  apply step hn 0.099331 0.113831
  all_goals norm_num [mass,ordinary]

private theorem cut2 (hn : threshold ≤ N) :
    0.0000006327625181104 ≤ gain N 0.0314031107 - gain N 0.0206159983 := by
  apply step hn 0.099531 0.114031
  all_goals norm_num [mass,ordinary]

private theorem cut3 (hn : threshold ≤ N) :
    0.0000005858395415366 ≤ gain N 0.0426471735 - gain N 0.0314031107 := by
  apply step hn 0.099738 0.114238
  all_goals norm_num [mass,ordinary]

private theorem cut4 (hn : threshold ≤ N) :
    0.00000053712347263 ≤ gain N 0.0543573054 - gain N 0.0426471735 := by
  apply step hn 0.099952 0.114452
  all_goals norm_num [mass,ordinary]

private theorem cut5 (hn : threshold ≤ N) :
    0.0000004929504627443 ≤ gain N 0.0667091755 - gain N 0.0543573054 := by
  apply step hn 0.100176 0.114676
  all_goals norm_num [mass,ordinary]

private theorem cut6 (hn : threshold ≤ N) :
    0.0000004441703620664 ≤ gain N 0.0796611428 - gain N 0.0667091755 := by
  apply step hn 0.100409 0.114909
  all_goals norm_num [mass,ordinary]

private theorem cut7 (hn : threshold ≤ N) :
    0.0000003982473298269 ≤ gain N 0.0933957676 - gain N 0.0796611428 := by
  apply step hn 0.100654 0.115154
  all_goals norm_num [mass,ordinary]

private theorem cut8 (hn : threshold ≤ N) :
    0.0000003509544427768 ≤ gain N 0.1079889548 - gain N 0.0933957676 := by
  apply step hn 0.100912 0.115412
  all_goals norm_num [mass,ordinary]

private theorem cut9 (hn : threshold ≤ N) :
    0.0000003044551894598 ≤ gain N 0.1236349585 - gain N 0.1079889548 := by
  apply step hn 0.101186 0.115686
  all_goals norm_num [mass,ordinary]

private theorem cut10 (hn : threshold ≤ N) :
    0.0000002584195092114 ≤ gain N 0.1405948614 - gain N 0.1236349585 := by
  apply step hn 0.10148 0.11598
  all_goals norm_num [mass,ordinary]

private theorem cut11 (hn : threshold ≤ N) :
    0.0000002118321126705 ≤ gain N 0.1591427463 - gain N 0.1405948614 := by
  apply step hn 0.101798 0.116298
  all_goals norm_num [mass,ordinary]

private theorem cut12 (hn : threshold ≤ N) :
    0.0000001662796459923 ≤ gain N 0.1798652636 - gain N 0.1591427463 := by
  apply step hn 0.102149 0.116649
  all_goals norm_num [mass,ordinary]

private theorem cut13 (hn : threshold ≤ N) :
    0.0000001207885943521 ≤ gain N 0.203565423 - gain N 0.1798652636 := by
  apply step hn 0.102545 0.117045
  all_goals norm_num [mass,ordinary]

private theorem cut14 (hn : threshold ≤ N) :
    0.0000000763738363416 ≤ gain N 0.2319619047 - gain N 0.203565423 := by
  apply step hn 0.103012 0.117512
  all_goals norm_num [mass,ordinary]

private theorem cut15 (hn : threshold ≤ N) :
    0.0000000337782663909 ≤ gain N 0.2692379427 - gain N 0.2319619047 := by
  apply step hn 0.103613 0.118113
  all_goals norm_num [mass,ordinary]

private theorem gain_lower (hn : threshold ≤ N) : 0.0000060375734337540 ≤ gain N 0.2692379427 := by
  have h0 : gain N 0 = 0 := sum_eq_zero fun t ht ↦ by rw [min_eq_right (gap_nonneg hn ht),zero_mul]
  linarith only [h0,
    cut0 hn, cut1 hn, cut2 hn, cut3 hn, cut4 hn, cut5 hn, cut6 hn, cut7 hn,
    cut8 hn, cut9 hn, cut10 hn, cut11 hn, cut12 hn, cut13 hn, cut14 hn, cut15 hn]

private theorem prices (hn : threshold ≤ N) (he : Even N) :
    0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) <
      ∑ t ∈ marked N, Dual69.lowerPrice N t := by
  have hprice : 3.077190977859993 * (T09.X N * Q11.density (small N ordinary)) *
      (∑ t ∈ marked N, 1 / ((modulus t).totient : ℝ)) +
      (T09.X N * Q11.density (small N ordinary)) * gain N 0.2692379427 ≤
      (∑ t ∈ marked N, Dual69.lowerPrice N t) + 1.72771810381854 * ∑ t ∈ marked N, BG17.main N t := by
    rw [gain,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    have hf : 3.077190977859993 + min (gap N t) 0.2692379427 ≤
        Kernel53.factor false N ordinary (BE07.radius N t) +
        1.72771810381854 * Kernel53.factor true N ordinary (BE07.radius N t) := by
      have hl := min_le_left (gap N t) 0.2692379427
      unfold gap at hl ⊢
      linarith only [hl]
    have h := mul_le_mul_of_nonneg_left hf hc
    unfold Dual69.lowerPrice BG17.main Ideal53.price
    convert h using 1 <;> ring
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (reciprocal hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3.077190977859993) hx)
  have hrect := Article169.R70A16.rectangle hn he
    (Article169.R70A16.cover hn (by decide : 0 < 3))
    (Article169.R70A16.cover hn (by decide : 1 < 3)) (dis N)
  have hu : 2 * (∑ t ∈ marked N, BG17.main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * 0.0054201215508710 := by
    refine hrect.trans (mul_le_mul_of_nonneg_left ?_ hx)
    have hc := (Rat.cast_le (K:=ℝ)).mpr Article169.R70A16.num01
    convert hc using 1
  have hp := P13.hpos (above hn)
  linarith only [mul_le_mul_of_nonneg_left (gain_lower hn) hx,h,hprice,hu,R66A01.base_lower hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- Strict 011 lower bound with a single distribution charge, retaining
the term of order H / log N from the common density. -/
theorem mixed_lower_log (hn : threshold ≤ N) (he : Even N) :
    0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N < Fine66.tri N 0 1 := by
  have herr : (∑ t ∈ marked N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (subset N ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (subset N ht)
    exact ⟨l,hl⟩
  change _ < Article169.BQ14.moment N (J12a.band N 0) (J12a.band N 1)
  rw [Article169.BQ14.transpose (Article169.BQ14.first N)
    ((sub N).trans (Article169.BQ14.side_sub N)) (dis N)]
  refine lt_of_lt_of_le ((sub_lt_sub_right (prices hn he) (3 * totalErr N)).trans_le (sub_le_sub_left herr _)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- One first-band mark and two distinct, unordered second-band marks. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.002009511266547 * H N - 3 * totalErr N < Fine66.tri N 0 1 := by
  linarith only [mixed_lower_log hn he,div_nonneg (P13.hpos (above hn)).le
    (Real.log_natCast_nonneg N)]

#print axioms mixed_lower_log
#print axioms mixed_lower
end Article169.Next75A19
