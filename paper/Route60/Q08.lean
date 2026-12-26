import Route60.Base60

/-! All early pairs at the radius N^0.499899/(pq). Integrate the nonnegative
deficit of the lower sieve function on both axes using the nine windows of BP17. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.BQ08
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN08.tangent from Route58.N08
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BN05.edge Article169.BN05.spanQ Article169.BN05.tile
  Article169.BN05.tile_early Article169.BN05.covers Article169.BN05.gap_bounds
  Article169.BN05.width Article169.BN05.limit Article169.BN05.zero Article169.BN05.first
  Article169.BN05.moments_bound from Route58.N05
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.hiWt Article169.BP17.loWt Article169.BP17.node
  Article169.BP17.quad Article169.BP17.axis Article169.BP17.quadQ Article169.BP17.weights
  Article169.BP17.size_bounds Article169.BP17.exchange from Route59.P17
attribute [local irreducible] Mertens52.eps
variable {N i p q : ℕ} {x y a b z : ℝ}

private def band (x : ℝ) := ordinary ≤ x ∧ x ≤ 0.1345
private def arg (x y : ℝ) := (0.499899 - (x+y)) * 11.49
private def D (x y : ℝ) := 1 - buchstabf cBuchstab (arg x y)

private theorem bounds (hx : band x) (hy : band y) : 2 ≤ arg x y ∧ arg x y ≤ 4 := by
  unfold band ordinary at hx hy
  unfold arg
  constructor <;> linarith

private theorem nonneg (hx : band x) (hy : band y) : 0 ≤ D x y := by
  obtain ⟨hl,hu⟩ := bounds hx hy
  refine sub_nonneg.mpr ((buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by linarith : 0 < arg x y)) (Set.mem_Ioi.mpr (by norm_num)) hu).trans ?_)
  rw [buchstabf_eq_on_2_4 _ (by norm_num) le_rfl,show (4:ℝ)-1 = 3 by norm_num]
  linarith only [mul_le_mul BD07.constant_upper log_three_lt_d9.le
    (log_nonneg (by norm_num)) (by norm_num)]

private theorem nodes (hi : i < 9) : band (Article169.BP17.node i) ∧ band (Article169.BP17.node (i+1)) := by
  have h : ∀ j ∈ range 10, 100/1149 ≤ Article169.BN05.edge j ∧ Article169.BN05.edge j ≤ 0.1345 := by decide +kernel
  unfold band Article169.BP17.node ordinary
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num,
    show (100:ℝ)/1149 = ((100/1149:ℚ):ℝ) by norm_num]
  exact_mod_cast And.intro (h i (mem_range.mpr (by omega))) (h (i+1) (mem_range.mpr (by omega)))

/-- A rational upper bound for the deficit, using twelve odd powers for log. -/
private def cap (x y : ℚ) : ℚ :=
  let s := (0.499899 - (x+y)) * 11.49
  1 - 3.5621447 * (2 * ∑ j ∈ range 12, ((s-2)/s)^(2*j+1)/(2*(j:ℚ)+1)) / s

private theorem numeric :
    Article169.BP17.quadQ 9 (fun x ↦ Article169.BP17.quadQ 9 (cap x)) ≤ 0.023329543312 := by decide +kernel

private theorem cap_le {u v : ℚ} (hu : band u) (hv : band v) :
    D u v ≤ (cap u v : ℝ) := by
  obtain ⟨hl,hr⟩ := bounds hu hv
  let s := arg u v
  have hs : 0 < s := by unfold s; linarith
  have hx : 0 ≤ (s-2)/s := div_nonneg (sub_nonneg.mpr hl) hs.le
  have h := Real.sum_range_le_log_div hx ((div_lt_one hs).mpr (by linarith)) 12
  rw [show (1+(s-2)/s)/(1-(s-2)/s) = s-1 by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one hs).mpr (by linarith : s-2 < s))).ne']
    field_simp
    ring] at h
  unfold D cap
  rw [buchstabf_eq_on_2_4 _ hl hr]
  dsimp only
  push_cast
  norm_num only [Rat.cast_ofScientific]
  rw [show (499899:ℝ)/1000000 = 0.499899 by norm_num, show (1149:ℝ)/100 = 11.49 by norm_num,
    show (35621447:ℝ)/10000000 = 3.5621447 by norm_num]
  refine sub_le_sub le_rfl (div_le_div_of_nonneg_right ?_ hs.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl])))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold s arg at h
  unfold arg
  linarith only [h]

private theorem sum_cap {f : ℝ → ℝ} {g : ℚ → ℚ}
    (h : ∀ t : ℚ, band t → f t ≤ (g t : ℝ)) : Article169.BP17.quad 9 f ≤ (Article169.BP17.quadQ 9 g : ℝ) := by
  unfold Article169.BP17.quad Article169.BP17.quadQ
  push_cast
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hr,_⟩ := Article169.BP17.weights (mem_range.mp hi)
  obtain ⟨ha,hb⟩ := nodes (mem_range.mp hi)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl) (mul_le_mul_of_nonneg_left (h _ hb) hr)

/-- The tangent to log at the interior point bounds both endpoint values. -/
private theorem secant (hx : band x) (ha : band a) (hb : band b) (hab : a < b) :
    ∃ m : ℝ, 0 ≤ m ∧ D x b = D x a + m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → D x z ≤ D x a + m * (z-a) := by
  have pa : 0 < arg x a := by linarith only [(bounds hx ha).1]
  have pb : 0 < arg x b := by linarith only [(bounds hx hb).1]
  have hle : D x a ≤ D x b :=
    sub_le_sub le_rfl (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr pb)
      (Set.mem_Ioi.mpr pa) (by unfold arg; linarith only [hab]))
  let m := (D x b - D x a) / (b-a)
  have hm := div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hab.le)
  have he : D x b = D x a + m * (b-a) := by
    rw [show m * (b-a) = _ from div_mul_cancel₀ (D x b - D x a) (sub_pos.mpr hab).ne']
    ring
  refine ⟨m,hm,he,fun z hl hu ↦ ?_⟩
  have hz : band z := ⟨ha.1.trans hl,hu.trans hb.2⟩
  have hp : 0 < arg x z - 1 := by linarith only [(bounds hx hz).1]
  have eqn (t : ℝ) (ht : band t) :
      arg x t * (1-D x t) = cBuchstab * log (arg x t-1) := by
    obtain ⟨hr,hs⟩ := bounds hx ht
    rw [D,sub_sub_cancel,buchstabf_eq_on_2_4 _ hr hs,mul_div_cancel₀ _ (by linarith)]
  have tangent (t : ℝ) (ht : band t) :
      arg x t * (1-D x t) ≤ arg x z * (1-D x z) +
        cBuchstab / (arg x z-1) * (arg x t - arg x z) := by
    rw [eqn t ht,eqn z hz]
    have h := Article169.BN08.tangent hp (by linarith only [(bounds hx ht).1] : 0 < arg x t-1)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h cBuchstab_pos.le]
  have L := mul_le_mul_of_nonneg_left (tangent a ha) (sub_nonneg.mpr hu)
  have R := mul_le_mul_of_nonneg_left (tangent b hb) (sub_nonneg.mpr hl)
  rw [he] at R
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hab) (by linarith : 0 < arg x z))
  unfold arg at L R ⊢
  linarith only [L,R,mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ m from hm)
    (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hab.le)]

private theorem window (hn : threshold ≤ N) (hi : i < 9) (hx : band x) :
    Article169.BP17.axis N (Article169.BN05.tile N i) (D x) ≤
      (Article169.BP17.loWt i : ℝ) * D x (Article169.BP17.node i) + (Article169.BP17.hiWt i : ℝ) * D x (Article169.BP17.node (i+1)) := by
  have hs := (Article169.BP17.weights hi).1
  obtain ⟨ha,hb⟩ := nodes hi
  have sp : (Article169.BN05.spanQ i : ℝ) = Article169.BP17.node (i+1) - Article169.BP17.node i := by
    simp only [Article169.BN05.spanQ,Article169.BP17.node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := secant hx ha hb (sub_pos.mp (sp ▸ hs))
  obtain ⟨_,h0,_,h1⟩ := Article169.BN05.moments_bound hn hi
  calc
    _ ≤ D x (Article169.BP17.node i) * Article169.BN05.zero N i + m * Article169.BN05.first N i := by
      unfold Article169.BP17.axis Article169.BN05.zero Article169.BN05.first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := Article169.BN05.gap_bounds hn hi hp
      rw [sp] at hu
      change 0 ≤ V04.size N p - Article169.BP17.node i at hl
      change V04.size N p - Article169.BP17.node i ≤ _ at hu
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) (by linarith only [hu]))
        (Article169.BN17.ap_nonneg (Article169.BN05.tile_early hn hi hp))
    _ ≤ D x (Article169.BP17.node i) * (Article169.BN05.width i:ℝ) + m * (Article169.BN05.limit i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (nonneg hx ha))
        (mul_le_mul_of_nonneg_left h1 hm)
    _ = _ := by
      rw [he,← sp]
      unfold Article169.BP17.loWt Article169.BP17.hiWt
      push_cast
      field_simp
      ring

private theorem axis_le (hn : threshold ≤ N) (hx : band x) :
    Article169.BP17.axis N (early N) (D x) ≤ Article169.BP17.quad 9 (D x) := by
  let g (p : ℕ) := D x (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (nonneg hx (Article169.BP17.size_bounds hn hp)) (Article169.BN17.ap_nonneg hp)
  refine le_trans (b := ∑ i ∈ range 9, ∑ p ∈ Article169.BN05.tile N i, g p) ?_
    (sum_le_sum fun _ hi ↦ window hn (mem_range.mp hi) hx)
  have e (i : ℕ) (hi : i ∈ range 9) :
      ∑ p ∈ Article169.BN05.tile N i, g p =
        ∑ p ∈ early N, if p ∈ Article169.BN05.tile N i then g p else 0 := by
    rw [← sum_filter, show (early N).filter (· ∈ Article169.BN05.tile N i) =
        Article169.BN05.tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ Article169.BN05.tile_early hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := Article169.BN05.covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ Article169.BN05.tile N i then g p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private theorem integrated (hn : threshold ≤ N) :
    Article169.BP17.axis N (early N) (fun x ↦ Article169.BP17.axis N (early N) (D x)) ≤
      0.023329543312 := by
  refine le_trans (b := Article169.BP17.axis N (early N)
    (fun x ↦ Article169.BP17.quad 9 (D x))) (sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_right (axis_le hn (Article169.BP17.size_bounds hn hp))
        (Article169.BN17.ap_nonneg hp)) ?_
  rw [Article169.BP17.exchange N (early N) 9 D]
  refine le_trans ?_ (((Rat.cast_le (K := ℝ)).mpr numeric).trans (by norm_num))
  refine sum_cap fun v hv ↦ ?_
  rw [show (fun t ↦ D t v) = D v by funext t; unfold D arg; rw [add_comm t]]
  exact (axis_le hn hv).trans (sum_cap fun u hu ↦ cap_le hv hu)

private def F (N : ℕ) (t : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N t)
private def delta (N : ℕ) (t : Finset ℕ) :=
  (0.9999999999 - F N t) * (1 / ((modulus t).totient : ℝ))
private def weight (N : ℕ) (w : ℕ × ℕ) :=
  D (V04.size N w.1) (V04.size N w.2) * Z13.a w.2 * Z13.a w.1

private theorem point (hn : threshold ≤ N) (hp : p ∈ early N) (hq : q ∈ early N)
    (hne : p ≠ q) : delta N {p,q} ≤ weight N (p,q) := by
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact BD05.early_prime N _ hp
      · exact BD05.early_prime N _ hq
    rw [← Z13.rho_eq hpr,Y05.rho,prod_pair hne]
  rw [delta,hv,weight]
  dsimp only
  rw [mul_assoc _ (Z13.a q) (Z13.a p),mul_comm (Z13.a q)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Article169.BN17.ap_nonneg hp)
    (Article169.BN17.ap_nonneg hq))
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (BD05.early_prime N _ hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (BD05.early_prime N _ hq).pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let a := arg (V04.size N p) (V04.size N q)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (bounds
    (Article169.BP17.size_bounds hn hp) (Article169.BP17.size_bounds hn hq)).1
  have hs : a ≤
      log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    have hr : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul]
      positivity
    refine le_trans ?_ (log_le_log hr (le_max_right _ _))
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, log_div (by positivity) (by positivity),
      log_mul hp'.ne' hq'.ne', Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold a arg V04.size ordinary
    exact le_of_eq (by field_simp; ring)
  have h : buchstabf cBuchstab a - 1/10^10 ≤ F N {p,q} :=
    sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr ha)
      (Set.mem_Ioi.mpr (ha.trans_le hs)) hs) Article169.BP08.eps_le
  change _ ≤ 1 - buchstabf cBuchstab a
  linarith only [h]

/-- Count both orientations and enlarge only the deficit sum by the diagonal. -/
private theorem ordered (hn : threshold ≤ N) :
    2 * (∑ t ∈ duo N, delta N t) ≤ 0.023329543312 := by
  let S := early N ×ˢ early N
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ weight N z := by
    rintro ⟨p,q⟩ hw
    obtain ⟨hp,hq⟩ := mem_product.mp hw
    exact mul_nonneg (mul_nonneg (nonneg (Article169.BP17.size_bounds hn hp)
      (Article169.BP17.size_bounds hn hq)) (Article169.BN17.ap_nonneg hq))
      (Article169.BN17.ap_nonneg hp)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ duo N,
    ∑ z ∈ S with g z = t, weight N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := weight N) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (point hn hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans ?_
    rw [sum_product]
    simp only [weight, ← sum_mul]
    exact integrated hn

private theorem main (hn : threshold ≤ N) (he : Even N) :
    1.07182544519 * H N ≤ ∑ t ∈ duo N,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have h := ordered hn
  have hl := BD11.reciprocal_lower hn
  simp only [delta, sub_mul, sum_sub_distrib, ← mul_sum] at h
  unfold reciprocal at hl
  have hm : 0.083072182634 ≤ ∑ t ∈ duo N,
      F N t * (1 / ((modulus t).totient : ℝ)) := by
    linarith only [h, hl]
  have hx := BG08.base_lower hn he
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num :
    (1.07182544519 : ℝ) ≤ 12.9023388 * 0.083072182634) (P13.hpos (above hn)).le) ?_
  rw [mul_right_comm]
  refine (mul_le_mul hx hm (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ ↦ by unfold F Ideal53.price; ring

/-- The mixed discrepancy estimate charges the six pair classes together. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    1.07182544519 * H N - 3 * totalErr N ≤ moments N := by
  have herr : (∑ t ∈ duo N, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ BD08.fits_some hn ht)
      (fun _ ht ↦ BE07.support hn ht) false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [BD03.moments_eq hn,pairSum]
  refine le_trans (sub_le_sub (main hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- Direct replacement for BG08.explicit_lower at the original error budget. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    1.07182544519 * H N - 18 * totalErr N ≤ moments N := by
  linarith only [mixed_lower hn he,Band55.total_nonneg N]

end Article169.BQ08
