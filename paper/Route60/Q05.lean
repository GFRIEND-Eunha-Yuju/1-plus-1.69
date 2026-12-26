import Route60.Base60

/-! Count unordered pairs in labels one and two at the product-dependent level.
Remove the positive tariff separately on each of the 36 oriented rectangles.
The diagonal is included only in the nonnegative main term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.BQ05
open Finset Sift Base60
open private Article169.BF15.main from Route56.F15
open private Article169.BN05.fee Article169.BN05.budget Article169.BN05.piece
  Article169.BN05.coeffs Article169.BN05.grid Article169.BN05.entry Article169.BN05.weight
  Article169.BN05.tile  Article169.BN05.tile_band Article169.BN05.tile_early Article169.BN05.rectangle
  Article169.BN05.entry_nonneg Article169.BN05.pair_point from Route58.N05

variable {N p q i j : ℕ}

private def cell (i j : ℕ) : ℚ :=
  if 3 ≤ i ∧ 3 ≤ j then Article169.BN05.budget i j / Article169.BN05.fee i j else 0

/-- Unordered, unweighted coefficient of the existing nine-window majorant. -/
def gridPrice : ℚ := (∑ i ∈ range 9, ∑ j ∈ range 9, cell i j) / 2

theorem grid_bounds :
    0.0364917897264187 < gridPrice ∧ gridPrice ≤ 0.0364917897264188 := by
  decide +kernel

private def rate (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (Base58.tariff [Tables.level N x.1, Tables.level N x.2] : ℝ) / 10^7

private theorem rate_pos (hp : p ∈ other N) (hq : q ∈ other N) : 0 < rate N (p,q) := by
  have h : ∀ a b : Fin 3, 0 < Base58.tariff [a.val,b.val] := by decide +kernel
  have ht : 0 < Base58.tariff [Tables.level N p,Tables.level N q] :=
    h ⟨_,(mem_filter.mp (mem_sdiff.mp hp).1).2⟩ ⟨_,(mem_filter.mp (mem_sdiff.mp hq).1).2⟩
  exact div_pos (Int.cast_pos.mpr ht) (by norm_num)

private theorem in_other (hn : threshold ≤ N) (hi : i < 9)
    (hp : p ∈ Article169.BN05.tile N i) : p ∈ other N ↔ 3 ≤ i := by
  have he := Article169.BN05.tile_early hn hi hp
  have hm := Article169.BN05.tile_band hn hi hp
  rw [other, mem_sdiff, and_iff_right he, J12a.band, mem_filter,
    and_iff_right (mem_filter.mp he).1, (mem_filter.mp hm).2]
  omega

private theorem tile_rate (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    {x : ℕ × ℕ} (hx : x ∈ Article169.BN05.tile N i ×ˢ Article169.BN05.tile N j) :
    rate N x = (Article169.BN05.fee i j : ℝ) := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  rw [rate, (mem_filter.mp (Article169.BN05.tile_band hn hi hp)).2,
    (mem_filter.mp (Article169.BN05.tile_band hn hj hq)).2]
  simp only [Article169.BN05.fee, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

private theorem rectangle (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (∑ x ∈ other N ×ˢ other N, Article169.BN05.entry N x (i,j) / rate N x) ≤
      (cell i j : ℝ) := by
  let T := Article169.BN05.tile N i ×ˢ Article169.BN05.tile N j
  have hT (x : ℕ × ℕ) (hx : x ∈ T) : x ∈ other N ×ˢ other N ↔ 3 ≤ i ∧ 3 ≤ j := by
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    rw [mem_product, in_other hn hi hp, in_other hn hj hq]
  change (∑ x ∈ other N ×ˢ other N,
    (if x ∈ T then Article169.BN05.piece N i j x else 0) / rate N x) ≤ _
  simp only [ite_div, zero_div, ← sum_filter]
  by_cases hij : 3 ≤ i ∧ 3 ≤ j
  · have he : (other N ×ˢ other N).filter (· ∈ T) = T := by
      ext x
      rw [mem_filter, and_iff_right_of_imp (fun hx ↦ (hT x hx).mpr hij)]
    have hf := (Article169.BN05.coeffs hi hj).1
    rw [he, cell, ite_eq_left hij, Rat.cast_div]
    refine le_trans (le_of_eq (sum_congr rfl (fun x hx ↦
      congrArg (Article169.BN05.piece N i j x / ·) (tile_rate hn hi hj hx)))) ?_
    rw [← Finset.sum_div, sum_product, sum_comm]
    exact div_le_div_of_nonneg_right (Article169.BN05.rectangle hn hi hj) hf
  · have he : (other N ×ˢ other N).filter (· ∈ T) = ∅ := by
      ext x
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun h ↦ hij ((hT x h.2).mp h.1)
    rw [he, sum_empty, cell, ite_eq_right hij, Rat.cast_zero]

private def price (N : ℕ) (x : ℕ × ℕ) := Article169.BN05.weight N x / rate N x

private theorem price_sum (hn : threshold ≤ N) :
    (∑ x ∈ other N ×ˢ other N, price N x) ≤ 2 * (gridPrice : ℝ) := by
  unfold price Article169.BN05.weight Article169.BN05.grid gridPrice
  rw [Rat.cast_div, Rat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Finset.sum_div, Rat.cast_sum]
  rw [sum_comm, sum_product]
  exact sum_le_sum fun _ hi ↦ sum_le_sum fun _ hj ↦ rectangle hn (mem_range.mp hi) (mem_range.mp hj)

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ other N) (hq : q ∈ other N) (hne : p ≠ q) :
    Article169.BF15.main N {p,q} ≤ BE11.base N * price N (p,q) := by
  have h := Article169.BN05.pair_point hn he (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 hne
  rw [BN04.pair hne] at h
  rw [price, ← mul_div_assoc, le_div_iff₀ (rate_pos hp hq), mul_comm]
  exact h

private theorem base_nonneg (N : ℕ) (he : Even N) : 0 ≤ BE11.base N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

/-- The two orientations are distinct even when both primes have the same label. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ (other N).powersetCard 2, Article169.BF15.main N t) ≤
      BE11.base N * ∑ x ∈ other N ×ˢ other N, price N x := by
  let S := other N ×ˢ other N
  let f := fun x : ℕ × ℕ ↦ BE11.base N * price N x
  let g := fun x : ℕ × ℕ ↦ ({x.1,x.2} : Finset ℕ)
  have h0 : ∀ x ∈ S, 0 ≤ f x := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact mul_nonneg (base_nonneg N he)
      (div_nonneg (sum_nonneg (Article169.BN05.entry_nonneg hn x)) (rate_pos hp hq).le)
  rw [mul_sum, mul_sum]
  refine le_trans (b := ∑ t ∈ (other N).powersetCard 2, ∑ x ∈ S with g x = t, f x)
    (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x ↦ g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ ↦ h0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ ↦ h0 x h

private theorem subset (N : ℕ) : (other N).powersetCard 2 ⊆ Duo55.duo N := by
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨fun _ hp ↦ (mem_sdiff.mp (hs hp)).1,hc⟩

/-- Direct upper-sieve main term, before adding the absolute discrepancies. -/
def direct (N : ℕ) (D : Finset ℕ → ℝ) :=
  ∑ t ∈ (other N).powersetCard 2, Ideal53.price true N (modulus t) ordinary (D t) (T09.X N)

/-- Sum of the upper tests evaluated on the actual progression counts. -/
def sieve (N : ℕ) (D : Finset ℕ → ℝ) :=
  ∑ t ∈ (other N).powersetCard 2,
    Kernel53.test true N (modulus t) ordinary (D t) (Kernel53.realAP N)

theorem comparison (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ → ℝ) :
    pairSum N ≤ sieve N D :=
  sum_le_sum fun t _ ↦
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (D t)).2

/-- Restrict to the required family before covering by the six eligible keys. -/
theorem discrepancy (hn : threshold ≤ N) (he : Even N) {D : Finset ℕ → ℝ}
    (hd : ∀ t ∈ (other N).powersetCard 2,
      (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    |sieve N D - direct N D| ≤ 18 * Charge55.totalErr N := by
  let S := (other N).powersetCard 2
  let loss := fun t : Finset ℕ ↦
    |Kernel53.test true N (modulus t) ordinary (D t) (Kernel53.realAP N) -
      Ideal53.price true N (modulus t) ordinary (D t) (T09.X N)|
  have hk : (∑ _k ∈ Double55.keys, ((1:ℝ) + 2) * Charge55.totalErr N) =
      18 * Charge55.totalErr N := by
    rw [sum_const, show Double55.keys.card = 6 by decide, nsmul_eq_mul]
    norm_num
    ring
  rw [sieve, direct, ← sum_sub_distrib, ← hk]
  refine le_trans (b := ∑ t ∈ S, loss t) (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (b := ∑ k ∈ Double55.keys,
    ∑ t ∈ S with t ∈ Scheme53.eligible N k, loss t) ?_ (sum_le_sum ?_)
  · simp only [sum_filter]
    rw [sum_comm (s := Double55.keys)]
    refine sum_le_sum fun t ht ↦ ?_
    obtain ⟨k,he',hk'⟩ := BD08.fits hn (subset N ht)
    have h := single_le_sum (f := fun j ↦ if t ∈ Scheme53.eligible N j then loss t else 0)
      (fun _ _ ↦ by split <;> [exact abs_nonneg _; exact le_rfl])
      (show k ∈ Double55.keys from List.mem_toFinset.mpr hk')
    rwa [ite_eq_left he'] at h
  · intro k _
    exact BL17.marks_abs_sum (D := D) (k := k) hn (fun _ ht ↦ (mem_filter.mp ht).2)
      (fun _ ht ↦ hd _ (mem_filter.mp ht).1) true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)

theorem density (hn : threshold ≤ N) (he : Even N) :
    sieve N (BE07.radius N) ≤ (gridPrice : ℝ) * BE11.base N + 18 * Charge55.totalErr N := by
  have hm : direct N (BE07.radius N) ≤ (gridPrice : ℝ) * BE11.base N := by
    have hu := (ordered hn he).trans (mul_le_mul_of_nonneg_left (price_sum hn) (base_nonneg N he))
    change 2 * direct N (BE07.radius N) ≤ _ at hu
    linarith only [hu]
  have hd := discrepancy hn he (D := BE07.radius N) (fun _ ht ↦ BE07.support hn (subset N ht))
  linarith only [hm, (abs_le.mp hd).2]

private theorem price_bounds :
    0.0364917897264187 < (gridPrice : ℝ) ∧ (gridPrice : ℝ) ≤ 0.0364917897264188 := by
  have hl := (Rat.cast_lt (K := ℝ)).mpr grid_bounds.1
  have hu := (Rat.cast_le (K := ℝ)).mpr grid_bounds.2
  simp only [Rat.cast_ofScientific] at hl hu
  exact ⟨hl,hu⟩

/-- Even with the actual density, the direct grid majorant alone exceeds the target. -/
theorem grid_floor (hn : threshold ≤ N) (he : Even N) :
    0.47082943446 * H N < (gridPrice : ℝ) * BE11.base N := by
  have hl : 12.9023388 * H N ≤ BE11.base N := BG08.base_lower hn he
  linarith only [mul_le_mul_of_nonneg_right price_bounds.1.le (base_nonneg N he),
    hl, P13.hpos (above hn)]

theorem explicit (hn : threshold ≤ N) (he : Even N) :
    pairSum N ≤ 0.4708299526521 * H N + 18 * Charge55.totalErr N := by
  refine ((comparison hn he _).trans (density hn he)).trans (add_le_add ?_ le_rfl)
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [mul_le_mul_of_nonneg_right price_bounds.2 (base_nonneg N he),
    hu, P13.hpos (above hn)]

/-- Actual unordered pairs of distinct primes outside the first band. -/
theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    pairSum N ≤ 0.470829952653 * H N := by
  linarith only [explicit hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-! A limitation of the direct upper sieve. Bound its main term from below
without any interpolation, for every choice of levels satisfying the support
condition. This is a bound on the method, not a lower bound on the count. -/

open Real GoldbachBelowTwo.Sieve
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.eps

private theorem tangent {s : ℝ} (hs : 0 < s) :
    3.562144 / 9 * (6-s) ≤ buchstabF cBuchstab s := by
  have h : cBuchstab / s ≤ buchstabF cBuchstab s := by
    by_cases hu : s ≤ 3
    · exact (buchstabF_on_zero_three _ hs hu).ge
    have hk := (buchstabF_sandwich cBuchstab_pos (le_refl 2) (show 2 ≤ s by linarith)).1
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num),
      buchstabf_le_two _ (by norm_num : (2:ℝ) - 1 ≤ 2)] at hk
    rw [div_le_iff₀ hs, mul_comm]
    linarith only [hk]
  refine le_trans ?_ h
  rw [le_div_iff₀ hs]
  linarith only [sq_nonneg (s-3), Article169.BG08.constant_lower]

private def intercept (θ : ℝ) := 3.562144 / 9 * (6 - 11.49 * θ)
private def slope : ℝ := 3.562144 / 9 * 22.98
private def row (N : ℕ) (θ : ℝ) (p : ℕ) := intercept θ + slope * V04.size N p

private theorem prime (hp : p ∈ other N) : p.Prime :=
  BD05.early_prime N p (mem_sdiff.mp hp).1

private theorem kernel (hn : threshold ≤ N) (hp : p ∈ other N) (hq : q ∈ other N)
    (hne : p ≠ q) {D θ : ℝ}
    (hd : (modulus {p,q} : ℝ) * Kernel53.level N ordinary D ≤ (N:ℝ)^θ) :
    row N θ p + row N θ q ≤ 2 * Kernel53.factor true N ordinary D := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hL := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hl : 1 < Kernel53.level N ordinary D := hz.trans_le (le_max_left _ _)
  have hd' := log_le_log (mul_pos (mul_pos hp' hq') (zero_lt_one.trans hl))
    (show (p:ℝ) * q * Kernel53.level N ordinary D ≤ (N:ℝ)^θ by
      rwa [modulus, prod_pair hne, Nat.cast_mul] at hd)
  rw [log_mul (by positivity) (by linarith only [hl]), log_mul hp'.ne' hq'.ne',
    log_rpow (zero_lt_one.trans hN)] at hd'
  have hs : log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) ≤
      11.49 * (θ - V04.size N p - V04.size N q) := by
    rw [div_le_iff₀ (log_pos hz), Core53.z, log_rpow (zero_lt_one.trans hN)]
    refine le_trans (show log (Kernel53.level N ordinary D) ≤ θ * log N - log p - log q by
      linarith only [hd']) ?_
    unfold V04.size ordinary
    exact le_of_eq (by field_simp; ring)
  have ht := tangent (div_pos (log_pos hl) (log_pos hz))
  have hε : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  simp only [Kernel53.factor, ite_true, row, intercept, slope]
  linarith only [ht,hs,hε]

private theorem split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ other N, f p) = (∑ p ∈ J12a.band N 1, f p) + ∑ p ∈ J12a.band N 2, f p := by
  have he : other N = J12a.band N 1 ∪ J12a.band N 2 := by
    ext p
    simp only [other, Duo55.early, J12a.band, mem_union, mem_sdiff, mem_filter]
    by_cases h : p ∈ G19.late N <;> simp [h]
    omega
  rw [he, sum_union]
  refine disjoint_left.mpr fun p h1 h2 ↦ ?_
  exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)

private theorem mass_lower (hn : threshold ≤ N) :
    0.247603846 ≤ ∑ p ∈ other N, Z13.a p := by
  rw [split_sum]
  exact le_trans (by norm_num) (add_le_add (BD11.band1 hn) (BD11.band2 hn))

private theorem log_lower (hn : threshold ≤ N) :
    0.0294999998 ≤ ∑ p ∈ other N, V04.size N p * Z13.a p := by
  rw [split_sum]
  simp only [Z13.a, V04.size, mul_one_div]
  refine le_trans ?_ (add_le_add (BG03.lower hn (by decide : 1 < 16))
    (BG03.lower hn (by decide : 2 < 16)))
  norm_num [Range52.edge, Tables.edges, List.getD]

private theorem erased (hn : threshold ≤ N) (hp : p ∈ other N) :
    0.247603845 ≤ ∑ q ∈ (other N).erase p, Z13.a q := by
  have hL := K15.huge hn
  have hb := (I17.late_range hn (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1).1
  unfold V04.size ordinary at hb
  rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hb
  have hlog := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (prime hp).pos)
  have ha : Z13.a p ≤ 1/10^9 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hb,hL])
  have hm := mass_lower hn
  rw [← add_sum_erase _ Z13.a hp] at hm
  linarith only [ha,hm]

private def line (θ : ℝ) := (intercept θ * 0.247603846 + slope * 0.0294999998) * 0.247603845

private theorem row_mass (hn : threshold ≤ N) {θ : ℝ} (hθ : θ ≤ 0.515845) :
    line θ ≤ ∑ p ∈ other N, ∑ q ∈ (other N).erase p, row N θ p * Z13.a p * Z13.a q := by
  have hc : 0 ≤ intercept θ := by unfold intercept; linarith only [hθ]
  have hs : 0 ≤ slope := by norm_num [slope]
  have hm : intercept θ * 0.247603846 + slope * 0.0294999998 ≤
      ∑ p ∈ other N, row N θ p * Z13.a p := by
    simp only [row, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass_lower hn) hc)
      (mul_le_mul_of_nonneg_left (log_lower hn) hs)
  refine (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 0.247603845)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← mul_sum]
  have ha : 0 ≤ Z13.a p :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))
  have hx : 0 ≤ V04.size N p :=
    div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  exact mul_le_mul_of_nonneg_left (erased hn hp)
    (mul_nonneg (add_nonneg hc (mul_nonneg hs hx)) ha)

/-- Convert a symmetric pointwise comparison into a bound on unordered pairs,
with each diagonal removed before summing the affine minorant. -/
private theorem collect (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : Finset ℕ → ℝ)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → f p q + f q p ≤ g {p,q}) :
    (∑ p ∈ s, ∑ q ∈ s.erase p, f p q) ≤ ∑ t ∈ s.powersetCard 2, g t := by
  let S := (s ×ˢ s).filter (fun x ↦ x.2 ≠ x.1)
  let key := fun x : ℕ × ℕ ↦ ({x.1,x.2} : Finset ℕ)
  have hk (x : ℕ × ℕ) (hx : x ∈ S) : key x ∈ s.powersetCard 2 := by
    obtain ⟨hu,hne⟩ := mem_filter.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hu
    exact mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),
      card_eq_two.mpr ⟨_,_,Ne.symm hne,rfl⟩⟩
  have he : (∑ p ∈ s, ∑ q ∈ s.erase p, f p q) = ∑ x ∈ S, f x.1 x.2 := by
    unfold S
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_filter]
    congr 1
    ext q
    rw [mem_erase, mem_filter, and_comm]
  rw [he, ← sum_fiberwise_of_maps_to hk]
  refine sum_le_sum fun t ht ↦ ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  have hf : S.filter (fun x ↦ key x = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨u,v⟩
    constructor
    · intro hx
      obtain ⟨hs',huv⟩ := mem_filter.mp hx
      have hne : v ≠ u := (mem_filter.mp hs').2
      change ({u,v} : Finset ℕ) = {p,q} at huv
      have hu : u ∈ ({p,q} : Finset ℕ) := by rw [← huv]; simp
      have hv : v ∈ ({p,q} : Finset ℕ) := by rw [← huv]; simp
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hu hv ⊢
      grind
    · intro hx
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hx
      rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hpq.symm⟩,rfl⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,hpq⟩,pair_comm _ _⟩
  rw [hf, sum_pair (show (p,q) ≠ (q,p) by simp [hpq])]
  exact h p hp q hq hpq

private theorem direct_lower (hn : threshold ≤ N) (he : Even N) {θ : ℝ} (hθ : θ ≤ 0.515845)
    {D : Finset ℕ → ℝ} (hd : ∀ t ∈ (other N).powersetCard 2,
      (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^θ) :
    12.9023388 * H N * line θ ≤ 2 * direct N D := by
  have hc : 0 ≤ intercept θ := by unfold intercept; linarith only [hθ]
  have hs : 0 ≤ slope := by norm_num [slope]
  have hl : 0 ≤ line θ := by unfold line; positivity
  have hb := base_nonneg N he
  refine (mul_le_mul (BG08.base_lower hn he) (row_mass hn hθ) hl hb).trans ?_
  rw [direct, mul_sum, mul_sum]
  simp only [mul_sum]
  refine collect _ _ _ (fun p hp q hq hne ↦ ?_)
  have ht : ({p,q} : Finset ℕ) ∈ (other N).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),
      card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime :=
      fun _ h ↦ prime ((mem_powersetCard.mp ht).1 h)
    rw [← Z13.rho_eq hpr, Y05.rho, prod_pair hne]
  have hw : 0 ≤ Z13.a p * Z13.a q := by rw [← hv]; positivity
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (kernel hn hp hq hne (hd _ ht)) hw) hb
  rw [Ideal53.price, div_eq_mul_one_div (T09.X N), hv]
  unfold BE11.base at hu
  linarith only [hu]

/-- Even a support exponent of 0.515845 leaves the direct main term above 0.44 H. -/
theorem support_floor (hn : threshold ≤ N) (he : Even N) {D : Finset ℕ → ℝ}
    (hd : ∀ t ∈ (other N).powersetCard 2,
      (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.515845:ℝ)) :
    0.44000295 * H N < direct N D := by
  have h := direct_lower hn he le_rfl hd
  unfold line intercept slope at h
  linarith only [h, P13.hpos (above hn)]

/-- The obstruction at the current product radius is independent of the grid. -/
theorem product_floor (hn : threshold ≤ N) (he : Even N) :
    0.46868393 * H N < direct N (BE07.radius N) := by
  have h := direct_lower hn he (D := BE07.radius N) (by norm_num : (0.499899:ℝ) ≤ 0.515845)
    (fun _ ht ↦ BE07.support hn (subset N ht))
  unfold line intercept slope at h
  linarith only [h, P13.hpos (above hn)]

/-- Retaining the signed progression error cannot reach 0.44 by these tests.
This applies even when the radius is chosen separately for every pair. -/
theorem test_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {D : Finset ℕ → ℝ} (hd : ∀ t ∈ (other N).powersetCard 2,
      (modulus t : ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    0.46868393 * H N < sieve N D := by
  have h := direct_lower hn he (by norm_num : (0.499899:ℝ) ≤ 0.515845) hd
  unfold line intercept slope at h
  linarith only [h, (abs_le.mp (discrepancy hn he hd)).1,
    Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.BQ05
