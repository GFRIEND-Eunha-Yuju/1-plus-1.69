import Route60.Base60

/-! Counting single anchors by signed shifted expenses and a truncated first-band price. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 32768
open scoped Classical

namespace Article169.BQ19
open Finset Filter Base59 BM19 Anchor57
variable {N p j : ℕ}

/-- Count actual complements, without a positivity test. -/
def uptoFour (N : ℕ) := (single N).filter fun p ↦ (N-p).primeFactorsList.length ≤ 4

/-- Rank and logarithmic excess give a second cap in addition to the anchor price. -/
theorem shifted_lt (hp : p ∈ single N) :
    boosted N p + 0.2945 < min 0.5775
      (0.2945 * (6 - ((N-p).primeFactorsList.length : ℝ)) - BP19.excess N p) := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have hlt : p < N := by
    have h := (mem_filter.mp hv).2.1
    omega
  exact lt_min (by linarith only [boosted_lt hlt])
    (by linarith only [BP19.point hp, BP19.size_lt_one hp])

theorem five (hp : p ∈ single N) (hk : (N-p).primeFactorsList.length = 5) :
    boosted N p + 0.2945 < 0.2945 - BP19.excess N p ∧ boosted N p + 0.2945 < 0.2945 := by
  have h := (lt_min_iff.mp (shifted_lt hp)).2
  rw [hk, Nat.cast_ofNat] at h
  constructor <;> linarith only [h, BP19.excess_nonneg N p]

theorem four (hp : p ∈ single N) (hk : (N-p).primeFactorsList.length = 4) :
    boosted N p + 0.2945 < 0.589 - BP19.excess N p ∧ boosted N p + 0.2945 < 0.5775 := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (shifted_lt hp)
  rw [hk, Nat.cast_ofNat] at h₂
  exact ⟨by linarith only [h₂], h₁⟩

/-- Deduct 0.306, 0.0115 and 0 from the combined excess and size deficit at
ranks three, four and five. Each subsequent factor adds another 0.2945. -/
def credit (N p : ℕ) : ℝ :=
  BP19.excess N p + (1 - V04.size N (N-p)) +
    0.2945 * (((N-p).primeFactorsList.length : ℝ) - 5) +
    (if (N-p).primeFactorsList.length ≤ 4 then 0.283 else 0)

theorem credit_eq (hp : p ∈ single N) :
    boosted N p + credit N p = if (N-p).primeFactorsList.length ≤ 4 then 0.283 else 0 := by
  rw [credit, BP19.point hp]
  ring

theorem credit_pos (hp : p ∈ single N) : 0 < credit N p := by
  have he := credit_eq hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (shifted_lt hp)
  split at he
  · linarith only [he, h₁]
  · rename_i h
    have hk : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
      exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
    linarith only [he, h₂, hk, BP19.excess_nonneg N p]

/-- Exact conversion from the shifted expense to an unweighted count at each rank. -/
theorem expense_eq (N j : ℕ) :
    let s := (Shift59.retained N).filter fun p ↦ (N-p).primeFactorsList.length = j
    Shift59.expense N j + (∑ p ∈ s, credit N p) =
      (if j ≤ 4 then 0.5775 else 0.2945) * (s.card : ℝ) := by
  dsimp only
  rw [Shift59.expense, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  have h := credit_eq (mem_filter.mp hs).1
  rw [hk] at h
  split_ifs at h ⊢ <;> linarith only [h]

/-- The signed long sum retains credits even outside the three positive ranks. -/
def correction (N : ℕ) : ℝ := ∑ p ∈ Shift59.long N, credit N p

theorem correction_nonneg (N : ℕ) : 0 ≤ correction N :=
  sum_nonneg fun _ hp ↦ (credit_pos (mem_filter.mp hp).1).le

theorem charge_eq (N : ℕ) :
    Base60.charge N + correction N =
      0.2945 * ((single N).card : ℝ) + 0.283 * ((uptoFour N).card : ℝ) := by
  unfold Base60.charge correction Shift59.shiftedNet Shift59.long Band59.short uptoFour
  rw [← sum_boole, mul_sum, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_boole, mul_sum, mul_comm 0.2945, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := credit_eq hp
  by_cases hk : (N-p).primeFactorsList.length < 3
  · simp [hk, not_le.mpr hk, show (N-p).primeFactorsList.length ≤ 4 by omega]
    norm_num
  simp only [hk, ite_false, le_of_not_gt hk, ite_true, mul_zero, zero_add]
  split_ifs at h ⊢ <;> linarith only [h]

/-- Eliminate all single anchors using the R59 upper window. -/
theorem window (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.12035234605875 * H N + correction N < 0.283 * ((uptoFour N).card : ℝ) := by
  have h : 0.729741328058 * H N < Base60.charge N := Shift59.residual hn he hb
  linarith only [h, charge_eq N, Window59.upper hn he hb]

theorem window_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.42527330762809 * H N < ((uptoFour N).card : ℝ) := by
  linarith only [window hn he hb, correction_nonneg N, P13.hpos (above hn)]

/-- Keeping the actual signed mass avoids the loss from the upper window. -/
theorem mass_eq (N : ℕ) :
    pureMass N + ∑ p ∈ single N, credit N p = 0.283 * ((uptoFour N).card : ℝ) := by
  rw [pureMass, ← sum_add_distrib, uptoFour, ← sum_boole, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [credit_eq hp]
  split <;> simp

theorem signed_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.57715541197526 * H N < ((uptoFour N).card : ℝ) := by
  have hc : 0 ≤ ∑ p ∈ single N, credit N p := sum_nonneg fun _ hp ↦ (credit_pos hp).le
  linarith only [hc, mass_eq N, Net59.lower hn he hb, P13.hpos (above hn)]

/-! To improve the uniform bound, cap the anchor at logarithmic size 0.099455.
Only the upper subinterval then needs a positive correction. -/

private def slice (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter fun q ↦ ¬ q ∣ N

private theorem band_split (hn : threshold ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ J12a.band N 0, f r = (∑ r ∈ slice N (100/1149) 0.099455, f r) +
      ∑ r ∈ slice N 0.099455 0.105, f r := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono : Monotone (fun t : ℝ ↦ primes (Cut.z N t)) := by
    intro a b h r hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hr).1).trans_le
      (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN h))), (mem_filter.mp hr).2⟩
  have h₀ := mono (show (100:ℝ)/1149 ≤ 0.099455 by norm_num)
  have h₁ := mono (show (0.099455:ℝ) ≤ 0.105 by norm_num)
  rw [BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = 100/1149 by norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]]
  simp only [slice, sum_filter]
  rw [sum_sdiff_eq_sub (h₀.trans h₁), sum_sdiff_eq_sub h₀, sum_sdiff_eq_sub h₁]
  ring

private theorem width : 0.05425506960 ≤ Real.log (0.105 / 0.099455) := by
  let x : ℝ := 5545/204455
  have h := Real.sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 4
  rw [show (1+x)/(1-x) = 0.105 / 0.099455 by norm_num [x]] at h
  norm_num [sum_range_succ, x] at h
  linarith only [h]

/-- Excess over the new cap for one anchor. -/
def premium (N r : ℕ) := max 0 (V04.size N r - 0.099455)

theorem moment (hn : threshold ≤ N) :
    ∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1) ≤ 0.000149062056 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := Real.log_pos hN
  have h0 := zero_lt_one.trans hN
  have hbig := K15.huge hn
  have low : 0.099455 - 100/1149 - 1/10^12 ≤
      ∑ r ∈ slice N (100/1149) 0.099455, V04.size N r / ((r:ℝ)-1) := by
    have h := BG03.interval_lower hn (by norm_num : (0.01:ℝ) ≤ 100/1149)
      (by norm_num : (100:ℝ)/1149 ≤ 0.099455)
    simp_rw [V04.size, div_right_comm (Real.log _) (Real.log N) _]
    rw [← sum_div, le_div_iff₀ hl]
    unfold slice
    linarith only [hbig, h]
  have tall : 0.05425506960 - 2/10^12 ≤
      ∑ r ∈ slice N 0.099455 0.105, 1/((r:ℝ)-1) :=
    (sub_le_sub width le_rfl).trans (BD11.interval_lower hn (by norm_num)
      (by norm_num) (by norm_num))
  have all := BE15.moment hn (by decide : 0 < 16)
  rw [band_split hn, show Range52.edge 0 = 100/1149 by
      norm_num [Range52.edge, Tables.edges, List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, Tables.edges, List.getD]] at all
  have left : (∑ r ∈ slice N (100/1149) 0.099455, premium N r / ((r:ℝ)-1)) = 0 := by
    refine sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1
    have hu : V04.size N r ≤ 0.099455 := by
      rw [V04.size, div_le_iff₀ hl, ← Real.log_rpow h0]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp (mem_range.mp hm)).le
    rw [premium, max_eq_left (sub_nonpos.mpr hu), zero_div]
  have right : (∑ r ∈ slice N 0.099455 0.105, premium N r / ((r:ℝ)-1)) =
      (∑ r ∈ slice N 0.099455 0.105, V04.size N r / ((r:ℝ)-1)) -
      0.099455 * ∑ r ∈ slice N 0.099455 0.105, 1/((r:ℝ)-1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hm,hout⟩ := mem_sdiff.mp (mem_filter.mp hr).1
    have hr' : Cut.z N 0.099455 ≤ r := le_of_not_gt fun h ↦
      hout (mem_filter.mpr ⟨mem_range.mpr h, (mem_filter.mp hm).2⟩)
    have hu : 0.099455 ≤ V04.size N r := by
      rw [V04.size, le_div_iff₀ hl, ← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (Nat.ceil_le.mp hr')
    rw [premium, max_eq_right (sub_nonneg.mpr hu), sub_div, mul_one_div]
  rw [band_split hn, left, zero_add, right]
  change (∑ r ∈ _, V04.size N r / ((r:ℝ)-1)) +
    (∑ r ∈ _, V04.size N r / ((r:ℝ)-1)) ≤ _ at all
  linarith only [all, low, tall]

private theorem factor_cap (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    Kernel53.factor true N Sift.ordinary (BL18.radius N r) ≤ 1.006022 := by
  have hs : (0:ℝ) ≤ (BE15.slope 0 : ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ BE15.slope 0)
  have h : BE15.offset 0 + BE15.slope 0 * 0.105 ≤ (1.006022:ℚ) := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  norm_num only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofScientific] at h'
  refine (BE15.factor hn (by decide : 0 < 16) hr).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (band_size hr).2.le hs)).trans ?_)
  linarith only [h']

/-- The first moment of the excess on the actual sieved pool. -/
theorem premium_bound (hn : threshold ≤ N) (he : Even N) :
    ∑ r ∈ J12a.band N 0, premium N r * S14.count N r ≤
      BE11.base N * 1.006022 * (∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1)) +
      0.005545 * (3 * Charge55.totalErr N) := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := Charge55.excess N (BL18.radius N)) hs
    (fun _ _ _ ↦ abs_nonneg _)).trans (Charge55.error hn he (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he _).le
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr
    (by norm_num : (0:ℝ) ≤ 0.005545)))
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r hr ↦ ?_
    have hn0 : 0 ≤ premium N r := le_max_left _ _
    have hn1 : premium N r ≤ 0.005545 :=
      max_le (by norm_num) (by linarith only [(band_size hr).2])
    have hpr := (Prime55.facts hn (hs hr)).1
    have hq : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
    have hx := mul_le_mul_of_nonneg_left (factor_cap hn hr) hp
    refine (mul_le_mul_of_nonneg_left
      (Charge55.pointwise hn he (hs hr) (BL18.radius N)) hn0).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hn1 (abs_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (div_nonneg hn0 hq))
    unfold Charge55.scalar BE11.base
    exact le_of_eq (by ring)

open private Article169.BN08.factor00 Article169.BN08.gap_bounds Article169.BN08.width
  Article169.BN08.plane Article169.BN08.pos Article169.BN08.pr from Route58.N08
open private Article169.BM08.weighted from Route57.M08

private theorem rows (s : Finset ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ s.offDiag, f x = ∑ r ∈ s, ∑ q ∈ s.erase r, f (r,q) := by
  have h : s.offDiag = (s ×ˢ s).filter fun x ↦ x.1 ≠ x.2 := by
    ext x
    simp only [mem_offDiag, mem_filter, mem_product]
    tauto
  rw [h, sum_filter, sum_product]
  refine sum_congr rfl fun r _ ↦ ?_
  have he : s.erase r = s.filter fun q ↦ r ≠ q := by
    ext q
    simp [ne_comm, and_comm]
  rw [he, sum_filter]

private theorem other_mass (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    0.18768216 ≤ ∑ q ∈ (J12a.band N 0).erase r, Z13.a q := by
  have h := (band_size hr).1
  rw [Sift.ordinary, V04.size, le_div_iff₀ (Real.log_pos
    (by exact_mod_cast (show 1 < N from above hn)))] at h
  have hp := Article169.BN08.pr hr
  have hq : (10:ℝ)^10 ≤ (r:ℝ)-1 := by
    linarith only [h, K15.huge hn, Real.log_le_sub_one_of_pos
      (by exact_mod_cast hp.pos : (0:ℝ) < r)]
  have ha : Z13.a r ≤ 1/10^10 := one_div_le_one_div_of_le (by norm_num) hq
  have hs : 0.187682162 ≤ ∑ q ∈ J12a.band N 0, Z13.a q := BD11.band0 hn
  rw [sum_erase_eq_sub hr]
  linarith only [ha, hs]

open private Article169.BP05.moment from Route59.P05
open private Article169.BN08.gap from Route58.N08

/-- Integrate the second coordinate of the pair minorant instead of using its minimum. -/
private def line (N q : ℕ) := 0.93765 - 1.817 * Article169.BN08.gap N q

private theorem line_mass (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    0.173012278 ≤ ∑ q ∈ (J12a.band N 0).erase r, line N q * Z13.a q := by
  have h : (∑ q ∈ (J12a.band N 0).erase r, Article169.BN08.gap N q * Z13.a q) ≤
      0.00163340626732 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_) ?_
    · exact fun _ hq _ ↦ mul_nonneg (Article169.BN08.gap_bounds hn hq).1
        (Article169.BN08.pos hq)
    exact Article169.BP05.moment hn
  simp only [line, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  linarith only [other_mass hn hr, h]

private theorem rectangle (hn : threshold ≤ N) :
    0.173012278 * (∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1)) ≤
      ∑ x ∈ pairs N 0, premium N x.1 * Z13.a x.1 * (line N x.2 * Z13.a x.2) := by
  have he : pairs N 0 = (J12a.band N 0).offDiag := by
    ext x
    simp only [pairs, mem_filter, mem_product, mem_offDiag]
    tauto
  rw [he, rows, mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  dsimp only
  rw [← mul_sum, mul_comm 0.173012278]
  have h : 0 ≤ premium N r * Z13.a r := mul_nonneg (le_max_left _ _) (Article169.BN08.pos hr)
  exact le_trans (le_of_eq (by rw [Z13.a, mul_one_div]))
    (mul_le_mul_of_nonneg_left (line_mass hn hr) h)

private theorem pair_price (hn : threshold ≤ N) (he : Even N) {r q : ℕ}
    (hr : r ∈ J12a.band N 0) (hq : q ∈ J12a.band N 0) (hne : r ≠ q) :
    BE11.base N * line N q * (Z13.a r * Z13.a q) ≤
      Ideal53.price false N (Sift.modulus {r,q}) Sift.ordinary (BE07.radius N {r,q})
        (T09.X N) := by
  have hv : 1 / ((Sift.modulus {r,q}).totient : ℝ) = Z13.a r * Z13.a q := by
    have ht : ∀ s ∈ ({r,q} : Finset ℕ), s.Prime := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Article169.BN08.pr hr
      · exact Article169.BN08.pr hq
    rw [← Z13.rho_eq ht, Y05.rho, prod_pair hne]
  have hf : line N q ≤ Kernel53.factor false N Sift.ordinary (BE07.radius N {r,q}) := by
    refine le_trans ?_ (Article169.BN08.factor00 hn hr hq hne)
    have hu := (Article169.BN08.gap_bounds hn hr).2
    have hv' := (Article169.BN08.gap_bounds hn hq).1
    have hprod := mul_le_mul_of_nonneg_right hu hv'
    unfold line Article169.BN08.plane
    unfold Article169.BN08.width at hu hprod
    linarith only [hu, hv', hprod]
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he _).le
  rw [← hv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hp)
    (by positivity : (0:ℝ) ≤ 1 / ((Sift.modulus {r,q}).totient : ℝ))).trans ?_
  unfold BE11.base Ideal53.price
  exact le_of_eq (by ring)

private theorem pair_error (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ pairs N 0, BG08.loss N (BE07.radius N) {x.1,x.2}) ≤
      6 * Charge55.totalErr N := by
  have hi : 0 < 16 := by decide
  have h : (∑ t ∈ bag N 0, BG08.loss N (BE07.radius N) t) ≤
      (1+2) * Charge55.totalErr N :=
    BL17.marks_abs_sum (D := BE07.radius N) hn (BM06.eligible hn hi)
      (fun _ ht ↦ BM15.support hn hi ht) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  exact (Article169.BM08.weighted N 0 (BG08.loss N (BE07.radius N))
    (fun _ ↦ abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- An ordered pair removes the first anchor's excess from the singleton estimate. -/
theorem pair_lower (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * (0.173012278 *
      (∑ r ∈ J12a.band N 0, premium N r / ((r:ℝ)-1))) ≤
      (∑ x ∈ pairs N 0, premium N x.1 * actual N x) + 6 * Charge55.totalErr N := by
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he _).le
  refine (mul_le_mul_of_nonneg_left (rectangle hn) hp).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (pair_error hn he))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have h0 : 0 ≤ premium N x.1 := le_max_left _ _
  have h1 : premium N x.1 ≤ 1 := max_le zero_le_one (by linarith only [(band_size hr).2])
  have h : BE11.base N * line N x.2 * (Z13.a x.1 * Z13.a x.2) ≤
      actual N x + BG08.loss N (BE07.radius N) {x.1,x.2} := by
    refine (pair_price hn he hr hq hne).trans ?_
    rw [← sub_le_iff_le_add]
    refine le_trans ?_ (Test53.tests hn he (by norm_num [Sift.ordinary] : 0 < Sift.ordinary)
      (Sift.modulus {x.1,x.2}) (BE07.radius N {x.1,x.2})).1
    rw [BG08.loss, sub_le_comm, abs_sub_comm]
    exact le_abs_self _
  have h' := mul_le_mul_of_nonneg_left h h0
  rw [mul_add] at h'
  refine le_trans (le_of_eq (by ring)) (h'.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (abs_nonneg _) h1)))

theorem premium_net (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ r ∈ J12a.band N 0, premium N r * S14.count N r) -
      (∑ x ∈ pairs N 0, premium N x.1 * actual N x) ≤ 0.001602087002 * H N := by
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (Sift.positive_density he _).le
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [premium_bound hn he, pair_lower hn he, hu, P13.hpos (above hn),
    Band55.small_error hn hb, mul_le_mul_of_nonneg_left (moment hn) hp]

open private Article169.BP07.price Article169.BP07.point Article169.BP07.exchange
  from Route59.P07

/-- A smaller support than the full set of ranks at most four. -/
def positive (N : ℕ) := (single N).filter fun p ↦ 0 < boosted N p

theorem positive_subset (N : ℕ) : positive N ⊆ uptoFour N := by
  intro p hp
  obtain ⟨hs,hw⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs, ?_⟩
  by_contra h
  have hc := credit_eq hs
  rw [ite_eq_right h] at hc
  exact (add_pos hw (credit_pos hs)).ne' hc

private def repeated (N : ℕ) :=
  (Base57.clean N).filter fun p ↦ 2 ≤ (start N p).card

private theorem account (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (if p ∈ positive N then boosted N p else 0) +
      (if p ∈ repeated N then boosted N p else 0) +
      (∑ x ∈ (start N p).offDiag, premium N x.1) ≤
    (if p ∈ positive N then (0.277455:ℝ) else 0) + (∑ r ∈ start N p, premium N r) +
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
  have hlt : p < N := by
    have h := (mem_filter.mp hp).2.1
    omega
  have hpair : (∑ x ∈ (start N p).offDiag, premium N x.1) ≤
      ∑ x ∈ (start N p).offDiag, Article169.BP07.price N x := by
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hx
    have hl := (start_size ha).1
    have hr := (start_size hb).1
    unfold Sift.ordinary at hl hr
    unfold premium Article169.BP07.price
    exact max_le (by linarith only [hl,hr]) (by linarith only [hr])
  by_cases h : p ∈ positive N
  · have ha := (mem_filter.mp (mem_filter.mp h).1).2
    have hnot : p ∉ repeated N := fun h' ↦ by
      have h2 := (mem_filter.mp h').2
      omega
    rw [ite_eq_left h, ite_eq_right hnot, add_zero, ite_eq_left h]
    refine add_le_add ?_ hpair
    obtain ⟨r,hr⟩ := card_eq_one.mp ha
    rw [boosted_eq hlt, hr, sum_singleton, sum_singleton]
    have hs : 0 ≤ side N p r := sum_nonneg fun _ _ ↦ le_max_left _ _
    have hu : V04.size N r - 0.099455 ≤ premium N r := le_max_right _ _
    linarith only [hs,hu]
  rw [ite_eq_right h, ite_eq_right h, zero_add, zero_add]
  have h0 : 0 ≤ ∑ r ∈ start N p, premium N r := sum_nonneg fun _ _ ↦ le_max_left _ _
  by_cases h2 : p ∈ repeated N
  · rw [ite_eq_left h2]
    have hk := (mem_filter.mp h2).2
    rcases hk.eq_or_lt with hk' | hk'
    · have hh : (∑ x ∈ (start N p).offDiag, premium N x.1) =
          ∑ r ∈ start N p, premium N r := by
        rw [rows]
        refine sum_congr rfl fun r hr ↦ ?_
        dsimp only
        rw [sum_const, card_erase_of_mem hr, ← hk']
        simp
      rw [hh, add_comm (boosted N p)]
      exact add_le_add le_rfl (Article169.BP07.point hn hp hk)
    exact add_le_add ((boosted_negative hlt hk').le.trans h0) hpair
  rw [ite_eq_right h2]
  exact add_le_add h0 hpair

private theorem on_pool {s : Finset ℕ} (hs : s ⊆ V20.survivors N) (f : ℕ → ℝ) :
    ∑ p ∈ s, f p = ∑ p ∈ V20.survivors N, if p ∈ s then f p else 0 := by
  have h : ((V20.survivors N).filter fun p ↦ p ∈ s) = s := by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨hs hp,hp⟩⟩
  rw [← sum_filter, h]

private theorem exchange_one (N : ℕ) :
    (∑ r ∈ J12a.band N 0, premium N r * S14.count N r) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, premium N r := by
  simp only [start, sum_filter]
  rw [sum_comm (s := V20.survivors N)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem exchange_two (N : ℕ) :
    (∑ x ∈ pairs N 0, premium N x.1 * actual N x) =
      ∑ p ∈ V20.survivors N, ∑ x ∈ (start N p).offDiag, premium N x.1 := by
  rw [sum_congr rfl (fun x hx ↦ congrArg (premium N x.1 * ·) (BM13.actual_of_pair hx))]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  have h : (pairs N 0).filter (fun x ↦ x.1 ∣ N-p ∧ x.2 ∣ N-p) =
      (start N p).offDiag := by
    ext x
    simp only [pairs, start, mem_filter, mem_product, mem_offDiag]
    tauto
  rw [← sum_filter, h]

/-- Use the pair bound only once, retaining its overlap with the premium. -/
theorem capped (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ positive N, boosted N p) + multi N ≤
      0.277455 * ((positive N).card : ℝ) + 0.038862829203 * H N := by
  have hs : positive N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ht : repeated N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  have h := sum_le_sum (s := V20.survivors N) fun _ hp ↦ account hn hp
  simp only [sum_add_distrib] at h
  rw [← on_pool hs (boosted N), ← on_pool ht (boosted N), ← exchange_two,
    ← on_pool hs (fun _ ↦ 0.277455), sum_const, nsmul_eq_mul, ← exchange_one,
    ← Article169.BP07.exchange] at h
  unfold Article169.BP07.price repeated at h
  unfold multi
  linarith only [h, premium_net hn he hb, BP05.weighted_strong hn he hb]

/-- Recover the exact loss of every nonpositive point, including ranks above five. -/
theorem positive_eq (hn : threshold ≤ N) :
    (∑ p ∈ positive N, boosted N p) =
      pureMass N + BP19.tailLoss N + BP19.clippedLoss N 3 + BP19.clippedLoss N 4 := by
  have h : (∑ p ∈ positive N, boosted N p) = Band59.take N + Single58.due N := by
    rw [positive, Band59.take, Band59.short, Single58.due, BP13.once_eq, sum_filter,
      sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    by_cases hk : (N-p).primeFactorsList.length < 3
    · have hw : 0 < boosted N p :=
        lt_of_lt_of_le (by norm_num) (Band59.price hn (mem_filter.mpr ⟨hp,hk⟩)).1
      simp [hk, not_le.mpr hk, hw]
    simp [hk, le_of_not_gt hk]
  rw [h, Single58.split hn]
  linarith only [Band59.signed_identity N, BP19.single_exact N]

/-- Strict count with the full R59 losses retained on the left. -/
theorem count_with_credit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1617328945879 * H N + BP19.tailLoss N + BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
      0.277455 * ((positive N).card : ℝ) := by
  linarith only [capped hn he hb, positive_eq hn, BP09.clean hn, Net59.bonus hn he hb,
    P13.hpos (above hn)]

theorem positive_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.58291576863 * H N < ((positive N).card : ℝ) := by
  linarith only [count_with_credit hn he hb, BP19.tailLoss_nonneg N,
    BP19.clippedLoss_nonneg N 3, BP19.clippedLoss_nonneg N 4, P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.58291576863 * H N < ((uptoFour N).card : ℝ) :=
  (positive_count hn he hb).trans_le (Nat.cast_le.mpr (card_le_card (positive_subset N)))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.58291576863 * H N < ((positive N).card : ℝ) ∧
      0.58291576863 * H N < ((uptoFour N).card : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨positive_count hn he hb, count hn he hb⟩


/-- The strictly positive part consists exactly of the short points and the two
active ranks. This counts primes, with no weight and no multiplicity. -/
theorem support_card (hn : threshold ≤ N) :
    ((positive N).card : ℝ) = ((Band59.short N).card : ℝ) +
      ((active N 3).card : ℝ) + ((active N 4).card : ℝ) := by
  have h : ((positive N).card : ℝ) =
      ((Band59.short N).card : ℝ) + ((Single58.once N).card : ℝ) := by
    rw [positive, Band59.short, BP13.once_eq, ← sum_boole, ← sum_boole, ← sum_boole,
      sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    by_cases hk : (N-p).primeFactorsList.length < 3
    · have hw : 0 < boosted N p :=
        lt_of_lt_of_le (by norm_num) (Band59.price hn (mem_filter.mpr ⟨hp,hk⟩)).1
      simp [hk, not_le.mpr hk, hw]
    simp [hk, le_of_not_gt hk]
  rw [h, add_assoc, add_right_inj]
  conv_rhs => rw [active, active, ← sum_boole, ← sum_boole, ← sum_add_distrib]
  rw [show ((Single58.once N).card : ℝ) = ∑ _p ∈ Single58.once N, (1:ℝ) by simp]
  refine sum_congr rfl fun p hp ↦ ?_
  rcases Single58.ranks hn hp with hk | hk <;> simp [hk]

/-- The target follows from an upper bound on the two unweighted active counts. -/
theorem target (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : ((active N 3).card : ℝ) + ((active N 4).card : ℝ) ≤ 0.582912329372 * H N)
    {b : ℝ} (hb' : Band59.index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb'))
  linarith only [h, support_card hn, positive_count hn he hb]

theorem eventual_target : ∀ᶠ N : ℕ in atTop, Even N →
    ((active N 3).card : ℝ) + ((active N 4).card : ℝ) ≤ 0.582912329372 * H N →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he h
  exact target hn he hb h (by norm_num [Band59.index, b170])

end Article169.BQ19
