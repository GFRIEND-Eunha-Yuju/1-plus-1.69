import Coupled69
import Route59.P03
import Route59.P11
import R66A13

/-! The first anchor and the smaller side prime of a rank-three complement.
The ordered prime quotient is retained until the last comparison with the
ordinary progression. The support condition is strict at the upper edge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
open scoped Classical
namespace Article169.R70A01
open Finset Sift Base59 Charge55
open private Article169.BP03.shape Article169.BP03.recover from Route59.P03
variable {N p : ℕ} {x : ℕ × ℕ}

def level (N : ℕ) (x : ℕ × ℕ) := V04.size N x.1 + V04.size N x.2

def panel (N : ℕ) :=
  (BM11.region N shifted 0.45649).filter fun x => level N x + V04.size N x.2 < 1

def fee (N : ℕ) (x : ℕ × ℕ) :=
  BN11.price N x / (0.178 + V04.size N x.1)

private theorem primes (hx : x ∈ BM11.region N shifted 0.45649) :
    x.1.Prime ∧ x.2.Prime ∧ x.2 < N ∧ x.1 ≠ x.2 := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hu,ps⟩ := mem_filter.mp (V04.mem_band.mp hs).1
  exact ⟨(F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1,
    ps, mem_range.mp hu, hne⟩

theorem ordered_support (hx : x ∈ BM11.region N shifted 0.45649)
    (hp : p ∈ BP03.orderedHits N x) : x ∈ panel N := by
  obtain ⟨hr,hs,hu,hne⟩ := primes hx
  obtain ⟨ha,ho⟩ := mem_filter.mp hp
  have hd := (mem_filter.mp (mem_filter.mp ha).1).2
  rw [modulus,prod_pair hne] at hd
  have hi : x.1*x.2*x.2 < N :=
    (Nat.mul_lt_mul_of_pos_left ho (Nat.mul_pos hr.pos hs.pos)).trans_le
      ((Nat.mul_div_cancel' hd).le.trans (Nat.sub_le _ _))
  have hN : (1:ℝ) < N := by exact_mod_cast hs.one_lt.trans hu
  have h1 : (0:ℝ) < x.1 := by exact_mod_cast hr.pos
  have h2 : (0:ℝ) < x.2 := by exact_mod_cast hs.pos
  refine mem_filter.mpr ⟨hx,?_⟩
  unfold level V04.size
  rw [← add_div,← add_div,div_lt_one (Real.log_pos hN),
      ← Real.log_mul h1.ne' h2.ne',← Real.log_mul (mul_pos h1 h2).ne' h2.ne']
  exact Real.log_lt_log (by positivity) (by exact_mod_cast hi)

theorem fee_bounds (hx : x ∈ panel N) : 0 ≤ fee N x ∧ fee N x ≤ 1 := by
  have hm := (mem_filter.mp hx).1
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp hm).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  exact ⟨div_nonneg (BP03.price_nonneg hm) hd.le,
    (div_le_one hd).mpr (sub_le_self _ (BG01.pay_nonneg _ _))⟩

/-- The normalized fee is affine below the payment cutoff after multiplication
by the local cap. It is exactly one above the cutoff. -/
theorem fee_formula (hx : x ∈ panel N) :
    fee N x = min 1 ((level N x - 0.1165) / (0.178 + V04.size N x.1)) := by
  have hm := (mem_filter.mp hx).1
  have hl := (BM19.band_size (mem_product.mp (mem_filter.mp hm).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  unfold fee BN11.price Base57.pay Base57.y level
  rcases le_total 0 (0.2945 - V04.size N x.2) with h|h
  · rw [max_eq_right h,min_eq_right ((div_le_one hd).mpr (by linarith only [h]))]
    congr 1
    ring
  · rw [max_eq_left h,sub_zero,div_self hd.ne',
      min_eq_left ((one_le_div hd).mpr (by linarith only [h]))]

theorem level_lt (hx : x ∈ panel N) : level N x < 0.5525 := by
  obtain ⟨hm,h⟩ := mem_filter.mp hx
  have hu := (BM19.band_size (mem_product.mp (mem_filter.mp hm).1).1).2
  unfold level at h ⊢
  linarith only [hu,h]

theorem modulus_iff (hx : x ∈ panel N) (u : ℝ) :
    (modulus {x.1,x.2} : ℝ) < (N:ℝ)^u ↔ level N x < u := by
  obtain ⟨hr,hs,hu,hne⟩ := primes (mem_filter.mp hx).1
  have hN : (1:ℝ) < N := by exact_mod_cast hs.one_lt.trans hu
  have h1 : (0:ℝ) < x.1 := by exact_mod_cast hr.pos
  have h2 : (0:ℝ) < x.2 := by exact_mod_cast hs.pos
  unfold level V04.size
  rw [← add_div,div_lt_iff₀ (Real.log_pos hN),modulus,prod_pair hne,Nat.cast_mul,
    ← Real.log_lt_log_iff (mul_pos h1 h2) (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _),
    Real.log_mul h1.ne' h2.ne',Real.log_rpow (zero_lt_one.trans hN)]

theorem modulus_bound (hx : x ∈ panel N) :
    (modulus {x.1,x.2} : ℝ) < (N:ℝ)^(0.5525:ℝ) :=
  (modulus_iff hx _).mpr (level_lt hx)

/-- The entire part with a nonzero side payment lies strictly below 0.3995. -/
theorem small_modulus (hx : x ∈ panel N) (hf : fee N x < 1) :
    (modulus {x.1,x.2} : ℝ) < (N:ℝ)^(0.3995:ℝ) := by
  have hr := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  rw [fee_formula hx] at hf
  have hd : 0 < 0.178 + V04.size N x.1 := by
    unfold ordinary at hr
    linarith only [hr.1]
  have h := (div_lt_one hd).mp ((min_lt_iff.mp hf).resolve_left (lt_irrefl _))
  exact (modulus_iff hx _).mpr (by linarith only [h,hr.2])

/-- One witness per active complement, with no exchange of the side primes. -/
theorem witness (hn : threshold ≤ N) (hp : p ∈ active N 3) :
    ∃ x ∈ panel N, p ∈ BP03.orderedHits N x ∧
      BM19.boosted N p / R66A11.cap N p = fee N x ∧
      (p ∈ BP11.strip N ↔ V04.size N x.2 < 0.1165) := by
  obtain ⟨ho,ht⟩ := mem_filter.mp hp
  obtain ⟨r,s,q,h,hr,_,hx,hw⟩ := Single58.triple hn ho ht
  have hs := (mem_filter.mp (R64A06.active_positive hp)).1
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have he : (N-p) / (r*s) = q := by
    rw [h.prod,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h.hit⟩,?_⟩,?_⟩
    · exact he.symm ▸ h.pq
    · exact he.symm ▸ h.order
  refine ⟨(r,s),ordered_support hx hit,hit,?_,?_⟩
  · rw [R66A11.cap,hr,sum_singleton,hw]
    rfl
  · rw [BP11.strip,mem_filter,and_iff_right hp]
    exact BP11.below_iff hp h (by norm_num [Base57.y])

private theorem unique (hx : x ∈ panel N) (hp : p ∈ BP03.orderedHits N x)
    {y : ℕ × ℕ} (hy : y ∈ panel N) (hq : p ∈ BP03.orderedHits N y) : x = y := by
  have he := (Article169.BP03.shape (mem_filter.mp hx).1 hp).1.symm.trans
    (Article169.BP03.shape (mem_filter.mp hy).1 hq).1
  simp only [List.cons.injEq] at he
  exact Prod.ext he.1 he.2.1

/-- Transport the full distribution of normalized weights, including the
small-side indicator, before any positivity or sieve relaxation. -/
theorem distribution (hn : threshold ≤ N) (f : ℝ → Prop → ℝ) :
    (∑ p ∈ active N 3, f (BM19.boosted N p / R66A11.cap N p) (p ∈ BP11.strip N)) =
      ∑ x ∈ panel N, f (fee N x) (V04.size N x.2 < 0.1165) *
        ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) := by
  calc
    _ = ∑ p ∈ active N 3, ∑ x ∈ panel N,
        if p ∈ BP03.orderedHits N x then f (fee N x) (V04.size N x.2 < 0.1165) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨x,hx,ho,hw,hl⟩ := witness hn hp
      rw [sum_eq_single_of_mem x hx,ite_eq_left ho,hw,propext hl]
      exact fun y hy hne => ite_eq_right fun ha => hne (unique hy ha hx ho)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      have eq : (active N 3).filter (fun p => p ∈ BP03.orderedHits N x) =
          BP03.orderedHits N x ∩ Base57.clean N := by
        ext p
        rw [mem_filter,mem_inter]
        exact ⟨fun h => ⟨h.2,(mem_filter.mp (mem_filter.mp (R64A06.active_positive h.1)).1).1⟩,
          fun h => ⟨Article169.BP03.recover hn (mem_filter.mp hx).1 h.1 h.2,h.1⟩⟩
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]

/-- The ordered projection drops only the exceptional-set restriction. -/
theorem ordered (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 ≤ ∑ x ∈ panel N, fee N x * BP03.orderedActual N x := by
  refine (distribution hn (fun w _ => w)).le.trans ?_
  exact sum_le_sum fun _ hx => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) (fee_bounds hx).1

theorem actual (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 ≤ ∑ x ∈ panel N, fee N x * Anchor57.actual N x := by
  refine (ordered hn).trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
    (fee_bounds hx).1)

/-- Leave a baseline on each complement. Only its positive excess is
projected, so negative coefficients never multiply enlarged progressions. -/
theorem excess (hn : threshold ≤ N) (d : ℝ) :
    R66A11.rankWeight N 3 - d * ((active N 3).card:ℝ) ≤
      ∑ x ∈ panel N, max 0 (fee N x - d) * BP03.orderedActual N x := by
  rw [R66A11.rankWeight,mul_comm d,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (distribution hn (fun w _ => w - d)).le.trans ?_
  exact sum_le_sum fun x _ => mul_le_mul (le_max_right _ _)
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) (Nat.cast_nonneg _) (le_max_left _ _)

/-- At and beyond half level keep the prime quotient and the strict order.
All moduli in the first sum are strictly below half level. -/
theorem split_half (hn : threshold ≤ N) (d : ℝ) :
    R66A11.rankWeight N 3 - d * ((active N 3).card:ℝ) ≤
      (∑ x ∈ panel N with level N x < 0.5,
        max 0 (fee N x - d) * Anchor57.actual N x) +
      max 0 (1-d) * ∑ x ∈ panel N with ¬level N x < 0.5, BP03.orderedActual N x := by
  refine (excess hn d).trans ?_
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => level N x < 0.5),mul_sum]
  refine add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
    (le_max_left _ _)) (le_of_eq (sum_congr rfl fun x hx => ?_))
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  have h : fee N x = 1 := (fee_bounds hm).2.eq_or_lt.resolve_right fun hf =>
    hl (lt_trans ((modulus_iff hm _).mp (small_modulus hm hf)) (by norm_num))
  rw [h]

#print axioms distribution
#print axioms actual
#print axioms split_half
#print axioms modulus_bound
#print axioms small_modulus

open private Article169.BP11.rect Article169.BP11.partners
  Article169.BP11.cut_iff Article169.BP11.rect_sub Article169.BP11.rect_price
  Article169.BP11.partner_iff Article169.BP11.partner_mass Article169.BP11.partner_moment
  Article169.BP11.anchor_mass from Route59.P11

private theorem low_subset (hn : threshold ≤ N) :
    (panel N).filter (fun x => V04.size N x.2 < 0.1165) ⊆ Article169.BP11.rect N := by
  intro x hx
  obtain ⟨hm,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have ps := (mem_filter.mp hp).2
  refine mem_product.mpr ⟨hr,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn ps).mpr hu),ps⟩,?_⟩,hd⟩⟩
  intro h
  have ht : V04.size N x.2 < 0.105 :=
    (Article169.BP11.cut_iff hn ps).mp (mem_range.mp (mem_filter.mp h).1)
  unfold shifted at hl
  linarith only [hl,ht]

private theorem rect_fee (hn : threshold ≤ N) (hx : x ∈ Article169.BP11.rect N) :
    0 ≤ fee N x ∧ fee N x ≤ 1 := by
  have hr := (BM19.band_size (mem_product.mp hx).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hr]
  exact ⟨div_nonneg (Article169.BP11.rect_price hn hx).2.1 hd.le,
    (div_le_one hd).mpr (sub_le_self _ (BG01.pay_nonneg _ _))⟩

/-- A tangent to the reciprocal cap, evaluated near the mean anchor.
The slack is exactly the side payment times a nonnegative square, scaled
by the two denominators. -/
private theorem tangent {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    0.273735^2 * ((u-v)/u) ≤ 0.273735^2 - (2*0.273735-u)*v := by
  rw [← mul_div_assoc,div_le_iff₀ hu]
  linarith only [mul_nonneg hv (sq_nonneg (u-0.273735))]

private def left (N r : ℕ) := (0.36947 - V04.size N r) * Z13.a r
private def right (N s : ℕ) := (0.2945 - V04.size N s) * Z13.a s

private theorem rect_point (hn : threshold ≤ N) (hx : x ∈ Article169.BP11.rect N) :
    0.273735^2 * (fee N x * Z13.a x.1 * Z13.a x.2) ≤
      0.273735^2 * Z13.a x.1 * Z13.a x.2 - left N x.1 * right N x.2 := by
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (Article169.BP11.rect_sub hn hx)).1
  have hl := (BM19.band_size hr).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  have he : Base57.pay N x.2 = 0.2945 - V04.size N x.2 := by
    have h := (Article169.BP11.rect_price hn hx).1
    unfold BN11.price at h
    linarith only [h]
  have ht := tangent hd (BG01.pay_nonneg N x.2)
  rw [he] at ht
  have nn {i t : ℕ} (hm : t ∈ J12a.band N i) : 0 ≤ Z13.a t :=
    div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hm).1).1.one_le))
  unfold fee BN11.price left right
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (nn hr)) (nn hs)]

private theorem rect_mass (hn : threshold ≤ N) :
    15.321936 * (∑ x ∈ Article169.BP11.rect N, fee N x * Z13.a x.1 * Z13.a x.2) ≤
      0.098138897734 := by
  let R := J12a.band N 0
  let S := Article169.BP11.partners N
  have hr : (∑ r ∈ R, V04.size N r * Z13.a r) ≤ 0.105 - 100/1149 + 1/10^12 := by
    have h := BE15.moment hn (by decide : 0 < 16)
    rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    simpa only [R,Z13.a,V04.size,mul_one_div] using h
  have hs : (∑ s ∈ S, V04.size N s * Z13.a s) ≤ 0.011500000001 := by
    simpa only [S,Z13.a,V04.size,mul_one_div] using Article169.BP11.partner_moment hn
  have hr0 : 0.187682162 ≤ ∑ r ∈ R, Z13.a r := BD11.band0 hn
  have hs0 : 0.103930922 ≤ ∑ s ∈ S, Z13.a s := (Article169.BP11.partner_mass hn).1
  have hl : 0.05137513030784 ≤ ∑ r ∈ R, left N r := by
    simp only [left,sub_mul,sum_sub_distrib,← mul_sum]
    linarith only [hr,hr0]
  have hu : 0.019107656528 ≤ ∑ s ∈ S, right N s := by
    simp only [right,sub_mul,sum_sub_distrib,← mul_sum]
    linarith only [hs,hs0]
  have hprod := mul_le_mul hl hu (by norm_num) (le_trans (by norm_num) hl)
  have hmass := mul_le_mul (Article169.BP11.anchor_mass hn)
    (Article169.BP11.partner_mass hn).2 (le_trans (by norm_num) hs0) (by norm_num)
  have h := sum_le_sum (s := Article169.BP11.rect N) fun x hx => rect_point hn hx
  rw [← mul_sum,sum_sub_distrib] at h
  have e : (∑ x ∈ Article169.BP11.rect N, 0.273735^2 * Z13.a x.1 * Z13.a x.2) =
      0.273735^2 * ((∑ r ∈ R, Z13.a r) * (∑ s ∈ S, Z13.a s)) := by
    rw [Article169.BP11.rect,sum_product,sum_mul_sum]
    simp only [mul_sum,mul_assoc,R,S]
  have e' : (∑ x ∈ Article169.BP11.rect N, left N x.1 * right N x.2) =
      (∑ r ∈ R, left N r) * (∑ s ∈ S, right N s) := by
    rw [Article169.BP11.rect,sum_product,sum_mul_sum]
  rw [e,e'] at h
  dsimp only [R,S] at hprod h
  linarith only [h,hprod,hmass]

private theorem rect_cap (hn : threshold ≤ N) (hx : x ∈ Article169.BP11.rect N) :
    (283/105) * fee N x ≤ 1 := by
  obtain ⟨hl,hu⟩ := BM19.band_size (mem_product.mp hx).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hl]
  have hs := (Article169.BP11.partner_iff hn).mp (mem_product.mp hx).2
  rw [fee,← mul_div_assoc,div_le_one hd,(Article169.BP11.rect_price hn hx).1]
  linarith only [hu,hs.2]

theorem low_modulus (hx : x ∈ panel N) (hs : V04.size N x.2 < 0.1165) :
    (modulus {x.1,x.2} : ℝ) < (N:ℝ)^(0.2215:ℝ) := by
  have hu := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  rw [modulus_iff hx,level]
  linarith only [hu,hs]

/-- Different bands fix the orientation of the unordered sieve key. -/
theorem pair_inj {i : ℕ} (hi : i ≠ 0) :
    Set.InjOn (fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)) ↑(Anchor57.pairs N i) := by
  intro x hx y hy he
  change ({x.1,x.2} : Finset ℕ) = {y.1,y.2} at he
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (show x ∈ Anchor57.pairs N i from hx)).1
  obtain ⟨ht,hu⟩ := mem_product.mp (mem_filter.mp (show y ∈ Anchor57.pairs N i from hy)).1
  have h₁ : x.1 ∈ ({y.1,y.2} : Finset ℕ) := by rw [← he]; simp
  have h₂ : x.2 ∈ ({y.1,y.2} : Finset ℕ) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  refine Prod.ext (h₁.resolve_right fun h => hi ?_) (h₂.resolve_left fun h => hi ?_)
  · exact (mem_filter.mp hu).2.symm.trans ((congrArg (Tables.level N) h.symm).trans
      (mem_filter.mp hr).2)
  · exact (mem_filter.mp hs).2.symm.trans ((congrArg (Tables.level N) h).trans
      (mem_filter.mp ht).2)

/-- Remove the extra orientation in BM08.fibers for every nonzero band. -/
theorem distinct_error (hn : threshold ≤ N) (he : Even N) {i : ℕ}
    (hi : i < 16) (h0 : i ≠ 0) :
    Anchor57.loss N i ≤ 3 * totalErr N := by
  have h : (∑ t ∈ Anchor57.bag N i, Anchor57.err N i t) ≤ (1 + 2) * totalErr N :=
    BL17.marks_abs_sum (D := fun _ => Anchor57.levelD N i) hn (BM06.eligible hn hi)
      (fun _ ht => BM07.size hn hi ht) true (by norm_num) (fun _ _ => BL04.beta hn he _)
  rw [Anchor57.bag,sum_image (pair_inj h0),show (1:ℝ)+2 = 3 by norm_num] at h
  exact h

theorem coprime (hx : x ∈ panel N) : (modulus {x.1,x.2}).Coprime N := by
  have hm := (mem_filter.mp hx).1
  obtain ⟨hr,hs,_,hne⟩ := primes hm
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hm).1
  rw [modulus,prod_pair hne]
  exact Nat.coprime_mul_iff_left.mpr
    ⟨hr.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_filter.mp ha).1).2,
     hs.coprime_iff_not_dvd.mpr (V04.mem_band.mp hb).2.1⟩

/-- The actual BV slice uses 0.4999, strictly below half level. -/
theorem slice (hx : x ∈ panel N) (hl : level N x < 0.4999) :
    modulus {x.1,x.2} ∈ Wider51.slice N := by
  obtain ⟨hr,hs,_,hne⟩ := primes (mem_filter.mp hx).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.le_floor ((modulus_iff hx _).mpr hl).le⟩,
    coprime hx⟩
  rw [modulus,prod_pair hne]
  exact Nat.mul_pos hr.pos hs.pos

/-- The low strip also supports the auxiliary linear-sieve level. -/
theorem low_support (hn : threshold ≤ N) (hx : x ∈ panel N)
    (hs : V04.size N x.2 < 0.1165) :
    (modulus {x.1,x.2} : ℝ) * Kernel53.level N ordinary (Anchor57.levelD N 1) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  have hp := Article169.BP11.rect_sub hn (low_subset hn (mem_filter.mpr ⟨hx,hs⟩))
  exact BM07.size hn (by decide : 1 < 16) (mem_image.mpr ⟨x,hp,rfl⟩)

open private Article169.BM04.price_pair from Route57.M04

/- Adapt the BP11 progression estimate to the injective family of keys. -/
open Anchor57 in
private theorem injective_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 1) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.321936 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        3 * Charge55.totalErr N := by
  have hi : 1 < 16 := by decide
  have hcap : (BM10.cap 1 : ℝ) ≤ 1.18753034 := by
    have h : BM10.cap 1 ≤ (1.18753034:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 1 : ℝ) ≤ 15.321936 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := distinct_error hn he hi (by decide)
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

/-- Scale the fee up to unit supremum before applying the progression error.
The factor on totalErr is 3 * (105/283), without rounding. -/
theorem low_actual (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165, fee N x * Anchor57.actual N x) ≤
      0.098138897734 * H N + (315/283) * totalErr N := by
  refine (sum_le_sum_of_subset_of_nonneg (low_subset hn) ?_).trans ?_
  · intro x hx _
    refine mul_nonneg (rect_fee hn hx).1 ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count]
    exact Nat.cast_nonneg _
  have h := injective_sieve hn he (Article169.BP11.rect_sub hn)
    (fun x => (283/105) * fee N x) (fun x hx =>
      ⟨mul_nonneg (by norm_num) (rect_fee hn hx).1, rect_cap hn hx⟩)
  simp only [mul_assoc,← mul_sum] at h
  have hm := mul_le_mul_of_nonneg_right (rect_mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc] at hm
  linarith only [h,hm]

/-- Only the positive excess is paid on the remaining interval. -/
def tail (N : ℕ) (d : ℝ) :=
  ∑ x ∈ panel N with ¬ V04.size N x.2 < 0.1165,
    max 0 (fee N x - d) * BP03.orderedActual N x

theorem priced (hn : threshold ≤ N) (he : Even N) {d : ℝ} (hd : 0 ≤ d) :
    R66A11.rankWeight N 3 - d * ((active N 3).card:ℝ) ≤
      max 0 (1 - (283/105)*d) * (0.098138897734 * H N + (315/283)*totalErr N) +
        tail N d := by
  refine (excess hn d).trans ?_
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.1165)]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left (low_actual hn he)
    (le_max_left _ _))) le_rfl
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hm := (mem_filter.mp hx).1
  have hf := (fee_bounds hm).1
  have hb := mul_le_mul_of_nonneg_right (rect_cap hn (low_subset hn hx)) hd
  rw [← mul_assoc]
  refine mul_le_mul (max_le (mul_nonneg (le_max_left _ _) hf) ?_)
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
    (Nat.cast_nonneg _) (mul_nonneg (le_max_left _ _) hf)
  exact le_trans (by linarith only [hb] :
    fee N x - d ≤ (1 - 283/105*d) * fee N x)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)

theorem low_weight (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ BP11.strip N, BM19.boosted N p / R66A11.cap N p) ≤
      0.098138897734 * H N + (315/283) * totalErr N := by
  have eq := distribution hn (fun w h => if h then w else 0)
  simp only [ite_mul,zero_mul,← sum_filter] at eq
  refine le_trans ?_ (eq.le.trans (le_trans ?_ (low_actual hn he)))
  · rw [BP11.strip,sum_filter]
    refine sum_le_sum fun p hp => ?_
    by_cases h : BP11.below N p 0.1165 <;> simp [hp,h]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (fee_bounds (mem_filter.mp hx).1).1
  exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))

#print axioms distinct_error
#print axioms slice
#print axioms low_support
#print axioms low_actual
#print axioms low_weight
#print axioms priced

open Base60
open private Article169.R66A13.coll Article169.R66A13.hits
  Article169.R66A13.single_explicit from R66A13

/-- Only two early marks are needed for the sharp quadratic correction.
At two marks the extremal debit is 2 * 0.1895, versus a cap of 0.283. -/
private theorem quadratic (k : ℕ) :
    0.1895 * (k:ℝ) ≤ 0.283 + 0.096 * (k.choose 2 : ℝ) := by
  by_cases hk : k < 3
  · interval_cases k <;> norm_num [Nat.choose]
  have h : (3:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hk)
  rw [Nat.cast_choose_two]
  nlinarith only [sq_nonneg ((k:ℝ)-3), h]

def positive (N p : ℕ) := max 0 (BM19.boosted N p / R66A11.cap N p)

/-- A majorant valid even off the active set. This permits an upper sum
on all single-anchor rows with a nonnegative unused part. -/
theorem positive_point (hp : p ∈ single N) :
    0.283 * positive N p ≤ 0.283 - 0.16 * b N p - R66A13.gap N p +
      0.096 * ((b N p).choose 2 : ℝ) := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have hg : R66A13.gap N p ≤ 0.0295 * (b N p : ℝ) := by
    rw [BQ01.card hv, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hq => by
      linarith only [BQ18.side_floor hp (BQ03.off_subset_rest hv hq)]
  have hdebit : 0.16 * (b N p:ℝ) + R66A13.gap N p ≤ ∑ q ∈ rest N p, Base57.pay N q := by
    rw [BQ01.card hv, mul_comm, ← nsmul_eq_mul, ← sum_const, R66A13.gap, ← sum_add_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (BQ03.off_subset_rest hv)
      fun _ _ _ => le_max_left _ _)
    exact sum_le_sum fun q _ => le_trans (by linarith :
      (0.16:ℝ) + (0.1345 - V04.size N q) ≤ 0.2945 - V04.size N q) (le_max_right _ _)
  have hb := BQ18.side_weight hp
  change BM19.boosted N p + 0.2945 = 0.4725 + BN19.anchorSum N p -
    ∑ q ∈ rest N p, Base57.pay N q at hb
  have hc : R66A11.cap N p = 0.178 + BN19.anchorSum N p := rfl
  have hl : 0 < R66A11.cap N p := by linarith only [hc,(BQ18.anchor_range hp).1]
  have hu : R66A11.cap N p ≤ 0.283 := by linarith only [hc,(BQ18.anchor_range hp).2]
  have hs : 0 ≤ ∑ q ∈ rest N p, Base57.pay N q :=
    sum_nonneg fun _ _ => le_max_left _ _
  have ha : 0.283 * (BM19.boosted N p / R66A11.cap N p) ≤
      0.283 - ∑ q ∈ rest N p, Base57.pay N q := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith only [hc,hb,mul_le_mul_of_nonneg_right hu hs]
  unfold positive
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.283),mul_zero]
  exact max_le (by linarith only [hg,quadratic (b N p)])
    (by linarith only [ha,hdebit,Nat.cast_nonneg (α := ℝ) ((b N p).choose 2)])

theorem positive_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ single N, positive N p) + (160/283) * BQ14.correction N ≤
      1.901227972509 * H N + (8442/283) * totalErr N := by
  have h := sum_le_sum (s := single N) fun p hp => positive_point hp
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  rw [← hitsOne,show (∑ p ∈ single N, R66A13.gap N p) = Side60.centre N from rfl] at h
  linarith only [h,Article169.R66A13.single_explicit hn he,Article169.R66A13.hits hn he,
    R64A04.centre_explicit hn he,Article169.R66A13.coll hn he,P13.hpos (above hn)]

/-- The part left outside rank three is retained, including rank four. -/
theorem explicit (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + (∑ p ∈ single N \ active N 3, positive N p) +
      (160/283) * BQ14.correction N ≤
        1.901227972509 * H N + (8442/283) * totalErr N := by
  have sub : active N 3 ⊆ single N :=
    fun _ hp => (mem_filter.mp (R64A06.active_positive hp)).1
  refine le_trans ?_ (positive_sum hn he)
  rw [sum_sdiff_eq_sub sub]
  have h : R66A11.rankWeight N 3 ≤ ∑ p ∈ active N 3, positive N p :=
    sum_le_sum fun _ _ => le_max_right _ _
  linarith only [h]

#print axioms positive_sum
#print axioms explicit

/-- The projection onto ordered hits costs at most the exceptional-set size,
without a combinatorial factor. An exceptional survivor can occur only once. -/
theorem ordered_gap (hn : threshold ≤ N) :
    (∑ x ∈ panel N, fee N x * BP03.orderedActual N x) - R66A11.rankWeight N 3 ≤
      2 * (H N / 10^150) := by
  let S := V20.survivors N \ Base57.clean N
  have eq : R66A11.rankWeight N 3 =
      ∑ x ∈ panel N, fee N x * ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) :=
    distribution hn (fun w _ => w)
  rw [eq,← sum_sub_distrib]
  have he (x : ℕ × ℕ) :
      fee N x * BP03.orderedActual N x -
        fee N x * ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) =
      ∑ p ∈ S, if p ∈ BP03.orderedHits N x then fee N x else 0 := by
    have sub : BP03.orderedHits N x ∩ Base57.clean N ⊆ BP03.orderedHits N x :=
      inter_subset_left
    have hs : S.filter (fun p => p ∈ BP03.orderedHits N x) =
        BP03.orderedHits N x \ (BP03.orderedHits N x ∩ Base57.clean N) := by
      ext p
      have hv : p ∈ BP03.orderedHits N x → p ∈ V20.survivors N :=
        fun h => (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      simp only [S,mem_filter,mem_sdiff,mem_inter]
      tauto
    rw [← sum_filter,hs,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,
      Nat.cast_sub (card_le_card sub),BP03.orderedActual,← mul_sub,mul_comm]
  rw [sum_congr rfl (fun x _ => he x),sum_comm]
  refine le_trans ?_ (BN09.exceptional_card hn)
  change _ ≤ (S.card:ℝ)
  rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  by_cases hh : ∃ x ∈ panel N, p ∈ BP03.orderedHits N x
  · obtain ⟨x,hx,hp⟩ := hh
    rw [sum_eq_single_of_mem x hx,ite_eq_left hp]
    · exact (fee_bounds hx).2
    · exact fun y hy hne => ite_eq_right fun h => hne (unique hy h hx hp)
  · rw [sum_eq_zero fun x hx => ite_eq_right fun hp => hh ⟨x,hx,hp⟩]
    exact zero_le_one

/-- Subtract the low strip once. The residual keeps the ordered prime
quotient on every remaining pair, including moduli outside the BV slice. -/
theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.510122450984765 * H N + Finish67.spill N -
      (tail N 0 + R66A11.rankWeight N 4 + (196.8 + 315/283) * totalErr N) <
      (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have h := priced hn he (le_refl (0:ℝ))
  rw [mul_zero,sub_zero,max_eq_right zero_le_one,one_mul] at h
  have hs := Coupled69.short_lower hn he
  unfold Finish67.charge at hs
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,hs,hd]

#print axioms ordered
#print axioms excess
#print axioms ordered_gap
#print axioms residual

/-- Inside the exact progression slice we may enlarge to ordinary
progressions. Outside it the fee is one, and the ordered quotient is kept. -/
theorem tail_slice (N : ℕ) (d : ℝ) :
    let T := (panel N).filter (fun x => ¬ V04.size N x.2 < 0.1165)
    tail N d ≤
      (∑ x ∈ T with modulus {x.1,x.2} ∈ Wider51.slice N,
         max 0 (fee N x - d) * Anchor57.actual N x) +
      max 0 (1-d) * ∑ x ∈ T with modulus {x.1,x.2} ∉ Wider51.slice N,
        BP03.orderedActual N x := by
  intro T
  change (∑ x ∈ T, max 0 (fee N x - d) * BP03.orderedActual N x) ≤ _
  rw [← sum_filter_add_sum_filter_not T
    (fun x => modulus {x.1,x.2} ∈ Wider51.slice N),mul_sum]
  refine add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
    (le_max_left _ _)) (le_of_eq (sum_congr rfl fun x hx => ?_))
  obtain ⟨ht,hs⟩ := mem_filter.mp hx
  have hm := (mem_filter.mp ht).1
  have h : fee N x = 1 := (fee_bounds hm).2.eq_or_lt.resolve_right fun hf =>
    hs (slice hm (lt_trans ((modulus_iff hm _).mp (small_modulus hm hf)) (by norm_num)))
  rw [h]

#print axioms tail_slice
end Article169.R70A01
