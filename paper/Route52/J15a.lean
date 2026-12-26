import Article169

/-! Exact strict rows, a two-residue majorant on the triangular domain, and a
harmonic lower bound for the Selberg denominator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.J15a
open Real Finset OffDiagonal Quadratic Y15 Selberg

variable {N r q D p z : ℕ} {s t : Finset ℕ}

/-- Largest admissible argument before the two primality tests, for remainders above z. -/
def stop (N r z : ℕ) : ℕ :=
  min ((N - (z+1)) / r) (⌈(r : ℝ) ^ (500000 / 349999 : ℝ)⌉₊ - 1)

theorem mem_interval (hr : r.Prime) :
    q ∈ Ioc r (stop N r z) ↔
      r < q ∧ r*q + z < N ∧ (q : ℝ)^b170 < r := by
  rw [mem_Ioc, stop, le_min_iff, Nat.le_div_iff_mul_le hr.pos, Nat.mul_comm q r]
  by_cases h : r < q
  · have hq := hr.pos.trans h
    have hpos := Nat.mul_pos hr.pos hq
    have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
    have hrr : 0 < (r:ℝ) := by exact_mod_cast hr.pos
    have ha : (q:ℝ)^b170 < r ↔ (q:ℝ) < (r:ℝ)^(500000 / 349999 : ℝ) := by
      rw [← log_lt_log_iff (rpow_pos_of_pos hqr _) hrr,
        ← log_lt_log_iff hqr (rpow_pos_of_pos hrr _), log_rpow hqr, log_rpow hrr, b170]
      constructor <;> intro h' <;> linarith only [h']
    rw [ha, ← Nat.lt_ceil]
    omega
  · simp [h]

/-- Both strict inequalities survive integer rounding, including integral endpoints. -/
theorem row_eq (hr : r.Prime) (N z : ℕ) :
    ((Q16.Q N r).filter fun q => z < N - r*q) =
      (Ioc r (stop N r z)).filter fun q => q.Prime ∧ (N-r*q).Prime := by
  ext q
  rw [mem_filter, mem_filter, mem_interval hr]
  constructor
  · rintro ⟨h,hz⟩
    obtain ⟨hq,hl,_,hp,hb⟩ := mem_filter.mp h
    exact ⟨⟨hl,by omega,hb⟩,(mem_filter.mp hq).2,hp⟩
  · rintro ⟨⟨hl,hu,hb⟩,hq,hp⟩
    have := Nat.le_mul_of_pos_left q hr.pos
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩,hl,
      by omega,hp,hb⟩,by omega⟩

theorem count_eq (N : ℕ) :
    OffDiagonal.count N = ∑ r ∈ U15.rows N,
      ((Ioc r (stop N r 1)).filter fun q => q.Prime ∧ (N-r*q).Prime).card := by
  rw [U15.count_eq]
  refine sum_congr rfl fun r hr => ?_
  rw [← row_eq (U15.row_prime hr), filter_true_of_mem
    (fun _ h => (mem_filter.mp h).2.2.2.1.one_lt)]

/-- Remove just the possible last argument before imposing the angular cutoff. -/
theorem short_row (hr : r ∈ outer N) :
    (Q16.Q N r).card ≤
      ((Q16.Q N r).filter fun q => r < N-r*q).card + 1 := by
  have hp := (mem_filter.mp (mem_filter.mp hr).1).2
  have sub : Q16.Q N r ⊆ ((Q16.Q N r).filter fun q => r < N-r*q) ∪ {(N-1)/r} := by
    intro q hq
    by_cases h : r < N-r*q
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
    have hx := (mem_filter.mp hq).2.2.1
    apply mem_union_right
    rw [mem_singleton]
    apply le_antisymm
    · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]
      omega
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, Nat.mul_succ]
      omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))

/-- The Gram expansion on a shortened interval. -/
private def hits (N r B : ℕ) (t : Finset ℕ) :=
  ((Ioc r B).filter fun q => hit N r q t).card

private def gramSum (N r B : ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :=
  ∑ s ∈ T, ∑ t ∈ T, f s * f t * hits N r B (s ∪ t)

private theorem expand_gram (N r B : ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :
    gramSum N r B T f = ∑ q ∈ Ioc r B, (test N r q T f)^2 := by
  have h (s t : Finset ℕ) : f s * f t * (hits N r B (s ∪ t) : ℝ) =
      ∑ q ∈ Ioc r B, (if hit N r q s then f s else 0) *
        (if hit N r q t then f t else 0) := by
    rw [hits,← sum_boole,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have e : hit N r q (s ∪ t) ↔ hit N r q s ∧ hit N r q t := by
      simp only [hit,mem_union]
      grind
    by_cases hs : hit N r q s <;> by_cases ht : hit N r q t <;> simp [e,hs,ht]
  unfold gramSum
  simp_rw [h]
  rw [show (∑ s ∈ T, ∑ t ∈ T, ∑ q ∈ Ioc r B,
      (if hit N r q s then f s else 0) * (if hit N r q t then f t else 0)) =
    ∑ s ∈ T, ∑ q ∈ Ioc r B, ∑ t ∈ T,
      (if hit N r q s then f s else 0) * (if hit N r q t then f t else 0) from
        sum_congr rfl fun _ _ => sum_comm, sum_comm]
  simp only [test,sq,sum_mul_sum]

private theorem interval_error (N B : ℕ) (hr : r.Prime) {u : Finset ℕ} (hu : u ⊆ primes r) :
    |(hits N r B u : ℝ) - ((B - r : ℕ) : ℝ) * X05.density N u| ≤
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
  have hd : 0 < Sift.modulus u :=
    prod_pos fun p hp => (mem_filter.mp (hu hp)).2.pos
  have h := V05.hit_Ioc_error N r (t := u) hd
    (fun _ hp => dvd_prod_of_mem (fun p => p) hp) r B
  have cast : ((∏ p ∈ u, if p ∣ N then 1 else 2 : ℕ) : ℝ) =
      ∏ p ∈ u, if p ∣ N then (1 : ℝ) else 2 := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p _ => by split <;> norm_num
  rw [V06.card_hit_of_subset N hr hu, cast, Sift.modulus, Nat.cast_prod, mul_div_assoc] at h
  rw [hits, X05.density, prod_div_distrib]
  exact h

/-- The error separates even for intersecting supports and signed coefficients. -/
private theorem cross (B : ℕ) (hr : r ∈ outer N) (v : Plan r) {s t : Finset ℕ}
    (hs : s ∈ v.family) (ht : t ∈ v.family) :
    |v.weight s * v.weight t * (hits N r B (s ∪ t) : ℝ) -
      ((B - r : ℕ) : ℝ) * (v.weight s * v.weight t * X05.density N (s ∪ t))| ≤
      |v.weight s| * 2 ^ s.card * (|v.weight t| * 2 ^ t.card) := by
  have hp : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
  have h := interval_error N B hp (union_subset (v.allowed s hs) (v.allowed t ht))
  have hpow : (∏ p ∈ s ∪ t, if p ∣ N then (1 : ℝ) else 2) ≤
      (2 : ℝ) ^ s.card * 2 ^ t.card := by
    calc
      _ ≤ ∏ _ ∈ s ∪ t, (2 : ℝ) := by
        apply prod_le_prod₀ <;> intro p _ <;> split <;> norm_num
      _ = (2 : ℝ) ^ (s ∪ t).card := prod_const _
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (card_union_le s t)
  rw [mul_left_comm _ (v.weight s * v.weight t), ← mul_sub, abs_mul, abs_mul,
    mul_mul_mul_comm (|v.weight s|) (2 ^ s.card)]
  exact mul_le_mul_of_nonneg_left (h.trans hpow) (by positivity)

open Y05

private theorem interval_main (he : Even N) (hD : 1 ≤ D) (r B : ℕ) :
    ((B - r : ℕ) : ℝ) * (∑ s ∈ family r D, ∑ t ∈ family r D,
      weight N r D s * weight N r D t * X05.density N (s ∪ t)) = ((B - r : ℕ) : ℝ) / G N r D := by
  have hg := G_pos he hD r
  have hx (u : Finset ℕ) (hu : u ∈ family r D) :
      (∑ s ∈ family r D, if u ⊆ s then weight N r D s * rho (a N) s else 0) =
        (-1:ℝ)^u.card * g (a N) u / G N r D := by
    refine Eq.trans ?_ (Y06.invert (g (a N)) (downward r D) hu)
    refine sum_congr rfl fun s hs => ?_
    have hp : 0 < rho (a N) s := prod_pos fun p h => (a_bounds he r D s hs p h).1
    rw [weight,div_mul_cancel₀ _ hp.ne']
  change ((B - r : ℕ) : ℝ) *
      (∑ s ∈ family r D, ∑ t ∈ family r D, weight N r D s * weight N r D t *
        rho (a N) (s ∪ t)) = _
  rw [diagonal _ _ _ (downward r D) (a_bounds he r D)]
  have eq : (∑ u ∈ family r D, (∑ s ∈ family r D, if u ⊆ s then
        weight N r D s * rho (a N) s else 0)^2 / g (a N) u) = G N r D / G N r D ^ 2 := by
    conv => rhs; lhs; unfold G
    rw [sum_div]
    refine sum_congr rfl fun u hu => ?_
    rw [hx u hu,div_pow,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    have hp := g_pos (a_bounds he r D u hu)
    norm_num
    field_simp
  rw [eq]
  field_simp

/-- The two-residue sieve acts only on the relevant part of the row. -/
theorem row_upper (he : Even N) (hr : r ∈ outer N) (hd : 1 ≤ D) :
    ((Q16.Q N r).card : ℝ) ≤ ((stop N r r - r : ℕ) : ℝ) / G N r D +
      Selberg.norm N D r ^ 2 + 1 := by
  let B := stop N r r
  let v := plan he hd r
  let S := (Q16.Q N r).filter fun q => r < N - r*q
  have hs : S ⊆ Ioc r B := by
    rw [show S = _ from row_eq (mem_filter.mp (mem_filter.mp hr).1).2 N r]
    exact filter_subset _ _
  have hg : (S.card : ℝ) ≤ gramSum N r B v.family v.weight := by
    rw [expand_gram]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    rw [show (S.card : ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hp⟩ := mem_filter.mp hq
    have hitfree := (mem_filter.mp ((U13.mem_sifted_iff hr (Subset.refl _) hq).mpr
      (fun h => hp.asymm (mem_range.mp (mem_filter.mp h).1)))).2
    have et : test N r q v.family v.weight = 1 := by
      unfold test
      rw [sum_eq_single_of_mem ∅ v.empty]
      · simp [hit,v.unit]
      intro t ht ht'
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht'
      have hx := hitfree p (v.allowed t ht hp)
      exact ite_eq_right (fun h => (h p hp).elim
        (fun hd' => hx.1 (Nat.modEq_zero_iff_dvd.mpr hd')) hx.2)
    rw [et, one_pow]
  have h := Nat.cast_le (α := ℝ) |>.mpr (short_row hr)
  rw [Nat.cast_add,Nat.cast_one] at h
  refine h.trans (add_le_add (hg.trans ?_) le_rfl)
  rw [← interval_main he hd r B, ← sub_le_iff_le_add']
  apply le_of_abs_le
  rw [gramSum, Selberg.norm, sq, sum_mul_sum, show v.family = family r D from rfl]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ ht => cross B hr v hs ht)

/-- Exact angular and remainder cuts in the main term. -/
def price (N D : ℕ) : ℝ :=
  ∑ r ∈ U15.rows N, ((stop N r r - r : ℕ) : ℝ) / G N r D

theorem upper (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D) (hu : D ≤ Level.cap N) :
    (OffDiagonal.count N : ℝ) ≤ price N D + 2 * (H N / 10^100) := by
  have h := sum_le_sum (s := U15.rows N) fun r hr => row_upper he (mem_filter.mp hr).1 hd
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  have hs := J05.sum_sq hn (w := Selberg.norm N D) (fun r _ =>
    J05.norm_bound hn he hd ((Nat.cast_le.mpr hu).trans (Level.cap_le N)) r)
  rw [U15.count_eq,Nat.cast_sum,price]
  linarith only [h,hs,Quadratic.rows_card hn]

theorem upper_of_price (hn : threshold ≤ N) (he : Even N) {e : ℝ}
    (h : price N (Level.cap N) + 2 * (H N / 10^100) ≤
      (Pricing.adjusted * log (500000 / 349999) + e) * H N) : Pricing.Upper N e :=
  (upper hn he (Level.pos hn) le_rfl).trans h

theorem price_le (he : Even N) (hd : 1 ≤ D) : price N D ≤ Selberg.price N D := by
  refine sum_le_sum fun r _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.sub_le_sub_right ?_ _)) (G_pos he hd r).le
  exact (min_le_left _ _).trans (Nat.div_le_div_right (Nat.sub_le _ _))

/-- Removing the last possible argument saves positive mass at every level. -/
theorem price_lt (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D) :
    price N D < Selberg.price N D := by
  have hex : ∃ r ∈ U15.rows N, r < N / r := by
    by_contra! h
    have hz (d : ℕ) : Selberg.price N d = 0 := by
      apply sum_eq_zero
      intro r hr
      rw [Nat.sub_eq_zero_of_le (h r hr), Nat.cast_zero, zero_div]
    have hh := Level.better hn he
    rw [hz, hz] at hh
    exact lt_irrefl _ hh
  obtain ⟨r,hr,hr'⟩ := hex
  refine sum_lt_sum (fun t _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.sub_le_sub_right ((min_le_left _ _).trans (Nat.div_le_div_right
      (Nat.sub_le _ _))) _)) (G_pos he hd t).le) ⟨r,hr,?_⟩
  have hp := (U15.row_prime hr).pos
  have hl : stop N r r < N / r := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
    have hpos := Nat.mul_pos hp (hp.trans hr')
    have hmod := Nat.mod_add_div N r
    have hrem := Nat.mod_lt N hp
    omega
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) (G_pos he hd r)

/-! Compare the Selberg sum with the harmonic measure of ordered factor pairs. -/
open Sift
private def pairs (D : ℕ) := (Icc 1 D).sigma fun m => Icc 1 (D/m)

private theorem log_harmonic (d : ℕ) :
    log ((d:ℝ)+1) ≤ ∑ n ∈ Icc 1 d, (n:ℝ)⁻¹ := by
  simpa only [Nat.cast_succ, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using log_add_one_le_harmonic d

private theorem log_weight (d : ℕ) :
    (log d)^2 / 2 ≤ ∑ m ∈ Icc 1 d, (log d - log m) * (m:ℝ)⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : 0 ≤ log (d+1 : ℕ) - log d := by
      by_cases hz : d = 0
      · simp [hz]
      exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ d)))
    have hh := log_harmonic d
    rw [← Nat.cast_succ] at hh
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), sub_self, zero_mul, add_zero]
    have h := mul_le_mul_of_nonneg_left hh hd
    rw [mul_sum] at h
    have e : (∑ m ∈ Icc 1 d, (log (d+1 : ℕ) - log m) * (m:ℝ)⁻¹) =
        (∑ m ∈ Icc 1 d, (log d - log m) * (m:ℝ)⁻¹) +
        ∑ m ∈ Icc 1 d, (log (d+1 : ℕ) - log d) * (m:ℝ)⁻¹ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      ring
    rw [e]
    linarith only [ih, h, sq_nonneg (log (d+1 : ℕ) - log d)]

private theorem pair_lower (D : ℕ) :
    (log D)^2 / 2 ≤ ∑ x ∈ pairs D, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ := by
  rw [pairs, sum_sigma]
  refine (log_weight D).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1,hmD⟩ := mem_Icc.mp hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm1
  have hD : 0 < (D:ℝ) := by exact_mod_cast hm1.trans hmD
  simp only [← mul_sum]
  rw [mul_comm, ← log_div hD.ne' hm'.ne']
  refine mul_le_mul_of_nonneg_left ((log_le_log (by positivity) ?_).trans
    (log_harmonic (D/m))) (by positivity)
  rw [div_le_iff₀ hm']
  exact_mod_cast (Nat.div_lt_iff_lt_mul hm1).mp (Nat.lt_succ_self (D/m)) |>.le

/-- Allow arbitrary powers of a fixed finite set of primes. -/
private theorem smooth_bound (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ n ∈ t, n ∈ Nat.factoredNumbers s) :
    ∑ n ∈ t, (n : ℝ)⁻¹ ≤ ∏ p ∈ s, X02.factor p := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf s).2
  rw [filter_true_of_mem hs] at h
  rw [← sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) ht]
  exact sum_le_hasSum _ (fun n _ => by change 0 ≤ (n.val : ℝ)⁻¹; positivity) h

private def w (p : ℕ) : ℝ := (p:ℝ)⁻¹ * X02.factor p
private def F (s : Finset ℕ) := ∏ p ∈ s, X02.factor p

/-- Pull one copy of every mandatory prime out of a harmonic sum. -/
private theorem harmonic_fiber {u : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ p ∈ t, p.Prime) (hst : Disjoint s t)
    (hu : ∀ n ∈ u, 0 < n ∧ s ⊆ n.primeFactors ∧ n.primeFactors ⊆ s ∪ t) :
    ∑ n ∈ u, (n:ℝ)⁻¹ ≤ (∏ p ∈ s, w p) * F t := by
  let d := modulus s
  have hd (n : ℕ) (hn : n ∈ u) : d ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) (hu n hn).2.1)
      (Nat.prod_primeFactors_dvd n)
  have recov (n : ℕ) (hn : n ∈ u) : d * (n / d) = n := Nat.mul_div_cancel' (hd n hn)
  have inj : Set.InjOn (fun n => n / d) ↑u := by
    intro n hn m hm e
    exact (recov n hn).symm.trans ((congrArg (d * ·) e).trans (recov m hm))
  have hq : ∀ m ∈ u.image (fun n => n / d), m ∈ Nat.factoredNumbers (s ∪ t) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    apply Nat.mem_factoredNumbers_of_dvd _ (Nat.div_dvd_of_dvd (hd n hn))
    exact (Nat.mem_factoredNumbers_of_primeFactors_subset (hu n hn).1.ne' (hu n hn).2.2)
  have h := smooth_bound (fun p hp => (mem_union.mp hp).elim (hs p) (ht p)) hq
  rw [prod_union hst, sum_image inj] at h
  simp only [w,prod_mul_distrib,prod_inv_distrib, F, mul_assoc]
  rw [← Nat.cast_prod]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [mul_sum]
  refine sum_le_sum fun n hn => le_of_eq ?_
  rw [← mul_inv, ← Nat.cast_mul]
  change (n:ℝ)⁻¹ = ((↑(d * (n / d))):ℝ)⁻¹
  rw [recov n hn]

private def left (N p : ℕ) := w p * if p ∈ N.primeFactors then 1 else X02.factor p
private def right (N p : ℕ) := if p ∈ N.primeFactors then 0 else w p

private theorem w_nonneg (hp : p.Prime) : 0 ≤ w p :=
  mul_nonneg (by positivity) (zero_le_one.trans (X02.factor_ge hp))

private theorem left_nonneg (N : ℕ) (hp : p.Prime) : 0 ≤ left N p :=
  mul_nonneg (w_nonneg hp) (by split; exact zero_le_one; exact zero_le_one.trans (X02.factor_ge hp))

private theorem right_nonneg (N : ℕ) (hp : p.Prime) : 0 ≤ right N p := by
  unfold right
  split
  · exact le_rfl
  exact w_nonneg hp

private theorem local_le (hN : N ≠ 0) (he : Even N) (hp : p.Prime) :
    left N p + right N p ≤ a N p / (1 - a N p) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have hsub : 0 < (p:ℝ)-1 := by linarith
  have eq : 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p := by field_simp
  by_cases hd : p ∣ N
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩
    simp only [left, right, ite_eq_left hm, a, ite_eq_left hd, w, X02.factor, one_div, eq]
    field_simp
    linarith
  have hm : p ∉ N.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  have h2 : (2:ℝ) < p := by
    exact_mod_cast hp.two_le.lt_of_ne (fun h => hd (h ▸ even_iff_two_dvd.mp he))
  have hp2 : 0 < (p:ℝ)-2 := by linarith
  simp only [left,right,ite_eq_right hm,a,ite_eq_right hd,w,X02.factor,eq]
  rw [show 1 - 2/(p:ℝ) = ((p:ℝ)-2)/p by field_simp]
  field_simp
  linarith

private def key (N : ℕ) (x : (_ : ℕ) × ℕ) :=
  x.1.primeFactors ∪ (x.2.primeFactors \ N.primeFactors)

private theorem key_mem (N : ℕ) (hd : D < r) {x : (_ : ℕ) × ℕ} (hx : x ∈ pairs D) :
    key N x ∈ family r D := by
  obtain ⟨hm,hn⟩ := mem_sigma.mp hx
  obtain ⟨hm0,_⟩ := mem_Icc.mp hm
  obtain ⟨hn0,hu⟩ := mem_Icc.mp hn
  have hpos := Nat.mul_pos hm0 hn0
  have hle : x.1 * x.2 ≤ D := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hm0).mp hu
  have hs : key N x ⊆ (x.1*x.2).primeFactors := by
    rw [Nat.primeFactors_mul (by omega : x.1 ≠ 0) (by omega : x.2 ≠ 0)]
    exact union_subset_union (Subset.refl _) sdiff_subset
  refine mem_family.mpr ⟨fun p hp => ?_, ?_⟩
  · have e := (Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors (hs hp))).trans hle
    exact mem_filter.mpr ⟨mem_range.mpr (e.trans_lt hd),Nat.prime_of_mem_primeFactors (hs hp)⟩
  exact (Nat.le_of_dvd hpos (dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs)
    (Nat.prod_primeFactors_dvd _))).trans hle

private theorem combine (N : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, w p) * F (s ∪ N.primeFactors) =
      F N.primeFactors * ∏ p ∈ s, left N p := by
  have eq : s ∪ N.primeFactors = (s.filter (fun p => p ∉ N.primeFactors)) ∪ N.primeFactors := by
    ext p
    simp only [mem_union,mem_filter]
    tauto
  have dis : Disjoint (s.filter (fun p => p ∉ N.primeFactors)) N.primeFactors :=
    disjoint_left.mpr fun _ h => (mem_filter.mp h).2
  rw [eq,F,F,prod_union dis,prod_filter]
  simp only [left,prod_mul_distrib,ite_not]
  ring

/-- The radical of the first coordinate determines which primes can repeat
in the second. Primes dividing N are free in the second coordinate. -/
private theorem fiber_bound (N : ℕ) (ht : ∀ p ∈ t, p.Prime) (hs : s ⊆ t)
    (u : Finset ((_ : ℕ) × ℕ)) (hu : ∀ x ∈ u, 0 < x.1 ∧ 0 < x.2 ∧
      key N x = t ∧ x.1.primeFactors = s) :
    ∑ x ∈ u, (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹ ≤
      F N.primeFactors * ((∏ p ∈ s, left N p) * ∏ p ∈ t \ s, right N p) := by
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => ht p (hs hp)
  have htp : ∀ p ∈ t \ s, p.Prime := fun p hp => ht p (mem_sdiff.mp hp).1
  have hnp : ∀ p ∈ N.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  rcases u.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h, sum_empty]
    exact mul_nonneg (X02.factor_prod_nonneg hnp)
      (mul_nonneg (prod_nonneg fun p hp => left_nonneg N (hsp p hp))
        (prod_nonneg fun p hp => right_nonneg N (htp p hp)))
  have eq (y) (hy : y ∈ u) : t = s ∪ (y.2.primeFactors \ N.primeFactors) := by
    rw [← (hu y hy).2.2.1, key, (hu y hy).2.2.2]
  have hv (p) (hp : p ∈ t \ s) : p ∉ N.primeFactors := by
    rw [eq x hx, mem_sdiff, mem_union, mem_sdiff] at hp
    tauto
  let A : Finset ℕ := u.image Sigma.fst
  let B : Finset ℕ := u.image Sigma.snd
  have ha : (∑ m ∈ A, (m:ℝ)⁻¹) ≤ ∏ p ∈ s, w p := by
    have h := harmonic_fiber (u := A) hsp (t := ∅) (by simp) (by simp) (by
      intro m hm
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      exact ⟨(hu y hy).1, by simp [(hu y hy).2.2.2]⟩)
    simpa [F] using h
  have hb : (∑ n ∈ B, (n:ℝ)⁻¹) ≤ (∏ p ∈ t \ s, w p) * F (s ∪ N.primeFactors) := by
    apply harmonic_fiber htp (fun p hp => (mem_union.mp hp).elim (hsp p) (hnp p))
    · exact disjoint_left.mpr fun p hp h =>
        (mem_union.mp h).elim (mem_sdiff.mp hp).2 (hv p hp)
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    refine ⟨(hu y hy).2.1,?_,?_⟩
    all_goals
      rw [eq y hy]
      intro p hp
      simp only [mem_sdiff,mem_union] at hp ⊢
      tauto
  have sub : u ⊆ A.sigma (fun _ => B) := fun y hy =>
    mem_sigma.mpr ⟨mem_image_of_mem _ hy, mem_image_of_mem _ hy⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) ?_
  rw [sum_sigma]
  simp only [← mul_sum, ← sum_mul]
  refine (mul_le_mul ha hb (by positivity) (prod_nonneg fun p hp => w_nonneg (hsp p hp))).trans_eq ?_
  rw [← mul_assoc (F N.primeFactors), ← combine,
    prod_congr (s₁ := t \ s) (s₂ := t \ s) (f := right N) (g := w) rfl
      (fun p hp => ite_eq_right (hv p hp))]
  ring

private def kernel (N p : ℕ) := left N p + right N p

private theorem kernel_nonneg (N : ℕ) (hp : p.Prime) : 0 ≤ kernel N p :=
  add_nonneg (left_nonneg N hp) (right_nonneg N hp)

private theorem harmonic_compare (N : ℕ) (hd : D < r) :
    (log D)^2 / 2 ≤ F N.primeFactors *
      ∑ t ∈ family r D, ∏ p ∈ t, kernel N p := by
  refine (pair_lower D).trans ?_
  rw [← sum_fiberwise_of_maps_to (fun _ hx => key_mem N hd hx), mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hs : ∀ x ∈ (pairs D).filter (fun y => key N y = t), x.1.primeFactors ∈ t.powerset := by
    intro x hx
    rw [mem_powerset, ← (mem_filter.mp hx).2]
    exact subset_union_left
  simp only [kernel,prod_add (left N) (right N)]
  rw [← sum_fiberwise_of_maps_to hs, mul_sum]
  refine sum_le_sum fun s hs' => fiber_bound N (fun _ hp => all_prime ht hp)
    (mem_powerset.mp hs') _ ?_
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_sigma.mp ha
  exact ⟨(mem_Icc.mp hl).1,(mem_Icc.mp hu).1,hb,he⟩

/-! Restoring small Euler factors costs only the product of their primes. -/
private def odds (N p : ℕ) := a N p / (1 - a N p)
private def gain (p : ℕ) := ((p:ℝ)-1)/(p-2)

private theorem gain_le (hp : 2 < p) : X02.factor p ≤ gain p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  rw [X02.factor, gain, show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp]
  field_simp
  linarith

private theorem restore (hN : N ≠ 0) (hp : p.Prime) (hp' : 2 < p) :
    (if p ∈ X02.divisors N then X02.factor p else 1) * (1 + kernel N p) =
      (if p ∈ X02.divisors N then gain p else 1) * ((1 + odds N p) * cFactor p) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp'
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have eq : 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p := by field_simp
  have hodd : p ∈ X02.divisors N ↔ p ∣ N := by
    simp [X02.divisors, Nat.mem_primeFactors, hp, hp', hN]
  have hm : p ∈ N.primeFactors ↔ p ∣ N := by simp [Nat.mem_primeFactors, hp, hN]
  by_cases hd : p ∣ N <;>
    simp only [hodd,kernel,left,right,odds,a,w,X02.factor,hm,hd,↓reduceIte,gain,cFactor,
      one_div,eq] <;>
    field_simp <;> ring

private theorem split_prod (v : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ s, f p) = (∏ p ∈ s \ v, f p) * ∏ p ∈ v, if p ∈ s then f p else 1 := by
  rw [← prod_filter, ← prod_union (by
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_filter.mp k).1)]
  congr 1
  ext
  simp only [mem_union,mem_sdiff,mem_filter]
  tauto

private theorem restored (hN : N ≠ 0) (he : Even N)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    0.33 * F N.primeFactors * (∏ p ∈ s, (1 + kernel N p)) ≤
      CN N * (∏ p ∈ s, (1 + odds N p)) * ∏ p ∈ s, cFactor p := by
  have e : N.primeFactors = insert 2 (X02.divisors N) := by
    ext p
    simp only [mem_insert, X02.divisors, mem_filter]
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hx =>
        ⟨h,(Nat.prime_of_mem_primeFactors h).two_le.lt_of_ne (Ne.symm hx)⟩
    rintro (rfl | h)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hN⟩
    exact h.1
  have hprim : ∀ p ∈ X02.divisors N \ s, p.Prime := fun _ hp =>
    X02.divisor_prime (mem_sdiff.mp hp).1
  have hsub : 0.33 * 2 * (∏ p ∈ X02.divisors N \ s, X02.factor p) ≤
      C2 * ∏ p ∈ X02.divisors N \ s, gain p :=
    mul_le_mul (by linarith only [G13.c2_lower])
      (prod_le_prod₀ (fun p hp => zero_le_one.trans (X02.factor_ge (hprim p hp)))
        (fun _ hp => gain_le (mem_filter.mp (mem_sdiff.mp hp).1).2))
      (X02.factor_prod_nonneg hprim) (by linarith only [G13.c2_lower])
  have heq : (∏ p ∈ s, if p ∈ X02.divisors N then X02.factor p else 1) *
      (∏ p ∈ s, (1 + kernel N p)) =
      (∏ p ∈ s, if p ∈ X02.divisors N then gain p else 1) *
        ((∏ p ∈ s, (1 + odds N p)) * ∏ p ∈ s, cFactor p) := by
    simp only [← prod_mul_distrib]
    exact prod_congr rfl fun p hp => restore hN (hs p hp).1 (hs p hp).2
  have hh : 0 ≤ (∏ p ∈ s, if p ∈ X02.divisors N then X02.factor p else 1) *
      (∏ p ∈ s, (1 + kernel N p)) := by
    rw [← prod_filter]
    exact mul_nonneg (X02.factor_prod_nonneg fun p hp => (hs p (mem_filter.mp hp).1).1)
      (prod_nonneg fun p hp => add_nonneg zero_le_one (kernel_nonneg N (hs p hp).1))
  change _ ≤ (C2 * ∏ p ∈ X02.divisors N, gain p) * _ * _
  rw [F,e,prod_insert (by simp [X02.divisors]),show X02.factor 2 = 2 by norm_num [X02.factor],
    split_prod s X02.factor, split_prod s gain]
  have ha := mul_le_mul_of_nonneg_right hsub hh
  simp only [mul_assoc] at ha ⊢
  rw [heq] at ha ⊢
  exact ha

private def outside (r d : ℕ) (s : Finset ℕ) :=
  (family r d).filter fun t => Disjoint t s

private theorem strip_prefix (N r d : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (∑ t ∈ family r d, ∏ p ∈ t, kernel N p) ≤
      (∏ p ∈ s, (1 + kernel N p)) * ∑ t ∈ outside r d s, ∏ p ∈ t, kernel N p := by
  rw [prod_one_add,sum_mul_sum,← sum_product']
  apply sum_le_sum_of_injOn (fun t => (t ∩ s, t \ s))
  · intro t _ u _ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    ext p
    have ha := Finset.ext_iff.mp h1 p
    have hb := Finset.ext_iff.mp h2 p
    simp only [mem_inter,mem_sdiff] at ha hb
    tauto
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_filter.mpr ⟨downward r d t ht _ sdiff_subset,sdiff_disjoint⟩⟩
  · intro t _
    exact le_of_eq (prod_inter_mul_prod_sdiff t s (kernel N)).symm
  · intro x hx _
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    exact mul_nonneg (prod_nonneg fun p hp => kernel_nonneg N (hs p (mem_powerset.mp hu hp)).1)
      (prod_nonneg fun _ hp => kernel_nonneg N (all_prime (mem_filter.mp hv).1 hp))

private theorem add_prefix {d : ℕ} (hN : N ≠ 0) (he : Even N)
    (hsub : s ⊆ primes r) (hd : modulus s * d ≤ D) :
    (∏ p ∈ s, (1 + odds N p)) * (∑ t ∈ outside r d s, ∏ p ∈ t, kernel N p) ≤ G N r D := by
  rw [prod_one_add, sum_mul_sum, ← sum_product', G]
  have split (x : Finset ℕ × Finset ℕ) (hx : x ∈ s.powerset ×ˢ outside r d s) :
      x.1 ⊆ s ∧ x.2 ∈ family r d ∧ Disjoint x.2 s :=
    ⟨mem_powerset.mp (mem_product.mp hx).1,mem_filter.mp (mem_product.mp hx).2⟩
  apply sum_le_sum_of_injOn (fun x => x.1 ∪ x.2)
  · intro x hx y hy h
    obtain ⟨h1,_,h2⟩ := split x hx
    obtain ⟨k1,_,k2⟩ := split y hy
    apply Prod.ext <;> ext p <;>
      have hi := Finset.ext_iff.mp h p <;> rw [mem_union,mem_union] at hi <;>
      have hxp := @h1 p <;> have hyp := @k1 p <;>
      have hxd := @disjoint_left.mp h2 p <;> have hyd := @disjoint_left.mp k2 p <;> tauto
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨h1,h2,h3⟩ := split x hx
    refine mem_family.mpr ⟨union_subset (h1.trans hsub) (allowed h2),?_⟩
    rw [modulus, prod_union (h3.symm.mono_left h1)]
    have hpos : 0 < modulus s := prod_pos fun p hp => (mem_filter.mp (hsub hp)).2.pos
    exact (Nat.mul_le_mul (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ (fun p => p) h1))
      (mem_family.mp h2).2).trans hd
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := split x hx
    rw [g,prod_union (h3.symm.mono_left h1)]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ hp => kernel_nonneg N (all_prime h2 hp))
      (fun _ hp => local_le hN he (all_prime h2 hp)))
      (g_pos (a := a N) (s := x.1) fun p hp =>
        a_mem_Ioo he (mem_filter.mp (hsub (h1 hp))).2).le
  exact fun _ hu _ => (g_pos (a_bounds he r D _ hu)).le

/-- Any finite odd prime prefix may be restored at its exact twin-product cost. -/
theorem mass_prefix {d : ℕ} (hN : N ≠ 0) (he : Even N) (hdr : d < r)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (hsub : s ⊆ primes r) (hd : modulus s * d ≤ D) :
    0.165 * (log d)^2 ≤ CN N * G N r D * ∏ p ∈ s, cFactor p := by
  have h := (harmonic_compare N hdr).trans (mul_le_mul_of_nonneg_left (strip_prefix N r d hs)
    (X02.factor_prod_nonneg fun _ hp => Nat.prime_of_mem_primeFactors hp))
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.33)
  rw [← mul_assoc, ← mul_assoc] at hh
  have hk := mul_le_mul_of_nonneg_right (restored hN he hs) (sum_nonneg (s := outside r d s)
    fun t ht => prod_nonneg (s := t) fun _ hp => kernel_nonneg N (all_prime (mem_filter.mp ht).1 hp))
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_prefix hN he hsub hd)
    (show 0 ≤ CN N by linarith only [Sector.cn N]))
    (show 0 ≤ ∏ p ∈ s, cFactor p by linarith only [G13.finite_lower s hs])
  linarith only [hh,hk,ha]

/-- A uniform two-dimensional harmonic lower bound below the row prime. -/
theorem mass_lower (hN : N ≠ 0) (he : Even N) (hd : D < r) :
    0.165 * (log D)^2 ≤ CN N * G N r D := by
  simpa only [prod_empty,mul_one] using
    (mass_prefix (s := ∅) (D := D) hN he hd (by simp) (empty_subset _) (by simp [modulus]))

private def frontPrimes : Finset ℕ :=
  {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71}

private theorem prefix_spec : ∀ p ∈ frontPrimes, p.Prime ∧ 2 < p ∧ p ≤ 71 := by
  decide +kernel

private theorem prefix_value : (∏ p ∈ frontPrimes, cFactor p) ≤ 0.663 := by
  norm_num [frontPrimes,cFactor]

private theorem below (hr : r ∈ U15.rows N) :
    0.41175 * log N < log r ∧ log r < 0.5 * log N := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hs : (r:ℝ)^2 < N := by exact_mod_cast (mem_filter.mp hr).2
  have h := log_lt_log (by positivity) hs
  rw [log_pow, Nat.cast_ofNat] at h
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, by linarith only [h]⟩

/-- Explicit mass at the common project level, uniformly over the strict rows. -/
theorem mass_cap (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    0.01542 * (log N)^2 ≤ CN N * G N r (Level.cap N) := by
  let d := Cut.z N 0.248999
  have hz : 0.248999*log N ≤ log d ∧ log d ≤ 0.248999*log N+1 :=
    R51.log_z hn (by norm_num)
  have ht := K15.huge hn
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3)
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.248999))
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp (by linarith only [hz.2,ht,(below hr).1])
  have hs : ∀ p ∈ frontPrimes, p.Prime ∧ 2 < p :=
    fun p h => ⟨(prefix_spec p h).1,(prefix_spec p h).2.1⟩
  have hsub : frontPrimes ⊆ primes r := by
    intro p h
    have hpr := (hs p h).1
    have hl : (p:ℝ) ≤ 71 := by exact_mod_cast (prefix_spec p h).2.2
    have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hpr⟩
    exact_mod_cast (log_lt_log_iff hp' hp).mp
      (by linarith only [ht,hl,log_le_sub_one_of_pos hp',(below hr).1])
  have hd : modulus frontPrimes * d ≤ Level.cap N := by
    have hm : 0 < modulus frontPrimes ∧ modulus frontPrimes ≤ 10^40 := by
      norm_num [modulus,frontPrimes]
    have hm0 : 0 < (modulus frontPrimes:ℝ) := by exact_mod_cast hm.1
    have hm' : (modulus frontPrimes:ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    rw [M62.cap_eq hn]
    apply Nat.le_floor
    rw [Nat.cast_mul, ← log_le_iff_le_exp (by positivity),log_mul hm0.ne' hd0.ne',M50.T]
    linarith only [ht,hm',hz.2,log_le_sub_one_of_pos hm0]
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0<2) (above hn)).ne'
  have h := mass_prefix hN he hdr hs hsub hd
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hu := h.trans (mul_le_mul_of_nonneg_left prefix_value
    (mul_nonneg hc (G_pos he (Level.pos hn) r).le))
  linarith only [hu,pow_le_pow_left₀ (by linarith only [ht]) hz.1 2, sq_nonneg (log N)]

private def tailSum (N : ℕ) (x : ℝ) :=
  ∑ r ∈ (U15.rows N).filter (fun r : ℕ => x * log N < log r), 1 / (r:ℝ)

private theorem band (hn : threshold ≤ N) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    tailSum N x ≤ (y-x+0.00000001)/x + tailSum N y := by
  let f (b : ℝ) := (⌊exp (b*log N)⌋₊).primesLE
  let u := (U15.rows N).filter fun r : ℕ => x*log N < log r ∧ log r ≤ y*log N
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hxy := mul_le_mul_of_nonneg_right hy hl.le
  have sub : u ⊆ f y \ f x := by
    intro r hr
    obtain ⟨h,ha,hb⟩ := mem_filter.mp hr
    have hp := U15.row_prime h
    have hp' : (0:ℝ) < r := by exact_mod_cast hp.pos
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
      ((log_le_iff_le_exp hp').mp hb),hp⟩,fun he => ha.not_ge ?_⟩
    exact (log_le_iff_le_exp hp').mpr ((Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.le_of_mem_primesLE he))
  have h : (∑ r ∈ u, 1 / (r:ℝ)) ≤ (y-x+0.00000001)/x := by
    apply le_of_mul_le_mul_left _ (show 0 < x * log N by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ r ∈ u, log r / (r:ℝ) := by
        refine sum_le_sum fun r hr => ?_
        rw [← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (mem_filter.mp hr).2.1.le (Nat.cast_nonneg _)
      _ ≤ ∑ r ∈ f y \ f x, log r / (r:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub fun r _ _ =>
          div_nonneg (log_natCast_nonneg r) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hm : f x ⊆ f y := Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hxy))
        rw [sum_sdiff_eq_sub hm]
        change M50.F (y*log N) - M50.F (x*log N) ≤ _
        have hpos := mul_nonneg hx.le hl.le
        rw [show x * log N * ((y-x+0.00000001)/x) = log N * (y-x+0.00000001)
          by field_simp]
        linarith only [(M59.F_bounds_five hpos).1,(M59.F_bounds_five (hpos.trans hxy)).2,ht]
  refine le_trans ?_ (add_le_add h (le_refl _))
  unfold tailSum u
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  split_ifs <;> first | positivity | linarith | grind

/-- A logarithmic partition of the strict rows with explicit finite errors. -/
theorem reciprocal (hn : threshold ≤ N) :
    (∑ r ∈ U15.rows N, 1 / (r:ℝ)) ≤ 0.1955 := by
  have h0 : tailSum N 0.41175 = ∑ r ∈ U15.rows N, 1 / (r:ℝ) := by
    rw [tailSum, filter_true_of_mem fun r hr => (below hr).1]
  have h1 : tailSum N 0.5 = 0 := by
    rw [tailSum,filter_false_of_mem fun r hr => (below hr).2.not_gt, sum_empty]
  rw [← h0]
  linarith only [h1,
    band hn (x := 0.41175) (y := 0.415) (by norm_num) (by norm_num),
    band hn (x := 0.415) (y := 0.420) (by norm_num) (by norm_num),
    band hn (x := 0.420) (y := 0.425) (by norm_num) (by norm_num),
    band hn (x := 0.425) (y := 0.430) (by norm_num) (by norm_num),
    band hn (x := 0.430) (y := 0.435) (by norm_num) (by norm_num),
    band hn (x := 0.435) (y := 0.440) (by norm_num) (by norm_num),
    band hn (x := 0.440) (y := 0.445) (by norm_num) (by norm_num),
    band hn (x := 0.445) (y := 0.450) (by norm_num) (by norm_num),
    band hn (x := 0.450) (y := 0.455) (by norm_num) (by norm_num),
    band hn (x := 0.455) (y := 0.460) (by norm_num) (by norm_num),
    band hn (x := 0.460) (y := 0.465) (by norm_num) (by norm_num),
    band hn (x := 0.465) (y := 0.470) (by norm_num) (by norm_num),
    band hn (x := 0.470) (y := 0.475) (by norm_num) (by norm_num),
    band hn (x := 0.475) (y := 0.480) (by norm_num) (by norm_num),
    band hn (x := 0.480) (y := 0.485) (by norm_num) (by norm_num),
    band hn (x := 0.485) (y := 0.490) (by norm_num) (by norm_num),
    band hn (x := 0.490) (y := 0.495) (by norm_num) (by norm_num),
    band hn (x := 0.495) (y := 0.500) (by norm_num) (by norm_num)]

theorem price_cap (hn : threshold ≤ N) (he : Even N) :
    price N (Level.cap N) ≤ (0.1955 / 0.01542) * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hh := P13.hpos (above hn)
  refine le_trans (b := H N / 0.01542 * ∑ r ∈ U15.rows N, 1 / (r:ℝ)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
    have hg := G_pos he (Level.pos hn) r
    have hlen : ((stop N r r - r : ℕ):ℝ) ≤ (N:ℝ) / r :=
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans ((min_le_left _ _).trans
        (Nat.div_le_div_right (Nat.sub_le _ _))))).trans Nat.cast_div_le
    refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (mass_cap hn he hr) (Nat.cast_nonneg (α:=ℝ) N)]
  · exact (mul_le_mul_of_nonneg_left (reciprocal hn) (by positivity :
      0 ≤ H N / 0.01542)).trans_eq (by ring)

/-- Absolute bound for the original strict count. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) ≤ 12.68 * H N := by
  linarith only [upper hn he (Level.pos hn) le_rfl, price_cap hn he, P13.hpos (above hn)]

end Article169.J15a
