import Route53.S15
import Route53.S18
import Route52.L15

/-! Positive marked savings at the individual row levels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
open scoped Classical

namespace Article169.T18
open Core53 Finset Real Quadratic Y05 Y15 OffDiagonal S18
variable {N r p D : ℕ} {s : Finset ℕ}

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [K15.huge hn]

private theorem row_log (hr : r ∈ U15.rows N) : log r < log N / 2 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have h := log_lt_log (by positivity) (show (r : ℝ)^2 < N by
    exact_mod_cast (mem_filter.mp hr).2)
  rw [log_pow, Nat.cast_ofNat] at h
  linarith

/-- Restrict the numerator to any prime set containing all supported supersets. -/
theorem restrict_weight (he : Even N) (hd : 1 ≤ D) (hs : s ∈ family r D)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ht : ∀ t ∈ family r D, s ⊆ t → t ⊆ P) :
    |Selberg.weight N r D s| * Selberg.G N r D ≤ M50.A N P := by
  have eq : Selberg.weight N r D s = Y13.selbergWeight (family r D) (a N) s := by
    unfold Selberg.weight Y06.c Y13.selbergWeight Y13.g Y13.ρ g rho
    ring
  have hnum : 0 ≤ ∑ t ∈ family r D, if s ⊆ t then Y13.g (a N) t else 0 := by
    rw [← sum_filter]
    exact sum_nonneg fun t h => (Y13.g_pos (a_bounds he r D t (mem_filter.mp h).1)).le
  have hρ : 0 < Y13.ρ (a N) s := prod_pos fun p hp => (a_bounds he r D s hs p hp).1
  have hg := Selberg.G_pos he hd r
  have hg' : 0 < ∑ t ∈ family r D, Y13.g (a N) t := hg
  have hdown : ∀ t ∈ P.powerset, ∀ u ⊆ t, u ∈ P.powerset :=
    fun _ h _ hu => mem_powerset.mpr (hu.trans (mem_powerset.mp h))
  have h := Y13.superset_sum_le (a := a N) hdown
    (fun _ ht' _ hp => a_mem_Ioo he (hP _ (mem_powerset.mp ht' hp)))
    (mem_powerset.mpr (ht s hs Subset.rfl))
  rw [eq, Y13.selbergWeight, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hnum,
    abs_of_pos (mul_pos hρ hg'), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hρ hg'),
    ← M53.full_mass hP he]
  have hsub : ((family r D).filter (s ⊆ ·)) ⊆ P.powerset.filter (s ⊆ ·) := by
    intro t hmem
    obtain ⟨h1,h2⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht t h1 h2), h2⟩
  rw [← sum_filter] at h ⊢
  have h' := (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ hx _ => M53.g_nonneg hP he (mem_filter.mp hx).1)).trans h
  exact (mul_le_mul_of_nonneg_right h' hg.le).trans_eq (by
    change (Y13.ρ (a N) s * ∑ t ∈ P.powerset, g (a N) t) * Selberg.G N r D =
      _ * (Y13.ρ (a N) s * Selberg.G N r D)
    ring)

private theorem box (hn : threshold ≤ N) (he : Even N) {m : ℕ}
    (hm : 0 < m) (hm' : (m : ℝ) ≤ N) :
    CN N * M50.A N (insert 2 (L15.front (N*m) 100000000)) ≤
      0.000000000001 * (log N)^2 := by
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hNm := Nat.mul_pos hN hm
  have hs := L15.front_spec (N*m) 100000000
  have hc : X02.divisors N ⊆ L15.front (N*m) 100000000 := by
    intro p hp
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨X02.divisor_prime hp, dvd_mul_of_dvd_left
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) m, hNm.ne'⟩, (mem_filter.mp hp).2⟩))
  have hf := L15.front_factor (hn.trans (Nat.le_mul_of_pos_right N hm)) 100000000
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hf
  have hb : ∏ p ∈ L15.front (N*m) 100000000, X02.factor p ≤ 0.0000003 * log N := by
    push_cast at hf
    linarith only [hf, log_le_log (by positivity) hm', K15.huge hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000000)]
  have ht : 2 ∉ L15.front (N*m) 100000000 := fun h => (hs 2 h).2.false
  have htwo : (1 - a N 2)⁻¹ = 2 := by norm_num [a, even_iff_two_dvd.mp he]
  rw [M50.A, prod_insert ht, htwo, mul_left_comm]
  have hpos := X02.factor_prod_nonneg (s := L15.front (N*m) 100000000) fun p h => (hs p h).1
  linarith only [Z09.cancel N _ hs hc, pow_le_pow_left₀ hpos hb 2, sq_nonneg (log N)]

private theorem sizes (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    0.249 * log N ≤ log (L17.D N r 1) ∧ 1 + log (L17.D N r 1) ≤ log N := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨lo,hi⟩ := L17.log_scale hn hr le_rfl (large hn)
  field_simp at lo hi
  constructor <;> linarith only [lo, hi, row_log hr, log_natCast_nonneg r, K15.huge hn]

/-- Near the truncation point all extra primes lie below the fixed cutoff.
The original density still uses N when bounding the enlarged prime product. -/
theorem outer_weight (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hs : s ∈ family r (L17.D N r 1))
    (hbig : L17.D N r 1 < 100000000 * Sift.modulus s) :
    |Selberg.weight N r (L17.D N r 1) s| ≤ 0.00000001 := by
  have hd := L17.pos hn hr le_rfl (large hn)
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hm : 0 < Sift.modulus s := prod_pos fun _ hp => (all_prime hs hp).pos
  have hle : (Sift.modulus s : ℝ) ≤ N := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    have hi : (Sift.modulus s : ℝ) ≤ L17.D N r 1 := by exact_mod_cast (mem_family.mp hs).2
    linarith only [log_le_log (by positivity) hi, (sizes hn hr).2]
  let P := insert 2 (L15.front (N * Sift.modulus s) 100000000)
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with h|h
    · exact h.symm ▸ Nat.prime_two
    exact (L15.front_spec _ _ p h).1
  have hsub : ∀ t ∈ family r (L17.D N r 1), s ⊆ t → t ⊆ P := by
    intro t ht hst p hp
    have hpr := all_prime ht hp
    by_cases h2 : p = 2
    · exact mem_insert.mpr (.inl h2)
    refine mem_insert.mpr (.inr (mem_union.mpr ?_))
    by_cases h : p ∈ s
    · have hdiv : p ∣ Sift.modulus s := dvd_prod_of_mem (fun i => i) h
      exact .inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_of_dvd_right hdiv N,
        (Nat.mul_pos hN hm).ne'⟩, hpr.two_le.lt_of_ne (Ne.symm h2)⟩)
    have hv := (mem_family.mp (downward _ _ t ht (insert p s) (insert_subset hp hst))).2
    rw [Sift.modulus, prod_insert h] at hv
    have hsmall : p < 100000000 := Nat.lt_of_mul_lt_mul_right (hv.trans_lt hbig)
    exact .inl (mem_erase.mpr ⟨h2,mem_filter.mpr ⟨mem_range.mpr hsmall,hpr⟩⟩)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left (restrict_weight he hd hs hP hsub) hc.le).trans
    (box hn he hm hle)
  have hl := zero_lt_one.trans_le (large hn)
  have hmin : 0.015 * (log N)^2 ≤ CN N * Selberg.G N r (L17.D N r 1) := by
    linarith only [S15.mass_lower hn he hr, sq_nonneg (log N),
      pow_le_pow_left₀ (show 0 ≤ log N / 2 by positivity)
        (show log N / 2 ≤ log N - log r by linarith only [row_log hr]) 2]
  apply le_of_mul_le_mul_right _ (mul_pos hc (Selberg.G_pos he hd r))
  linarith only [h, hmin, sq_nonneg (log N)]

/-- The short initial segment is counted trivially. The other coefficients
are small by restriction of the numerator. -/
theorem norm_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    Selberg.norm N (L17.D N r 1) r ≤ 0.00000002 * (L17.D N r 1 : ℝ) * log N := by
  let d := L17.D N r 1
  let T := family r d
  let b := d / 100000000
  have hfull := Y09.aggregate (T := T) (D := d) (fun _ hs _ hp => all_prime hs hp)
    (fun _ hs => (mem_family.mp hs).2)
  have hpart := Y09.aggregate (T := T.filter fun s => Sift.modulus s ≤ b) (D := b)
    (fun _ hs _ hp => all_prime (mem_filter.mp hs).1 hp) (fun _ hs => (mem_filter.mp hs).2)
  have hlog : 1 + log b ≤ log N := by
    rcases b.eq_zero_or_pos with h|h
    · rw [h,Nat.cast_zero,log_zero,add_zero]; exact large hn
    have hbd : (b:ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 100000000
    exact (add_le_add le_rfl (log_le_log (by positivity) hbd)).trans (sizes hn hr).2
  have hb : (b : ℝ) * 100000000 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 100000000
  have hle : Selberg.norm N d r ≤
      (∑ s ∈ T with Sift.modulus s ≤ b, (2:ℝ)^s.card) +
        0.00000001 * ∑ s ∈ T, (2:ℝ)^s.card := by
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    split
    · exact (mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)).trans
        (le_add_of_nonneg_right (by positivity))
    · rename_i hnle
      rw [zero_add]
      have hx : d < 100000000 * Sift.modulus s := by
        rw [mul_comm]
        exact Nat.lt_mul_of_div_lt (lt_of_not_ge hnle) (by decide)
      exact mul_le_mul_of_nonneg_right (outer_weight hn he hr hs hx) (by positivity)
  have h₁ := hpart.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b))
  have h₂ := hfull.trans (mul_le_mul_of_nonneg_left (sizes hn hr).2 (Nat.cast_nonneg d))
  change Selberg.norm N d r ≤ 0.00000002 * (d:ℝ) * log N
  linarith only [hle,h₁,h₂,mul_le_mul_of_nonneg_right hb (zero_le_one.trans (large hn))]

theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ U15.rows N, Selberg.norm N (L17.D N r 1) r ^ 2) ≤
      0.000000000000001 * (H N / log N) := by
  have hl := zero_lt_one.trans_le (large hn)
  have hpos : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have row (r : ℕ) (hr : r ∈ U15.rows N) :
      Selberg.norm N (L17.D N r 1) r ^ 2 ≤
        0.00000002^2 * L17.budget N 1 * (1 / (r:ℝ)) := by
    have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
    have hb : (L17.D N r 1 : ℝ) ≤ L17.radius N r 1 := Nat.floor_le (sqrt_nonneg _)
    have hnrm : 0 ≤ Selberg.norm N (L17.D N r 1) r := sum_nonneg fun _ _ => by positivity
    refine (pow_le_pow_left₀ hnrm ((norm_bound hn he hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hl.le)) 2).trans_eq ?_
    rw [mul_pow, mul_pow, L17.radius, sq_sqrt (by positivity), L17.budget]
    field_simp
  have h := sum_le_sum row
  rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (J18a.row_mass hn) (by positivity)).trans ?_)
  unfold H L17.budget
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Sector.cn N).le (Nat.cast_nonneg (α := ℝ) N),
    Nat.cast_nonneg (α := ℝ) N]

private theorem levels (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    10^20 ≤ K14.D N ∧ 6 * K14.D N * K14.D N ≤ L17.D N r 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hd : (0 : ℝ) < K14.D N := by exact_mod_cast lt_of_lt_of_le (by decide) (K14.two_le_D hn)
  have hh := log_le_log hd (K14.D_le N)
  rw [log_rpow hN] at hh
  constructor
  · have h : (10 : ℝ)^20 ≤ K14.D N := by
      apply (log_le_log_iff (by positivity) hd).mp
      linarith only [K14.log_D_lower hn, K15.huge hn,
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10^20)]
    exact_mod_cast h
  have hD : (0 : ℝ) < L17.D N r 1 := by exact_mod_cast L17.pos hn hr le_rfl (large hn)
  have h : 6 * (K14.D N : ℝ) * K14.D N ≤ L17.D N r 1 := by
    rw [← log_le_log_iff (by positivity) hD, log_mul (by positivity) hd.ne',
      log_mul (by norm_num) hd.ne']
    linarith only [hh, (sizes hn hr).1, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact_mod_cast h

/-- Only the primes up to D can occur, even though the row extends to r. -/
theorem mass_upper (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    CN N * Selberg.G N r (L17.D N r 1) ≤ 0.179 * (log N)^2 := by
  let d := L17.D N r 1
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast L17.pos hn hr le_rfl (large hn)
  have hbound : ((d + 1 : ℕ) : ℝ) ≤ (N:ℝ)^(0.295:ℝ) := by
    push_cast
    have hd' := zero_lt_one.trans_le hd
    rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hN _), log_rpow hN]
    have h := log_le_log (by positivity) (show (d : ℝ) + 1 ≤ 2 * d by linarith)
    rw [log_mul (by norm_num) hd'.ne'] at h
    have hh := (L17.log_scale hn hr le_rfl (large hn)).2
    have hl := zero_lt_one.trans_le (large hn)
    field_simp at hh
    unfold d at h ⊢
    linarith only [h,hh, (mem_filter.mp (mem_filter.mp hr).1).2, K15.huge hn, log_two_lt_d9]
  have hsub : family r d ⊆ family (d+1) d := by
    intro t ht
    refine mem_family.mpr ⟨?_, (mem_family.mp ht).2⟩
    intro p hp
    have hm : 0 < Sift.modulus t := prod_pos fun _ hu => (all_prime ht hu).pos
    have hv : p ∣ Sift.modulus t := dvd_prod_of_mem (fun i => i) hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd hm hv).trans (mem_family.mp ht).2)),all_prime ht hp⟩
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine le_trans ?_ ((L15.mass_power hn he d (by norm_num) hbound).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ ht _ => (Y05.g_pos (a_bounds he _ _ _ ht)).le)) hc

private theorem row_large (hn : threshold ≤ N) (hr : r ∈ U15.rows N) : K14.D N < r := by
  have h : 0 < 6 * K14.D N := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (K14.two_le_D hn))
  exact (Nat.le_mul_of_pos_left _ h).trans_lt
    ((levels hn hr).2.trans_lt (L17.D_lt hn hr le_rfl (large hn)))

theorem ratio (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hp : p.Prime) (h3 : 3 ≤ p) (h7 : p ≤ 7) :
    0.00249 * CN N / (log N)^3 ≤ boundary N r (L17.D N r 1) p / Selberg.G N r (L17.D N r 1)^2 := by
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hcap := L17.D_lt hn hr le_rfl (large hn)
  obtain ⟨hd,hD⟩ := levels hn hr
  have hle : log (L17.D N r 1) ≤ log N := by linarith only [(sizes hn hr).2]
  have hmass := boundary_mass he hd hD hcap hle hp h3 (by omega)
  have hmin := J15a.mass_lower (show N ≠ 0 from ne_of_gt (lt_trans (by decide) (above hn))) he
    (row_large hn hr)
  have hmax := mass_upper hn he hr
  have hb : 0.00007986 * (log N)^2 ≤ CN N * (boundary N r (L17.D N r 1) p * log N) := by
    linarith only [mul_le_mul_of_nonneg_left hmass hc.le, hmin,
      pow_le_pow_left₀ (show 0 ≤ 0.11 * log N by positivity) (K14.log_D_lower hn) 2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [pow_le_pow_left₀ (mul_pos hc hg).le hmax 2,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (log N)), pow_nonneg hl.le 4]


/-- One marked prime suffices for the union of strikes at the adaptive level. -/
theorem correction_lower (hn : threshold ≤ N) (he : Even N) (hp : p ∈ ({3,5,7} : Finset ℕ))
    {z : ℕ} (hz : p ≤ z) :
    0.000356 * a N p * (H N / log N) ≤ S15.correction N z := by
  have hpr : p.Prime ∧ 3 ≤ p ∧ p ≤ 7 :=
    (show ∀ q ∈ ({3,5,7} : Finset ℕ), q.Prime ∧ 3 ≤ q ∧ q ≤ 7 by decide) p hp
  have ha := (a_mem_Ioo he hpr.1).1
  have hh := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hlow : 1/7 ≤ a N p := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.1.pos
    have h7 : (p : ℝ) ≤ 7 := by exact_mod_cast hpr.2.2
    rw [a, div_le_div_iff₀ (by norm_num) hp0]
    split <;> linarith
  let w (r : ℕ) := Selberg.norm N (L17.D N r 1) r
  let k := 0.00224 * a N p * (H N / log N)
  have hk : 0 ≤ k := by unfold k; positivity
  have row (r : ℕ) (hr : r ∈ Width.strip N) :
      k * (1 / (r : ℝ)) ≤ struck N r (L17.D N r 1) p + 2 * w r ^ 2 := by
    have hr' := Width.support hn hr
    have hpr' : p ∈ primes r := by
      have h1 := (levels hn hr').1
      have h4 := row_large hn hr'
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr.1⟩
    have herr := (abs_le.mp (struck_error he (U15.row_prime hr') hpr' (L17.D N r 1))).1
    have hlen := (Z14.length_lower hn (mem_filter.mp (mem_filter.mp hr').1).1
      (Z15.prime_interval N r hr).2).2
    have hc : 0 < CN N := by linarith only [Sector.cn N]
    have hm := mul_le_mul hlen (mul_le_mul_of_nonneg_left
      (ratio hn he hr' hpr.1 hpr.2.1 hpr.2.2) ha.le)
      (by positivity) (Nat.cast_nonneg _)
    have heq : k * (1 / (r : ℝ)) ≤
        (9/10 * (N:ℝ) / r) * (a N p * (0.00249 * CN N / (log N)^3)) := by
      unfold k H
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (U15.row_prime hr').pos
      field_simp
      linarith
    unfold w
    rw [mul_div_assoc (a N p)] at herr
    exact heq.trans (hm.trans (by linarith only [herr]))
  have hs : (∑ r ∈ Width.strip N, struck N r (L17.D N r 1) p) ≤ S15.correction N z := by
    rw [S15.correction]
    refine (sum_le_sum_of_subset_of_nonneg (f := fun r => struck N r (L17.D N r 1) p)
      (Width.support hn) (fun _ _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl)).trans ?_
    refine sum_le_sum fun r hr => sum_le_sum fun q _ => ?_
    have hpr' : p ∈ U13.sievingPrimes r z := by
      have h1 := (levels hn hr).1
      have h4 := row_large hn hr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpr.1⟩, hz⟩
    split
    · rename_i h
      rw [ite_eq_left ⟨p,hpr',h⟩]
    · exact ite_nonneg (sq_nonneg _) le_rfl
  have hu := (sum_le_sum_of_subset_of_nonneg (f := fun r => w r ^ 2) (Width.support hn)
    (fun _ _ _ => sq_nonneg _)).trans (errors hn he)
  have hsum := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hv := (mul_le_mul_of_nonneg_left (Barrier.reciprocal hn) hk).trans hsum
  unfold k at hv
  linarith only [hs, hu, hv, mul_le_mul_of_nonneg_right hlow (div_pos hh hl).le, div_pos hh hl]

/-- Use the strongest of the three local factors without an overlap loss. -/
theorem three_marks (hn : threshold ≤ N) (he : Even N) :
    0.000356 * max (a N 3) (max (a N 5) (a N 7)) * (H N / log N) ≤ S15.correction N 7 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  simp only [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.000356),
    max_mul_of_nonneg _ _ (div_pos (P13.hpos (above hn)) hl).le, max_le_iff]
  exact ⟨correction_lower hn he (p := 3) (by decide) (by decide),
    correction_lower hn he (p := 5) (by decide) (by decide),
    correction_lower hn he (p := 7) (by decide) (by decide)⟩

/-- A uniform positive subtraction from the strict count bound at level seven. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (count N : ℝ) + 0.000118 * (H N / log N) ≤ (10.576286 + 2/10^100) * H N := by
  have h3 : 1/3 ≤ a N 3 := by unfold a; split <;> norm_num
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [div_pos (P13.hpos (above hn)) hl, S15.count_corrected hn he 7, correction_lower hn he (p := 3) (z := 7)
    (by decide) (by decide), mul_le_mul_of_nonneg_right h3 (div_pos (P13.hpos (above hn)) hl).le]

end Article169.T18
