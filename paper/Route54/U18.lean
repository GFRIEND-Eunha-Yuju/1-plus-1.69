import Route54.T18
import Route54.T15

/-! A separate prime interval for each mark and an optimal single charge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
open scoped Classical
namespace Article169.Ux18
open Core53 Finset Real Quadratic Y05 Y15 OffDiagonal S18
variable {N r p D : ℕ} {s : Finset ℕ}

/-- Guaranteed logarithmic mass in the interval from x/p to x. -/
def rate (p : ℕ) : ℝ := 0.68 - 1.4 / p

/-- A local mark gains its density and loses at most that fraction of the base. -/
def gain (N p : ℕ) : ℝ := a N p * (rate p * (1 - a N p))

private theorem rate_pos (hp : 3 ≤ p) : 0 < rate p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith))

private def band (p x : ℕ) := x.primesLE \ (x/p).primesLE

private theorem theta_lower {x : ℝ} (hx : 10^20 ≤ x) : 0.68 * x ≤ Chebyshev.theta x := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hs : 10^10 ≤ √x := le_sqrt_of_sq_le (by linarith only [hx])
  have he := pow_div_factorial_le_exp (√x / 1000) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hsq := sq_sqrt (show 0 ≤ x by linarith only [hx])
  have hlog : log (x+2) < √x / 1000 := by
    apply (log_lt_iff_lt_exp (by linarith only [hx])).mpr
    linarith only [he, hsq, hx, mul_le_mul_of_nonneg_right hs (sq_nonneg (√x))]
  have hlog' := (log_lt_log (by linarith only [hx] : 0 < x)
    (show x < x+2 by linarith)).trans hlog
  have hroot : √x ≤ x / 1000 := by
    linarith only [hsq, hs, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)]
  have hm := mul_le_mul_of_nonneg_left (show (0.69 : ℝ) ≤ log 2 by
    linarith only [log_two_gt_d9]) (sub_nonneg.mpr hx1)
  have hb := mul_le_mul_of_nonneg_left hlog'.le (sqrt_nonneg x)
  linarith only [Chebyshev.theta_ge' hx1, hm, hb, hlog, hlog', hroot, hsq, hx]

private theorem band_mass (p : ℕ) {x : ℕ} (hx : 10^20 ≤ (x : ℝ)) (hl : log x ≤ log N) :
    rate p ≤ (∑ q ∈ band p x, 1 / (q : ℝ)) * log N := by
  have h0 : (0 : ℝ) < x := by linarith only [hx]
  have hh : rate p * x ≤ ∑ q ∈ band p x, log q := by
    rw [band, sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self _ _)),
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
    have h4 : log 4 ≤ 1.40 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    have hu : (↑(x/p : ℕ) : ℝ) ≤ (x:ℝ)/p := by
      exact (Nat.cast_div_le (α := ℝ) (m := x) (n := p))
    have hh := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (x/p))
    have eq : rate p * x = 0.68 * x - 1.4 * ((x : ℝ) / p) := by unfold rate; ring
    rw [eq]
    linarith only [theta_lower hx, hh, hu, mul_le_mul_of_nonneg_right h4
      (Nat.cast_nonneg (α := ℝ) (x/p)), hx]
  apply le_of_mul_le_mul_right _ h0
  rw [sum_mul, sum_mul]
  refine hh.trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hpr.pos
  have hqx : (q : ℝ) ≤ x := by exact_mod_cast hle
  refine ((log_le_log hq0 hqx).trans hl).trans ?_
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hq0]
  exact mul_le_mul_of_nonneg_left hqx (log_natCast_nonneg N)

private def base (r d p : ℕ) := (family r d).filter fun s => p ∉ s


private theorem base_mass (he : Even N) {d : ℕ} (hp : p.Prime) (hpd : p ≤ d) (hpr : p < r) :
    (1 - a N p) * Selberg.G N r d ≤ ∑ s ∈ base r d p, g (a N) s := by
  have h : ({p} : Finset ℕ) ∈ family r d := mem_family.mpr
    ⟨singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_range.mpr hpr,hp⟩),
      by simpa [Sift.modulus] using hpd⟩
  have hu := Y13.superset_sum_le (downward r d) (a_bounds he r d) h
  simp only [singleton_subset_iff,Y13.ρ,prod_singleton,← sum_filter] at hu
  change (∑ t ∈ family r d with p ∈ t, g (a N) t) ≤ a N p * Selberg.G N r d at hu
  have hsum := sum_filter_add_sum_filter_not (family r d) (fun t => p ∈ t) (g (a N))
  unfold base
  unfold Selberg.G at *
  linarith only [hsum,hu]

private def marks (p D : ℕ) (s : Finset ℕ) := band p (D / Sift.modulus s)

private theorem large_factor {d : ℕ} (hp3 : 3 ≤ p) (hp7 : p ≤ 7) (_hd : 10^20 ≤ d) (hD : 8*d*d ≤ D)
    (hs : s ∈ base r d p) {q : ℕ} (hq : q ∈ marks p D s) :
    q.Prime ∧ d < q ∧ q * Sift.modulus s ≤ D ∧ D < p * (q * Sift.modulus s) := by
  have hm := (mem_family.mp (mem_filter.mp hs).1).2
  have h0 : 0 < Sift.modulus s := Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi)
  obtain ⟨hl,ho⟩ := mem_sdiff.mp hq
  obtain ⟨ht,hpr⟩ := Nat.mem_primesLE.mp hl
  have hx : 8*d ≤ D / Sift.modulus s :=
    (Nat.le_div_iff_mul_le h0).mpr ((Nat.mul_le_mul_left _ hm).trans hD)
  have hu : D / Sift.modulus s < p*q := by
    have h : D / Sift.modulus s / p < q := lt_of_not_ge fun h => ho (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    rw [mul_comm]
    exact Nat.lt_mul_of_div_lt h (by omega)
  have hq7 := hu.trans_le (Nat.mul_le_mul_right q hp7)
  exact ⟨hpr, by omega, (Nat.le_div_iff_mul_le h0).mp ht, by
    rw [← mul_assoc]
    exact (Nat.div_lt_iff_lt_mul h0).mp hu⟩

/-- Adjoining a unique large prime to a smaller support creates a boundary
term. The lower bound uses the whole interval above the cutoff divided by p. -/
theorem boundary_mass (he : Even N) {d : ℕ} (hd : 10^20 ≤ d) (hD : 8*d*d ≤ D)
    (hr : D < r) (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7) (hpd : p ≤ d) :
    rate p * ((1 - a N p) * Selberg.G N r d) ≤ boundary N r D p * log D := by
  let T := base r d p
  let U := T.sigma (marks p D)
  let f (x : Σ _ : Finset ℕ, ℕ) := insert x.2 x.1
  have small (s : Finset ℕ) (hs : s ∈ T) (i : ℕ) (hi : i ∈ s) : i ≤ d :=
    (Nat.le_of_dvd (Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi))
      (dvd_prod_of_mem (fun j => j) hi)).trans (mem_family.mp (mem_filter.mp hs).1).2
  have inj : Set.InjOn f ↑U := by
    rintro ⟨s,q⟩ hx ⟨t,l⟩ hy e
    obtain ⟨hs,hq⟩ := mem_sigma.mp hx
    obtain ⟨ht,hl⟩ := mem_sigma.mp hy
    have hq' := (large_factor hp3 hp7 hd hD hs hq).2.1
    have hl' := (large_factor hp3 hp7 hd hD ht hl).2.1
    change insert q s = insert l t at e
    have h : q = l := (mem_insert.mp (show q ∈ insert l t by rw [← e]; simp)).resolve_right
      (fun h => hq'.not_ge (small t ht q h))
    subst l
    have hs' : q ∉ s := fun h => hq'.not_ge (small s hs q h)
    have ht' : q ∉ t := fun h => hq'.not_ge (small t ht q h)
    have := congrArg (fun u : Finset ℕ => u.erase q) e
    simp only [erase_insert hs', erase_insert ht'] at this
    rw [this]
  have sub : U.image f ⊆ F19.edge (family r D) p := by
    intro u hu
    obtain ⟨⟨s,q⟩,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hs,hq⟩ := mem_sigma.mp hx
    obtain ⟨hpr,hqd,hm,hbig⟩ := large_factor hp3 hp7 hd hD hs hq
    have hq0 : q ∉ s := fun h => hqd.not_ge (small s hs q h)
    have hqr : q < r := (Nat.le_mul_of_pos_right q
      (Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi))).trans_lt (hm.trans_lt hr)
    have hmul : Sift.modulus (insert q s) = q * Sift.modulus s := prod_insert hq0
    refine mem_filter.mpr ⟨mem_family.mpr ⟨insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hqr,hpr⟩, allowed (mem_filter.mp hs).1⟩,
      hmul.trans_le hm⟩, fun h => ?_⟩
    have hpn : p ∉ insert q s := by simp [hpd.trans_lt hqd |>.ne, (mem_filter.mp hs).2]
    have heq : Sift.modulus (insert p (insert q s)) = p * (q * Sift.modulus s) := by
      rw [← hmul]; exact prod_insert hpn
    exact hbig.not_ge (heq.symm.trans_le (mem_family.mp h).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (f := g (a N)) sub (fun u hu _ => (g_pos (a_bounds he r D u (mem_filter.mp hu).1)).le))
    (log_natCast_nonneg D))
  rw [sum_image inj, sum_sigma, sum_mul]
  have hpr : p < r := by nlinarith only [hpd,hr,hD,hd]
  refine (mul_le_mul_of_nonneg_left (base_mass he hp hpd hpr) (rate_pos hp3).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hg := g_pos (a_bounds he r d s (mem_filter.mp hs).1)
  have h0 := Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi)
  have hx : 10^20 ≤ D / Sift.modulus s := by
    refine (Nat.le_div_iff_mul_le h0).mpr ((Nat.mul_le_mul (by omega : 10^20 ≤ 8*d)
      (mem_family.mp (mem_filter.mp hs).1).2).trans hD)
  have hlog := log_le_log (by exact_mod_cast (show 0 < D / Sift.modulus s by omega) :
    (0 : ℝ) < ↑(D / Sift.modulus s)) (Nat.cast_le.mpr (Nat.div_le_self _ _))
  refine (mul_le_mul_of_nonneg_right (band_mass p (by exact_mod_cast hx) hlog) hg.le).trans ?_
  rw [mul_right_comm, sum_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg D)
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hpr,hqd,_⟩ := large_factor hp3 hp7 hd hD hs hq
  have hq0 : q ∉ s := fun h => hqd.not_ge (small s hs q h)
  change _ ≤ g (a N) (insert q s)
  rw [g, g, prod_insert hq0]
  apply mul_le_mul_of_nonneg_right _ hg.le
  have ha := a_mem_Ioo he hpr
  have hx : a N q ≤ a N q / (1 - a N q) :=
    (le_div_iff₀ (sub_pos.mpr ha.2)).mpr (mul_le_of_le_one_right ha.1.le (sub_le_self _ ha.1.le))
  apply le_trans _ hx
  unfold a
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg q)

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [K15.huge hn]

private theorem row_log (hr : r ∈ U15.rows N) : log r < log N / 2 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have h := log_lt_log (by positivity) (show (r : ℝ)^2 < N by
    exact_mod_cast (mem_filter.mp hr).2)
  rw [log_pow, Nat.cast_ofNat] at h
  linarith

private theorem sizes (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    0.2499 * log N ≤ log (L17.D N r 1) ∧ log (L17.D N r 1) ≤ 0.295 * log N := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨lo,hi⟩ := L17.log_scale hn hr le_rfl (large hn)
  field_simp at lo hi
  constructor <;> linarith only [lo, hi, row_log hr, (mem_filter.mp (mem_filter.mp hr).1).2, K15.huge hn]


private abbrev inner (N : ℕ) := Cut.z N 0.1249

private theorem levels (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    10^20 ≤ inner N ∧ 8 * inner N * inner N ≤ L17.D N r 1 := by
  have hd : (0 : ℝ) < inner N := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn (b := 0.1249) (by norm_num))
  have hh := R51.log_z hn (b := 0.1249) (by norm_num)
  constructor
  · have h : (10 : ℝ)^20 ≤ inner N := by
      apply (log_le_log_iff (by positivity) hd).mp
      unfold inner
      refine le_trans (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10^20)) (le_trans ?_ hh.1)
      linarith only [K15.huge hn]
    exact_mod_cast h
  have hD : (0 : ℝ) < L17.D N r 1 := by exact_mod_cast L17.pos hn hr le_rfl (large hn)
  have h : 8 * (inner N : ℝ) * inner N ≤ L17.D N r 1 := by
    rw [← log_le_log_iff (by positivity) hD, log_mul (by positivity) hd.ne',
      log_mul (by norm_num) hd.ne']
    unfold inner
    linarith only [hh.2, (sizes hn hr).1, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact_mod_cast h

private theorem row_large (hn : threshold ≤ N) (hr : r ∈ U15.rows N) : inner N < r := by
  obtain ⟨h1,h2⟩ := levels hn hr
  have h : 0 < 8 * inner N := Nat.mul_pos (by decide) (by omega)
  exact (Nat.le_mul_of_pos_left _ h).trans_lt (h2.trans_lt (L17.D_lt hn hr le_rfl (large hn)))

private theorem twin : (∏ p ∈ J18a.front, cFactor p) ≤ 0.662 := by
  norm_num [J18a.front, cFactor]


private theorem inner_mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    0.00387 * (log N)^2 ≤ CN N * Selberg.G N r (inner N) := by
  have ht := K15.huge hn
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hd : 1 ≤ inner N := le_trans (by decide) (levels hn hr).1
  have hd' : 0 < (inner N:ℝ) := by exact_mod_cast hd
  have hs := (R51.log_z hn (b := 0.1249) (by norm_num)).1
  let b : ℝ := 0.1248
  let d := Cut.z N b
  have hb : 0.01 ≤ b := by unfold b; norm_num
  have hlog := R51.log_z hn hb
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    apply lt_trans _ (row_large hn hr)
    exact_mod_cast (log_lt_log_iff hd0 hd').mp (by unfold d inner; unfold b at hlog ⊢; linarith only [hlog.2,ht,hs])
  have hsub : J18a.front ⊆ primes r :=
    (J18a.front_subset hn hr).trans (filter_subset _ _)
  have hpr : ∀ p ∈ J18a.front, p.Prime ∧ 2 < p := by decide +kernel
  have hm : 1 ≤ Sift.modulus J18a.front ∧ Sift.modulus J18a.front ≤ 10^40 := by
    decide +kernel
  have hcut : Sift.modulus J18a.front * d ≤ inner N := by
    have hm0 : (0:ℝ) < Sift.modulus J18a.front := by exact_mod_cast hm.1
    have hm1 : (Sift.modulus J18a.front:ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    unfold d inner
    unfold b at hlog ⊢
    linarith only [log_le_sub_one_of_pos hm0, hm1, hlog.2, ht, hs]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he hd r
  have h := (J15a.mass_prefix hN he hdr hpr hsub hcut).trans
    (mul_le_mul_of_nonneg_left twin (mul_nonneg hc hg.le))

  have hx : 0 ≤ b * log N := mul_nonneg (by unfold b; norm_num) (log_natCast_nonneg N)
  have hl := pow_le_pow_left₀ hx hlog.1 2
  unfold b at hl
  unfold d at h
  unfold b at h
  linarith only [h, hl, sq_nonneg (log N)]

theorem ratio (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hp : p.Prime) (h3 : 3 ≤ p) (h7 : p ≤ 7) :
    0.409 * (rate p * (1 - a N p)) * CN N / (log N)^3 ≤
      boundary N r (L17.D N r 1) p / Selberg.G N r (L17.D N r 1)^2 := by
  have hl := zero_lt_one.trans_le (large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hcap := L17.D_lt hn hr le_rfl (large hn)
  obtain ⟨hd,hD⟩ := levels hn hr
  have hmass := boundary_mass he hd hD hcap hp h3 h7 (by omega)
  have hpos : 0 ≤ boundary N r (L17.D N r 1) p :=
    sum_nonneg fun _ h => (g_pos (a_bounds he _ _ _ (mem_filter.mp h).1)).le
  have hh := hmass.trans (mul_le_mul_of_nonneg_left (sizes hn hr).2 hpos)
  have hw := mul_pos (rate_pos h3) (sub_pos.mpr (a_mem_Ioo he hp).2)
  have hb : 0.00387 * (log N)^2 * (rate p * (1 - a N p)) ≤
      CN N * (boundary N r (L17.D N r 1) p * (0.295 * log N)) := by
    linarith only [mul_le_mul_of_nonneg_left hh hc.le,
      mul_le_mul_of_nonneg_right (inner_mass hn he hr) hw.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos hc hg).le (T18.mass_upper hn he hr) 2) hw.le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (log N)), mul_nonneg (pow_nonneg hl.le 4) hw.le]

/-- One marked prime suffices for the union of strikes at the adaptive level. -/
theorem correction_lower (hn : threshold ≤ N) (he : Even N) (hp : p ∈ ({3,5,7} : Finset ℕ))
    {z : ℕ} (hz : p ≤ z) :
    0.0583 * gain N p * (H N / log N) ≤ S15.correction N z := by
  have hpr : p.Prime ∧ 3 ≤ p ∧ p ≤ 7 :=
    (show ∀ q ∈ ({3,5,7} : Finset ℕ), q.Prime ∧ 3 ≤ q ∧ q ≤ 7 by decide) p hp
  have ha := (a_mem_Ioo he hpr.1).1
  have hh := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hlow : 0.04 ≤ gain N p := by
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> unfold gain rate a <;> split <;> norm_num
  have hw := mul_pos (rate_pos hpr.2.1) (sub_pos.mpr (a_mem_Ioo he hpr.1).2)
  have hgain : 0 < gain N p := mul_pos ha hw
  let w (r : ℕ) := Selberg.norm N (L17.D N r 1) r
  let k := 0.367 * gain N p * (H N / log N)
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
        (9/10 * (N:ℝ) / r) * (a N p * (0.409 * (rate p * (1 - a N p)) * CN N / (log N)^3)) := by
      unfold k H gain
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (U15.row_prime hr').pos
      field_simp
      linarith only [mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) N)]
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
    (fun _ _ _ => sq_nonneg _)).trans (T18.errors hn he)
  have hsum := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hv := (mul_le_mul_of_nonneg_left (Barrier.reciprocal hn) hk).trans hsum
  unfold k at hv
  linarith only [hs, hu, hv, mul_le_mul_of_nonneg_right hlow (div_pos hh hl).le, div_pos hh hl]

/-- Use the strongest of the three local factors without an overlap loss. -/
theorem three_marks (hn : threshold ≤ N) (he : Even N) :
    0.0583 * max (gain N 3) (max (gain N 5) (gain N 7)) * (H N / log N) ≤ S15.correction N 7 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  simp only [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.0583),
    max_mul_of_nonneg _ _ (div_pos (P13.hpos (above hn)) hl).le, max_le_iff]
  exact ⟨correction_lower hn he (p := 3) (by decide) (by decide),
    correction_lower hn he (p := 5) (by decide) (by decide),
    correction_lower hn he (p := 7) (by decide) (by decide)⟩


/-- The best certified mark is seven unless seven divides N, in which case five wins. -/
theorem best_mark (N : ℕ) :
    max (gain N 3) (max (gain N 5) (gain N 7)) =
      if 7 ∣ N then (if 5 ∣ N then 0.064 else 0.096) else 24/245 := by
  by_cases h3 : 3 ∣ N <;> by_cases h5 : 5 ∣ N <;> by_cases h7 : 7 ∣ N <;>
    norm_num [gain,rate,a,h3,h5,h7, max_def]

theorem correction_uniform (hn : threshold ≤ N) (he : Even N) :
    0.0037312 * (H N / log N) ≤ S15.correction N 7 := by
  have h := three_marks hn he
  rw [best_mark] at h
  have hl := zero_lt_one.trans_le (large hn)
  exact le_trans (mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num)
    (div_pos (P13.hpos (above hn)) hl).le) h

theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (count N : ℝ) + 0.0037312 * (H N / log N) ≤ (10.51152606 + 2/10^100) * H N :=
  (add_le_add le_rfl (correction_uniform hn he)).trans (T15.count_corrected hn he 7)

end Article169.Ux18
