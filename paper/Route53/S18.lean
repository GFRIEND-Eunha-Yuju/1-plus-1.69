import Route53.Core53
import Route52.J18a
import Route52.J15a

/-! A positive lower bound for the mass removed by a small marked prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
open scoped Classical

namespace Article169.S18
open Core53 Finset Real Quadratic Y05 Y15 OffDiagonal
variable {N r p D : ℕ} {s t : Finset ℕ}

/-- The marked mass is supported where adjoining the prime exceeds the level. -/
def boundary (N r D p : ℕ) :=
  ∑ u ∈ F19.edge (family r D) p, g (a N) u

section Mark
open Z13
variable {T : Finset (Finset ℕ)} {u : Finset ℕ} {b : ℕ → ℝ}

private def force (b : ℕ → ℝ) (p i : ℕ) := if i = p then (1 : ℝ) else b i

private theorem rho_off (hu : p ∉ u) : rho (force b p) u = rho b u :=
  prod_congr rfl fun i hi => ite_eq_right (show i ≠ p from fun e => hu (e ▸ hi))

private theorem rho_mark (p : ℕ) (s : Finset ℕ) :
    rho b (insert p s) = b p * rho (force b p) s := by
  by_cases hp : p ∈ s
  · rw [insert_eq_of_mem hp, ← insert_erase hp]
    rw [rho, rho, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)]
    simp only [force, ite_true, one_mul]
    exact congrArg (b p * ·) (rho_off (notMem_erase p s)).symm
  rw [rho_off hp, rho, rho, prod_insert hp]

private theorem shift (hp : 0 < b p) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ)
    (u : Finset ℕ) :
    transform (force b p) T f u =
      transform b T f u + (1 - b p) / b p * transform b T f (insert p u) := by
  unfold transform
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [insert_subset_iff]
  by_cases h : u ⊆ s
  · by_cases k : p ∈ s
    · have e := rho_mark (b := b) p s
      rw [insert_eq_of_mem k] at e
      simp only [h, k, true_and, ite_true, e]
      field_simp
      ring
    simp [h, k, rho_off k]
  simp [h]

/-- The marked diagonal identity of F19 for any local probabilities.
The forced probability one contributes zero on supports containing the mark. -/
theorem marked_diagonal (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hb : ∀ s ∈ T, ∀ i ∈ s, 0 < b i ∧ b i < 1) (hp : 0 < b p ∧ b p < 1) :
    (∑ s ∈ T, ∑ t ∈ T, coeff b T s * coeff b T t * rho b (insert p (s ∪ t))) =
      b p * (∑ u ∈ F19.edge T p, g b u) / mass b T ^ 2 := by
  have hpos : ∀ s ∈ T, ∀ i ∈ s, 0 < force b p i := by
    intro s hs i h
    unfold force
    split
    · exact zero_lt_one
    · exact (hb s hs i h).1
  have diag (f : Finset ℕ → ℝ) :
      (∑ s ∈ T, ∑ t ∈ T, f s * f t * rho (force b p) (s ∪ t)) =
        ∑ u ∈ T, transform (force b p) T f u ^ 2 / g (force b p) u := by
    symm
    simp only [transform, sq, div_eq_mul_inv, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have e : T.filter (fun u => u ⊆ s ∧ u ⊆ t) = (s ∩ t).powerset := by
      ext u
      rw [mem_filter, mem_powerset, subset_inter_iff]
      exact and_iff_right_of_imp fun h => hd s hs u h.1
    have hi : ∀ i ∈ s ∩ t, 0 < force b p i := fun i h => hpos s hs i (mem_inter.mp h).1
    rw [rho_union hi, ← e, ← mul_assoc, mul_sum, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : u ⊆ s <;> by_cases k : u ⊆ t <;> simp only [h,k,ite_true,ite_false,true_and,false_and,mul_zero,zero_mul]
    ring
  have eq (s t : Finset ℕ) : coeff b T s * coeff b T t * rho b (insert p (s ∪ t)) =
      b p * (coeff b T s * coeff b T t * rho (force b p) (s ∪ t)) := by
    rw [rho_mark, mul_left_comm]
  simp_rw [eq, ← mul_sum]
  rw [diag, mul_div_assoc, F19.edge, sum_filter, sum_div]
  refine congrArg (b p * ·) (sum_congr rfl fun u hu => ?_)
  by_cases hm : p ∈ u
  · have hz : g (force b p) u = 0 := prod_eq_zero hm (by simp [force])
    simp [hz, insert_eq_of_mem hm, hu]
  have hg : g (force b p) u = g b u := by
    exact prod_congr rfl fun i hi => by simp [force, show i ≠ p from fun e => hm (e ▸ hi)]
  rw [hg, shift hp.1, transform_coeff hd hb hu]
  by_cases hi : insert p u ∈ T
  · have hgi : g b (insert p u) = b p / (1 - b p) * g b u := prod_insert hm
    rw [transform_coeff hd hb hi, hgi, card_insert_of_notMem hm, pow_succ,
      ite_eq_right (not_not.mpr hi), zero_div]
    have hc : (1 - b p) / b p * (b p / (1 - b p)) = 1 := by
      have ha := hp.1
      have he := sub_pos.mpr hp.2
      field_simp
    rw [mul_div_assoc', mul_left_comm ((1 - b p) / b p), ← mul_assoc ((1 - b p) / b p),
      hc, one_mul]
    ring
  · have hz : transform b T (coeff b T) (insert p u) = 0 :=
      sum_eq_zero fun t ht => ite_eq_right (fun h => hi (hd t ht _ h))
    rw [hz, mul_zero, add_zero, ite_eq_left hi, div_pow, mul_pow, ← pow_mul,
      Nat.mul_comm, pow_mul]
    have hp' := g_pos (hb u hu)
    norm_num
    field_simp
end Mark

/-- The actual mass of tests hitting at least one of the two classes at p. -/
def struck (N r D p : ℕ) :=
  ∑ q ∈ Ioc r (N/r), if p ∣ q ∨ r*q ≡ N [MOD p] then
    (test N r q (family r D) (Selberg.weight N r D))^2 else 0

private theorem gram_mark (N r D p : ℕ) (w : Finset ℕ → ℝ) :
    (∑ q ∈ Ioc r (N/r), if p ∣ q ∨ r*q ≡ N [MOD p] then
      (test N r q (family r D) w)^2 else 0) =
    ∑ s ∈ family r D, ∑ t ∈ family r D,
      w s * w t * overlap N r (insert p (s ∪ t)) := by
  have h (s t : Finset ℕ) : w s * w t * (overlap N r (insert p (s ∪ t)) : ℝ) =
      ∑ q ∈ Ioc r (N/r), if p ∣ q ∨ r*q ≡ N [MOD p] then
        (if hit N r q s then w s else 0) * (if hit N r q t then w t else 0) else 0 := by
    rw [overlap, ← sum_boole, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have e : hit N r q (insert p (s ∪ t)) ↔
        (p ∣ q ∨ r*q ≡ N [MOD p]) ∧ hit N r q s ∧ hit N r q t := by
      simp only [hit,mem_union,mem_insert]
      grind
    by_cases hs : hit N r q s <;> by_cases ht : hit N r q t <;>
      simp [e,hs,ht,mul_ite]
  simp_rw [h]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm (s := family r D) (t := Ioc r (N/r))]
  refine sum_congr rfl fun q _ => ?_
  split <;> simp [test,sq,sum_mul_sum]

/-- The discrepancy costs at most two classes times the ordinary squared norm. -/
theorem struck_error (he : Even N) (hr : r.Prime) (hp : p ∈ primes r) (D : ℕ) :
    |struck N r D p - ((N / r - r : ℕ) : ℝ) *
      (a N p * boundary N r D p / Selberg.G N r D ^ 2)| ≤ 2 * Selberg.norm N D r ^ 2 := by
  let w := Selberg.weight N r D
  have hm : (∑ s ∈ family r D, ∑ t ∈ family r D,
      w s * w t * X05.density N (insert p (s ∪ t))) =
      a N p * boundary N r D p / Selberg.G N r D ^ 2 :=
    marked_diagonal (downward r D) (a_bounds he r D) (a_mem_Ioo he (mem_filter.mp hp).2)
  rw [struck, gram_mark, ← hm, Selberg.norm, sq (∑ s ∈ family r D, |Selberg.weight N r D s| * 2 ^ s.card),
    sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  let u := insert p (s ∪ t)
  have h := X05.overlap_error N hr (u := u)
    (insert_subset_iff.mpr ⟨hp, union_subset (allowed hs) (allowed ht)⟩)
  have hc : (∏ i ∈ u, if i ∣ N then (1 : ℝ) else 2) ≤ 2 * (2 ^ s.card * 2 ^ t.card) := by
    calc
      _ ≤ ∏ _ ∈ u, (2 : ℝ) := by
        apply prod_le_prod₀ <;> intro i _ <;> split <;> norm_num
      _ = (2 : ℝ)^u.card := prod_const _
      _ ≤ _ := by
        rw [← pow_add, ← pow_succ']
        exact pow_le_pow_right₀ (by norm_num)
          ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le s t)))
  unfold w
  rw [mul_left_comm _ (Selberg.weight N r D s * Selberg.weight N r D t),
    ← mul_sub, abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.trans hc) (by positivity :
    0 ≤ |Selberg.weight N r D s| * |Selberg.weight N r D t|)).trans_eq ?_
  ring

private def band (x : ℕ) := x.primesLE \ (x/3).primesLE

private theorem theta_lower {x : ℝ} (hx : 10^20 ≤ x) : 0.59 * x ≤ Chebyshev.theta x := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hs : 10^10 ≤ √x := le_sqrt_of_sq_le (by linarith only [hx])
  have he := pow_div_factorial_le_exp (√x / 100) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hsq := sq_sqrt (show 0 ≤ x by linarith only [hx])
  have hlog : log (x+2) < √x / 100 := by
    apply (log_lt_iff_lt_exp (by linarith only [hx])).mpr
    linarith only [he, hsq, hx, mul_le_mul_of_nonneg_right hs (sq_nonneg (√x))]
  have hlog' := (log_lt_log (by linarith only [hx] : 0 < x)
    (show x < x+2 by linarith)).trans hlog
  have hroot : √x ≤ x / 100 := by
    linarith only [hsq, hs, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)]
  have hm := mul_le_mul_of_nonneg_left (show (0.69 : ℝ) ≤ log 2 by
    linarith only [log_two_gt_d9]) (sub_nonneg.mpr hx1)
  have hb := mul_le_mul_of_nonneg_left hlog'.le (sqrt_nonneg x)
  linarith only [Chebyshev.theta_ge' hx1, hm, hb, hlog, hlog', hroot, hsq, hx]

private theorem band_mass {x : ℕ} (hx : 10^20 ≤ (x : ℝ)) (hl : log x ≤ log N) :
    0.12 ≤ (∑ q ∈ band x, 1 / (q : ℝ)) * log N := by
  have h0 : (0 : ℝ) < x := by linarith only [hx]
  have hh : 0.12 * x ≤ ∑ q ∈ band x, log q := by
    rw [band, sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self _ _)),
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
    have h4 : log 4 ≤ 1.40 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    have hu : (↑(x/3 : ℕ) : ℝ) ≤ (x:ℝ)/3 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := x) (n := 3))
    have hh := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (x/3))
    linarith only [theta_lower hx, hh, hu, mul_le_mul_of_nonneg_right h4
      (Nat.cast_nonneg (α := ℝ) (x/3)), hx]
  apply le_of_mul_le_mul_right _ h0
  rw [sum_mul, sum_mul]
  refine hh.trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hpr.pos
  have hqx : (q : ℝ) ≤ x := by exact_mod_cast hle
  refine ((log_le_log hq0 hqx).trans hl).trans ?_
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hq0]
  exact mul_le_mul_of_nonneg_left hqx (log_natCast_nonneg N)

private theorem levels (hn : threshold ≤ N) :
    10^20 ≤ K14.D N ∧ 6 * K14.D N * K14.D N ≤ Level.cap N := by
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
  apply Nat.le_floor
  push_cast
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hN _), log_mul (by positivity) hd.ne',
    log_mul (by norm_num) hd.ne', log_rpow hN]
  linarith only [hh, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]

private def base (r d p : ℕ) := (family r d).filter fun s => p ∉ s

private theorem base_mass (he : Even N) (hp : p.Prime) (hp3 : 3 ≤ p) (r d : ℕ) :
    Selberg.G N r d ≤ 3 * ∑ s ∈ base r d p, g (a N) s := by
  have h : a N p / (1 - a N p) ≤ 2 := by
    rw [div_le_iff₀ (sub_pos.mpr (a_mem_Ioo he hp).2)]
    have hp0 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hu : a N p ≤ 2/3 := by
      unfold a
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      split <;> linarith
    linarith
  let T := (family r d).filter fun s => ¬ p ∉ s
  have sub : T.image (fun s => s.erase p) ⊆ base r d p := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨downward r d s (mem_filter.mp hs).1 _ (erase_subset _ _), notMem_erase _ _⟩
  have eq (s : Finset ℕ) (hs : s ∈ T) : insert p (s.erase p) = s :=
    insert_erase (not_not.mp (mem_filter.mp hs).2)
  have hi : Set.InjOn (fun s : Finset ℕ => s.erase p) ↑T := by
    intro s hs t ht e
    exact (eq s hs).symm.trans ((congrArg (insert p) e).trans (eq t ht))
  have hu : (∑ s ∈ T, g (a N) s) ≤ 2 * ∑ s ∈ base r d p, g (a N) s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (f := g (a N)) sub (fun u hu _ => (g_pos (a_bounds he r d u (mem_filter.mp hu).1)).le))
      (by norm_num))
    rw [sum_image hi, mul_sum]
    refine sum_le_sum fun s hs => ?_
    have heq : g (a N) s = a N p / (1 - a N p) * g (a N) (s.erase p) := by
      conv_lhs => rw [← eq s hs, g, prod_insert (notMem_erase _ _)]
      rfl
    rw [heq]
    exact mul_le_mul_of_nonneg_right h (g_pos (a_bounds he r d _
      (downward _ _ s (mem_filter.mp hs).1 _ (erase_subset _ _)))).le
  rw [Selberg.G, ← sum_filter_add_sum_filter_not (family r d) (fun s => p ∉ s)]
  change (∑ s ∈ base r d p, g (a N) s) + (∑ s ∈ T, g (a N) s) ≤ _
  linarith only [hu]

private def marks (D : ℕ) (s : Finset ℕ) := band (D / Sift.modulus s)

private theorem large_factor {d : ℕ} (_hd : 10^20 ≤ d) (hD : 6*d*d ≤ D)
    (hs : s ∈ base r d p) {q : ℕ} (hq : q ∈ marks D s) :
    q.Prime ∧ d < q ∧ q * Sift.modulus s ≤ D ∧ D < 3 * (q * Sift.modulus s) := by
  have hm := (mem_family.mp (mem_filter.mp hs).1).2
  have h0 : 0 < Sift.modulus s := Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi)
  obtain ⟨hl,ho⟩ := mem_sdiff.mp hq
  obtain ⟨ht,hpr⟩ := Nat.mem_primesLE.mp hl
  have hx : 6*d ≤ D / Sift.modulus s :=
    (Nat.le_div_iff_mul_le h0).mpr ((Nat.mul_le_mul_left _ hm).trans hD)
  have hu : D / Sift.modulus s < 3*q := by
    have h : D / Sift.modulus s / 3 < q := lt_of_not_ge fun h => ho (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    omega
  exact ⟨hpr, by omega, (Nat.le_div_iff_mul_le h0).mp ht, by
    rw [← mul_assoc]
    exact (Nat.div_lt_iff_lt_mul h0).mp hu⟩

/-- Adjoining a unique large prime to a smaller support creates a boundary
term. The lower bound uses the whole interval above one third of the cutoff. -/
theorem boundary_mass (he : Even N) {d : ℕ} (hd : 10^20 ≤ d) (hD : 6*d*d ≤ D)
    (hr : D < r) (hL : log D ≤ log N) (hp : p.Prime) (hp3 : 3 ≤ p) (hpd : p ≤ d) :
    0.04 * Selberg.G N r d ≤ boundary N r D p * log N := by
  let T := base r d p
  let U := T.sigma (marks D)
  let f (x : Σ _ : Finset ℕ, ℕ) := insert x.2 x.1
  have small (s : Finset ℕ) (hs : s ∈ T) (i : ℕ) (hi : i ∈ s) : i ≤ d :=
    (Nat.le_of_dvd (Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi))
      (dvd_prod_of_mem (fun j => j) hi)).trans (mem_family.mp (mem_filter.mp hs).1).2
  have inj : Set.InjOn f ↑U := by
    rintro ⟨s,q⟩ hx ⟨t,l⟩ hy e
    obtain ⟨hs,hq⟩ := mem_sigma.mp hx
    obtain ⟨ht,hl⟩ := mem_sigma.mp hy
    have hq' := (large_factor hd hD hs hq).2.1
    have hl' := (large_factor hd hD ht hl).2.1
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
    obtain ⟨hpr,hqd,hm,hbig⟩ := large_factor hd hD hs hq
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
    exact hbig.not_ge ((Nat.mul_le_mul_right _ hp3).trans
      (heq.symm.trans_le (mem_family.mp h).2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (f := g (a N)) sub (fun u hu _ => (g_pos (a_bounds he r D u (mem_filter.mp hu).1)).le))
    (log_natCast_nonneg N))
  rw [sum_image inj, sum_sigma, sum_mul]
  refine (mul_le_mul_of_nonneg_left (base_mass he hp hp3 r d) (by norm_num :
    (0 : ℝ) ≤ 0.04)).trans ?_
  rw [← mul_assoc, show (0.04:ℝ) * 3 = 0.12 by norm_num, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hg := g_pos (a_bounds he r d s (mem_filter.mp hs).1)
  have h0 := Moment.mp (fun _ hi => all_prime (mem_filter.mp hs).1 hi)
  have hx : 10^20 ≤ D / Sift.modulus s := by
    refine (Nat.le_div_iff_mul_le h0).mpr ((Nat.mul_le_mul (by omega : 10^20 ≤ 6*d)
      (mem_family.mp (mem_filter.mp hs).1).2).trans hD)
  have hlog := (log_le_log (by exact_mod_cast (show 0 < D / Sift.modulus s by omega) :
    (0 : ℝ) < ↑(D / Sift.modulus s)) (Nat.cast_le.mpr (Nat.div_le_self _ _))).trans hL
  refine (mul_le_mul_of_nonneg_right (band_mass (by exact_mod_cast hx) hlog) hg.le).trans ?_
  rw [mul_right_comm, sum_mul]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg N)
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hpr,hqd,_⟩ := large_factor hd hD hs hq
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

private theorem cap_lt (hn : threshold ≤ N) (hr : r ∈ U15.rows N) : Level.cap N < r := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu := log_le_log (show (0 : ℝ) < Level.cap N by exact_mod_cast Level.pos hn)
    (Level.cap_le N)
  rw [log_rpow (zero_lt_one.trans hN)] at hu
  have hh : log (Level.cap N) < log r := by
    linarith only [hu, log_pos hN, (mem_filter.mp (mem_filter.mp hr).1).2]
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast Level.pos hn : (0:ℝ) < Level.cap N)
    (by exact_mod_cast (U15.row_prime hr).pos)).mp hh

private theorem ratio (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hp : p.Prime) (h3 : 3 ≤ p) (h7 : p ≤ 7) :
    0.0049 * CN N / (log N)^3 ≤ boundary N r (Level.cap N) p / Selberg.G N r (Level.cap N)^2 := by
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he (Level.pos hn) r
  have hcap := cap_lt hn hr
  obtain ⟨hd,hD⟩ := levels hn
  have hle : log (Level.cap N) ≤ log N := by
    have hh := log_le_log (show (0 : ℝ) < Level.cap N by exact_mod_cast Level.pos hn)
      (Level.cap_le N)
    rw [log_rpow (by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn)))] at hh
    linarith
  have hmass := boundary_mass he hd hD hcap hle hp h3 (by omega)
  have hmin := J15a.mass_lower (show N ≠ 0 from ne_of_gt (lt_trans (by decide) (above hn))) he
    (show K14.D N < r by have := Level.twice hn; omega)
  have hmax : CN N * Selberg.G N r (Level.cap N) ≤ 0.127008 * (log N)^2 := by
    refine le_trans ?_ (M57.A_bound_sharp he (M56.factor_bound hn))
    rw [← M53.full_mass (M57.S_spec N) he]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (M55.family_subset le_rfl r) (fun _ ht _ => M53.g_nonneg (M57.S_spec N) he ht)) hc.le
  have hb : 0.00007986 * (log N)^2 ≤ CN N * (boundary N r (Level.cap N) p * log N) := by
    linarith only [mul_le_mul_of_nonneg_left hmass hc.le, hmin,
      pow_le_pow_left₀ (show 0 ≤ 0.11 * log N by positivity) (K14.log_D_lower hn) 2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [pow_le_pow_left₀ (mul_pos hc hg).le hmax 2,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (log N)), pow_nonneg hl.le 4]

/-- The total rounding error is smaller than the boundary saving by a
power of N. A constant multiple of H alone would not suffice here. -/
private theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ U15.rows N, Selberg.norm N (Level.cap N) r ^ 2) ≤
      0.0000001 * (H N / log N) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_trans (by decide) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : ((U15.rows N).card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine (Nat.cast_le.mpr (J05.rows_card N)).trans ?_
    simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, sq] using
      (P17.ipow (r := Nat.sqrt N) (q := N) (a := 1) (b := 2) (by decide)).mpr
        (by simpa only [pow_one, sq] using Nat.sqrt_le N)
  have hs : (∑ r ∈ U15.rows N, Selberg.norm N (Level.cap N) r ^ 2) ≤
      (N : ℝ) ^ (999 / 1000 : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ U15.rows N, ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (J05.norm_bound hn he (Level.pos hn) (Level.cap_le N) r) 2
      _ = ((U15.rows N).card : ℝ) * ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (499 / 2000 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by rw [sq, ← rpow_add hN, ← rpow_add hN]; norm_num
  have hab : (log N)^3 ≤ 0.0000001 * CN N * (N : ℝ) ^ (1/1000 : ℝ) := by
    have hx := pow_div_factorial_le_exp (log N * (1/1000)) (by positivity) 4
    norm_num [Nat.factorial] at hx
    have hcn := mul_le_mul_of_nonneg_right (Sector.cn N).le (exp_pos (log N * (1/1000))).le
    rw [rpow_def_of_pos hN]
    linarith only [hx, hcn, mul_le_mul_of_nonneg_right (K15.huge hn) (pow_nonneg hl.le 3),
      pow_nonneg hl.le 3]
  unfold H
  rw [div_div, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_succ]
  refine (mul_le_mul hs hab (by positivity) (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← rpow_add hN]
  norm_num
  ring

/-- Each mark is counted separately, so simultaneous hits never pay twice.
The local factor retains the distinction between one and two residue classes. -/
theorem correction_lower (hn : threshold ≤ N) (he : Even N) (hp : p ∈ ({3,5,7} : Finset ℕ))
    {z : ℕ} (hz : p ≤ z) :
    0.00069 * a N p * (H N / log N) ≤ J18a.correction N z := by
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
  let w (r : ℕ) := Selberg.norm N (Level.cap N) r
  let k := 0.0044 * a N p * (H N / log N)
  have hk : 0 ≤ k := by unfold k; positivity
  have row (r : ℕ) (hr : r ∈ Width.strip N) :
      k * (1 / (r : ℝ)) ≤ struck N r (Level.cap N) p + 2 * w r ^ 2 := by
    have hr' := Width.support hn hr
    have hpr' : p ∈ primes r := by
      have h1 := (levels hn).1
      have h2 := Level.twice hn
      have h3 := cap_lt hn hr'
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr.1⟩
    have herr := (abs_le.mp (struck_error he (U15.row_prime hr') hpr' (Level.cap N))).1
    have hlen := (Z14.length_lower hn (mem_filter.mp (mem_filter.mp hr').1).1
      (Z15.prime_interval N r hr).2).2
    have hc : 0 < CN N := by linarith only [Sector.cn N]
    have hm := mul_le_mul hlen (mul_le_mul_of_nonneg_left
      (ratio hn he hr' hpr.1 hpr.2.1 hpr.2.2) ha.le)
      (by positivity) (Nat.cast_nonneg _)
    have heq : k * (1 / (r : ℝ)) ≤
        (9/10 * (N:ℝ) / r) * (a N p * (0.0049 * CN N / (log N)^3)) := by
      unfold k H
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (U15.row_prime hr').pos
      field_simp
      linarith
    unfold w
    rw [mul_div_assoc (a N p)] at herr
    exact heq.trans (hm.trans (by linarith only [herr]))
  have hs : (∑ r ∈ Width.strip N, struck N r (Level.cap N) p) ≤ J18a.correction N z := by
    rw [J18a.correction]
    refine (sum_le_sum_of_subset_of_nonneg (f := fun r => struck N r (Level.cap N) p)
      (Width.support hn) (fun _ _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl)).trans ?_
    refine sum_le_sum fun r hr => sum_le_sum fun q _ => ?_
    have hpr' : p ∈ U13.sievingPrimes r z := by
      have h1 := (levels hn).1
      have h2 := Level.twice hn
      have h3 := cap_lt hn hr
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
    0.00069 * max (a N 3) (max (a N 5) (a N 7)) * (H N / log N) ≤ J18a.correction N 7 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  simp only [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.00069),
    max_mul_of_nonneg _ _ (div_pos (P13.hpos (above hn)) hl).le, max_le_iff]
  exact ⟨correction_lower hn he (p := 3) (by decide) (by decide),
    correction_lower hn he (p := 5) (by decide) (by decide),
    correction_lower hn he (p := 7) (by decide) (by decide)⟩

/-- A uniform positive subtraction from the strict count bound at level seven. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (count N : ℝ) + 0.00023 * (H N / log N) ≤ (12.5712133 + 2/10^100) * H N := by
  have h3 : 1/3 ≤ a N 3 := by unfold a; split <;> norm_num
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [J18a.count_corrected hn he 7, correction_lower hn he (p := 3) (z := 7)
    (by decide) (by decide), mul_le_mul_of_nonneg_right h3 (div_pos (P13.hpos (above hn)) hl).le]

end Article169.S18
