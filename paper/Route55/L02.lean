import Article169.G13
import Article169.R55
import GoldbachBelowTwo.Sieve.Linear.BuchstabSeries.EulerMascheroniIntegral

/-! An explicit Euler product bound by comparison at a shifted exponent. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.BL02
open Real Finset Sift Filter GoldbachBelowTwo.Sieve.External

private theorem gamma_le {x : ℝ} (hx : 0 < x) :
    eulerMascheroniConstant ≤ expIntE x - log x := by
  have h : AntitoneOn (fun t => expIntE t - log t) (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (continuous_expIntE.continuousOn.sub (continuousOn_log.mono fun t ht =>
        ne_of_gt (show 0 < t from ht))) (f' := fun t => expIntKernel t - t⁻¹) ?_ ?_
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      exact ((hasDerivAt_expIntE t).sub (hasDerivAt_log ht'.ne')).hasDerivWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [expIntKernel_of_ne_zero ht'.ne', sub_nonpos, ← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) ht'.le
  refine le_of_tendsto tendsto_expIntE_sub_log ?_
  filter_upwards [eventually_ge_atTop x] with t ht
  exact h hx (hx.trans_le ht) ht

private theorem decreasing {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    expIntKernel y ≤ expIntKernel x := by
  have hy := hx.trans_le h
  rw [expIntKernel_of_ne_zero hx.ne', expIntKernel_of_ne_zero hy.ne',
    div_le_div_iff₀ hy hx]
  have ha := add_one_le_exp (x-y)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at ha
  rw [exp_neg, exp_neg]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha hx.le,
    mul_le_mul_of_nonneg_right (add_one_le_exp x)
      (mul_nonneg (sub_nonneg.mpr h) (exp_pos y).le)]

private def mass (n : ℕ) := ∑ p ∈ n.primesBelow, log p / (p : ℝ)
private def fac (a : ℝ) (p : ℕ) := 1 - (p : ℝ) ^ (-1 - a)
private def prodM (a : ℝ) (n : ℕ) := ∏ p ∈ n.primesBelow, fac a p

private theorem mass_bound (n : ℕ) : log n ≤ mass n + 11 := by
  by_cases hn : 2 ≤ n - 1
  · have h : log (n-1 : ℕ) - 10 ≤ mass n := by
      unfold mass
      rw [Nat.primesBelow_eq_primesLE_sub_one]
      refine (Z03.first_lower hn).trans (sum_le_sum fun p hp => ?_)
      exact div_le_div_of_nonneg_left (log_natCast_nonneg p)
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) (by linarith)
    have hm : (0:ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    have hu := log_le_log (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
      (show (n:ℝ) ≤ 2 * (n-1 : ℕ) by exact_mod_cast (show n ≤ 2*(n-1) by omega))
    rw [log_mul (by norm_num) hm.ne'] at hu
    linarith only [h,hu,log_two_lt_d9]
  have hm : 0 ≤ mass n := sum_nonneg fun p _ =>
    div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)
  have hh : n ≤ 2 := by omega
  interval_cases n <;> norm_num at hm ⊢ <;> linarith only [hm,log_two_lt_d9]

private theorem fac_pos {p : ℕ} {a : ℝ} (ha : 0 ≤ a) (hp : p.Prime) : 0 < fac a p :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))

private theorem prod_pos' {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 < prodM a n :=
  prod_pos fun _ h => fac_pos ha (Nat.prime_of_mem_primesBelow h)

private theorem gain {p : ℕ} {a : ℝ} (ha : 0 < a) (hp : p.Prime) :
    expIntKernel (a * log p) * (a * (log p / (p : ℝ))) ≤
      log (fac a p) - log (fac 0 p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp'
  have hL := log_pos hp'
  have h0 := fac_pos (le_refl (0:ℝ)) hp
  have h1 := fac_pos ha.le hp
  have h := log_le_sub_one_of_pos (div_pos h0 h1)
  rw [log_div h0.ne' h1.ne'] at h
  have he : fac a p - fac 0 p = expIntKernel (a * log p) * (a * (log p / (p : ℝ))) := by
    unfold fac
    rw [sub_zero, sub_eq_add_neg (-1:ℝ), rpow_add hp0, rpow_neg_one, rpow_def_of_pos hp0,
      expIntKernel_of_ne_zero (mul_pos ha hL).ne', mul_neg, mul_comm (log p) a]
    field_simp
    ring
  have hl : fac 0 p / fac a p ≤ 1 - (fac a p - fac 0 p) := by
    rw [div_le_iff₀ h1]
    have hh : 0 ≤ fac a p - fac 0 p := he.symm ▸
      mul_nonneg (expIntKernel_nonneg (mul_pos ha hL).le) (by positivity)
    have hu : fac a p ≤ 1 := sub_le_self _ (rpow_nonneg hp0.le _)
    linarith only [mul_le_of_le_one_right hh hu]
  rw [← he]
  linarith only [h,hl]

/-- Each prime pays for an interval of the exponential integral. -/
private theorem tilt {a : ℝ} (ha : 0 < a) (n : ℕ) :
    expIntE (a * (mass n + 11)) ≤ 11*a + log (prodM a n) - log (prodM 0 n) := by
  induction n with
  | zero =>
    simpa [mass,prodM,mul_comm] using expIntE_le (show 0 ≤ a*11 by positivity)
  | succ n ih =>
    rw [mass, prodM, prodM, Nat.primesBelow_succ]
    split
    · rename_i hp
      rw [sum_insert (Nat.notMem_primesBelow n), prod_insert (Nat.notMem_primesBelow n),
        prod_insert (Nat.notMem_primesBelow n)]
      change expIntE (a * (log n / (n:ℝ) + mass n + 11)) ≤
        11*a + log (fac a n * prodM a n) - log (fac 0 n * prodM 0 n)
      rw [log_mul (fac_pos ha.le hp).ne'
          (prod_pos' ha.le n).ne', log_mul (fac_pos le_rfl hp).ne' (prod_pos' le_rfl n).ne']
      have hL : 0 < log n := log_pos (by exact_mod_cast hp.one_lt)
      have hp0 : (0:ℝ) < n := by exact_mod_cast hp.pos
      have hab : a * (mass n + 11) < a * (log n / (n:ℝ) + mass n + 11) :=
        mul_lt_mul_of_pos_left (by linarith only [div_pos hL hp0]) ha
      obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope expIntE expIntKernel hab
        continuous_expIntE.continuousOn (fun t _ => hasDerivAt_expIntE t)
      have hd' := (div_le_iff₀ (sub_pos.mpr hab)).mp
        (hd.symm.le.trans (decreasing (mul_pos ha hL)
          ((mul_le_mul_of_nonneg_left (mass_bound n) ha.le).trans hx.1.le)))
      rw [show a * (log n / (n:ℝ) + mass n + 11) - a * (mass n + 11) =
        a * (log n / (n:ℝ)) by ring] at hd'
      linarith only [ih,hd',gain ha hp]
    · exact ih

/-- The shifted Euler product contains every term below the strict cutoff. -/
private theorem shifted_product {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    (1 - (n:ℝ)^(-a)) * prodM a n ≤ a := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m:ℝ)^(-1-a)
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)^(-1-a)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact sub_pos.mp (fac_pos ha.le hp)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf n).2
  have hmem : ∀ m ∈ Ico 1 n, m ∈ n.smoothNumbers := fun m hm =>
    Nat.mem_smoothNumbers_of_lt (mem_Ico.mp hm).1 (mem_Ico.mp hm).2
  have hu : (∑ m ∈ Ico 1 n, (m:ℝ)^(-1-a)) ≤ (prodM a n)⁻¹ := by
    rw [← sum_subtype_of_mem (fun m : ℕ => (m:ℝ)^(-1-a)) hmem, prodM, ← prod_inv_distrib]
    exact sum_le_hasSum _ (fun m _ => by change 0 ≤ (m.val:ℝ)^(-1-a); positivity) hs
  have h : AntitoneOn (fun x : ℝ => x ^ (-1-a)) (Set.Icc ((1:ℕ):ℝ) n) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
  have hi := (h.integral_le_sum_Ico hn).trans hu
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_one, integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le h0]; simp⟩), one_rpow, show -1-a+1 = -a by ring,
    div_neg, ← neg_div, neg_sub] at hi
  have he := (div_le_iff₀ ha).mp hi
  rw [inv_mul_eq_div] at he
  exact (le_div_iff₀ (prod_pos' ha.le n)).mp he

private theorem gamma_lower : 57696 / 100000 ≤ eulerMascheroniConstant := by
  have hh : (820159 / 100000 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
  rw [eulerMascheroniSeq, show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num, log_pow,
    Nat.cast_ofNat] at hg
  linarith only [hg,hh',log_two_lt_d9]

/-- A finite Mertens bound with a fixed shift of one millionth. -/
private theorem mertens {n : ℕ} (hn : 1 ≤ n) (hl : 10^12 ≤ log n) :
    prodM 0 n * log n ≤ 0.562 := by
  let a : ℝ := 1 / 10^6
  have ha : 0 < a := by unfold a; norm_num
  have hp := prod_pos' ha.le n
  have hm := prod_pos' (le_refl (0:ℝ)) n
  have hL : 0 < log n := by linarith
  have hlog := log_le_log (mul_pos ha hL)
    (mul_le_mul_of_nonneg_left (mass_bound n) ha.le)
  have hg := gamma_le ((mul_pos ha hL).trans_le
    (mul_le_mul_of_nonneg_left (mass_bound n) ha.le))
  have h : 0.5769 + log (a * log n) + log (prodM 0 n) ≤ log (prodM a n) := by
    have hs : 11*a ≤ 6 / 100000 := by unfold a; norm_num
    linear_combination gamma_lower + hlog + hg + tilt ha n + hs
  rw [← exp_le_exp, exp_add, exp_add, exp_log (mul_pos ha hL), exp_log hm, exp_log hp] at h
  have hx : 1.78 ≤ exp 0.5769 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ht : (n:ℝ)^(-a) ≤ 1 / 100000 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg,
      inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hu : 10^6 ≤ log n * a := by unfold a; linarith only [hl]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0:ℝ) < 100000)]
    exact (by norm_num : (1:ℝ)*100000 ≤ 10^6).trans
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlower := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (mul_pos ha hL).le) hm.le).trans h
  have hupper := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (shifted_product ha hn)
  apply le_of_mul_le_mul_left _ (show 0 < (1 - (1:ℝ)/100000) * 1.78 * a by unfold a; norm_num)
  calc
    _ = (1 - 1/100000) * (1.78 * (a * log n) * prodM 0 n) := by ring
    _ ≤ a := (mul_le_mul_of_nonneg_left hlower (by norm_num)).trans hupper
    _ ≤ _ := by unfold a; norm_num

/-- Restore the missing tail of the twin prime product. -/
private theorem twin {n : ℕ} (hn : 1200 < n) :
    0.9997 * (∏ p ∈ (primes n).erase 2, cFactor p) ≤ C2 := by
  let s := (primes n).erase 2
  have hpr : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h,lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  let t := s.subtype (fun p => p.Prime ∧ 2 < p)
  have he : (∏ p ∈ t, cFactor p.val) = ∏ p ∈ s, cFactor p :=
    prod_subtype_of_mem cFactor hpr
  have h0 : 0 ≤ ∏ p ∈ t, cFactor p.val := by
    rw [he]
    exact (by norm_num : (0:ℝ) ≤ 0.66004).trans (G13.finite_lower s hpr)
  change 0.9997 * (∏ p ∈ s, cFactor p) ≤ C2
  rw [← he]
  refine ge_of_tendsto P13.product_converges.hasProd ?_
  filter_upwards [eventually_ge_atTop t] with v hv
  have htail := G13.tail ((v \ t).image (fun p : OddPrime => p.val)) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    refine ⟨lt_of_not_ge fun h => (mem_sdiff.mp hq).2 (mem_subtype.mpr ?_),q.property.1⟩
    exact mem_erase.mpr ⟨q.property.2.ne',mem_filter.mpr ⟨mem_range.mpr
      (h.trans_lt hn),q.property.1⟩⟩)
  have hi : Set.InjOn (fun p : OddPrime => p.val) ↑(v \ t) := fun _ _ _ _ h => Subtype.ext h
  rw [prod_image hi] at htail
  exact (mul_le_mul_of_nonneg_right ((by norm_num :
    (0.9997:ℝ) ≤ (1 - 1 / (6 * 1195 : ℝ))^2).trans htail) h0).trans_eq
    (prod_sdiff (show t ⊆ v from hv))

/-- Extract the factor at two and the correction at primes dividing the target. -/
private theorem normalize {N n : ℕ} (hN : 0 < N) (he : Even N) (hn : 1200 < n) :
    0.9997 * Q11.density ((primes n).filter fun p => ¬p ∣ N) ≤
      2 * prodM 0 n * CN N := by
  let s := (primes n).erase 2
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h,lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  have hcut : (primes n).filter (fun p => ¬p ∣ N) = s.filter (fun p => ¬p ∣ N) := by
    ext p
    simp only [s,mem_filter,mem_erase]
    exact ⟨fun h => ⟨⟨fun e => h.2 (e.symm ▸ even_iff_two_dvd.mp he),h.1⟩,h.2⟩,
      fun h => ⟨h.1.2,h.2⟩⟩
  have htwo : 2 ∈ primes n := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have hbase : 2 * prodM 0 n = ∏ p ∈ s, fac 0 p := by
    change 2 * (∏ p ∈ primes n, fac 0 p) = _
    rw [← mul_prod_erase _ _ htwo, ← mul_assoc, show 2 * fac 0 2 = 1 by
      norm_num [fac, rpow_neg_one], one_mul]
  have hd : Q11.density s = 2 * prodM 0 n * ∏ p ∈ s, cFactor p := by
    rw [hbase, ← prod_mul_distrib,Q11.density]
    refine prod_congr rfl fun p hp => ?_
    have hp' : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
    have h0 : (0:ℝ) < p := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    rw [fac, sub_zero, rpow_neg_one, cFactor]
    field_simp
    ring
  let f := fun p : ℕ => ((p:ℝ)-1)/(p-2)
  have sub : s.filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨h, hdvd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p h).1,hdvd,hN.ne'⟩,(hs p h).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hc := prod_le_prod_of_subset_of_one_le₀ sub
    (fun p hp => zero_le_one.trans (hf p (sub hp))) (fun p hp _ => hf p hp)
  have hpos : 0 ≤ ∏ p ∈ s with p ∣ N, f p :=
    prod_nonneg fun p hp => zero_le_one.trans (hf p (sub hp))
  have hcn : 0 ≤ C2 := le_trans (by norm_num) P13.c2.le
  rw [hcut,J09.omitted N (fun p hp => (hs p hp).2),hd, ← mul_assoc,
    mul_left_comm (0.9997:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (twin hn) hc hpos hcn)
    (mul_nonneg (by norm_num) (prod_pos' le_rfl n).le)

variable {N : ℕ}

/-- The sharp ordinary bound holds already at the explicit threshold. -/
theorem density_1292 (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 12.92 * CN N / log N := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
  have hb : ordinary * log N ≤ log (Cut.low N) :=
    (R51.log_z hn (by norm_num [ordinary] : 0.01 ≤ ordinary)).1
  have hlog : 10^12 ≤ log (Cut.low N) := by
    unfold ordinary at hb
    linarith only [hL,hb]
  have hcut : 1200 < Cut.low N := by
    have hp : 0 < (Cut.low N : ℝ) := by exact_mod_cast (show 0 < Cut.low N by omega)
    exact_mod_cast (show (1200:ℝ) < Cut.low N by
      linarith only [hlog,log_le_sub_one_of_pos hp])
  have hm := mertens (by omega : 1 ≤ Cut.low N) hlog
  have hu := (mul_le_mul_of_nonneg_left hb (prod_pos' le_rfl (Cut.low N)).le).trans hm
  rw [le_div_iff₀ hl, R55.small_eq hn]
  unfold ordinary at hu
  linarith only [mul_le_mul_of_nonneg_right (normalize hN he hcut) hl.le,
    mul_le_mul_of_nonneg_right hu hc,hc]

theorem density : ∀ᶠ N : ℕ in atTop, Even N →
    Q11.density (small N ordinary) ≤ 13 * CN N / log N := by
  filter_upwards [eventually_ge_atTop threshold] with N hn he
  exact (density_1292 hn he).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by norm_num) (Sector.cn N).le))
    (log_natCast_nonneg N))

end Article169.BL02
