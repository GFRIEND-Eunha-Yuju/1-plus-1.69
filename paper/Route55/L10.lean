import Article169.G10
import Article169.J02
import Article169.X02
import Article169.Y09

/-! A lower bound for the reciprocal Mertens product by removing large prime
multiples from a longer harmonic sum. The twin-prime tail is bounded separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.BL10
open Finset Real Sift

variable {N q n p : ℕ}

private theorem smooth (q : ℕ) (t : Finset ℕ) (ht : ∀ m ∈ t, 0 < m ∧ m.primeFactors ⊆ q.primesLE) :
    ∑ m ∈ t, (m:ℝ)⁻¹ ≤ ∏ p ∈ q.primesLE, X02.factor p := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m:ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf q.primesLE).2
  rw [filter_true_of_mem (fun _ hp => Nat.prime_of_mem_primesLE hp)] at h
  have hmem : ∀ m ∈ t, m ∈ Nat.factoredNumbers q.primesLE := fun m hm =>
    Nat.mem_factoredNumbers_of_primeFactors_subset (ht m hm).1.ne' (ht m hm).2
  rw [← sum_subtype_of_mem (fun m : ℕ => (m:ℝ)⁻¹) hmem]
  exact sum_le_hasSum _ (fun m _ => by change 0 ≤ (m.val:ℝ)⁻¹; positivity) h

private theorem multiples (hp : p ∈ n.primesLE) :
    (∑ m ∈ Icc 1 n, if p ∣ m then (m:ℝ)⁻¹ else 0) ≤
      (1 + log n) * (1 / ((p:ℝ)-1)) - log p / ((p:ℝ)-1) := by
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hd : 1 ≤ n/p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa)
  have hm : log (n/p : ℕ) ≤ log n - log p := by
    rw [← log_div (by exact_mod_cast (hpr.pos.trans_le hle).ne') hp0.ne']
    apply log_le_log (by exact_mod_cast hd)
    rw [le_div_iff₀ hp0]
    exact_mod_cast Nat.div_mul_le_self n p
  let t := (Icc 1 n).filter (fun m => p ∣ m)
  have recov (m : ℕ) (h : m ∈ t) : m/p*p = m := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun m => m/p) (↑t : Set ℕ) := by
    intro a ha b hb e
    exact (recov a ha).symm.trans ((congrArg (· * p) e).trans (recov b hb))
  have sub : t.image (fun m => m/p) ⊆ Icc 1 (n/p) := by
    intro a ha
    obtain ⟨m, h, rfl⟩ := mem_image.mp ha
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (mem_filter.mp h).2) hpr.pos,
      Nat.div_le_div_right hu⟩
  rw [← sum_filter]
  calc
    _ = (∑ a ∈ t.image (fun m => m/p), (a:ℝ)⁻¹) / p := by
      rw [sum_image inj, sum_div]
      refine sum_congr rfl fun m h => ?_
      rw [div_eq_mul_inv, ← mul_inv, ← Nat.cast_mul, recov m h]
    _ ≤ (1 + log (n/p : ℕ)) / p := div_le_div_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
        (Y09.harmonic_bound _)) hp0.le
    _ ≤ (1 + log (n/p : ℕ)) / ((p:ℝ)-1) := div_le_div_of_nonneg_left
      (add_nonneg zero_le_one (log_nonneg (by exact_mod_cast hd)))
      (sub_pos.mpr hp1) (sub_le_self _ zero_le_one)
    _ ≤ _ := by
      rw [mul_one_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hm]) (sub_pos.mpr hp1).le

/-- A unit budget for the reciprocal prime sum pays for all discarded multiples. -/
theorem mertens (hq : 2 ≤ q) (hqn : q ≤ n)
    (h : (∑ p ∈ n.primesLE \ q.primesLE, 1 / ((p:ℝ)-1)) ≤ 1) :
    log n - log q - 6.78 ≤ ∏ p ∈ q.primesLE, X02.factor p := by
  let P := n.primesLE \ q.primesLE
  let t := (Icc 1 n).filter fun m => m.primeFactors ⊆ q.primesLE
  have ht := smooth q t fun m hm =>
    ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩
  have hl : log n ≤ ∑ m ∈ Icc 1 n, (m:ℝ)⁻¹ := by
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine (log_le_log hn (le_add_of_nonneg_right zero_le_one)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one] using
      log_add_one_le_harmonic n
  have hu : log n ≤ (∑ m ∈ t, (m:ℝ)⁻¹) +
      ∑ p ∈ P, ∑ m ∈ Icc 1 n, if p ∣ m then (m:ℝ)⁻¹ else 0 := by
    unfold t
    rw [sum_filter, sum_comm (s := P), ← sum_add_distrib]
    refine hl.trans (sum_le_sum fun m hm => ?_)
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> positivity)
    next hbad =>
      obtain ⟨p, hp, ho⟩ := Set.not_subset.mp hbad
      obtain ⟨hp', hd, hz⟩ := Nat.mem_primeFactors.mp hp
      have hpn : p ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans (mem_Icc.mp hm).2
      have hP : p ∈ P := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hp'⟩, ho⟩
      rw [zero_add]
      exact le_trans (by rw [ite_eq_left hd] : (m:ℝ)⁻¹ ≤ if p ∣ m then (m:ℝ)⁻¹ else 0)
        (single_le_sum (f := fun a => if a ∣ m then (m:ℝ)⁻¹ else 0)
          (fun _ _ => by split <;> positivity) hP)
  have hs := sum_le_sum (s := P) fun p hp => multiples (mem_sdiff.mp hp).1
  rw [sum_sub_distrib, ← mul_sum, sum_sdiff_eq_sub (f := fun p : ℕ => log p / ((p:ℝ)-1)) (Nat.primesLE_mono hqn)] at hs
  have hn := hq.trans hqn
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hw := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + log n by positivity)
  have ha := (Window.bracket hq).2
  have hb := (Window.bracket hn).1
  unfold Window.B at ha hb
  unfold P at hu hs
  linarith only [ha, hb, hu, hs, hw, ht]

/-- Use the enlarged cutoff just below the point where the reciprocal budget is one. -/
theorem mertens_ordinary (hn : threshold ≤ N) :
    1.718279 * ordinary * log N ≤ ∏ p ∈ (J02.bound N).primesLE, X02.factor p := by
  let b := 2.71828 * ordinary
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hb : ordinary ≤ b := by norm_num [b, ordinary]
  have hq := J02.two_le_bound hn
  have hqu : J02.bound N ≤ u :=
    Nat.sub_le_sub_right (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hb)) 1
  have hs := G10.prefix_lt hn hb (C := 1) (by
    unfold b ordinary
    linarith only [exp_one_gt_d9])
  rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.low N) = (J02.bound N).primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _] at hs
  refine le_trans ?_ (mertens hq hqu hs.le)
  have hi : 2 ≤ u := hq.trans hqu
  have hu : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hu' : (Cut.z N b : ℝ) ≤ 2*u := by
    exact_mod_cast (show Cut.z N b ≤ 2*u by unfold u at *; omega)
  have hz : (0:ℝ) < Cut.z N b := by
    exact_mod_cast (show 0 < Cut.z N b by unfold u at *; omega)
  have hl := log_le_log hz hu'
  rw [log_mul (by norm_num) hu.ne'] at hl
  have hx := (R51.log_z hn (by norm_num [b, ordinary] : 0.01 ≤ b)).1
  have hy := J02.log_bound_le hn
  unfold b at hx hl
  unfold ordinary at hx hy hl ⊢
  linarith only [hx, hy, hl, log_two_lt_d9, Sector.at_tower hn]

private theorem c_nonneg (hp : 2 < p) : 0 ≤ cFactor p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp)
  exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by linarith)))

private theorem c_le (p : ℕ) : cFactor p ≤ 1 :=
  sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

/-- Telescoping over all integers bounds the loss beyond the last included prime. -/
private theorem tail (s : Finset ℕ) (hs : ∀ p ∈ s, 100000000 < p) :
    (0.99999999:ℝ) ≤ ∏ p ∈ s, cFactor p := by
  have interval (m : ℕ) (hm : 100000000 ≤ m) :
      (∏ p ∈ Icc 100000001 m, cFactor p) = 0.99999999 * ((m:ℝ) / (m-1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Icc_eq_empty_of_lt (by decide : (100000000:ℕ) < 100000001)]
      norm_num
    | succ m hm ih =>
      have h : (100000000:ℝ) ≤ m := by exact_mod_cast hm
      have h0 : 0 < (m:ℝ) := by linarith
      have h1 : 0 < (m:ℝ)-1 := by linarith
      rw [prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      field_simp
      ring
  let m := 100000000 + s.sup id
  have hm : 100000000 ≤ m := Nat.le_add_right _ _
  have sub : s ⊆ Icc 100000001 m := fun p hp =>
    mem_Icc.mpr ⟨hs p hp, (show p ≤ s.sup id from le_sup (f := id) hp).trans (Nat.le_add_left _ _)⟩
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ (f := cFactor) sub
    (fun p hp => c_nonneg (lt_of_lt_of_le (by decide : 2 < 100000001) (mem_Icc.mp hp).1))
    (fun p _ _ => c_le p))
  rw [interval m hm]
  have h : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  exact le_mul_of_one_le_right (by norm_num)
    ((one_le_div (by linarith : 0 < (m:ℝ)-1)).mpr (by linarith))

private theorem odd_spec (hp : p ∈ q.primesLE.erase 2) : 2 < p :=
  (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2).two_le.lt_of_ne (mem_erase.mp hp).1.symm

theorem twin_prefix (hq : 100000000 ≤ q) :
    0.99999999 * (∏ p ∈ q.primesLE.erase 2, cFactor p) ≤ C2 := by
  apply ge_of_tendsto P13.product_converges.hasProd
  refine Filter.Eventually.of_forall fun s => ?_
  let t := s.image (fun p : OddPrime => p.val)
  have ht (p : ℕ) (hp : p ∈ t) : p.Prime ∧ 2 < p := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    exact a.property
  have he : (∏ p ∈ t, cFactor p) = ∏ p ∈ s, cFactor p.val :=
    prod_image (fun _ _ _ _ h => Subtype.ext h)
  rw [← he, ← prod_filter_mul_prod_filter_not t (fun p => p ≤ q) cFactor, mul_comm (0.99999999:ℝ)]
  have sub : t.filter (· ≤ q) ⊆ q.primesLE.erase 2 := by
    intro p hp
    obtain ⟨h, hl⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨(ht p h).2.ne', Nat.mem_primesLE.mpr ⟨hl, (ht p h).1⟩⟩
  exact mul_le_mul (prod_le_prod_of_subset_of_le_one₀ sub
    (fun _ hp => c_nonneg (odd_spec hp)) (fun p _ _ => c_le p))
    (tail _ fun _ hp => hq.trans_lt (not_le.mp (mem_filter.mp hp).2))
    (by norm_num) (prod_nonneg fun p hp => c_nonneg (ht p (mem_filter.mp hp).1).2)

private def correction (p : ℕ) : ℝ := ((p:ℝ)-1) / ((p:ℝ)-2)

/-- The Euler product cancels the ordinary denominators. The prime two contributes
a factor of two, and odd prime divisors of the residue give the correction. -/
theorem euler_identity (he : Even N) (hq : 2 ≤ q) :
    Q11.density (q.primesLE.filter fun p => ¬p ∣ N) * (∏ p ∈ q.primesLE, X02.factor p) =
      2 * ((∏ p ∈ q.primesLE.erase 2, cFactor p) *
        ∏ p ∈ (q.primesLE.erase 2).filter (fun p => p ∣ N), ((p:ℝ)-1) / ((p:ℝ)-2)) := by
  have h2 : 2 ∈ q.primesLE := Nat.mem_primesLE.mpr ⟨hq, Nat.prime_two⟩
  have hset : q.primesLE.filter (fun p => ¬p ∣ N) =
      (q.primesLE.erase 2).filter (fun p => ¬p ∣ N) := by
    ext p
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨fun e => h.2 (e.symm ▸ even_iff_two_dvd.mp he), h.1⟩, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩
  rw [hset, ← mul_prod_erase _ X02.factor h2, show X02.factor 2 = 2 by norm_num [X02.factor],
    mul_left_comm, Q11.density, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg ((2:ℝ) * ·) (prod_congr rfl fun p hp => ?_)
  have h : (2:ℝ) < p := by exact_mod_cast odd_spec hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2' : 0 < (p:ℝ)-2 := by linarith
  have hl : 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p := by field_simp
  rw [X02.factor, hl, cFactor]
  by_cases hd : p ∣ N
  · rw [ite_eq_right (not_not.mpr hd), ite_eq_left hd]
    field_simp
    ring
  · rw [ite_eq_left hd, ite_eq_right hd]
    field_simp
    ring

private theorem correction_bound (hn : 0 < N) (q : ℕ) :
    (∏ p ∈ (q.primesLE.erase 2).filter (fun p => p ∣ N), correction p) ≤
      ∏ p ∈ X02.divisors N, correction p := by
  have sub : (q.primesLE.erase 2).filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE
      (mem_erase.mp hp).2, hd, hn.ne'⟩, odd_spec hp⟩
  have h1 (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ correction p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
  exact prod_le_prod_of_subset_of_one_le₀ sub (fun p hp => zero_le_one.trans (h1 p (sub hp)))
    (fun p hp _ => h1 p hp)

/-- Comparison with the full singular series at any sufficiently large integer cutoff. -/
theorem density_euler (hn : 0 < N) (he : Even N) (hq : 100000000 ≤ q) :
    0.99999999 * (Q11.density (q.primesLE.filter fun p => ¬p ∣ N) *
      (∏ p ∈ q.primesLE, X02.factor p)) ≤ 2 * CN N := by
  rw [euler_identity he (by omega), mul_left_comm, ← mul_assoc (0.99999999:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul (twin_prefix hq) (correction_bound hn q) ?_
    (le_trans (by norm_num) P13.c2.le)
  refine prod_nonneg fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast odd_spec (mem_filter.mp hp).1
  exact div_nonneg (by linarith) (by linarith)

theorem density_sharp (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 13.37385 * CN N / log N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hp : (0:ℝ) < N := by exact_mod_cast hn'
  have hq : 100000000 ≤ J02.bound N := by
    rw [J02.le_bound_iff hn, rpow_def_of_pos hp, mul_comm]
    exact lt_of_lt_of_le (by norm_num; linarith only [Sector.at_tower hn]) (Moment.large hn)
  have h := density_euler hn' he hq
  rw [← J02.small_eq hn] at h
  have hu := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mertens_ordinary hn) (positive_density he ordinary).le)
    (by norm_num : (0:ℝ) ≤ 0.99999999)).trans h
  rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
  unfold ordinary at hu ⊢
  linarith only [hu, Sector.cn N]

/-- The rounded ordinary density budget. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 14 * CN N / log N := by
  have h := density_sharp hn he
  rw [mul_div_assoc] at h ⊢
  linarith only [h, positive_density he ordinary]

end Article169.BL10
