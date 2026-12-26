import Article169.M50

/-! The pooled slope-one test with a larger modulus limit and a finite density bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.M68
open Finset Real Sift Selberg Y15
variable {N : ℕ}

private def front : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

/-- A rational tangent bound after placing the fourth power in a dyadic interval. -/
private def bound (p : ℕ) : ℚ :=
  let j := Nat.log 2 (p^4)
  (j * (693148/1000000 : ℚ) + (p:ℚ)^4 / 2^j - 1) / 4

private theorem log_bound {p : ℕ} (hp : p.Prime) : log p ≤ (bound p : ℝ) := by
  let j := Nat.log 2 (p^4)
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h := log_le_sub_one_of_pos (show 0 < (p:ℝ)^4 / 2^j by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat] at h
  have h2 : log 2 ≤ 693148/1000000 := by linarith only [log_two_lt_d9]
  unfold bound
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)]

theorem initial :
    Window.B 101 ≤ 4.19 ∧ Q11.density ((101:ℕ).primesLE.erase 2) ≤ 0.15756 := by
  have hf : (101:ℕ).primesLE = (2 :: front).toFinset := by decide +kernel
  have ho : (101:ℕ).primesLE.erase 2 = front.toFinset := by decide +kernel
  have h : ((2 :: front).map fun p : ℕ => bound p / ((p:ℚ) - 1)).sum ≤ (419/100 : ℚ) :=
    by decide +kernel
  constructor
  · unfold Window.B
    calc
      _ ≤ ∑ p ∈ (101:ℕ).primesLE, (bound p : ℝ) / ((p:ℝ)-1) := by
        refine sum_le_sum fun p hp => ?_
        have hpr := Nat.prime_of_mem_primesLE hp
        exact div_le_div_of_nonneg_right (log_bound hpr)
          (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))
      _ ≤ _ := by
        rw [hf, List.sum_toFinset _ (show (2 :: front).Nodup by decide)]
        have hc := (Rat.cast_le (K := ℝ)).mpr h
        rw [Rat.cast_list_sum, List.map_map] at hc
        norm_num only [Function.comp_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
          Rat.cast_one, Rat.cast_ofNat] at hc
        exact hc.trans (by norm_num)
  · rw [Q11.density, ho, List.prod_toFinset _ (show front.Nodup by decide)]
    norm_num [front, List.prod_cons]

def odd (z : ℕ) := (primes z).erase 2

/-- The density at the strict cutoff is at most 82 divided by log N. -/
theorem density_bound (hn : threshold ≤ N) :
    Q11.density (odd (Early.cutoff N)) * log N ≤ 82 := by
  let z := Early.cutoff N
  let m := z - 1
  have hz : 3 ≤ z := K14.three_le_z hn
  have hl : 0.01 * log N ≤ log z := (K14.log_z hn).1
  have hm : (m:ℝ) ≥ 1 := by exact_mod_cast (show 1 ≤ m by unfold m; omega)
  have hzm : (z:ℝ) ≤ 2 * m := by exact_mod_cast (show z ≤ 2*m by unfold m; omega)
  have hlog := log_le_log (by exact_mod_cast (show 0 < z by omega) : (0:ℝ) < z) hzm
  rw [log_mul (by norm_num) (by linarith only [hm])] at hlog
  have hL := Sector.at_tower hn
  have hml : 0.009999 * log N ≤ log m := by linarith only [hl,hL,hlog,log_two_lt_d9]
  have h101 : 101 ≤ m := by
    have := log_le_sub_one_of_pos (show 0 < (m:ℝ) by linarith only [hm])
    exact_mod_cast (show (101:ℝ) ≤ m by linarith only [this,hml,hL])
  have he : odd z = (101:ℕ).primesLE.erase 2 ∪ (m.primesLE \ (101:ℕ).primesLE) := by
    ext p
    simp only [odd, primes, mem_erase, mem_filter, mem_range, mem_union, mem_sdiff,
      Nat.mem_primesLE]
    unfold m at *
    grind
  have hd : Disjoint ((101:ℕ).primesLE.erase 2) (m.primesLE \ (101:ℕ).primesLE) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_of_mem_erase h)
  have eq : Q11.density (odd z) = Q11.density ((101:ℕ).primesLE.erase 2) * Window.V 101 m := by
    rw [he, Window.V, Q11.density, Q11.density, Q11.density, prod_union hd]
  have hw := (Window.weighted (by decide : 2 ≤ 101) h101).2
  have hv := Window.V_nonneg 101 m
  have hu : Window.V 101 m * log N ≤ 520 := by
    linarith only [hw, initial.1, mul_le_mul_of_nonneg_left
      (hml.trans (sub_le_iff_le_add.mp (Window.bracket (by omega : 2 ≤ m)).1)) hv]
  change Q11.density (odd z) * log N ≤ _
  rw [eq, mul_assoc]
  exact (mul_le_mul initial.2 hu (mul_nonneg hv (by linarith only [hL]))
    (by norm_num)).trans (by norm_num)

/-- At odd primes the square of the one-class density leaves just the twin factor. -/
private theorem cancel (N p : ℕ) (hp : 2 < p) :
    (if p ∣ N then ((p:ℝ)-1)/(p-2) else 1) * (1-a N p)⁻¹ *
      (1 - 1 / ((p:ℝ)-1))^2 = cFactor p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  unfold a cFactor
  by_cases hd : p ∣ N <;> simp only [hd, ↓reduceIte] <;>
    rw [show (1:ℝ) - 1/((p:ℝ)-1) = ((p:ℝ)-2)/(p-1) by field_simp; ring]
  · rw [show (1:ℝ) - 1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
    field_simp
    ring
  · rw [show (1:ℝ) - 2/(p:ℝ) = ((p:ℝ)-2)/p by field_simp]
    field_simp
    ring

/-- Keep the finite twin factors in the normalization of the full Selberg mass. -/
theorem product_lower (hN : 0 < N) (he : Even N) {z : ℕ} (hz : 3 ≤ z) :
    0.845 ≤ CN N * K13.A N z * Q11.density (odd z)^2 := by
  let s := odd z
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h, lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  let f := fun p : ℕ => ((p:ℝ)-1)/(p-2)
  have sub : s.filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p h).1, hd, hN.ne'⟩, (hs p h).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hcorr := prod_le_prod_of_subset_of_one_le₀ sub
    (fun p hp => zero_le_one.trans (hf p (sub hp))) (fun p hp _ => hf p hp)
  have hC : 0.65 ≤ C2 := by linarith only [P13.c2]
  have hn : C2 * (∏ p ∈ s with p ∣ N, f p) ≤ CN N :=
    mul_le_mul_of_nonneg_left hcorr (by linarith only [hC])
  have hA : 0 ≤ K13.A N z := prod_nonneg fun p hp =>
    inv_nonneg.mpr (sub_nonneg.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn hA) (sq_nonneg _))
  have htwo : 2 ∈ primes z := mem_filter.mpr ⟨mem_range.mpr hz, Nat.prime_two⟩
  have heq : K13.A N z = 2 * ∏ p ∈ s, (1-a N p)⁻¹ := by
    rw [K13.A, ← mul_prod_erase _ _ htwo,
      show (1-a N 2)⁻¹ = 2 by norm_num [a, even_iff_two_dvd.mp he]]
    rfl
  have hid : (∏ p ∈ s with p ∣ N, f p) * (∏ p ∈ s, (1-a N p)⁻¹) *
      Q11.density s ^ 2 = ∏ p ∈ s, cFactor p := by
    rw [prod_filter, Q11.density, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => cancel N p (hs p hp).2
  rw [heq]
  have hc := hC.trans (Moment.finite_ge_c2 s hs)
  calc
    _ ≤ 2 * (C2 * ∏ p ∈ s, cFactor p) := by
      linarith only [mul_le_mul hC hc (by norm_num) (by linarith only [hC])]
    _ = _ := by rw [← hid]; change _ = _ * Q11.density s ^ 2; ring

/-- The first moment uses the prime sum with denominator p minus one. -/
theorem first (N : ℕ) {z : ℕ} (hz : 2 ≤ z) : K13.L N z ≤ 2 * (log z + 4.78) := by
  have sub : primes z ⊆ z.primesLE := fun _ h =>
    Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp h).1).le, (mem_filter.mp h).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Window.bracket hz).2 (by norm_num))
  unfold Window.B K13.L
  rw [mul_sum]
  refine (sum_le_sum (s := primes z) (g := fun p : ℕ => 2 * (log p / ((p:ℝ)-1))) ?_).trans
    (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have ha : a N p ≤ 2 / ((p:ℝ)-1) := by
      rw [a, div_le_div_iff₀ (by linarith) (by linarith)]
      split <;> linarith
    exact (mul_le_mul_of_nonneg_left ha (log_nonneg h.le)).trans_eq (by ring)
  · intro p hp _
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg h.le) (by linarith))

/-- Only one full interval is charged at slope one. -/
def limit (N : ℕ) := ⌊(N:ℝ) ^ (0.49:ℝ)⌋₊

theorem limit_bounds (hn : threshold ≤ N) :
    2 ≤ limit N ∧ 0.489 * log N ≤ log (limit N) ∧ log (limit N) ≤ 0.49 * log N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hd : 2 ≤ limit N := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, rpow_def_of_pos hN]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have hd' : (2:ℝ) ≤ limit N := by exact_mod_cast hd
  have hp : (0:ℝ) < limit N := by linarith only [hd']
  have hu : (N:ℝ) ^ (0.49:ℝ) ≤ 2 * limit N := by
    unfold limit at hd' ⊢
    linarith only [Nat.lt_floor_add_one ((N:ℝ) ^ (0.49:ℝ)), hd']
  have h₁ := log_le_log (rpow_pos_of_pos hN _) hu
  have h₂ := log_le_log hp (Nat.floor_le (rpow_pos_of_pos hN (0.49:ℝ)).le)
  rw [log_rpow hN, log_mul (by norm_num) hp.ne'] at h₁
  rw [log_rpow hN] at h₂
  exact ⟨hd, by linarith only [h₁, hl, log_two_lt_d9], h₂⟩

theorem endpoint (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    Selberg.norm N (limit N) z ^ 2 ≤ H N / 10^100 := by
  obtain ⟨hd,hl,hu⟩ := limit_bounds hn
  have hL := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd' : 0 < (limit N:ℝ) := by exact_mod_cast (by omega : 0 < limit N)
  have h : Selberg.norm N (limit N) z ≤ (limit N:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (show log (limit N) ≤ log N by linarith only [hu,hp]) 1) hd'.le)
    refine le_trans ?_ (Y09.aggregate (D := limit N) (T := family z (limit N))
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  refine (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) h 2).trans ?_
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hd'.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul (by norm_num) hN.ne']
  norm_num only [Nat.cast_ofNat]
  have h₀ := log_le_sub_one_of_pos (show 0 < ((65:ℝ)/100)⁻¹ by norm_num)
  rw [log_inv] at h₀
  linarith only [hu, hL, h₀, Sector.log_cut hL, log_le_log hp (show log N ≤ 1 + log N by linarith),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- The enlarged support retains at least 95.9 percent of the Euler mass. -/
theorem retained (hn : threshold ≤ N) (he : Even N) :
    0.959 * K13.A N (Early.cutoff N) ≤ G N (Early.cutoff N) (limit N) := by
  obtain ⟨hd,hl,_⟩ := limit_bounds hn
  have hL := Sector.at_tower hn
  have hp : 0 < log (limit N) := by linarith only [hL,hl]
  have hz : 3 ≤ Early.cutoff N := K14.three_le_z hn
  have hu : log (Early.cutoff N) ≤ 0.01 * log N + 1 := (K14.log_z hn).2
  have ha : 0 ≤ K13.A N (Early.cutoff N) := prod_nonneg fun p h =>
    inv_nonneg.mpr (sub_nonneg.mpr (a_mem_Ioo he (mem_filter.mp h).2).2.le)
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) (K13.G_lower he hd _)
  rw [le_sub_comm, div_le_iff₀ hp]
  linarith only [first N (show 2 ≤ Early.cutoff N by omega), hu, hl, hL]

theorem mass (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 8299 * CN N * G N (Early.cutoff N) (limit N) := by
  have hz : 3 ≤ Early.cutoff N := K14.three_le_z hn
  have hN := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have ha : 0 ≤ K13.A N (Early.cutoff N) := prod_nonneg fun p h =>
    inv_nonneg.mpr (sub_nonneg.mpr (a_mem_Ioo he (mem_filter.mp h).2).2.le)
  have hd := Q11.density_nonneg (odd (Early.cutoff N)) fun _ h =>
    (mem_filter.mp (mem_of_mem_erase h)).2
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  have hs := pow_le_pow_left₀ (mul_nonneg hd hl) (density_bound hn) 2
  rw [mul_pow] at hs
  linarith only [mul_le_mul_of_nonneg_right (product_lower hN he hz) (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hc ha),
    mul_le_mul_of_nonneg_left (retained hn he) hc, mul_nonneg hc ha]

theorem main_term (hn : threshold ≤ N) (he : Even N) :
    (N:ℝ) / G N (Early.cutoff N) (limit N) ≤ 8299 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd : 1 ≤ limit N := le_trans (by decide) (limit_bounds hn).1
  rw [H, ← mul_div_assoc, div_le_div_iff₀ (G_pos he hd _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (mass hn he) (Nat.cast_nonneg N)]

/-- The same pooled count as in Early, with both endpoint costs included. -/
theorem total_upper (hn : threshold ≤ N) (he : Even N) :
    Early.total N ≤ 8300 * H N := by
  have hd : 1 ≤ limit N := le_trans (by decide) (limit_bounds hn).1
  rw [Early.total_eq hn]
  refine (K05.base_le N (Early.cutoff N) (plan he hd _)).trans
    ((add_le_add le_rfl (K06.test_le he hd _)).trans ?_)
  have hz : (Early.cutoff N:ℝ) ≤ H N / 10^100 := K14.z_le hn
  linarith only [hz, endpoint hn he (Early.cutoff N), main_term hn he, P13.hpos (above hn)]

/-- Propagate the improved count to the absolute late error. -/
theorem variation (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ Early.late N, |Early.delta N q| ≤ 257300 * H N := by
  have hz : 3 ≤ Early.cutoff N := K14.three_le_z hn
  have hl : (1:ℝ)/100 * log N ≤ log (Early.cutoff N) := by
    rw [show (1:ℝ)/100 = 0.01 by norm_num]
    exact (K14.log_z hn).1
  have h := K07.late_sum hn (show 2 ≤ Early.cutoff N by omega) hl
  have ht : 0 ≤ Early.total N := by rw [Early.total_eq hn]; positivity
  refine (K04.late_error N _ (Early.cutoff N) (is_prime N ordinary)).trans ?_
  change (1 + _) * Early.total N ≤ _
  linarith only [mul_le_mul_of_nonneg_right h ht, total_upper hn he]

end Article169.M68
