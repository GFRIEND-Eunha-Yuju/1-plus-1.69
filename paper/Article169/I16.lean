import Article169.Separated

/-! Boundary identities and upper bounds for the one-residue Selberg deficit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open scoped Classical

namespace Article169.I16
open Separated Finset Real Sift Y05 Z13 G19

variable {N D q r : ℕ} {s : Finset ℕ}

private theorem prime (hq : q ∈ early N) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2

private theorem rate (he : Even N) (hq : q ∈ early N) : 0 < a q ∧ a q < 1 := by
  have h : (2 : ℝ) < q := by
    exact_mod_cast (prime hq).two_le.lt_of_ne
      (fun e => (mem_filter.mp hq).2 (e ▸ even_iff_two_dvd.mp he))
  unfold a
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem pos (he : Even N) (hs : s ∈ support N D) : 0 < g a s :=
  g_pos fun _ hp => rate he ((mem_filter.mp hs).2 hp)

theorem G_pos (he : Even N) (hd : 1 ≤ D) : 0 < G (support N D) :=
  mass_pos (mem_filter.mpr ⟨Y15.empty_mem _ hd, empty_subset _⟩)
    fun _ hs _ hp => rate he ((mem_filter.mp hs).2 hp)

/-- Weight the missing extensions by any signed function of the marked prime. -/
theorem mixed_tail (he : Even N) (hd : 1 ≤ D) (w : ℕ → ℝ) :
    G (support N D) * (∑ q ∈ early N, w q * a q) -
      (∑ s ∈ support N D, (∑ q ∈ s, w q) * g a s) =
    ∑ q ∈ early N, w q * a q * (∑ s ∈ F19.edge (support N D) q, g a s) := by
  have hG := G_pos he hd
  have h (q : ℕ) (hq : q ∈ early N) :
      a q * (∑ s ∈ F19.edge (support N D) q, g a s) =
      a q * G (support N D) - ∑ s ∈ support N D with q ∈ s, g a s :=
    (div_left_inj₀ (pow_ne_zero 2 hG.ne')).mp (energy_eq he hq D)
  have hs : (∑ s ∈ support N D, (∑ q ∈ s, w q) * g a s) =
      ∑ q ∈ early N, w q * ∑ s ∈ support N D with q ∈ s, g a s := by
    simp only [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm (s := early N)]
    refine sum_congr rfl fun s hs => ?_
    have hf : (early N).filter (· ∈ s) = s := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp hs).2 h))
    rw [← sum_filter, hf, sum_mul]
  rw [hs, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [mul_assoc (w q), h q hq]
  ring

/-- The edge sum carries exactly one factor of the normalizing mass. -/
theorem deficit_eq (he : Even N) (hd : 1 ≤ D) :
    G (support N D) * deficit N D =
      ∑ q ∈ early N, a q * (∑ s ∈ F19.edge (support N D) q, g a s) := by
  rw [deficit, mul_sub, mul_div_cancel₀ _ (G_pos he hd).ne']
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
    mixed_tail he hd (fun _ => 1)

/-- The logarithmic deficit is the loss of the first moment of the log modulus. -/
theorem log_tail (he : Even N) (hd : 1 ≤ D) :
    G (support N D) * (∑ q ∈ early N, log q * a q) -
      (∑ s ∈ support N D, log (modulus s) * g a s) =
    ∑ q ∈ early N, log q * a q * (∑ s ∈ F19.edge (support N D) q, g a s) := by
  rw [← mixed_tail he hd (fun q => log q)]
  congr 1
  exact sum_congr rfl fun s hs => by
    rw [K13.log_modulus (mem_powerset.mpr (Y15.allowed (mem_filter.mp hs).1))]

/-- Mass of the half-open interval D/r < modulus ≤ D. -/
def topMass (N D r : ℕ) := ∑ s ∈ support N D with D < r * modulus s, g a s

theorem topMass_eq (N D : ℕ) (hr : 1 ≤ r) :
    topMass N D r = G (support N D) - G (support N (D/r)) := by
  have hf : (support N D).filter (fun s => ¬D < r * modulus s) = support N (D/r) := by
    ext s
    simp only [support, mem_filter, Y15.mem_family, not_lt, Nat.le_div_iff_mul_le hr]
    rw [Nat.mul_comm (modulus s) r]
    have := Nat.le_mul_of_pos_left (modulus s) hr
    grind
  rw [topMass, ← hf, eq_sub_iff_add_eq]
  exact sum_filter_add_sum_filter_not _ _ _

theorem edge_le_top (he : Even N) (hq : q ∈ early N) (hqr : q ≤ r) :
    (∑ s ∈ F19.edge (support N D) q, g a s) ≤ topMass N D r := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun s hs _ => (pos he (mem_filter.mp hs).1).le)
  intro s hs
  obtain ⟨hs, _, ht⟩ := (edge_iff hq).mp hs
  exact mem_filter.mpr ⟨hs, ht.trans_le (Nat.mul_le_mul_right _ hqr)⟩

private theorem early_le (hq : q ∈ early N) : q ≤ Cut.low N :=
  (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1).le

theorem early_log_le (hz : 2 ≤ Cut.low N) :
    (∑ q ∈ early N, log q * a q) ≤ log (Cut.low N) + 4.78 := by
  simp only [a, mul_one_div]
  refine le_trans ?_ (Window.bracket hz).2
  refine sum_le_sum_of_subset_of_nonneg
    (fun _ h => Nat.mem_primesLE.mpr ⟨early_le h, prime h⟩) ?_
  intro p hp _
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  exact div_nonneg (log_nonneg h.le) (sub_nonneg.mpr h.le)

/-- One common top interval controls the full logarithmic loss. -/
theorem log_tail_le (he : Even N) (hd : 1 ≤ D) (hz : 2 ≤ Cut.low N) :
    G (support N D) * (∑ q ∈ early N, log q * a q) -
      (∑ s ∈ support N D, log (modulus s) * g a s) ≤
    (log (Cut.low N) + 4.78) *
      (G (support N D) - G (support N (D / Cut.low N))) := by
  rw [log_tail he hd, ← topMass_eq N D (by omega : 1 ≤ Cut.low N)]
  have ht : 0 ≤ topMass N D (Cut.low N) :=
    sum_nonneg fun _ h => (pos he (mem_filter.mp h).1).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (early_log_le hz) ht)
  rw [sum_mul]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (edge_le_top he hq (early_le hq))
    (mul_nonneg (log_nonneg (by exact_mod_cast (prime hq).one_le)) (rate he hq).1.le)

/-- A uniform bound per unit log width transfers directly to the unweighted deficit. -/
theorem deficit_le_of_top (he : Even N) (hd : 1 ≤ D) (hz : 2 ≤ Cut.low N)
    {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ q ∈ early N, topMass N D q ≤ B * log q) :
    deficit N D ≤ B * (log (Cut.low N) + 4.78) / G (support N D) := by
  rw [le_div_iff₀' (G_pos he hd), deficit_eq he hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (early_log_le hz) hb)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_left ((edge_le_top he hq le_rfl).trans (hu q hq))
    (rate he hq).1.le).trans_eq ?_
  ring

/-- The local odds differ from the usual prime kernel by a summable correction. -/
private theorem window (he : Even N) (hr : 1 ≤ r) (m : ℕ) :
    (∑ p ∈ early N with p ≤ m ∧ m < r*p, log p * (a p / (1-a p))) ≤ log r + 14 := by
  let u := (early N).filter fun p => p ≤ m ∧ m < r*p
  have hR : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
  by_cases hu : u.Nonempty
  · obtain ⟨p, hp⟩ := hu
    have hm := (prime (mem_filter.mp hp).1).two_le.trans (mem_filter.mp hp).2.1
    have sub : u ⊆ m.primesLE \ (m/r).primesLE := by
      intro q hq
      obtain ⟨hq,h₁,h₂⟩ := mem_filter.mp hq
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h₁, prime hq⟩, fun h => h₂.not_ge ?_⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hr).mp (Nat.le_of_mem_primesLE h)
    have base : (∑ p ∈ u, log p / ((p : ℝ)-1)) ≤ log r + 7 := by
      refine (sum_le_sum_of_subset_of_nonneg sub (by
        intro q hq _
        have h : (1 : ℝ) ≤ q := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
        exact div_nonneg (log_nonneg h) (sub_nonneg.mpr h))).trans ?_
      rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self m r))]
      change Window.B m - Window.B (m/r) ≤ _
      have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
      have hx : m < (m/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
      by_cases h : 2 ≤ m/r
      · have hq : 0 < ((m/r : ℕ) : ℝ) := by exact_mod_cast (show 0 < m/r by omega)
        have hu' : (m : ℝ) ≤ 2 * ((m/r : ℕ) : ℝ) * r := by
          exact_mod_cast hx.le.trans (Nat.mul_le_mul_right r (show m/r+1 ≤ 2*(m/r) by omega))
        have hl := log_le_log hm' hu'
        rw [log_mul (by positivity) hr'.ne', log_mul (by norm_num) hq.ne'] at hl
        linarith only [hl, log_two_lt_d9, (Window.bracket hm).2, (Window.bracket h).1]
      · have hu' : (m : ℝ) ≤ 2 * r := by
          exact_mod_cast hx.le.trans (Nat.mul_le_mul_right r (show m/r+1 ≤ 2 by omega))
        have hl := log_le_log hm' hu'
        rw [log_mul (by norm_num) hr'.ne'] at hl
        have hb : 0 ≤ Window.B (m/r) := by
          refine sum_nonneg fun q hq => ?_
          have hh : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le
          exact div_nonneg (log_nonneg hh) (sub_nonneg.mpr hh)
        linarith only [hl, log_two_lt_d9, (Window.bracket hm).2, hb]
    let gap (p : ℕ) := log p / ((p : ℝ)-1) - log p / ((p : ℝ)+1)
    have herr : ∑ p ∈ u, gap p ≤ 2 * (log 2 + 1) := by
      have hsub : u ⊆ m.primesLE := sub.trans sdiff_subset
      refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
      · intro p hp _
        have hh : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg hh.le)
          (by linarith) (by linarith))
      · unfold gap
        rw [sum_sub_distrib]
        exact Z03.kernel_gap hm
    have hsum : (∑ p ∈ u, log p * (a p / (1-a p))) ≤
        (∑ p ∈ u, log p / ((p : ℝ)-1)) + 2 * ∑ p ∈ u, gap p := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have ha := (rate he (mem_filter.mp hp).1).2
      have h1 : 0 < (p : ℝ)-1 := sub_pos.mpr
        (by exact_mod_cast (prime (mem_filter.mp hp).1).one_lt)
      have h2 : (2 : ℝ) < p := by
        unfold a at ha
        linarith only [(div_lt_one h1).mp ha]
      have h3 : (3 : ℝ) ≤ p := by
        exact_mod_cast Nat.succ_le_of_lt (show 2 < p by exact_mod_cast h2)
      have h0 : 0 < (p : ℝ)-2 := by linarith
      have eq : a p / (1-a p) = 1 / ((p : ℝ)-2) := by
        unfold a
        rw [show 1 - 1/((p:ℝ)-1) = ((p:ℝ)-2)/(p-1) by field_simp; ring,
          div_div_div_cancel_right₀ h1.ne']
      rw [eq]
      unfold gap
      have hlog := log_nonneg (show (1 : ℝ) ≤ p by linarith)
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr h3) hlog]
    exact hsum.trans (by linarith only [base, herr, log_two_lt_d9])
  · change (∑ p ∈ u, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hu, sum_empty]
    linarith

private theorem modulus_pos (hs : s ∈ support N D) : 0 < modulus s :=
  prod_pos fun _ h => (prime ((mem_filter.mp hs).2 h)).pos

/-- Removing one prime from a modulus in the top interval restricts that
prime to a multiplicative interval of the same width. -/
private theorem remove_prime (he : Even N) (hq : q ∈ early N) (D r : ℕ) :
    (∑ s ∈ (support N D).filter (fun s => D < r * modulus s) with q ∈ s,
      log q * g a s) ≤
    ∑ t ∈ support N D, if q ≤ D / modulus t ∧ D / modulus t < r*q then
      log q * (a q / (1-a q)) * g a t else 0 := by
  let U := ((support N D).filter (fun s => D < r * modulus s)).filter fun s => q ∈ s
  let f := fun s : Finset ℕ => s.erase q
  have hi : Set.InjOn f ↑U := by
    intro s hs t ht e
    simpa only [f, insert_erase (mem_filter.mp hs).2, insert_erase (mem_filter.mp ht).2]
      using congrArg (insert q) e
  have sub : U.image f ⊆ (support N D).filter
      (fun t => q ≤ D / modulus t ∧ D / modulus t < r*q) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨hs, hq'⟩ := mem_filter.mp hs
    obtain ⟨hs, htop⟩ := mem_filter.mp hs
    obtain ⟨hy, ha⟩ := mem_filter.mp hs
    have ht : f s ∈ support N D := mem_filter.mpr
      ⟨Y15.downward _ _ s hy _ (erase_subset q s), (erase_subset q s).trans ha⟩
    have hmod : q * modulus (f s) = modulus s := mul_prod_erase s (fun x => x) hq'
    have hm := modulus_pos ht
    refine mem_filter.mpr ⟨ht, (Nat.le_div_iff_mul_le hm).mpr ?_,
      (Nat.div_lt_iff_lt_mul hm).mpr ?_⟩
    · exact hmod.trans_le (Y15.mem_family.mp hy).2
    · rwa [mul_assoc, hmod]
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_image hi]
    refine le_of_eq (sum_congr rfl fun s hs => ?_)
    have h : g a s = a q / (1-a q) * g a (f s) :=
      (mul_prod_erase s (fun p => a p / (1-a p)) (mem_filter.mp hs).2).symm
    rw [h, mul_assoc]
  · intro t ht _
    exact mul_nonneg (mul_nonneg (log_nonneg (by exact_mod_cast (prime hq).one_le))
      (div_nonneg (rate he hq).1.le (sub_nonneg.mpr (rate he hq).2.le)))
      (pos he (mem_filter.mp ht).1).le

/-- Uniform bound for the mass near the cutoff, with no distribution hypothesis. -/
theorem topMass_bound (he : Even N) (hd : 1 ≤ D) (hr : 1 ≤ r) :
    (log D - log r) * topMass N D r ≤ (log r + 14) * G (support N D) := by
  let U := (support N D).filter fun s => D < r * modulus s
  have sub : U ⊆ support N D := filter_subset _ _
  have h (s : Finset ℕ) (hs : s ∈ U) :
      (log D - log r) * g a s ≤ ∑ q ∈ early N, if q ∈ s then log q * g a s else 0 := by
    have hf : (early N).filter (· ∈ s) = s := by
      ext q
      exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp (sub hs)).2 h))
    rw [← sum_filter, hf, ← sum_mul, ← K13.log_modulus
      (mem_powerset.mpr (Y15.allowed (mem_filter.mp (sub hs)).1))]
    have hl := log_lt_log (by exact_mod_cast hd : (0 : ℝ) < D)
      (show (D : ℝ) < r * (modulus s : ℝ) by exact_mod_cast (mem_filter.mp hs).2)
    rw [log_mul (by exact_mod_cast (show r ≠ 0 by omega))
      (by exact_mod_cast (modulus_pos (sub hs)).ne')] at hl
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (pos he (sub hs)).le
  rw [topMass, mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  simp_rw [← sum_filter]
  refine (sum_le_sum fun q hq => remove_prime he hq D r).trans ?_
  rw [sum_comm, G, mass, mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [← sum_filter, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (window he hr _) (pos he hs).le

/-- The mixed tail is small when the level exceeds the largest sieving prime. -/
theorem deficit_bound (he : Even N) (hd : 1 ≤ D) (hz : 2 ≤ Cut.low N)
    (hD : log (Cut.low N) ≤ log D) :
    (log D - log (Cut.low N)) * deficit N D ≤
      log (Cut.low N) + 4.78 + 14 * ∑ q ∈ early N, a q := by
  have hg := G_pos he hd
  apply le_of_mul_le_mul_right _ hg
  rw [mul_comm _ (G _), mul_left_comm, deficit_eq he hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_le_add_left (early_log_le hz) (14 * ∑ q ∈ early N, a q)) hg.le)
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun q hq => ?_
  have hq1 := (prime hq).one_le
  have hu := log_le_log (show (0 : ℝ) < q by exact_mod_cast (prime hq).pos)
    (Nat.cast_le.mpr (early_le hq))
  have h := (mul_le_mul (sub_le_sub_left hu (log D)) (edge_le_top he hq le_rfl)
    (sum_nonneg fun _ h => (pos he (mem_filter.mp h).1).le)
    (sub_nonneg.mpr (hu.trans hD))).trans (topMass_bound he hd hq1)
  linarith only [mul_le_mul_of_nonneg_left h (rate he hq).1.le]

private theorem reciprocal_le (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ early N, a q) ≤ 0.00000001 * log N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hd : 1 / log N ≤ Q11.density (early N) := by
    rw [show early N = small N ordinary from (R55.small_eq hn).symm]
    refine le_trans ?_ (Dilate.density hn he)
    exact div_le_div_of_nonneg_right (by linarith only [Sector.cn N]) hp.le
  have h : (∑ q ∈ early N, a q) ≤ log (log N) := by
    rw [← neg_le_neg_iff, ← log_inv, ← one_div, log_le_iff_le_exp (by positivity),
      ← sum_neg_distrib, exp_sum]
    refine hd.trans (prod_le_prod₀ (fun p hq => sub_nonneg.mpr (rate he hq).2.le) ?_)
    intro p _
    change 1 - a p ≤ exp (-a p)
    rw [sub_eq_add_neg, add_comm]
    exact add_one_le_exp _
  refine h.trans ?_
  have hx := log_le_sub_one_of_pos (show (0 : ℝ) < log N / 10^9 by positivity)
  rw [log_div hp.ne' (by positivity), log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx, hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- At the separated early radius this bound needs no further tail estimate. -/
theorem deficit_radius (hn : threshold ≤ N) (he : Even N) :
    deficit N (radius N) ≤ 0.738 := by
  have hL := Sector.at_tower hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hr : 1 ≤ radius N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := above hn; omega)) (by norm_num))
  have hr' : (1 : ℝ) ≤ radius N := by exact_mod_cast hr
  have hu : (N : ℝ) ^ (0.205 : ℝ) ≤ 2 * radius N := by
    unfold radius at hr' ⊢
    linarith only [hr', Nat.lt_floor_add_one ((N : ℝ) ^ (0.205 : ℝ))]
  have hlog := log_le_log (rpow_pos_of_pos hN _) hu
  rw [log_rpow hN, log_mul (by norm_num) (by linarith only [hr'])] at hlog
  have hlo : log (Cut.low N) ≤ 100/1149 * log N + 1 :=
    (R51.log_z hn (by norm_num [ordinary] : 0.01 ≤ ordinary)).2
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [ordinary])
  have hh : log (Cut.low N) < log (radius N) := by
    linarith only [hlog, hlo, hL, log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  refine (deficit_bound he hr (by omega) hh.le).trans ?_
  linarith only [hlog, hlo, hL, log_two_lt_d9, reciprocal_le hn he]

end Article169.I16
