import Route55.Positive55

/-! Subinterval estimates with a shared error sum and a split at exponent 0.278. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.BE08
open Finset Real Tables Sift Charge55 GoldbachBelowTwo.Sieve
variable {N q i : ℕ} {a b w f : ℝ} {S : Finset ℕ}

/-- The available level at a prime is independent of the partition. -/
def radius (N q : ℕ) := (N : ℝ)^(0.499899 : ℝ) / q

theorem admissible (hn : threshold ≤ N) : Prime55.admissible N (radius N) := by
  intro q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Prime55.facts hn hq).1.pos
  have h := Prime55.admissible_fixed hn q hq
  rw [Kernel53.level, ← le_div_iff₀' hq0] at h ⊢
  exact max_le ((le_max_left _ _).trans h) le_rfl

/-- Every prime below the right edge admits its full endpoint exponent. -/
theorem support (hn : threshold ≤ N) (hq : q ∈ G19.late N) (hu : q < Cut.z N b) :
    (N : ℝ)^(0.499899 - b) ≤ radius N q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Prime55.facts hn hq).1.pos
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn))
  rw [radius, le_div_iff₀' hq0]
  refine (mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp hu).le (by positivity :
    0 ≤ (N : ℝ)^(0.499899 - b))).trans ?_
  rw [← rpow_add hN, add_sub_cancel]

/-- The elementary branch of the upper sieve, clipped at the last late prime. -/
def cap (b : ℝ) := 3.562588 / min 3 ((0.499899 - min b 0.2945) * 11.49) + 1/10^6

private theorem arg_pos (b : ℝ) : 0 < min 3 ((0.499899 - min b 0.2945) * 11.49) := by
  exact lt_min (by norm_num) (by linarith only [min_le_right b (0.2945 : ℝ)])

theorem factor (hn : threshold ≤ N) (hq : q ∈ G19.late N) (hu : q < Cut.z N b) :
    Kernel53.factor true N ordinary (radius N q) ≤ cap b := by
  have ht : q < Cut.z N (min b 0.2945) := by
    rcases le_total b 0.2945 with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  unfold cap
  refine BL07.ordinary_le hn (support hn hq ht) (arg_pos b) ?_ ?_
  · unfold ordinary
    linarith only [min_le_right (3 : ℝ) ((0.499899 - min b 0.2945) * 11.49)]
  · rw [buchstabF_on_zero_three _ (arg_pos b) (min_le_left _ _)]
    exact div_le_div_of_nonneg_right BD07.constant_upper (arg_pos b).le

/-- The late cutoff permits positive lower endpoints even below the Mertens range. -/
theorem reciprocal (hn : threshold ≤ N) (ha : 0 < a) (hab : a ≤ b)
    (hs : S ⊆ G19.late N) (he : ∀ q ∈ S, Cut.z N a ≤ q ∧ q < Cut.z N b) :
    (∑ q ∈ S, 1 / ((q : ℝ) - 1)) ≤ log (b / a) + 1 / 10^12 := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have mono : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le h)
  have hsub : S ⊆ primes (Cut.z N (max b 0.01)) \ primes (Cut.z N (max a 0.01)) := by
    intro q hq
    obtain ⟨hp, hlo, _⟩ := F18.mem_late.mp (mem_filter.mp (hs hq)).1
    obtain ⟨hl, hu⟩ := he q hq
    have ht : Cut.z N (max a 0.01) ≤ q := by
      rw [mono.map_max]
      exact max_le hl ((mono (by norm_num [ordinary] : 0.01 ≤ ordinary)).trans hlo)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hu.trans_le (mono (le_max_left _ _))), hp⟩,
      fun h => ht.not_gt (mem_range.mp (mem_filter.mp h).1)⟩
  have hm := ha.trans_le (le_max_left a (0.01 : ℝ))
  have hr : max b 0.01 / max a 0.01 ≤ b / a := by
    rw [div_le_iff₀ hm]
    apply max_le
    · exact (div_mul_cancel₀ b ha.ne').ge.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_pos (ha.trans_le hab) ha).le)
    · exact (le_max_right _ _).trans
        (le_mul_of_one_le_left hm.le ((one_le_div ha).mpr hab))
  refine le_trans ?_ ((BL09.interval_sharp hn (le_max_right a 0.01) (max_le_max hab le_rfl)).trans
    (add_le_add (log_le_log (div_pos ((ha.trans_le hab).trans_le (le_max_left _ _)) hm) hr) le_rfl))
  refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
  have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

/-- Price the main term while keeping each prime's error available for disjoint sums. -/
theorem count_with (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ G19.late N)
    (hf : 0 ≤ f) (hc : ∀ q ∈ S, Kernel53.factor true N ordinary (radius N q) ≤ f)
    (hw : (∑ q ∈ S, 1 / ((q : ℝ) - 1)) ≤ w) :
    (∑ q ∈ S, S14.count N q) ≤ (f * w) * (T09.X N * Q11.density (small N ordinary)) +
      ∑ q ∈ S, excess N (radius N) q := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hf) hm) le_rfl)
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq => (pointwise hn he (hs hq) (radius N)).trans (add_le_add ?_ le_rfl)
  have hq0 : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn (hs hq)).1.one_le)
  rw [scalar, ← mul_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc q hq) hm) hq0).trans_eq (by ring)

/-- An arbitrary subset of late primes in a positive half-open exponent interval. -/
theorem band_count_local (hn : threshold ≤ N) (he : Even N) (ha : 0 < a) (hab : a ≤ b)
    (hs : S ⊆ G19.late N) (hu : ∀ q ∈ S, Cut.z N a ≤ q ∧ q < Cut.z N b) :
    (∑ q ∈ S, S14.count N q) ≤ (cap b * (log (b / a) + 1 / 10^12)) *
      (T09.X N * Q11.density (small N ordinary)) + ∑ q ∈ S, excess N (radius N) q := by
  have hp := arg_pos b
  exact count_with hn he hs (by unfold cap; positivity)
    (fun q hq => factor hn (hs hq) (hu q hq).2) (reciprocal hn ha hab hs hu)

/-- Closed estimate with one distribution error, independent of the interval. -/
theorem band_count (hn : threshold ≤ N) (he : Even N) (ha : 0 < a) (hab : a ≤ b)
    (hs : S ⊆ G19.late N) (hu : ∀ q ∈ S, Cut.z N a ≤ q ∧ q < Cut.z N b) :
    (∑ q ∈ S, S14.count N q) ≤ (cap b * (log (b / a) + 1 / 10^12)) *
      (T09.X N * Q11.density (small N ordinary)) + 3 * totalErr N := by
  refine (band_count_local hn he ha hab hs hu).trans (add_le_add le_rfl ?_)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
    (Charge55.error hn he (admissible hn))

/-- A split changes the upper factors and leaves the primewise error sum intact. -/
theorem split_count (hn : threshold ≤ N) (he : Even N) {x : ℝ}
    (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b)
    (hs : S ⊆ G19.late N) (hu : ∀ q ∈ S, Cut.z N a ≤ q ∧ q < Cut.z N b) :
    (∑ q ∈ S, S14.count N q) ≤
      (cap x * (log (x / a) + 1 / 10^12) + cap b * (log (b / x) + 1 / 10^12)) *
      (T09.X N * Q11.density (small N ordinary)) + ∑ q ∈ S, excess N (radius N) q := by
  let P (q : ℕ) := q < Cut.z N x
  have hl := band_count_local hn he ha hx ((filter_subset P S).trans hs) (by
    intro q hq
    obtain ⟨h, h'⟩ := mem_filter.mp hq
    exact ⟨(hu q h).1, h'⟩)
  have hr := band_count_local hn he (ha.trans_le hx) hb
      ((filter_subset (fun q => ¬ P q) S).trans hs) (by
    intro q hq
    obtain ⟨h, h'⟩ := mem_filter.mp hq
    exact ⟨le_of_not_gt h', (hu q h).2⟩)
  rw [← sum_filter_add_sum_filter_not S P, add_mul,
    ← sum_filter_add_sum_filter_not S P (excess N (radius N)), add_add_add_comm]
  exact add_le_add hl hr

private theorem width_left : log (0.278 / 0.26275) + 1 / 10^12 ≤ 0.056418103935 := by
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ, Nat.factorial]

private theorem width_right : log (0.2945 / 0.278) + 1 / 10^12 ≤ 0.057657889403 := by
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ, Nat.factorial]

theorem split_numeric :
    cap 0.278 * (log (0.278 / 0.26275) + 1 / 10^12) +
    cap 0.2945 * (log (0.2945 / 0.278) + 1 / 10^12) ≤ 0.165870649568 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left width_left (by norm_num [cap, min_def] :
    0 ≤ cap 0.278)) (mul_le_mul_of_nonneg_left width_right (by norm_num [cap, min_def] :
    0 ≤ cap 0.2945))).trans ?_
  norm_num [cap, min_def]

/-- The last label uses the two half-open intervals meeting at exponent 0.278. -/
theorem band15 (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 15 ≤ 0.165870649568 * (T09.X N * Q11.density (small N ordinary)) +
      ∑ q ∈ J12a.band N 15, excess N (radius N) q := by
  rw [Band55.count_band]
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right split_numeric hm) le_rfl)
  refine split_count hn he (by norm_num) (by norm_num) (by norm_num) (filter_subset _ _) ?_
  intro q hq
  have h := BL09.band_subset hn (by decide : 15 < 16) hq
  rw [show Range52.edge 15 = 0.26275 by norm_num [Range52.edge, edges, List.getD],
      show Range52.edge (15+1) = 0.2945 by norm_num [Range52.edge, edges, List.getD]] at h
  obtain ⟨hu, hl⟩ := mem_sdiff.mp h
  obtain ⟨hq', hp⟩ := mem_filter.mp hu
  exact ⟨le_of_not_gt fun e => hl (mem_filter.mpr ⟨mem_range.mpr e, hp⟩), mem_range.mp hq'⟩

/-- Keep the original panel bounds on labels zero through fourteen. -/
def cost (i : ℕ) : ℚ :=
  if i = 15 then 165870649568 / 10^12 else BD15.cap i * BL09.width i

theorem numeric_exact :
    (∑ i ∈ range 16, BD15.rate i * (cost i : ℝ)) = 13.7824430085189114315739 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * cost i) =
      137824430085189114315739 / 10^22 := by decide +kernel
  have ht := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at ht
  exact ht.trans (by norm_num)

theorem label_count (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ (cost i : ℝ) * (T09.X N * Q11.density (small N ordinary)) +
      ∑ q ∈ J12a.band N i, excess N (radius N) q := by
  by_cases h : i = 15
  · subst i
    rw [show (cost 15 : ℝ) = 0.165870649568 by norm_num [cost]]
    exact band15 hn he
  rw [Band55.count_band, cost, ite_eq_right h, Rat.cast_mul]
  have hc : 0 ≤ (BD15.cap i : ℝ) := by unfold BD15.cap; positivity
  refine count_with hn he (filter_subset _ _) hc ?_ (BL09.band_numeric hn hi)
  intro q hq
  have hu : q < Cut.z N (Range52.edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hq)).1).1
  exact BD15.factor hn hi (support hn (mem_filter.mp hq).1 hu)

private theorem rate_bounds (i : ℕ) : 0 ≤ BD15.rate i ∧ BD15.rate i ≤ 14.8301887 := by
  simpa only [BD15.rate, Duo55.fee, Int.cast_natCast, V20.debit] using V20.debit_bounds i

theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, BD15.rate i * ∑ q ∈ J12a.band N i, excess N (radius N) q) ≤
      44.4905661 * totalErr N := by
  have h := mul_le_mul_of_nonneg_left (Charge55.error hn he (admissible hn))
    (by norm_num : (0 : ℝ) ≤ 14.8301887)
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  rw [mul_sum] at h
  refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
  have ht : level N q < 16 := (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, ite_eq_left ht]
  exact mul_le_mul_of_nonneg_right (rate_bounds _).2 (abs_nonneg _)

/-- All seventeen intervals share the original distribution allowance. -/
theorem singles_upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.7824430085189114315739 * (T09.X N * Q11.density (small N ordinary)) +
      44.4905661 * totalErr N := by
  refine le_trans ?_ (add_le_add le_rfl (errors hn he))
  rw [← numeric_exact, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (label_count hn he (mem_range.mp hi)) (rate_bounds i).1

theorem mass_upper (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ (1.000001 * 12.90234) * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  refine (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans
    ((mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity)).trans_eq ?_)
  unfold H
  ring

/-- A closed multiple of H for any positive subinterval of the late primes. -/
theorem band_count_H (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : 0 < a) (hab : a ≤ b) (hs : S ⊆ G19.late N)
    (hu : ∀ q ∈ S, Cut.z N a ≤ q ∧ q < Cut.z N b) :
    (∑ q ∈ S, S14.count N q) ≤
      (cap b * (log (b / a) + 1 / 10^12) * (1.000001 * 12.90234) + 3 / 10^139) * H N := by
  have hl := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hc : 0 ≤ cap b := by
    have hp := arg_pos b
    unfold cap
    positivity
  refine (band_count hn he ha hab hs hu).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (mass_upper hn he) (by positivity :
    0 ≤ cap b * (log (b / a) + 1 / 10^12)))
    (mul_le_mul_of_nonneg_left (Band55.small_error hn hb) (by norm_num : (0 : ℝ) ≤ 3))).trans_eq ?_
  ring

/-- The singleton debit for label fifteen, including its own distribution error. -/
theorem singleton15 (hn : threshold ≤ N) (he : Even N) :
    BD15.rate 15 * J12a.bandCount N 15 ≤ 6.783781812 * H N + 9.5094339 * totalErr N := by
  have hs : J12a.band N 15 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := excess N (radius N)) hs
    (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he (admissible hn))
  rw [show BD15.rate 15 = 3.1698113 by
    norm_num [BD15.rate, Duo55.fee, V20.debits, List.getD]]
  linarith only [band15 hn he, mass_upper hn he, herr, P13.hpos (above hn)]

/-- Saving against the former unsplit main-term allowance, even after paying the error. -/
theorem saving15 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    BD15.rate 15 * J12a.bandCount N 15 + 0.25900232 * H N <
      (BD15.rate 15 * ((BD15.cap 15 : ℝ) * (BL09.width 15 : ℝ)) *
        (1.000001 * 12.90234)) * H N := by
  have hold : BD15.rate 15 * ((BD15.cap 15 : ℝ) * (BL09.width 15 : ℝ)) *
      (1.000001 * 12.90234) = 7.042784140858187280705894364694748 := by
    norm_num [BD15.rate, BD15.cap, BL09.width, Duo55.fee, V20.debits, List.getD]
  rw [hold]
  linarith only [singleton15 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 177.825943553 * H N + 44.4905661 * totalErr N := by
  linarith only [singles_upper hn he, mass_upper hn he, P13.hpos (above hn)]

/-- The full signed lower estimate obtained by splitting just the last label. -/
theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    35.11402526 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => Positive55.point hp)
  linarith only [Positive55.ordinary_lower hn he hb, singles_upper hn he, mass_upper hn he,
    Double55.bound hn he, Band55.small_error hn hb, P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    35.11402526 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BE08
