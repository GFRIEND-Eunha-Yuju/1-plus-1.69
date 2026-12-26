import Route59.Base59

/-! Signed single-anchor weights. Keep the exact logarithmic loss at rank five
and above, and combine the lower and upper estimates on their common sieve density. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
open scoped Classical

namespace Article169.BP19
open Finset Filter BM19 Base59
variable {N p q j : ℕ}

/-- Logarithmic mass above the payment cutoff. -/
def excess (N p : ℕ) : ℝ :=
  ∑ q ∈ (N-p).primeFactors, max 0 (V04.size N q - 0.2945)

theorem excess_nonneg (N p : ℕ) : 0 ≤ excess N p :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

/-- Exact payment, including all factors beyond the cutoff, at every rank. -/
theorem point (hp : p ∈ single N) :
    boosted N p = 0.4725 - ((N-p).primeFactorsList.length : ℝ) * 0.2945 +
      V04.size N (N-p) - excess N p := by
  obtain ⟨hc,ha⟩ := mem_filter.mp hp
  obtain ⟨hk,hs⟩ := BG19.clean_sizes hc
  have he : Base57.cost N p =
      (∑ q ∈ (N-p).primeFactors, (0.2945 - V04.size N q)) + excess N p := by
    rw [Base57.cost, excess, ← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold Base57.pay Base57.y
    rcases le_total (V04.size N q) 0.2945 with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hk, hs] at he
  rw [boosted, ha, Nat.cast_one, one_mul, he]
  ring

theorem size_lt_one (hp : p ∈ single N) : V04.size N (N-p) < 1 := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  have hr := (mem_filter.mp hv).2
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  rw [V04.size, div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
  exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)

/-- All three summands are nonnegative. The middle one is strictly positive. -/
theorem high_exact (hp : p ∈ single N) (hk : 5 ≤ (N-p).primeFactorsList.length) :
    -boosted N p = excess N p + (1 - V04.size N (N-p)) +
      0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ) : ℝ) := by
  rw [point hp, Nat.cast_sub hk]
  push_cast
  ring

theorem high_lt (hp : p ∈ single N) (hk : 5 ≤ (N-p).primeFactorsList.length) :
    boosted N p < -excess N p - 0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ) : ℝ) := by
  linarith only [high_exact hp hk, size_lt_one hp]

theorem factor_lt (hp : p ∈ single N) (hk : 5 ≤ (N-p).primeFactorsList.length)
    (hq : q ∈ (N-p).primeFactors) :
    boosted N p < 0.2945 - V04.size N q -
      0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ) : ℝ) := by
  have h : V04.size N q - 0.2945 ≤ excess N p :=
    (le_max_right _ _).trans (single_le_sum (f := fun r ↦ max 0 (V04.size N r - 0.2945))
      (fun _ _ ↦ le_max_left _ _) hq)
  linarith only [high_lt hp hk, h]

def high (N : ℕ) := (single N).filter fun p ↦ 5 ≤ (N-p).primeFactorsList.length

def tailLoss (N : ℕ) : ℝ :=
  ∑ p ∈ high N, (excess N p + (1 - V04.size N (N-p)) +
    0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ) : ℝ))

theorem tailLoss_nonneg (N : ℕ) : 0 ≤ tailLoss N :=
  sum_nonneg fun p hp ↦ add_nonneg (add_nonneg (excess_nonneg N p)
    (sub_nonneg.mpr (size_lt_one (mem_filter.mp hp).1).le)) (by positivity)

theorem tailLoss_pos (h : (high N).Nonempty) : 0 < tailLoss N :=
  sum_pos (fun p hp ↦ add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (excess_nonneg N p) (sub_pos.mpr (size_lt_one (mem_filter.mp hp).1))) (by positivity)) h

/-- The signed net recovers the two signed low ranks after restoring the tail. -/
theorem net_exact (N : ℕ) : net N + tailLoss N = Base59.loss N 3 + Base59.loss N 4 := by
  have h : tailLoss N = ∑ p ∈ high N, -boosted N p :=
    sum_congr rfl fun _ hp ↦ (high_exact (mem_filter.mp hp).1 (mem_filter.mp hp).2).symm
  rw [h, net, high, Base59.loss, Base59.loss, sum_filter, sum_filter, sum_filter,
    sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h3 : (N-p).primeFactorsList.length = 3
  · simp [h3]
  by_cases h4 : (N-p).primeFactorsList.length = 4
  · simp [h4]
  have he : 3 ≤ (N-p).primeFactorsList.length ↔ 5 ≤ (N-p).primeFactorsList.length := by
    omega
  simp only [he, ite_eq_right h3, ite_eq_right h4]
  split <;> simp

/-- The two low ranks can also contain negative terms discarded in Single58. -/
def clippedLoss (N j : ℕ) : ℝ :=
  ∑ p ∈ single N with (N-p).primeFactorsList.length = j, max 0 (-boosted N p)

theorem clippedLoss_nonneg (N j : ℕ) : 0 ≤ clippedLoss N j :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

theorem part_exact (N : ℕ) (hj : 3 ≤ j) :
    Base59.loss N j + clippedLoss N j = Single58.part N j := by
  have he : ((Single58.once N).filter fun p ↦ (N-p).primeFactorsList.length = j) =
      ((single N).filter fun p ↦ (N-p).primeFactorsList.length = j).filter
        fun p ↦ 0 < boosted N p := by
    ext p
    simp only [Single58.once, Base58.removed, Base58.hot, single, mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hc,hw⟩,_⟩,ha⟩,hk⟩
      exact ⟨⟨⟨hc,ha⟩,hk⟩,hw⟩
    · rintro ⟨⟨⟨hc,ha⟩,hk⟩,hw⟩
      exact ⟨⟨⟨⟨hc,hw⟩,hk.symm ▸ hj⟩,ha⟩,hk⟩
  rw [Base59.loss, clippedLoss, ← sum_add_distrib, Single58.part, he]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  split
  · rename_i h
    rw [max_eq_left (neg_nonpos.mpr h.le), add_zero]
  · rename_i h
    rw [max_eq_right (neg_nonneg.mpr (le_of_not_gt h)), add_neg_cancel]

theorem single_exact (N : ℕ) :
    net N + tailLoss N + clippedLoss N 3 + clippedLoss N 4 =
      Single58.part N 3 + Single58.part N 4 := by
  rw [net_exact, ← part_exact N (le_refl 3), ← part_exact N (by decide : 3 ≤ 4)]
  ring

theorem net_le (N : ℕ) : net N ≤ Single58.part N 3 + Single58.part N 4 := by
  linarith only [single_exact N, tailLoss_nonneg N, clippedLoss_nonneg N 3, clippedLoss_nonneg N 4]

theorem net_lt (h : (high N).Nonempty) : net N < Single58.part N 3 + Single58.part N 4 := by
  linarith only [single_exact N, tailLoss_pos h, clippedLoss_nonneg N 3, clippedLoss_nonneg N 4]

/-- A signed term is kept in full whenever the single anchor has rank at least three. -/
private theorem clean_point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    boosted N p ≤ 0.283 * (if Fits b170 (N-p) then (1:ℝ) else 0) +
      (if (Anchor57.start N p).card = 1 then
        if 3 ≤ (N-p).primeFactorsList.length then boosted N p else 0
       else 0) + 0.0935 * ((Anchor57.start N p).offDiag.card : ℝ) := by
  have h0 : 0 ≤ 0.283 * (if Fits b170 (N-p) then (1:ℝ) else 0) := by split <;> norm_num
  have h1 : 0 ≤ 0.0935 * ((Anchor57.start N p).offDiag.card : ℝ) := by positivity
  by_cases ha : (Anchor57.start N p).card = 1
  · rw [ite_eq_left ha]
    by_cases hk : 3 ≤ (N-p).primeFactorsList.length
    · rw [ite_eq_left hk]
      exact (le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right h1)
    rw [ite_eq_right hk, add_zero]
    apply le_trans _ (le_add_of_nonneg_right h1)
    by_cases hw : 0 < boosted N p
    · have hh : p ∈ Base58.hot N := mem_filter.mpr ⟨hp,hw⟩
      rw [ite_eq_left (BN09.hot_fits hn hh (lt_of_not_ge hk)), mul_one]
      exact boosted_le (mem_inter.mp hp).1
    exact (le_of_not_gt hw).trans h0
  rw [ite_eq_right ha, add_zero]
  by_cases hw : 0 < boosted N p
  · have hh : p ∈ Base58.hot N := mem_filter.mpr ⟨hp,hw⟩
    obtain ⟨he,hu⟩ := (BN14.hot_cases hh).resolve_left fun h ↦ ha h.1
    refine le_trans ?_ (le_add_of_nonneg_left h0)
    rw [offDiag_card, he]
    norm_num
    linarith only [hu]
  exact (le_of_not_gt hw).trans (add_nonneg h0 h1)

/-- Bound the exceptional set and repeated anchors without truncating the signed net. -/
theorem balance (hn : threshold ≤ N) :
    Base58.bonus N ≤ 0.283 * (D b170 N : ℝ) + net N +
      0.0935 * Anchor57.block N 0 + 0.566 * (H N / 10^150) := by
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hc : Base57.clean N ⊆ primes N :=
    fun _ hp ↦ (mem_filter.mp (mem_filter.mp (hs hp)).1).1
  have hd : (((Base57.clean N).filter fun p ↦ Fits b170 (N-p)).card : ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hc))
  have hb : (∑ p ∈ Base57.clean N, ((Anchor57.start N p).offDiag.card : ℝ)) ≤
      Anchor57.block N 0 := by
    rw [BN07.block_eq]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _
  have hclean : (∑ p ∈ Base57.clean N, boosted N p) ≤
      0.283 * (D b170 N : ℝ) + net N + 0.0935 * Anchor57.block N 0 := by
    refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 0.283)) le_rfl) (mul_le_mul_of_nonneg_left hb (by norm_num)))
    rw [← sum_boole, mul_sum, net, single, sum_filter, sum_filter, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ hp ↦ clean_point hn hp
  have he : (∑ p ∈ V20.survivors N \ Base57.clean N, boosted N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (0.283 : ℝ) :=
    sum_le_sum fun _ hp ↦ boosted_le (mem_sdiff.mp hp).1
  rw [sum_sdiff_eq_sub hs, sum_const, nsmul_eq_mul] at he
  unfold Base58.bonus
  linarith only [he, hclean, BN09.exceptional_card hn]

/-- Combining the pair cost with the gain before estimating the common density
avoids using an upper bound for that density on the subtracted term. -/
theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    0.15162553367070644 * H N <
      0.283 * (D b170 N : ℝ) + net N + 21.326928 * Charge55.totalErr N := by
  have hw := BN10.weighted_lower hn he (fun _ ↦ 1) (by norm_num : (0:ℝ) ≤ 1)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul] at hw
  rw [← Band55.count_band] at hw
  have hs := AnchorPrice57.scale hn he
  have hh := P13.hpos (above hn)
  have hp : 0 ≤ BE11.base N := le_trans (by positivity) hs
  have hband := mul_le_mul_of_nonneg_left (BD11.band0 hn)
    (by positivity : 0 ≤ BE11.base N * 0.99415057)
  have hg := BN10.gain_explicit hn he
  rw [BM01.mass hn] at hg
  linarith only [balance hn, hw, hs, hh, hband, hg, BN15.explicit_error hn he,
    BN07.block_upper hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1516255336707064 * H N < 0.283 * (D b170 N : ℝ) + net N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- The old positive parts now carry the three discarded losses on the left. -/
theorem strengthened (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1516255336707064 * H N + tailLoss N + clippedLoss N 3 + clippedLoss N 4 <
      0.283 * (D b170 N : ℝ) + Single58.part N 3 + Single58.part N 4 := by
  linarith only [residual hn he hb, single_exact N]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : net N ≤ 0.1516245603606924 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  linarith only [residual hn he hb, h, P13.hpos (above hn)]

theorem count_of_losses (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Base59.loss N 3 + Base59.loss N 4 ≤ 0.1516245603606924 * H N + tailLoss N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  apply count hn he hb
  linarith only [h, net_exact N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.1516255336707064 * H N < 0.283 * (D b170 N : ℝ) + net N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact residual hn he hb

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    net N ≤ 0.1516245603606924 * H N → (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact count hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ net N ≤ 0.1516245603606924 * H N) : Statement312 := by
  intro N he hn
  exact count hn he (h N he hn).1 (h N he hn).2

end Article169.BP19
