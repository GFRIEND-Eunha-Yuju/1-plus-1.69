import Route60.Pool60

/-! Cancel the actual six pair tariffs against their credits before estimating any moment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.R64A01
open Finset Sift BQ16 Filter
variable {N : ℕ}

private theorem row (i : ℕ) (s : List ℕ) :
    ((s.sublistsLen 1).map (Base58.tariff ∘ List.cons i)).sum =
      Base58.tariff [i,0] * (s.count 0 : ℤ) +
      Base58.tariff [i,1] * (s.count 1 : ℤ) +
      Base58.tariff [i,2] * (s.count 2 : ℤ) := by
  induction s with
  | nil => simp
  | cons j s ih =>
    rw [List.sublistsLen_succ_cons 0, List.map_append, List.sum_append, ih]
    have h (k : ℕ) : Base58.tariff [i,k+3] = 0 := by
      rcases i with _ | _ | _ | i <;> rfl
    rcases j with _ | _ | _ | j <;>
      simp [List.sublistsLen_zero, h] <;> ring

/-- Unordered positions, including repetitions of the same band. -/
theorem tariff_counts (s : List ℕ) :
    ((s.sublistsLen 2).map Base58.tariff).sum =
      53207549 * ((s.count 0).choose 2 : ℤ) +
      49861635 * (s.count 0 : ℤ) * s.count 1 +
      54753144 * (s.count 0 : ℤ) * s.count 2 +
      106415096 * ((s.count 1).choose 2 : ℤ) +
      5660375 * (s.count 1 : ℤ) * s.count 2 +
      9666669 * ((s.count 2).choose 2 : ℤ) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.sublistsLen_succ_cons 1, List.map_append, List.sum_append, ih, List.map_map, row]
    have h (k : ℕ) : (k+1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    rcases i with _ | _ | _ | i <;>
      simp [Base58.tariff, h] <;> ring

theorem price (hn : threshold ≤ N) :
    Base58.weighted N =
      5.3207549 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      4.9861635 * cross N 0 1 + 5.4753144 * cross N 0 2 +
      10.6415096 * diag N 1 + 0.5660375 * cross N 1 2 + 0.9666669 * diag N 2 := by
  rw [BN03.trans hn]
  simp only [BQ16.diag, cross, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [tariff_counts, countAt, BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16), BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  push_cast
  ring

/-- The six net coefficients are positive. Keep the best aggregate moment for the
common part, then use five individual or mixed lower bounds for the excess. -/
theorem net (hn : threshold ≤ N) :
    8.490566 * Duo55.moments N +
      3.1698113 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      1.4113203 * Base60.mixed N + 0.1735854 * cross N 0 2 +
      1.5849057 * BQ16.diag N 1 + 0.7924529 * cross N 1 2 -
      12.4301888 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      7.113208 * Base58.triples N ≤ BP16.refund N - Base58.weighted N := by
  rw [price hn, ← BQ07.identity hn, mixed_eq, sidePairs_eq]
  linarith only [BQ16.moments hn]

theorem net_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    6.662930374886 * H N < BP16.refund N - Base58.weighted N := by
  apply lt_of_lt_of_le _ (net hn)
  rw [Pool60.second]
  linarith only [BQ08.mixed_lower hn he, BP08.explicit_lower hn he,
    Direct60.mixed_lower hn he hb, BQ11.two hn he hb, pair11 hn he, pair12 hn he,
    BP17.explicit000 hn he, BP17.explicit_all hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.138537736308 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb, BE15.singles hn he hb, net_lower hn he hb,
    BP17.explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.138537736308 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb, h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.7893256407541 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    62.138537736308 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.7893256407541 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb, pooled hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 62.138475829663 * H N) :
    (3439258 : ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h, full hn he hb, P13.hpos (above hn)])
    (Sharp54.account hn)

#print axioms Article169.R64A01.eventual
#print axioms Article169.R64A01.count

/-- Raw binomial moments of the actual first-band multiplicities. -/
def moment (N k : ℕ) : ℕ :=
  ∑ p ∈ V20.survivors N, (Anchor57.start N p).card.choose k

private theorem constraints (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    moment N 1 ≤ moment N 0 ∧ 2 * moment N 2 ≤ moment N 1 + 3 * moment N 3 ∧
      3 * moment N 3 ≤ moment N 2 := by
  have h0 : (moment N 0 : ℝ) = (V20.survivors N).card := by simp [moment]
  have h1 : (moment N 1 : ℝ) = J12a.bandCount N 0 := by
    simp [moment, BM13.count]
  have h2 : (moment N 2 : ℝ) =
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
    simp [moment]
  have h3 : (moment N 3 : ℝ) = Base58.triples N := by simp [moment, Base58.triples]
  have herr := Band55.small_error hn hb
  have hp := P13.hpos (above hn)
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ?_, Nat.cast_le (α := ℝ) |>.mp ?_,
    Nat.cast_le (α := ℝ) |>.mp ?_⟩
  · rw [h1, h0]
    linarith only [Window59.upper_first hn he, Integrated56.ordinary_count hn he hb, herr, hp]
  · push_cast
    rw [h1, h2, h3]
    linarith only [Window59.isolate hn, Nat.cast_nonneg (α := ℝ) (Base59.single N).card]
  · push_cast
    rw [h2, h3]
    linarith only [BP17.explicit000 hn he, BP08.explicit_lower hn he, herr, hp]

/-- A nonnegative integer histogram matching the actual moments through degree three.
It is a countermodel for moment-only inference, without an arithmetic realization claim. -/
theorem countermodel (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ∃ w : Fin 4 → ℕ,
      (∀ k : ℕ, k ≤ 3 → (∑ i : Fin 4, w i * i.val.choose k) = moment N k) ∧
      (∑ i : Fin 4, w i * (i.val - 1).choose 3) = 0 := by
  obtain ⟨ha, hb', hc⟩ := constraints hn he hb
  let w : Fin 4 → ℕ := ![moment N 0 + moment N 2 - (moment N 1 + moment N 3),
    moment N 1 + 3 * moment N 3 - 2 * moment N 2, moment N 2 - 3 * moment N 3, moment N 3]
  refine ⟨w, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> norm_num [Fin.sum_univ_succ, w, Nat.choose] <;> omega
  · apply sum_eq_zero
    intro i _
    rw [Nat.choose_eq_zero_of_lt (show i.val - 1 < 3 by omega), mul_zero]

#print axioms Article169.R64A01.countermodel

private theorem local_refund (s : List ℕ) :
    ((s.count 0 - 1).choose 3 : ℝ) + ((s.count 0).choose 2 : ℝ) +
      (if 0 ∈ s then (1:ℝ) else 0) =
      (s.count 0 : ℝ) + ((s.count 0).choose 3 : ℝ) := by
  by_cases h : 0 ∈ s
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.count_pos_iff.mpr h).ne'
    rw [ite_eq_left h, hk, Nat.succ_sub_one, Nat.choose_succ_succ k 2,
      Nat.choose_succ_succ k 1, Nat.choose_one_right]
    push_cast
    ring
  · simp [h, List.count_eq_zero.mpr h]

/-- The extra datum needed to determine the refund is the zero-hit count from
the shifted sieve. The first four raw binomial moments alone do not encode it. -/
theorem shift_identity (hn : threshold ≤ N) :
    (moment N 0 : ℝ) - moment N 1 + moment N 2 - moment N 3 + Third58.refund N =
      Book52.sift N shifted := by
  have h : Third58.refund N + (moment N 2 : ℝ) +
      (∑ p ∈ V20.survivors N, if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0) =
      (moment N 1 : ℝ) + moment N 3 := by
    simp only [Third58.refund, moment, Nat.cast_sum, Nat.choose_one_right, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [BN01.card hn hp]
    exact local_refund _
  rw [BE11.switch_eq hn] at h
  have h0 : (moment N 0 : ℝ) = (V20.survivors N).card := by simp [moment]
  linarith only [h, h0]

/-- Exact comparison with the moment-matching histogram. The zero-hit excess is
precisely the remaining credit in the strengthened pooled bound. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ∃ w : Fin 4 → ℕ,
      (∀ k : ℕ, k ≤ 3 → (∑ i : Fin 4, w i * i.val.choose k) = moment N k) ∧
      (∑ i : Fin 4, w i * (i.val - 1).choose 3) = 0 ∧
      (w 0 : ℝ) + Third58.refund N = Book52.sift N shifted ∧
      62.138537736308 * H N + 5.3207547 * (Book52.sift N shifted - w 0) <
        sumAP N (small N ordinary) (Joint.combined N) := by
  obtain ⟨w, hw, hz⟩ := countermodel hn he hb
  have h : (w 0 : ℝ) + Third58.refund N = Book52.sift N shifted := by
    rw [← shift_identity hn, ← hw 0 (by decide), ← hw 1 (by decide), ← hw 2 (by decide),
      ← hw 3 (by decide)]
    norm_num [Fin.sum_univ_succ, Nat.choose]
    ring
  refine ⟨w, hw, hz, h, ?_⟩
  rw [← h, add_sub_cancel_left]
  exact full hn he hb

#print axioms Article169.R64A01.full
#print axioms Article169.R64A01.pooled
#print axioms Article169.R64A01.obstruction


open private Article169.BN16.length_le from Route58.N16

/-- On the support 0..11 the fourth moment controls the refund with best
constant 4/11. The second inequality is tight at multiplicities 4 and 5. -/
theorem refund_floor (hn : threshold ≤ N) :
    max (4 / 11 * (moment N 4 : ℝ)) ((moment N 4 : ℝ) - moment N 5) ≤
      Third58.refund N := by
  have tab : ∀ z : Fin 12,
      4 * z.val.choose 4 ≤ 11 * (z.val - 1).choose 3 ∧
      z.val.choose 4 ≤ (z.val - 1).choose 3 + z.val.choose 5 := by decide +kernel
  have aux (p : ℕ) (hp : p ∈ V20.survivors N) :
      4 * (Anchor57.start N p).card.choose 4 ≤ 11 * ((Anchor57.start N p).card - 1).choose 3 ∧
      (Anchor57.start N p).card.choose 4 ≤
        ((Anchor57.start N p).card - 1).choose 3 + (Anchor57.start N p).card.choose 5 := by
    rw [BN01.card hn hp]
    exact tab ⟨_, Nat.lt_succ_of_le (List.count_le_length.trans (Article169.BN16.length_le hp))⟩
  apply max_le
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 11), mul_comm _ (11:ℝ)]
    simp only [moment, Third58.refund, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    exact_mod_cast (aux p hp).1
  · rw [sub_le_iff_le_add]
    simp only [moment, Third58.refund, Nat.cast_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    exact_mod_cast (aux p hp).2

/-- A data-dependent lower bound retaining the fourth and fifth moments. -/
theorem moment_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.138537736308 * H N +
      5.3207547 * max (4 / 11 * (moment N 4 : ℝ)) ((moment N 4 : ℝ) - moment N 5) <
        sumAP N (small N ordinary) (Joint.combined N) := by
  exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (refund_floor hn) (by norm_num))) (full hn he hb)

#print axioms Article169.R64A01.moment_lower
end Article169.R64A01
