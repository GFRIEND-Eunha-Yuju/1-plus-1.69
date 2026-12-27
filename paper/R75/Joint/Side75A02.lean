import Sieve74

/-! A fourth-moment penalty for unused incidences. The two binding multiplicities
are (5,5) and (6,4). All error terms in the analytic estimates are explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Side75A02
open Finset Filter Sift Anchor57 Base59 Charge55 Panel74
open private Article169.R66A12.row from R66A12
open private Article169.R70A15.budget from R70A15
open private Article169.Refund74.incidence from Refund74
variable {N p : ℕ}

/-- A support line for incidences in terms of mixed triples and pure quartets. -/
theorem polynomial (a b : ℕ) (h : 100*a + 120*b ≤ 1148) :
    17 * (a.choose 2 * b) ≤ 30 * (a*b) + 20 * a.choose 4 := by
  have ha : a ≤ 11 := by omega
  interval_cases a <;> norm_num [Nat.choose] <;> omega

theorem per_prime (hp : p ∈ V20.survivors N) :
    (589/50940:ℝ) * (17 * (((start N p).card.choose 2:ℝ) * Base60.b N p) -
        20 * ((start N p).card.choose 4:ℝ)) ≤
      if p ∈ R66A13.both N then 0 else Article169.R66A12.row N p (R70A04.price N) := by
  split
  next hb =>
    have hs : p ∈ Base59.single N := (mem_filter.mp (show p ∈ BQ19.positive N from
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive)).1
    rw [(mem_filter.mp hs).2]
    norm_num [Nat.choose]
  next =>
    have hk : 17 * (((start N p).card.choose 2:ℝ) * Base60.b N p) ≤
        30 * ((start N p).card * (Base60.b N p:ℝ)) + 20 * ((start N p).card.choose 4:ℝ) := by
      exact_mod_cast polynomial _ _ (Article169.R70A15.budget hp)
    linarith only [hk, Article169.Refund74.incidence hp]

theorem saved (N : ℕ) :
    (589/50940:ℝ) * (17 * Base60.missed N - 20 * Quartic70.fourth N) ≤ unused N := by
  have h := sum_le_sum (s := V20.survivors N) (fun _ hp ↦ per_prime hp)
  simp only [sum_sub_distrib, ← mul_sum] at h
  have ht : V20.survivors N \ R66A13.both N =
      (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
  rw [unused,ht,sum_filter]
  simp only [ite_not,Base60.missed,Base60.a,Quartic70.fourth]
  exact h

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    0.0019951368511517854 * H N - (25327/16980) * totalErr N ≤ unused N := by
  linarith only [saved N, R71A12.mixed_lower hn he, QuarticEnvelope74.bound hn he,
    P13.hpos (above hn)]

/-- The two contact points give a sharp upper bound on the leading coefficient of
any linear estimate using only this incidence budget and these two moments. -/
theorem optimal {c d : ℝ}
    (h : ∀ a b : ℕ, 100*a + 120*b ≤ 1148 →
      c * ((a.choose 2:ℝ) * b) - d * (a.choose 4:ℝ) ≤ (a:ℝ)*b) :
    c * 0.01228265 - d * 0.0018127252336441469372391 ≤
      (17 * 0.01228265 - 20 * 0.0018127252336441469372391) / 30 := by
  have h5 := h 5 5 (by decide)
  have h6 := h 6 4 (by decide)
  norm_num [Nat.choose] at h5 h6
  linarith only [h5,h6]

theorem price (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N ≤ Reduction74.cost N + 0.0043916803029662146 * H N +
      (41/566 + 25327/16980) * totalErr N := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  unfold Reduction74.cost
  linarith only [Rank70.debit_le hn, Panel74.priced hn he, analytic hn he, hs]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.6196322786660687854 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 25327/16980) * totalErr N - Reduction74.cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Sieve74.rank_floor hn he, price hn he]


/-- Improvement over the actual refund, retaining its dependence on missed. -/
theorem gain (hn : threshold ≤ N) (he : Even N) :
    (589/7641:ℝ) * Base60.missed N + 0.0010483392003207423 * H N -
      (64201/50940) * totalErr N < unused N := by
  linarith only [saved N, R71A12.mixed_lower hn he, QuarticEnvelope74.bound hn he,
    P13.hpos (above hn)]

theorem eventual_gain : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    (589/7641:ℝ) * Base60.missed N + 0.0010483392003207423 * H N < unused N := by
  filter_upwards [Prefix54.eventual, Filter.eventually_ge_atTop threshold] with N hb hn he
  linarith only [saved N, R71A12.mixed_lower hn he, QuarticEnvelope74.bound hn he,
    P13.hpos (above hn), Band55.small_error hn hb]

/- The quartic cost is smaller if both credits are priced at the same (a,b).
The sum argument below adapts Spill70.mixed, with a separate subset proof for
the incidence payment. Only the clean, non-singleton survivors use both. -/
open Base60 (b missed)
open R70A15 (outside)
open private Article169.R70A15.paid_rows from R70A15
open private Article169.R66A12.row_nonneg from R66A12

theorem combined_ratio {k j : ℕ} (hk : 2 ≤ k) (hc : 100*k + 120*j ≤ 1148) :
    0.5561243404 * ((k.choose 2 : ℝ) * j) + 3 * (k.choose 3 : ℝ) - 4 * (k.choose 4 : ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + 0.56537 * j) + (589/1698) * ((k:ℝ) * j) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hc
  have hl : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hf : k = 5 → (j:ℝ) ≤ 5 := fun _ ↦ by exact_mod_cast (show j ≤ 5 by omega)
  interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
    (first | linarith only [hl,hu] | linarith only [hl,hf rfl])

theorem combined_point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    0.5561243404 * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + Article169.R66A12.row N p (R70A04.price N) := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (Article169.R70A15.paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [combined_ratio hk (Article169.R70A15.budget hv),hi,h,
      Article169.Refund74.incidence hv]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) (Article169.R66A12.row_nonneg _ _ _)

theorem combined (hn : threshold ≤ N) :
    0.5561243404 * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + unused N := by
  let w (p : ℕ) := ((start N p).card.choose 2:ℝ) * Base60.b N p
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : missed N - (∑ p ∈ Base57.clean N, w p) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    change (∑ p ∈ V20.survivors N, w p) - _ ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine le_trans (sum_le_sum (s := V20.survivors N \ Base57.clean N)
      (g := fun _ ↦ (605:ℝ)) fun p hp ↦ ?_) ?_
    · have hc := Article169.R70A15.budget (mem_sdiff.mp hp).1
      have ha := Nat.choose_le_choose 2 (show (start N p).card ≤ 11 by omega)
      unfold w
      exact_mod_cast (show (start N p).card.choose 2 * Base60.b N p ≤ 605 from
        Nat.mul_le_mul ha (show Base60.b N p ≤ 11 by omega))
    · simp only [sum_const,nsmul_eq_mul,le_refl]
  have h0 : (∑ p ∈ single N, w p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [w,(mem_filter.mp hp).2]
  have hw : missed N - 1210 * (H N / 10^150) ≤ ∑ p ∈ Base57.clean N \ single N, w p := by
    rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _),h0]
    linarith only [he,BN09.exceptional_card hn]

  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have h3 := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h3
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦ combined_point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    obtain ⟨hv,hx⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨sub hv,fun h ↦ hx ?_⟩
    exact (mem_filter.mp (show p ∈ BQ19.positive N from
      (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive)).1
  have hr : (∑ p ∈ Base57.clean N \ single N,
      Article169.R66A12.row N p (R70A04.price N)) ≤ unused N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _)
  unfold w at hw
  unfold outside
  linarith only [hw,h3,h4,hv,hr]


theorem combined_ranks (hn : threshold ≤ N) (he : Even N) :
    0.59733875656411747 * H N + 0.60414579401715 * (H N / Real.log N) +
      3 * Base58.triples N - (26.2683730212 + 41/566) * totalErr N -
      Reduction74.cost N < ((Band59.short N).card:ℝ) := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  have hd := Rank70.debit_le hn
  unfold Rank70.debit at hd
  unfold Reduction74.cost
  linarith only [Rank70.short_raw hn he,combined hn,hd,Panel74.priced hn he,hs,
    R71A12.mixed_lower hn he,QuarticEnvelope74.bound hn he,P13.hpos (above hn)]

theorem combined_floor (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.61983832830028747 * H N + 0.62664536575309 * (H N / Real.log N) -
      (35.2683730212 + 41/566) * totalErr N - Reduction74.cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [combined_ranks hn he,R71A13.triples_with_log_finer hn he,hq]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.65961538324951747 * H N + 0.60414579401715 * (H N / Real.log N) -
      (17.2683730212 + 41/566) * totalErr N - Reduction74.cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,combined_ranks hn he,hs]

#print axioms analytic
#print axioms optimal
#print axioms floor_count
#print axioms gain
#print axioms eventual_gain
#print axioms combined_floor
#print axioms joint
end Article169.Side75A02
