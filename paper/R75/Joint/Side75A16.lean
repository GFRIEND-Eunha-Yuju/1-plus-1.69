import Sieve74

/-! Joint pricing of the mixed moment. For k ≥ 2 the unused panel
and the outside slack are both available on the very same prime.
The coefficient of the fourth moment is free in the dual certificates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Side75A16
open Finset Filter Sift Anchor57 Base59 Charge55 R70A15
open Base60 (b missed off)
open private Article169.R70A15.budget from R70A15
open private Article169.Refund74.incidence from Refund74
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
variable {N p r : ℕ}

/-- Finite relaxation, with full cubic coefficient t before subtracting 0.6. -/
def Fits (d a t c : ℝ) : Prop :=
  ∀ k j : ℕ, 2 ≤ k → 100*k + 120*j ≤ 1148 →
    a * ((k.choose 2 : ℝ) * j) + t * (k.choose 3 : ℝ) - c * (k.choose 4 : ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + d * j)

theorem finite : Fits (160/283) (320/849) 3 4 ∧
    Fits (1549/1698) (9443/16980) 3 4 := by
  constructor <;> intro k j hk hc <;>
    have hk' : k ≤ 11 := by omega
  all_goals
    have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hc
    have hl : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    have hf : k = 5 → (j:ℝ) ≤ 5 := fun he ↦ by exact_mod_cast (show j ≤ 5 by omega)
    interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
      (first | linarith only [hl,hu] | linarith only [hl,hf rfl])

def objective (a t c : ℝ) : ℝ :=
  a * 0.01228265 + t * 0.00749985724539 - c * 0.0018127252336441469372391

/-- Exact optimality for the standalone relaxation, allowing c to vary. -/
theorem optimal {a t c : ℝ} (h : Fits (160/283) a t c) :
    objective a t c ≤ objective (320/849) 3 4 := by
  have x := h 3 0 (by decide) (by decide)
  have y := h 4 0 (by decide) (by decide)
  have z := h 4 6 (by decide) (by decide)
  norm_num [Nat.choose,objective] at x y z ⊢
  linarith only [x,y,z]

/-- Co-pricing moves the third active constraint from (4,6) to (5,5). -/
theorem optimal_panel {a t c : ℝ} (h : Fits (1549/1698) a t c) :
    objective a t c ≤ objective (9443/16980) 3 4 := by
  have x := h 3 0 (by decide) (by decide)
  have y := h 4 0 (by decide) (by decide)
  have z := h 5 5 (by decide) (by decide)
  norm_num [Nat.choose,objective] at x y z ⊢
  linarith only [x,y,z]

open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ13.off_split from Route60.Q13

/-- The same off-band divisor pays in every anchor row. -/
private theorem paid_rows (hp : p ∈ V20.survivors N) (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (160/283:ℝ) * (Base60.b N p:ℝ) ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) (hi' : i < 3) :
      (160/283:ℝ) * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have ho : q ∈ off N p := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.symm ▸ hi'⟩,hq0⟩,hd⟩
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hu,BQ03.off_size ho]) (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 3, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 3 ≤ 16)) (fun i _ _ ↦ pos i))
  rw [BQ01.card hp,Article169.BQ13.off_split,Nat.cast_add,mul_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  linarith only [side 1 (by decide) (by decide),side 2 (by decide) (by decide)]

private theorem point {a u f : ℝ} (fit : Fits (160/283 + u) a 3 4)
    (hn : threshold ≤ N) (hp : p ∈ Base57.clean N)
    (hf : u * ((start N p).card * (b N p:ℝ)) ≤ f) (hf0 : 0 ≤ f) :
    a * (((start N p).card.choose 2:ℝ) * b N p) +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + f := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := (mem_inter.mp hp).1
    have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [fit _ _ hk (Article169.R70A15.budget hv),hi,h,hf]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) hf0

private theorem aggregate {a u : ℝ} (fit : Fits (160/283 + u) a 3 4) (ha : 0 ≤ a)
    (hn : threshold ≤ N) (f : ℕ → ℝ)
    (hf : ∀ p ∈ Base57.clean N, u * ((start N p).card * (b N p:ℝ)) ≤ f p)
    (hf0 : ∀ p, 0 ≤ f p) :
    a * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + ∑ p ∈ Base57.clean N \ single N, f p := by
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
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point fit hn (mem_sdiff.mp hp).1 (hf p (mem_sdiff.mp hp).1) (hf0 p)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold w at hw
  unfold outside
  linarith only [mul_le_mul_of_nonneg_left hw ha,h3,h4,hv]

theorem mixed (hn : threshold ≤ N) :
    (320/849) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N := by
  have h : Fits (160/283 + 0) (320/849) 3 4 := by rw [add_zero]; exact finite.1
  simpa using aggregate h (by norm_num) hn (fun _ ↦ 0) (by simp) (by simp)

theorem mixed_panel (hn : threshold ≤ N) :
    (9443/16980) * (missed N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + Panel74.unused N := by
  have fit : Fits (160/283 + 589/1698) (9443/16980) 3 4 := by
    rw [show (160/283 + 589/1698:ℝ) = 1549/1698 by norm_num]
    exact finite.2
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨(mem_inter.mp (Finset.mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (Finset.mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  refine (aggregate fit (by norm_num) hn
    (fun p ↦ Article169.R66A12.row N p (R70A04.price N))
    (fun _ hp ↦ Article169.Refund74.incidence (mem_inter.mp hp).1)
    (fun _ ↦ Article169.R66A12.row_nonneg _ _ _)).trans ?_
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _))

theorem spill (hn : threshold ≤ N) (he : Even N) :
    0.015378259398999 * H N + 0.01799965738875 * (H N / Real.log N) -
      (49144/1415 - 10.8) * totalErr N < Finish67.spill N := by
  refine lt_of_lt_of_le ?_ (outside_le_spill hn)
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [mixed hn, R71A12.mixed_lower hn he, QuarticEnvelope74.bound hn he,
    R71A13.triples_with_log_finer hn he,hp,hq]

theorem rank_floor (hn : threshold ≤ N) (he : Even N) :
    0.624023967769432 * H N + 0.62664536575309 * (H N / Real.log N) -
      (49144/1415) * totalErr N - Rank70.debit N < ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Rank70.debit
  linarith only [Rank70.short_raw hn he,mixed hn,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,R71A13.triples_with_log_finer hn he,hp,hq]

/-- Keep the cubic intact for cancellation with the sieve. The unused
panel has already been credited in mixed_panel, so use Panel74.priced
directly, with no separate refund estimate. -/
theorem ranks_panel (hn : threshold ≤ N) (he : Even N) :
    0.5973387628573538 * H N + 0.60414579401715 * (H N / Real.log N) +
      3 * Base58.triples N - (199619/5660 - 9 + 41/566) * totalErr N -
      Reduction74.cost N + Panel74.surplus N < ((Band59.short N).card:ℝ) := by
  have hd := Rank70.debit_le hn
  unfold Rank70.debit at hd
  unfold Reduction74.cost
  linarith only [Rank70.short_raw hn he,mixed_panel hn,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,hd,Panel74.priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {β : ℝ} (hb : Band59.index ≤ β) :
    0.6198383345935238 * H N + 0.62664536575309 * (H N / Real.log N) -
      (199619/5660 + 41/566) * totalErr N - Reduction74.cost N + Panel74.surplus N <
      (D β N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks_panel hn he,R71A13.triples_with_log_finer hn he,hq]

theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.619838334593523 * H N - Reduction74.cost N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hk ↦ (R70A04.surplus_pos hk).le
  linarith only [floor_count hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170),
    hp,hq,hs,Band55.small_error hn hb]

/-- Cancel the triple before using any lower bound for it. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.6596153895427538 * H N + 0.60414579401715 * (H N / Real.log N) -
      (199619/5660 - 18 + 41/566) * totalErr N - Reduction74.cost N + Panel74.surplus N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks_panel hn he,hs]

#print axioms finite
#print axioms optimal
#print axioms optimal_panel
#print axioms mixed
#print axioms mixed_panel
#print axioms spill
#print axioms rank_floor
#print axioms ranks_panel
#print axioms floor_count
#print axioms eventual_floor
#print axioms joint
end Article169.Side75A16
