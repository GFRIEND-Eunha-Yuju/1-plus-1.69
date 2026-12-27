import Close85
import A85N07

/-! Cross the two signed accounts only on four- and five-anchor rows.
The actual side-pair credits are taken out of the free-row refund exactly
once. The row with one anchor is never used in this transfer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A86N15
open Finset Real Sift Charge55 Base59 Anchor57
open Base60 (b off)
open BQ16 (countAt)
open B81N14 (rows deposit anchor demand excess)
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.bounds from B76N16
open private Article169.B81N14.excess_row Article169.B81N14.mixed_price from B81N14
open private Article169.A77N16.w_max Article169.A77N16.shared
  Article169.A77N16.shared_nn Article169.A77N16.loss Article169.A77N16.loss_nn from A77N16
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.R70A15.budget from R70A15
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
local notation "sideSet" => Article169.B76N16.sides
local notation "item" => Article169.Incidence75.item
variable {N p : ℕ}

def takeRate (k : ℕ) : ℕ := if k = 4 then 875800 else if k = 5 then 452000 else 0
def keepRate (k : ℕ) : ℕ := if k = 2 then 693508 else if k = 3 then 191712 else 0

set_option maxHeartbeats 20000000 in
private theorem table :
    ∀ k ∈ range 12, ∀ j ∈ range 8, ∀ v ∈ range 8, 2 ≤ k → 100*k+120*j ≤ 1148 → v ≤ j →
    3000000 * k.choose 3 + 419730 * k.choose 2 * j + 145970 * k.choose 2 * v + keepRate k * j ≤
    3875800 * k.choose 4 + 1000000 * k * (k-2) + 629604 * k * j +
    1000000 * (k-1).choose 3 + takeRate k * v.choose 2 := by decide +kernel

theorem tariff {k j v : ℕ} (hk : 2 ≤ k) (hc : 100*k+120*j ≤ 1148) (hv : v ≤ j) :
    demand true k j + 0.02493 * (k.choose 2:ℝ) * j + 0.14597 * (k.choose 2:ℝ) * v +
      keepRate k / (10^6:ℝ) * j ≤
    (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j + ((k-1).choose 3:ℝ) +
    0.8758 * (k.choose 4:ℝ) + takeRate k / (10^6:ℝ) * v.choose 2 := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (table k (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) v (mem_range.mpr (by omega)) hk hc hv)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at h
  have hd : ((k - 2:ℕ):ℝ) = (k:ℝ)-2 := by rw [Nat.cast_sub hk];norm_num
  push_cast at h
  norm_num [demand,B81N14.third,B81N14.side,B81N14.fourth]
  linarith only [h,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) j),
    congrArg (fun x : ℝ => (k:ℝ) * x) hd]

def takeAt (N p : ℕ) := takeRate (start N p).card / (10^6:ℝ) * (b N p).choose 2
def keepAt (N p : ℕ) := keepRate (start N p).card / (10^6:ℝ) * (sideSet N p).card
def spent (N : ℕ) := ∑ p ∈ rows N, takeAt N p
def retained (N : ℕ) := ∑ p ∈ rows N, keepAt N p

private theorem surv (hp : p ∈ rows N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_sdiff.mp hp).1).1

theorem retained_nn (N : ℕ) : 0 ≤ retained N :=
  sum_nonneg fun _ _ => by unfold keepAt; positivity

/-- Every positive contribution to spent lies outside the free support. -/
theorem spent_le (hn : threshold ≤ N) : spent N ≤ (500/89) * A85N11.returned N := by
  let U := V20.survivors N \ Unified77.free N
  have hsum : spent N ≤ ∑ p ∈ U, (500/89:ℝ) * (0.1559 * (b N p).choose 2) := by
    have heq : spent N = ∑ p ∈ rows N ∩ U, takeAt N p := by
      symm
      refine sum_subset inter_subset_left fun p hp h => ?_
      have hf : p ∈ Unified77.free N := by
        by_contra hf
        exact h (mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨surv hp,hf⟩⟩)
      have hz : (start N p).card = 0 := (mem_filter.mp hf).2
      simp [takeAt,hz,takeRate]
    rw [heq]
    refine (sum_le_sum (s := rows N ∩ U) (g := fun p => (500/89:ℝ) *
      (0.1559 * (b N p).choose 2)) fun p _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity)
    have h : (takeRate (start N p).card:ℝ) / 10^6 ≤ (500/89:ℝ) * 0.1559 := by
      unfold takeRate
      split_ifs <;> norm_num
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  rw [← mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (A85N11.returned_floor hn)
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)))

private theorem row (hn : threshold ≤ N) (hp : p ∈ rows N) :
    0.02493 * ((start N p).card.choose 2:ℝ) * (sideSet N p).card +
    0.14597 * ((start N p).card.choose 2:ℝ) * b N p + keepAt N p ≤
      (R66A11.slack N p + deposit N p + anchor N p -
        demand true (start N p).card (sideSet N p).card) +
      0.8758 * ((start N p).card.choose 4:ℝ) + takeAt N p := by
  by_cases hk : 2 ≤ (start N p).card
  · have hv := surv hp
    have hb : b N p ≤ (sideSet N p).card := by rw [Article169.B76N16.js hv];omega
    have h := tariff hk (Article169.B76N16.bounds hn hv).1 hb
    unfold takeAt keepAt anchor
    have hr := B81N14.revenue hp
    dsimp only at hr
    linarith only [hr,h]
  have hne : (start N p).card ≠ 1 :=
    fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,e⟩)
  have he : (start N p).card = 0 := by omega
  have h := Article169.B81N14.excess_row true hn hp
  simpa [he,takeAt,keepAt,takeRate,keepRate,Nat.choose] using h

#print axioms tariff
#print axioms spent_le
#print axioms row
open private Article169.A76N13.family from A76N13

private theorem levy (hn : threshold ≤ N) (hp : p ∈ rows N) :
    (0.1709/0.6142) * A77N16.incidence N p +
    0.02493 * (item N p 3 + item N p 4 + item N p 5) + keepAt N p ≤
      (R66A11.slack N p + deposit N p + anchor N p -
        demand true (start N p).card (sideSet N p).card) +
      0.8758 * ((start N p).card.choose 4:ℝ) + takeAt N p := by
  have hv := surv hp
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hv] using h
  refine le_trans ?_ (row hn hp)
  rw [Article169.B76N16.js hv]
  unfold Article169.Incidence75.item
  push_cast
  linarith only [hw]

theorem aggregate (hn : threshold ≤ N) :
    (0.1709/0.6142) * (A77N16.mixed N - 1210 * (H N / 10^150)) +
      0.02493 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
        3630 * (H N / 10^150)) + retained N ≤
      excess true N + 0.8758 * Quartic70.fourth N + spent N := by
  have hw : A77N16.mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, A77N16.incidence N p := by
    refine Article169.Incidence75.kept hn (A77N16.incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold A77N16.incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [A77N16.incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := rows N) fun p hp => levy hn hp
  unfold rows at hv
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold B81N14.excess retained spent rows
  simp only [sum_sub_distrib,sum_add_distrib]
  linarith only [hw,h3,h04,h05,h4,hv]

theorem gain (hn : threshold ≤ N) (he : Even N) :
    0.00067496408464223 * H N + 0.00242545145659 * (H N / log N) + retained N ≤
      excess true N + spent N := by
  obtain ⟨f,hf⟩ := A85N15.schedule hn he
  have hp := P13.hpos (above hn)
  have hs : Article169.A77N16.loss N (Article169.R71A12.family N) ≤
      Article169.A77N16.shared N := by
    unfold Article169.A77N16.shared
    linarith only [Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
      Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
      Article169.A77N16.loss_nn N (Article169.A76N13.family N 5)]
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),hs,aggregate hn,
    Article169.B81N14.mixed_price hn he,Article169.A78N16.mixed_exact hn he,
    A85N15.fourth hn he hf,A85N15.lower_error hn hf,Article169.A77N16.loss_nn N (Triple67.window N),
    hf.cap,hf.nn 1,hf.nn 2,hf.nn 3]

#print axioms gain

open A81N14 (shortfall)
open B81N14 (carry singles)
def surplus (N : ℕ) := A85N12.saved N - A81N14.returned N - B81N14.excess true N

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold surplus A85N12.saved A85N12.rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho,A81N19.retained_gain hn,B81N19.keeps N]

def balance (N : ℕ) := (500/89) * A85N11.returned N - spent N + retained N + surplus N

theorem balance_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ balance N :=
  add_nonneg (add_nonneg (sub_nonneg.mpr (spent_le hn)) (retained_nn N)) (surplus_nn hn he)

def outstanding (N : ℕ) := A81N14.signed N + (500/89)*A85N11.rest N -
    2*A78N17.plus00 N - A80N19.offGain80 N

theorem signed_margin (hn : threshold ≤ N) (he : Even N) :
    0.00234349604815953 * H N + 6.191440014647922844 * (H N / log N) + balance N <
      outstanding N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Close85.compact_margin hn he
  unfold Close85.compact at h
  unfold outstanding balance surplus
  linarith only [h,gain hn he,A81N14.signed_eq N]

theorem signed_count (hn : threshold ≤ N) (he : Even N)
    (hb : outstanding N ≤ 0.00234349604815953 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [hb,balance_nn hn he,signed_margin hn he,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms signed_margin
#print axioms signed_count

/- Independent direct pair route. Here we spend the side-pair credit on all
multi-anchor rows and the reserve on the same row. This route is alternative
to signed_margin, so no payment from that result is added to it. -/
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A81N14.transpose Article169.A81N14.left_eq from A81N14

def potAt (k b : ℕ) : ℝ := if k = 0 then 0 else 0.8758 * (b.choose 2:ℝ)
def pot (N : ℕ) := ∑ p ∈ rows N, potAt (start N p).card (b N p)

theorem pot_le (hn : threshold ≤ N) : pot N ≤ (500/89) * A85N11.returned N := by
  let U := V20.survivors N \ Unified77.free N
  have hsum : pot N ≤ ∑ p ∈ U, (500/89:ℝ) * (0.1559 * (b N p).choose 2) := by
    have heq : pot N = ∑ p ∈ rows N ∩ U, potAt (start N p).card (b N p) := by
      symm
      refine sum_subset inter_subset_left fun p hp h => ?_
      have hf : p ∈ Unified77.free N := by
        by_contra hf
        exact h (mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨surv hp,hf⟩⟩)
      have hz : (start N p).card = 0 := (mem_filter.mp hf).2
      simp [potAt,hz]
    rw [heq]
    refine (sum_le_sum (s := rows N ∩ U) (g := fun p => (500/89:ℝ) *
      (0.1559 * (b N p).choose 2)) fun p _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity)
    unfold potAt
    split
    · positivity
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  rw [← mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (A85N11.returned_floor hn)
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)))

def netRate (k j v b : ℕ) : ℝ :=
  A85N07.rate k j v - potAt k b - ((k-1).choose 3:ℝ)

def thin (k j b : ℕ) : Prop :=
  (k = 3 ∧ b ≤ 2 ∧ j ≤ 5) ∨ (k = 4 ∧ b ≤ 4 ∧ j ≤ 5) ∨ (k = 5 ∧ b ≤ 4 ∧ 3 ≤ j)

private theorem pairs_min {m t : ℕ} (h : m ≤ t) :
    (m.choose 2:ℝ) ≤ (t.choose 2:ℝ) := by exact_mod_cast Nat.choose_le_choose 2 h

open private Article169.B76N16.data Article169.B76N16.limits
  Article169.B76N16.sizes Article169.B76N16.Y from B76N16

/-- Price every side beyond the two lowest bands at the third endpoint. -/
theorem geometry (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.087 * ((start N p).card:ℝ) + 0.1345 * (sideSet N p).card ≤
      1 + 0.0145 * (countAt N p 1:ℝ) + 0.015 * b N p := by
  have hc (i : ℕ) :
      (((sideSet N p).filter fun q => Tables.level N q = i).card:ℝ) ≤ countAt N p i := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨h,l⟩ := mem_filter.mp hq
    obtain ⟨a,d,_⟩ := Article169.B76N16.data h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,l⟩,d⟩
  have hr := sum_le_sum (s := start N p) fun r hr => (BM19.start_size hr).1
  have hq : ∀ q ∈ sideSet N p, (0.1345:ℝ) ≤ V04.size N q +
      (if Tables.level N q = 1 then 0.0295 else 0) +
      (if Tables.level N q = 2 then 0.015 else 0) := by
    intro q hq
    have hl := (Article169.B76N16.data hq).2.2.1
    split_ifs with h h' h''
    · omega
    · linarith only [(Article169.B76N16.limits hq).1]
    · have hu := (V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mp
        (show 2 ≤ Tables.level N q by omega)
      change (((239/2000:ℚ):ℝ)) ≤ V04.size N q at hu
      norm_num at hu
      linarith only [hu]
    · have hu := (V18.le_level_iff (N := N) (q := q) (j := 3) (by decide) (by decide)).mp
        (show 3 ≤ Tables.level N q by omega)
      change (((269/2000:ℚ):ℝ)) ≤ V04.size N q at hu
      norm_num at hu
      linarith only [hu]
  have hs := sum_le_sum hq
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hs
  rw [sum_const,nsmul_eq_mul,ordinary] at hr
  have h := Article169.B76N16.sizes hn hp
  unfold Article169.B76N16.Y at h
  have he := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hp)
  push_cast at he
  linarith only [h,hr,hs,hc 1,hc 2,he,Nat.cast_nonneg (α := ℝ) (start N p).card]

theorem support {k j v t : ℕ} (hb : 100*k + 120*j ≤ 1148) (hv : v ≤ t)
    (hg : 0.087 * (k:ℝ) + 0.1345 * j ≤ 1 + 0.0145 * v + 0.015 * t)
    (h : 0 < netRate k j v t) : thin k j t ∧ netRate k j v t ≤ 1.580928645 * (k.choose 3:ℝ) := by
  have h0 : 0 ≤ (t.choose 2:ℝ) := Nat.cast_nonneg _
  have hv0 : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have he : k = 3 ∨ k = 4 ∨ k = 5 := by
    by_contra! he
    have hp : 0 ≤ potAt k t := by unfold potAt;split <;> positivity
    simp only [netRate,A85N07.rate,ite_eq_right he.1,ite_eq_right he.2.1,ite_eq_right he.2.2] at h
    linarith only [h,hp,Nat.cast_nonneg (α:=ℝ) ((k-1).choose 3)]
  rcases he with rfl|rfl|rfl
  · have h7 : (j:ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
    norm_num [netRate,A85N07.rate,potAt,Nat.choose] at h hg ⊢
    have ht : t ≤ 2 := by
      by_contra! he
      have hx := pairs_min (show 3 ≤ t by omega)
      norm_num [Nat.choose] at hx
      have hx := (Nat.cast_le (α:=ℝ)).mpr hx
      push_cast at hx
      linarith only [h,h7,hx]
    have hj : j ≤ 5 := by
      by_contra! he
      linarith only [hg,show (6:ℝ) ≤ j by exact_mod_cast he,
        show (t:ℝ) ≤ 2 by exact_mod_cast ht,
        show (v:ℝ) ≤ 2 by exact_mod_cast (hv.trans ht)]
    exact ⟨Or.inl ⟨rfl,ht,hj⟩,by linarith only [h0,show (j:ℝ) ≤ 5 by exact_mod_cast hj]⟩
  · have h6 : (j:ℝ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
    norm_num [netRate,A85N07.rate,potAt,Nat.choose] at h hg ⊢
    have ht : t ≤ 4 := by
      by_contra! he
      have hx := pairs_min (show 5 ≤ t by omega)
      norm_num [Nat.choose] at hx
      have hx := (Nat.cast_le (α:=ℝ)).mpr hx
      push_cast at hx
      linarith only [h,h6,hx,hv0]
    have hj : j ≤ 5 := by
      by_contra! he
      linarith only [hg,show (6:ℝ) ≤ j by exact_mod_cast he,
        show (v:ℝ) ≤ 4 by exact_mod_cast (hv.trans ht),show (t:ℝ) ≤ 4 by exact_mod_cast ht]
    refine ⟨Or.inr (Or.inl ⟨rfl,ht,hj⟩),?_⟩
    by_cases hh : 2 ≤ t
    · have hx : (1:ℝ) ≤ t.choose 2 := by
        exact_mod_cast (show 1 ≤ t.choose 2 from Nat.choose_le_choose 2 hh)
      linarith only [hx,hv0,show (j:ℝ) ≤ 5 by exact_mod_cast hj]
    by_cases hj4 : j ≤ 4
    · linarith only [h0,hv0,show (j:ℝ) ≤ 4 by exact_mod_cast hj4]
    have hv1 : 1 ≤ v := by
      by_contra! hv1
      linarith only [hg,show (v:ℝ) = 0 by exact_mod_cast (show v = 0 by omega),
        show (t:ℝ) ≤ 1 by exact_mod_cast (show t ≤ 1 by omega),
        show (j:ℝ) = 5 by exact_mod_cast (show j = 5 by omega)]
    linarith only [h0,show (1:ℝ) ≤ v by exact_mod_cast hv1,show (j:ℝ) ≤ 5 by exact_mod_cast hj]
  · have h5 : (j:ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
    norm_num [netRate,A85N07.rate,potAt,Nat.choose] at h ⊢
    have ht : t ≤ 4 := by
      by_contra! he
      have hx := pairs_min (show 5 ≤ t by omega)
      norm_num [Nat.choose] at hx
      have hx := (Nat.cast_le (α:=ℝ)).mpr hx
      push_cast at hx
      linarith only [h,h5,hx]
    have hj : 3 ≤ j := by
      by_contra! he
      linarith only [h,h0,show (j:ℝ) ≤ 2 by exact_mod_cast (show j ≤ 2 by omega)]
    exact ⟨Or.inr (Or.inr ⟨rfl,ht,hj⟩),by linarith only [h0,h5]⟩

theorem transpose_pair (hn : threshold ≤ N) :
    Pair77.rest N - A78N03.credit N 0.222 - Window78.shortCredit N -
      A81N16.kept N - A81N14.saved N =
    A81N14.signed N - A81N14.unused N + A81N14.multi N - A85N07.legacy N := by
  have ht := Article169.A81N14.transpose hn
  unfold A78N05.ordered A81N14.misses at ht
  unfold Pair77.rest A77N08.remaining Rank75.credit A81N16.kept A80N14.Exclusion.released
    A80N14.cornerGain A81N14.multi A85N07.legacy
  linarith only [ht,Article169.A81N14.left_eq N]

#print axioms support
#print axioms transpose_pair
def netAt (N p : ℕ) := netRate (start N p).card (sideSet N p).card (countAt N p 1) (b N p)
def active (N : ℕ) := (rows N).filter fun p =>
  thin (start N p).card (sideSet N p).card (b N p)
def openRows (N : ℕ) := ∑ p ∈ active N, max 0 (netAt N p)
def overpaid (N : ℕ) := ∑ p ∈ rows N, max 0 (-netAt N p)

theorem active_row (hn : threshold ≤ N) (hp : p ∈ rows N) (h : 0 < netAt N p) :
    p ∈ active N ∧ netAt N p ≤ 1.580928645 * ((start N p).card.choose 3:ℝ) := by
  have hs := surv hp
  have he := Article169.BQ16.side_eq hs
  have hv : countAt N p 1 ≤ b N p := by omega
  have hd := support (Article169.B76N16.bounds hn hs).1 hv (geometry hn hs) h
  exact ⟨mem_filter.mpr ⟨hp,hd.1⟩,hd.2⟩

theorem thin_cap (hn : threshold ≤ N) :
    openRows N ≤ 1.580928645 * Base58.triples N := by
  have hs : active N ⊆ V20.survivors N := fun p hp => surv (mem_filter.mp hp).1
  have ht : (∑ p ∈ active N, ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [openRows,mul_sum]
  refine sum_le_sum fun p hp => max_le (by positivity) ?_
  by_cases h : 0 < netAt N p
  · exact (active_row hn (mem_filter.mp hp).1 h).2
  exact le_trans (le_of_not_gt h) (by positivity)

theorem net_identity (hn : threshold ≤ N) :
    A85N07.load N + overpaid N = openRows N + pot N + B81N14.draw N := by
  have he : openRows N = ∑ p ∈ rows N, max 0 (netAt N p) := by
    refine sum_subset (filter_subset _ _) fun p hp h => max_eq_left ?_
    exact le_of_not_gt fun hh => h (active_row hn hp hh).1
  rw [he]
  unfold A85N07.load A81N01.multi overpaid pot B81N14.draw rows
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold netAt netRate B81N14.anchor
  rw [max_def,max_def]
  split_ifs <;> linarith

def payments (N : ℕ) :=
  A81N14.unused N + (A85N07.legacy N - A78N16.rebate N) +
  0.319209514 * A81N01.two N + A85N07.highReturn N +
  (Window79.extra N - B81N14.draw N) + (500/89 * A85N11.returned N - pot N) +
  overpaid N + 2*A78N17.plus00 N + A80N13.uplift N + A79N08.choice N +
  B81N19.combined N + B81N20.recovered N + A85N15.saved N

def pairDue (N : ℕ) := A81N14.signed N + A81N14.saved N + (500/89)*A85N11.rest N +
  openRows N - payments N

theorem pair_margin (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N - Close85.pairLimit N ≤ pairDue N -
    (0.0026336544728583067 * H N + 6.191978599049586524147227031460674157 * (H N / log N)) := by
  unfold Window78.cost Close85.pairLimit A85N15.refunds Window78.credit pairDue payments
  linarith only [P13.hpos (above hn),A85N11.unconditional hn he,transpose_pair hn,
    A85N07.multi_price hn,net_identity hn]

theorem pair_count (hn : threshold ≤ N) (he : Even N)
    (hb : pairDue N ≤ 0.0026336544728583067 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  apply Close85.point hn he
  exact Or.inr (Or.inl (by
    linarith only [hb,pair_margin hn he,div_nonneg hp.le (log_natCast_nonneg N)]))

#print axioms thin_cap
#print axioms net_identity
#print axioms pair_margin
#print axioms pair_count


/-- This part of the direct credit survives after both reserve deductions. -/
def keepPair (N : ℕ) :=
  A81N14.unused N + 0.13074 * ((Side75A15.collisions N).card:ℝ) +
  0.10597 * Next75A15.singlePairs N + A81N14.shortfall N +
  0.319209514 * A81N01.two N + A85N07.highReturn N + overpaid N

theorem payments_floor (hn : threshold ≤ N) (he : Even N) :
    keepPair N + 0.00000017077 * H N + 2*A78N17.plus00 N + A80N19.offGain80 N ≤
      payments N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hl := le_max_left (0:ℝ) (A77N03.Left.base N - 0.076584186333421*H N)
  have hu := le_trans (A81N20.recovered_nonneg N) (B81N20.recovered_le hn)
  unfold payments keepPair A85N07.legacy Window78.shortCredit Window79.extra
  linarith only [hr,hb,hl,hu,pot_le hn,A78N16.saved_nonneg N,A78N03.credit_nonneg N 0.222,
    A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,
    A79N04.Estimate.fee_nonneg N,A80N13.uplift_nonneg hn he,A79N08.choice_nonneg N,
    A81N19.retained_gain hn,B81N19.keeps N,A85N15.saved_nn N]

theorem keepPair_nn (N : ℕ) : 0 ≤ keepPair N := by
  have h2 : 0 ≤ A81N01.two N := by
    refine sum_nonneg fun p _ => ?_
    unfold A81N01.pairHits
    split <;> positivity
  have hh : 0 ≤ A85N07.highReturn N := by
    refine sum_nonneg fun p _ => ?_
    unfold A85N07.high
    split <;> norm_num
  have ho : 0 ≤ overpaid N := sum_nonneg fun _ _ => le_max_left _ _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold keepPair
  linarith only [h2,hh,ho,hs,hj,A81N14.unused_nn N,
    Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card]

theorem pair_clean (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N - Close85.pairLimit N + 0.0026338252428583067 * H N +
      6.191978599049586524147227031460674157 * (H N / log N) + keepPair N ≤
    outstanding N + A81N14.saved N + openRows N := by
  have h := pair_margin hn he
  unfold pairDue at h
  unfold outstanding
  linarith only [h,payments_floor hn he]

#print axioms keepPair_nn
#print axioms pair_clean
end Article169.A86N15
