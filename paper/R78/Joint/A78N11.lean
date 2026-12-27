import Pair77
import A77N11
import A77N15
import A77N16

/-! Refund the base prices not used by the multiple-anchor certificate.
The low-strip taper is identically zero on its critical five-anchor rows.
The singleton allowance charges only early side primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.A78N11
open Finset Sift Anchor57 Base59 Charge55 Filter R70A15
open Base60 (b off)
open BQ16 (countAt)
open B76N16 (demand)
open Side75A15 (collisions)
open A77N16 (incidence incidence_eq mixed gap gap_bounds)
open B76N15 (taper addend bonus)
open private Article169.A77N16.cover Article169.A77N16.margin Article169.A77N16.w_max
  Article169.A77N16.W Article169.A77N16.mixed_exact Article169.A77N16.exact3
  Article169.A77N16.common Article169.A77N16.shared Article169.A77N16.loss_nn
  Article169.A77N16.loss Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A77N15.short5 from A77N15
open private Article169.A76N15.localCount from A76N15
open private Article169.B76N15.lc_le from B76N15
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.js
  Article169.B76N16.limits Article169.B76N16.paid Article169.B76N16.pair
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue from B76N16
open private Article169.A76N16.sides Article169.A76N16.pair11
  Article169.A76N16.kept11 from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.item from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.A76N13.family Article169.A76N13.fifth from A76N13
open private Article169.B76N13.fourth from B76N13
local notation "sideSet" => Article169.B76N16.sides
local notation "pair11" => Article169.A76N16.pair11
local notation "item" => Article169.Incidence75.item
local notation "row" => Article169.R66A12.row
local notation "price" => R70A04.price
variable {N p q r : ℕ}

def used (N p : ℕ) := ∑ r ∈ start N p, ∑ q ∈ sideSet N p, price N (r,q)
def release (N : ℕ) := Panel74.unused N -
    (∑ p ∈ Base57.clean N \ single N, used N p) - 589/1698 * Side75A15.unusedHits N
def singleton (N : ℕ) := (∑ p ∈ single N,
    A77N15.tariff (start N p).card (A77N15.hits N p)) + 0.024 * A77N15.residue N
def gain (N : ℕ) := release N + bonus N + singleton N

private theorem taper_cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3)
      (countAt N p 4) (countAt N p 5) + 0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      addend N p ≤ Article169.B76N16.revenue N p := by
  by_cases hu : (start N p).card ≤ 4
  · obtain ⟨hb,_,hm⟩ := Article169.B76N16.bounds hn hp
    have hv := Next75A15.one_le_side hp
    have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤
        (sideSet N p).card := by rw [Article169.B76N16.js hp]; omega
    have hf := Article169.A77N16.margin hp
    have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right
      (show 0.283 * 0.38 * ((start N p).card.choose 2:ℝ) ≤ ((start N p).card:ℝ) by
        generalize (start N p).card = k at *
        interval_cases k <;> norm_num [Nat.choose]) (gap_bounds hp).1
    have hz := mul_le_mul_of_nonneg_left (Article169.B76N15.lc_le hn p)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04122) (le_max_left (0:ℝ)
        (1 - (((start N p).card:ℝ)-1)/4)))
    change addend N p ≤ 0.04122 * taper (start N p).card * pair11 N p at hz
    unfold Article169.A76N16.pair11 at hz
    unfold Article169.B76N16.mass
    linarith only [h1,h2,hz,Article169.A77N15.short5 hk hu hb hc]
  · have ht : taper (start N p).card = 0 := by
      have h : (5:ℝ) ≤ (start N p).card := by exact_mod_cast (show 5 ≤ (start N p).card by omega)
      exact max_eq_left (by linarith only [h])
    rw [addend,ht,mul_zero,zero_mul,add_zero]
    exact Article169.A77N16.cover hn hp hk

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) + addend N p ≤
        Recovery67.extra N p + used N p := by
  obtain ⟨hc,hs⟩ := Finset.mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 used
  by_cases hk : 2 ≤ (start N p).card
  · have hr := taper_cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hl := Article169.B76N15.lc_le hn p
    rw [Article169.A76N16.pair11,hz,Nat.cast_zero,zero_mul] at hl
    have hc0 := Nat.cast_nonneg (α:=ℝ) (Article169.A76N15.localCount N p)
    have h0 := le_antisymm hl hc0
    rw [addend,h0,mul_zero,add_zero]
    have hpos : 0 ≤ ∑ r ∈ start N p, ∑ q ∈ sideSet N p, price N (r,q) :=
      sum_nonneg fun r hr ↦ sum_nonneg fun q hq ↦
        (by linarith only [(Article169.B76N16.pair hv hr hq).2.2])
    norm_num [hz,Nat.choose]
    exact add_nonneg (Recovery67.nonnegative hn hc) hpos

/-- A single charge on each of 001, 002, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + gain N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦ point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs := A77N15.single_refund hn
  simp only [outside,A77N15.newRow,sum_add_distrib] at hs
  have hb : (∑ p ∈ Base57.clean N \ single N, addend N p) +
      (∑ p ∈ single N, addend N p) = bonus N :=
    sum_sdiff (show single N ⊆ Base57.clean N from filter_subset _ _)
  unfold gain release singleton
  linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs,hb]

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60728025224482888 * H N + 0.61477553398036405 * (H N / Real.log N) +
      3 * Base58.triples N - (698232547/28300000) * totalErr N - 0.6142 * Article169.A77N16.shared N -
      Short76.cost N + gain N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h4 := Article169.B76N13.fourth hn he
  have h5 := Article169.A76N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold Article169.A77N16.shared
  linarith only [ha,aggregate hn,Article169.A77N16.mixed_exact hn he,Article169.A77N16.exact3 hn he,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60728025224482888 * H N + 0.61477553398036405 * (H N / Real.log N) +
      3 * Base58.triples N - (750378127/28300000) * totalErr N -
      Short76.cost N + gain N < ((Band59.short N).card:ℝ) := by
  linarith only [raw hn he,Article169.A77N16.common hn he,Article169.A77N16.loss_nn N (Triple67.window N)]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62977982398099888 * H N + 0.63727510571630905 * (H N / Real.log N) -
      (952932547/28300000) * totalErr N -
      Short76.cost N + gain N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.common hn he,Article169.A77N16.shared_nn N,hq]


#print axioms before
#print axioms short

/-- Price of all actual base incidences at or above a side cutoff. -/
def late (N p : ℕ) (u : ℝ) :=
  ∑ x ∈ R66A12.panel N (price N) with u ≤ V04.size N x.2,
    if modulus {x.1,x.2} ∣ N-p then price N x else 0

theorem late_nonneg (N p : ℕ) (u : ℝ) : 0 ≤ late N p u :=
  sum_nonneg fun _ hx ↦ ite_nonneg (mem_filter.mp (mem_filter.mp hx).1).2.le le_rfl

/-- Early marks are disjoint from the entire late part of the bill. -/
private theorem two_parts (hp : p ∈ V20.survivors N) {s : Finset ℕ} {u : ℝ}
    (hs : s ⊆ sideSet N p) (hu : ∀ q ∈ s, V04.size N q < u) :
    (∑ r ∈ start N p, ∑ q ∈ s, price N (r,q)) + late N p u ≤ row N p (price N) := by
  let t := start N p ×ˢ s
  let A := R66A12.panel N (price N)
  let f := fun x : ℕ × ℕ ↦ if modulus {x.1,x.2} ∣ N-p then price N x else 0
  have ht (x : ℕ × ℕ) (hx : x ∈ t) := Article169.B76N16.pair hp
    (mem_product.mp hx).1 (hs (mem_product.mp hx).2)
  have h : t ⊆ A.filter (fun x ↦ ¬ u ≤ V04.size N x.2) := fun x hx ↦
    mem_filter.mpr ⟨(ht x hx).1,not_le.mpr (hu x.2 (mem_product.mp hx).2)⟩
  change _ + _ ≤ ∑ x ∈ A, f x
  rw [← sum_filter_add_sum_filter_not A (fun x ↦ u ≤ V04.size N x.2) f,add_comm]
  refine add_le_add le_rfl (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) h
    (fun _ hx _ ↦ ite_nonneg (mem_filter.mp (mem_filter.mp hx).1).2.le le_rfl)))
  rw [← sum_product']
  refine sum_le_sum fun x hx ↦ ?_
  exact (ite_eq_left (ht x hx).2.1).symm.le

/-- The minimum 589/1698 is attained only at the open endpoint.
Keep the anchor deficit at each genuine off-band hit. -/
def deficit (N p : ℕ) := (∑ r ∈ start N p, (0.105 - V04.size N r)) * (b N p:ℝ)

theorem deficit_nonneg (N p : ℕ) : 0 ≤ deficit N p :=
  mul_nonneg (sum_nonneg fun _ hr ↦ sub_nonneg.mpr (BM19.start_size hr).2.le)
    (Nat.cast_nonneg _)

private theorem lower_price (hr : r ∈ start N p) (hq : q ∈ off N p) :
    589/1698 + (589000/480534) * (0.105 - V04.size N r) ≤ price N (r,q) := by
  obtain ⟨h0,h1⟩ := BM19.start_size hr
  unfold ordinary at h0
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h0]
  have hy := BQ03.off_size hq
  rw [R70A04.price,le_div_iff₀ hd,R70A04.share,R66A12.high,
    max_eq_left (show V04.size N q - 0.2945 ≤ 0 by linarith only [hy])]
  refine le_max_of_le_right ?_
  linarith only [sq_nonneg (0.105 - V04.size N r)]

private theorem one_part (hp : p ∈ single N) :
    (589/1698) * b N p + (589000/480534) * deficit N p + late N p 0.1345 ≤
      row N p (price N) := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have hs : off N p ⊆ sideSet N p := fun q hq ↦ mem_union_left _ (mem_union_left _ hq)
  refine le_trans (add_le_add ?_ le_rfl) (two_parts hv hs fun _ hq ↦ BQ03.off_size hq)
  have h := sum_le_sum (s := start N p) fun r hr ↦
    sum_le_sum (s := off N p) fun q hq ↦ lower_price hr hq
  refine le_trans ?_ h
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← BQ01.card hv,
    (mem_filter.mp hp).2,Nat.cast_one,one_mul,deficit]
  ring_nf
  exact le_rfl

def cold (N : ℕ) :=
  (∑ p ∈ Base57.clean N \ single N, late N p 0.16675) +
  ∑ p ∈ single N \ R66A13.both N, ((589000/480534) * deficit N p + late N p 0.1345)

theorem cold_nonneg (N : ℕ) : 0 ≤ cold N :=
  add_nonneg (sum_nonneg fun _ _ ↦ late_nonneg _ _ _) (sum_nonneg fun _ _ ↦
    add_nonneg (mul_nonneg (by norm_num) (deficit_nonneg _ _)) (late_nonneg _ _ _))

theorem cold_le (N : ℕ) : cold N ≤ release N := by
  let A := Base57.clean N \ single N
  let B := single N \ R66A13.both N
  have hs : A ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨(mem_inter.mp (Finset.mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (Finset.mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have ht : B ⊆ V20.survivors N \ R66A13.both N := fun p hp ↦
    Finset.mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1,(Finset.mem_sdiff.mp hp).2⟩
  have hd : Disjoint A B :=
    disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hu : (∑ p ∈ A, row N p (price N)) + (∑ p ∈ B, row N p (price N)) ≤ Panel74.unused N := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hs ht)
      (fun _ _ _ ↦ Article169.R66A12.row_nonneg _ _ _)
  have h1 := sum_le_sum (s := A) fun p hp ↦
    two_parts (Finset.mem_sdiff.mp (hs hp)).1 (Subset.refl _) (fun _ hq ↦ (Article169.B76N16.limits hq).2)
  have h2 := sum_le_sum (s := B) fun _ hp ↦ one_part (Finset.mem_sdiff.mp hp).1
  simp only [sum_add_distrib,← mul_sum] at h1 h2
  unfold release cold used Side75A15.unusedHits
  dsimp only [A,B] at h1 h2 hu
  rw [sum_add_distrib,← mul_sum]
  linarith only [h1,h2,hu]

theorem singleton_nonneg (N : ℕ) : 0 ≤ singleton N :=
  add_nonneg (sum_nonneg fun _ _ ↦ by unfold A77N15.tariff; positivity)
    (mul_nonneg (by norm_num) (A77N15.residue_nonneg N))

theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    cold N + singleton N + 0.00000019694 * H N - 0.204039 * totalErr N < gain N := by
  unfold gain
  linarith only [cold_le N,B76N15.bonus_lower hn he]

#print axioms cold_le
#print axioms gain_lower

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N := by
  have hb : 0 ≤ bonus N := sum_nonneg fun _ _ ↦ by unfold addend taper; positivity
  exact add_nonneg (add_nonneg ((cold_nonneg N).trans (cold_le N)) hb) (singleton_nonneg N)

open private Article169.A77N11.mixedCost Article169.A77N11.sameCost Article169.A77N11.fee
  Article169.A77N11.cost Article169.A77N11.shared Article169.A77N11.loss from A77N11
open private Article169.Next75A17.digit from Next75A17
open private Article169.A76N18.base_nn from A76N18
open private Article169.R70A16.tri12_local Article169.R70A16.cube1_local Article169.R70A16.tri21_local
  Article169.R70A16.loss Article169.R70A16.code from R70A16
local notation "pc" => Article169.A77N11.cost
local notation "pf" => Article169.A77N11.fee
local notation "loss3" => Article169.R70A16.loss
section
open Duo55 GoldbachBelowTwo.Sieve Fine66
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R70A16.inner Article169.R70A16.cells Article169.R70A16.value
  Article169.R70A16.compression Article169.R70A16.align2 Article169.R70A16.cover
  Article169.R70A16.local_sieve Article169.R70A16.code_band Article169.R70A16.main_le from R70A16

-- Rounded inner integrals for the 61 sums of endpoints of band 2.
private def row22 (t : ℕ) : ℚ :=
  (([27376864059914449, 27479579787087651, 27583070004808152, 27687343515325193, 27792409254925952,
    27898276296499434, 28004953852159507, 28112451275928672, 28220778066484236, 28329943869968558,
    28439958482865152, 28550831854942440, 28662574092267023, 28775195460288395, 28888706386997094,
    29003117466158325, 29118439460623188, 29234683305719679, 29351860112725728, 29469981172426601,
    29589057958759061, 29709102132544781, 29830125545315568, 29952140243233040, 30075158471105504,
    30199192676504854, 30324255513986408, 30450359849414713, 30577518764398431, 30705745560837537,
    30835053765586164, 30965457135234550, 31096969661013641, 31229605573826068, 31363379349407293,
    31498305713620885, 31634399647892024, 31771676394783451, 31910151463718263, 32049840636854076,
    32190759975113264, 32332925824374138, 32476354821828105, 32621063902508031, 32767070305993214,
    32914391583296583, 33063045603939935, 33213050563223219, 33364424989694149, 33517187752824582,
    33671358070900425, 33826955519132003, 33984000037992155, 34142511941789533, 34302511927484925,
    34464021083758659, 34627060900337517, 34791653277589842, 34957820536397937, 35125585428317119,
    35294971146031252] : List ℕ).getD (t-166) 0 : ℚ) / 10^17

private theorem rows22 : ∀ t ∈ Icc 166 226,
    Article169.R70A16.inner (Article169.R70A16.cells 2) t ≤ row22 t := by
  decide +kernel

private theorem num22 : Article169.R70A16.value (Article169.R70A16.cells 2)
    (Article169.R70A16.cells 2) ≤ 0.004312333743631 := by
  refine (Article169.R70A16.compression (by decide) Article169.R70A16.align2 rows22).trans ?_
  decide +kernel

private theorem cube2_local (hn : threshold ≤ N) (he : Even N) :
    cube N 2 ≤ 0.009273199028221 * H N + Article169.R70A16.loss N (fun k ↦ k = 0) := by
  have hs := Article169.R70A16.cover hn (by decide : 2 < 3)
  have heq : cube N 2 = ∑ t ∈ (J12a.band N 2).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 2).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 2).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 2).powersetCard 3, Article169.R70A16.code N t = 0 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 0) hk).trans (add_le_add ?_ le_rfl)
  refine (Article169.R70A16.main_le hn he hs (K := 0.004312333743631/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr num22
    norm_num at h ⊢
    exact h
  · refine (mul_le_mul_of_nonneg_left (R66A10.scale hn he) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

end

private theorem joint_triples (N : ℕ) :
    0.0115 * loss3 N (fun k ↦ k = 3) + 0.0415 * loss3 N (fun k ↦ k = 2) +
    0.0715 * loss3 N (fun k ↦ k = 1) + 0.1015 * loss3 N (fun k ↦ k = 0) ≤
    0.1015 * Next75A17.tripleErr N := by
  simp only [Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [hx]

/-- Price the three pair cells by their rectangle integrals, sharing the
absolute error between distinct labels. The triple labels are disjoint too. -/
theorem spent_upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.023331005813991 * H N + 0.26801 * totalErr N := by
  have n : 12.90233953981291 * (0.0555*pc 1 1/2 + 0.0405*pc 1 2 + 0.0255*pc 2 2/2) ≤
      (0.019247484773423:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr n
  push_cast at hc
  have h12 := Article169.A77N11.mixedCost hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  have h11 := Article169.A77N11.sameCost hn he (by decide : 1 < 3)
  have h22 := Article169.A77N11.sameCost hn he (by decide : 2 < 3)
  norm_num [Article169.Next75A17.digit] at h12 h11 h22
  have hf (k : ℕ) : 0 ≤ pf N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : BE11.base N ≤ 12.90233953981291 * H N := R71A10.scale_sharp hn he
  have hpair : 0.0555 * BQ16.diag N 1 + 0.0405 * BQ16.cross N 1 2 + 0.0255 * BQ16.diag N 2 ≤
      0.019247484773423 * H N + 0.1665 * totalErr N := by
    linarith only [h11,h12,h22,Article169.A77N11.shared hn he,hf 1,hf 4,hf 5,hf 8,hs,
      mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he)]
  have ht := cube2_local hn he
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Pair77.spent_eq]
  linarith only [hpair,ht,hp,joint_triples N,Article169.R70A16.cube1_local hn he,
    Article169.R70A16.tri21_local hn he,Article169.R70A16.tri12_local hn he,
    Next75A17.joint_error hn he,R70A12.marked_le N,Band55.total_nonneg N,P13.hpos (above hn)]

#print axioms spent_upper

private theorem joint_count (hn : threshold ≤ N) (he : Even N) :
    5.956252742707748 * H N + 5.963748024437799 * (H N / Real.log N) -
      40.493 * totalErr N - Surplus77.cost N - (OffDiagonal.count N:ℝ) + gain N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Surplus77.cost
  linarith only [Surplus77.lower hn he,Unified77.book hn,before hn he,
    R71A13.triples_with_log_finer hn he,Band55.total_nonneg N,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def rest (N : ℕ) := Pair77.rest N - gain N
def cost (N : ℕ) := rest N + (500/89) * (Pair77.charge N - Pair77.rebate N)

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.28166292525955 * H N + 5.963748024437799 * (H N / Real.log N) -
      43.834 * totalErr N - cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := joint_count hn he
  unfold Surplus77.cost at h
  unfold cost A78N11.rest
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,spent_upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

/-- Version for the original Pair77 ledger, with refunds on actual rows. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    5.28166312219955 * H N + 5.963748024437799 * (H N / Real.log N) -
      44.038039 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) +
      cold N + singleton N < (D b170 N:ℝ) := by
  have h := count hn he
  unfold cost A78N11.rest at h
  unfold Pair77.cost
  linarith only [h,gain_lower hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02822471351418 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + A77N09.gain N + cold N + singleton N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [direct hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms gain_nonneg
#print axioms count
#print axioms direct
#print axioms eventual

end Article169.A78N11
