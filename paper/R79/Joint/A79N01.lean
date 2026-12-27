import Close78
import Route59.P18

/-! Localize the unused panel budget, keeping the five-band incidence proof
of A78N16. Only the first two side bands are needed on inactive singletons. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A79N01
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open Anchor57 Base59 Duo55
open Base60 (b off)
open BQ16 (countAt)
open A77N16 (mixed incidence incidence_eq)
open A78N16 (refund rebate)
open R70A15
open B76N16 (demand)
open Side75A15 (collisions)
open private Article169.A78N16.cover Article169.A78N16.mixed_exact from A78N16
open private Article169.A77N16.w_max Article169.A77N16.shared Article169.A77N16.shared_nn
  Article169.A77N16.exact0 Article169.A77N16.loss Article169.A77N16.loss_nn from A77N16
open private Article169.A76N13.family from A76N13
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.B76N16.sides Article169.B76N16.pair Article169.B76N16.js
  Article169.B76N16.limits Article169.B76N16.paid Article169.B76N16.actual
  Article169.B76N16.revenue from B76N16
open private Article169.A76N16.pair11 Article169.A76N16.kept11 from A76N16
open private Article169.R66A12.row from R66A12
open private Article169.Refund74.pair from Refund74
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.item from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.A77N04.tail_nn from A77N04
local notation "sideSet" => Article169.B76N16.sides
variable {N p r s : ℕ} {x : ℕ × ℕ}

def keys (N : ℕ) := R66A12.panel N (R70A04.price N)
def reserve (N p : ℕ) (x : ℕ × ℕ) : ℝ :=
  if p ∈ single N then
    if x ∈ start N p ×ˢ off N p then min (589/1698) (R70A04.price N x) else 0
  else if p ∈ Base57.clean N ∧ V04.size N x.2 < 0.16675 then R70A04.price N x else 0

def part (N p : ℕ) (x : ℕ × ℕ) : ℝ :=
  if modulus {x.1,x.2} ∣ N-p then reserve N p x else 0
def lowRow (N p : ℕ) := ∑ x ∈ keys N, part N p x
def saved (N p : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if modulus {x.1,x.2} ∣ N-p then R70A04.price N x else 0) - part N p x
def gain (N : ℕ) := ∑ p ∈ V20.survivors N \ R66A13.both N, ∑ x ∈ keys N, saved N p x

theorem reserve_bounds (p : ℕ) (hx : x ∈ keys N) :
    0 ≤ reserve N p x ∧ reserve N p x ≤ R70A04.price N x := by
  have h : 0 ≤ R70A04.price N x := (mem_filter.mp hx).2.le
  unfold reserve
  split_ifs <;> simp [h,le_min_iff]
  norm_num

private theorem off_upper (hs : s ∈ Base60.off N p) : V04.size N s < 0.1345 := by
  have hi := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hs).1).1).2
  have h3 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 3) (by decide) (by decide)).mpr h))
  change V04.size N s < ((269/2000:ℚ):ℝ) at h3
  norm_num at h3
  linarith only [h3]

theorem high_zero (p : ℕ) (hx : 0.16675 ≤ V04.size N x.2) : reserve N p x = 0 := by
  have h : x ∉ start N p ×ˢ off N p := by
    intro he
    have hu := off_upper (mem_product.mp he).2
    linarith
  simp [reserve,h,hx.not_gt]

theorem saved_nonneg (p : ℕ) (hx : x ∈ keys N) : 0 ≤ saved N p x := by
  unfold saved part
  split <;> exact sub_nonneg.mpr (by first | exact (reserve_bounds p hx).2 | exact le_rfl)

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N :=
  sum_nonneg fun p _ ↦ sum_nonneg fun _ hx ↦ saved_nonneg p hx

private theorem low_nn (N p : ℕ) : 0 ≤ lowRow N p :=
  sum_nonneg fun _ hx ↦ ite_nonneg (reserve_bounds p hx).1 le_rfl

private theorem split_unused (N : ℕ) :
    Panel74.unused N - gain N = ∑ p ∈ V20.survivors N \ R66A13.both N, lowRow N p := by
  unfold Panel74.unused gain
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [saved, sum_sub_distrib,lowRow,keys,Article169.R66A12.row,sub_sub_cancel]

private theorem panel_keep (hc : p ∈ Base57.clean N) (hn : p ∉ single N) (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, ∑ q ∈ sideSet N p, R70A04.price N (r,q)) ≤
      lowRow N p := by
  let t := start N p ×ˢ sideSet N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) :=
    Article169.B76N16.pair hp (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ R66A12.panel N (R70A04.price N) := fun x hx ↦ (ht x hx).1
  have he : (∑ r ∈ start N p, ∑ q ∈ sideSet N p, R70A04.price N (r,q)) =
      ∑ x ∈ t, R70A04.price N x := by rw [show t = start N p ×ˢ sideSet N p from rfl, sum_product]
  rw [he, lowRow,keys]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hx _ ↦ ite_nonneg (reserve_bounds p hx).1 le_rfl))
  refine sum_le_sum fun x hx ↦ ?_
  have hu := (Article169.B76N16.limits (mem_product.mp hx).2).2
  rw [part, ite_eq_left (ht x hx).2.1,reserve,ite_eq_right hn,ite_eq_left ⟨hc,hu⟩]


private theorem single_keep (hsp : p ∈ single N) (hp : p ∈ V20.survivors N) :
    (589/1698:ℝ) * ((start N p).card * (Base60.b N p:ℝ)) ≤
      lowRow N p := by
  let t := start N p ×ˢ Base60.off N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) := Article169.Refund74.pair hp (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ R66A12.panel N (R70A04.price N) := fun x hx ↦ (ht x hx).1
  have hc : (589/1698:ℝ) * ((start N p).card * (Base60.b N p:ℝ)) =
      ∑ _x ∈ t, (589/1698:ℝ) := by
    rw [BQ01.card hp,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_comm]
  rw [hc,lowRow,keys]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hx _ ↦ ite_nonneg (reserve_bounds p hx).1 le_rfl))
  refine sum_le_sum fun x hx ↦ ?_

  rw [part,ite_eq_left (ht x hx).2.1,reserve,ite_eq_left hsp,ite_eq_left hx,min_eq_left (ht x hx).2.2]


private theorem separate (N : ℕ) (hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N) :
    (∑ p ∈ Base57.clean N \ single N, lowRow N p) + (589/1698) * Side75A15.unusedHits N ≤
      Panel74.unused N - gain N := by
  rw [split_unused]
  let s := single N \ R66A13.both N
  have ht : s ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,
      (mem_sdiff.mp hp).2⟩
  have hd : Disjoint (Base57.clean N \ single N) s :=
    disjoint_left.mpr fun _ hp hq ↦ (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have hu : (589/1698) * Side75A15.unusedHits N ≤ ∑ p ∈ s, lowRow N p := by
    rw [Side75A15.unusedHits,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have h := single_keep (mem_sdiff.mp hp).1 (mem_sdiff.mp (ht hp)).1
    rw [(mem_filter.mp (mem_sdiff.mp hp).1).2,Nat.cast_one,one_mul] at h
    exact h
  refine (add_le_add le_rfl hu).trans ?_
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs ht)
    (fun _ _ _ ↦ low_nn _ _)



local notation "pair11" => Article169.A76N16.pair11
private def bill (N p : ℕ) : ℝ := lowRow N p
local notation "item" => Article169.Incidence75.item

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 bill
  by_cases hk : 2 ≤ (start N p).card
  · have hr := Article169.A78N16.cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h,panel_keep hc hs hv]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose,refund]
    exact add_nonneg (Recovery67.nonnegative hn hc) (low_nn _ _)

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
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N ≤
      Finish67.spill N + Panel74.unused N - gain N := by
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
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  unfold rebate
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']




private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - (698232547/28300000) * totalErr N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + rebate N + gain N <
      ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold Article169.A77N16.shared
  linarith only [ha,aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]



theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - (Window78.shortNet N - gain N) < ((Band59.short N).card:ℝ) := by
  unfold Window78.shortNet Window78.shortCredit A78N16.saved
  linarith only [raw hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,A78N15.lower_error hn he,A78N03.strip_price hn he,Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N + gain N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Window78.cost Window78.credit Window78.shortCredit A78N16.saved
  linarith only [Net78.lower hn he,Exact78.book hn,Balance78.separate hn,Cover78.upper hn he,
    raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]



#print axioms short
#print axioms combined

/-- Keys still billed by the base part of the short interval. -/
def outer (N : ℕ) := (keys N \ B76N08.strip N) \ A77N08.strip N 0.22808

theorem outer_sub (N : ℕ) : outer N ⊆ keys N := sdiff_subset.trans sdiff_subset

def inactive (N : ℕ) := V20.survivors N \ R66A13.both N

/-- This is the entire surviving support after consuming the existing
unusedHits credit. The second disjunct can only have multiple anchors. -/
def retained (N : ℕ) (x : ℕ × ℕ) := (V20.survivors N).filter fun p ↦
  modulus {x.1,x.2} ∣ N-p ∧ (p ∈ R66A13.both N ∨
    p ∈ Base57.clean N \ single N ∧ V04.size N x.2 < 0.16675)

def reduced (N : ℕ) := ∑ x ∈ outer N, R70A04.price N x * ((retained N x).card:ℝ)
def outsideGain (N : ℕ) := ∑ x ∈ outer N, ∑ p ∈ inactive N, saved N p x
def insideGain (N : ℕ) := ∑ x ∈ keys N \ outer N, ∑ p ∈ inactive N, saved N p x

theorem gain_split (N : ℕ) : gain N = outsideGain N + insideGain N := by
  unfold outsideGain insideGain gain inactive
  rw [sum_sdiff_eq_sub (outer_sub N),add_sub_cancel,sum_comm]

theorem outsideGain_nn (N : ℕ) : 0 ≤ outsideGain N :=
  sum_nonneg fun _ hx ↦ sum_nonneg fun p _ ↦ saved_nonneg p (outer_sub N hx)

theorem insideGain_nn (N : ℕ) : 0 ≤ insideGain N :=
  sum_nonneg fun _ hx ↦ sum_nonneg fun p _ ↦ saved_nonneg p (mem_sdiff.mp hx).1

private theorem single_sub (N : ℕ) : single N \ R66A13.both N ⊆ inactive N := by
  intro p hp
  exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,
    (mem_sdiff.mp hp).2⟩

private theorem single_exact (hp : p ∈ single N) :
    (∑ x ∈ outer N, part N p x) = (589/1698) * (b N p:ℝ) := by
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  let t := start N p ×ˢ off N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) :=
    Article169.Refund74.pair hv (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ outer N := by
    intro x hx
    have hu := off_upper (mem_product.mp hx).2
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(ht x hx).1,fun h ↦ ?_⟩,fun h ↦ ?_⟩
    · linarith only [hu,(mem_filter.mp h).2.1]
    · linarith only [hu,(mem_filter.mp h).2.1]
  rw [← sum_subset hs (f := part N p) (fun x _ hx ↦ by unfold t at hx; simp [part,reserve,hp,hx])]
  refine (sum_congr rfl (g := fun _ ↦ (589/1698:ℝ)) fun x hx ↦ ?_).trans ?_
  · rw [part,ite_eq_left (ht x hx).2.1,reserve,ite_eq_left hp,ite_eq_left hx,
      min_eq_left (ht x hx).2.2]
  · rw [sum_const,nsmul_eq_mul,show t = start N p ×ˢ off N p from rfl,card_product,
      (mem_filter.mp hp).2,one_mul,BQ01.card hv,mul_comm]

theorem key_exact (N : ℕ) (x : ℕ × ℕ) :
    R70A04.price N x * Anchor57.actual N x =
      R70A04.price N x * ((retained N x).card:ℝ) +
      (∑ p ∈ inactive N, saved N p x) + ∑ p ∈ single N \ R66A13.both N, part N p x := by
  have hs : (inactive N).filter (fun p ↦ p ∈ single N) = single N \ R66A13.both N := by
    ext p
    exact ⟨fun h ↦ mem_sdiff.mpr ⟨(mem_filter.mp h).2,(mem_sdiff.mp (mem_filter.mp h).1).2⟩,
      fun h ↦ mem_filter.mpr ⟨single_sub N h,(mem_sdiff.mp h).1⟩⟩
  have hi : inactive N = (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by
    ext p
    simp [inactive]
  rw [← hs,sum_filter,hi,Anchor57.actual,← Prime55.count_eq,S14.count,retained,
      mul_comm (R70A04.price N x),mul_comm (R70A04.price N x),← nsmul_eq_mul,
      ← nsmul_eq_mul,← sum_const,← sum_const,sum_filter,sum_filter,sum_filter,sum_filter,
      ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hd : modulus {x.1,x.2} ∣ N-p
  · by_cases hb : p ∈ R66A13.both N
    · simp [hd,hb]
    by_cases hs' : p ∈ single N
    · simp [saved,part,hb,hd,hs']
    simp only [saved,part,reserve,hd,hb,hs',mem_sdiff]
    by_cases hc : p ∈ Base57.clean N ∧ V04.size N x.2 < 0.16675
    · simp [hc.1,hc.2]
    · simp [hc]
  · simp [saved,part,hd]

theorem outside_exact (N : ℕ) :
    A77N08.outside N 0.22808 = reduced N + outsideGain N + (589/1698) * Side75A15.unusedHits N := by
  have h := sum_congr (s₁ := outer N) rfl (fun x _ ↦ key_exact N x)
  rw [sum_add_distrib,sum_add_distrib] at h
  refine h.trans (congrArg (fun y : ℝ ↦ reduced N + outsideGain N + y) ?_)
  rw [sum_comm,Side75A15.unusedHits,mul_sum]
  exact sum_congr rfl fun p hp ↦ single_exact (mem_sdiff.mp hp).1

section Shapes
variable {j : ℕ}

private theorem factors (hx : x ∈ keys N) :
    x.1 ∈ J12a.band N 0 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2 := by
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  exact ⟨hr,(F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1,
    (mem_filter.mp (V04.mem_band.mp hs).1).2,hne⟩

private theorem divisor (hx : x ∈ keys N) (hd : modulus {x.1,x.2} ∣ N-p) :
    x.1 * x.2 ∣ N-p := by
  rwa [modulus,prod_pair (factors hx).2.2.2] at hd

private theorem cofactor (hx : x ∈ keys N) (hp : p ∈ active N j)
    (hd : modulus {x.1,x.2} ∣ N-p) :
    x.2 ∈ rest N p ∧ ((rest N p).erase x.2).card = j - 1 - 1 ∧
      (N-p) / (x.1*x.2) = ∏ t ∈ (rest N p).erase x.2, t := by
  obtain ⟨hr,pr,ps,hne⟩ := factors hx
  have hm := divisor hx hd
  have ha : x.1 ∈ start N p :=
    mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hm⟩
  obtain ⟨a,he,_,hprod⟩ := BP01.active_anchor hp
  have heq : x.1 = a := mem_singleton.mp (he ▸ ha)
  subst a
  have hs : x.2 ∈ rest N p := by
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨ps,dvd_trans (dvd_mul_left _ _) hm,
      (Nat.sub_pos_of_lt (BP01.active_data hp).1).ne'⟩,?_⟩
    simpa only [he,mem_singleton] using hne.symm
  refine ⟨hs,by rw [card_erase_of_mem hs,BP01.rest_card hp],?_⟩
  rw [hprod,← prod_erase_mul _ _ hs,mul_comm _ x.2,← mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]

/-- The large quotient is forced even before using the rank-three hypothesis. -/
theorem quotient_order (hn : threshold ≤ N) (hx : x ∈ keys N) (hp : p ∈ active N j)
    (hd : modulus {x.1,x.2} ∣ N-p) : x.2 < (N-p) / (x.1*x.2) := by
  have hm := (mem_filter.mp (mem_filter.mp hp).1).1
  rw [BN19.removed_eq hn] at hm
  have hl : 1 - 1 / 18384000 < V04.size N (N-p) :=
    Z18.live_log_lower hn (mem_filter.mp hm).1
  obtain ⟨hr,pr,ps,_⟩ := factors hx
  have h1 := (BM19.band_size hr).2
  have h2 := (V04.mem_band.mp (mem_product.mp
    (mem_filter.mp (mem_filter.mp hx).1).1).2).2.2.2
  by_contra! h
  have hu : N-p ≤ x.1*x.2*x.2 :=
    (Nat.mul_div_cancel' (divisor hx hd)).symm.le.trans (Nat.mul_le_mul_left _ h)
  have h0 : (0:ℝ) < ((N-p:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (BP01.active_data hp).1
  have ha : (0:ℝ) < x.1 := by exact_mod_cast pr.pos
  have hb : (0:ℝ) < x.2 := by exact_mod_cast ps.pos
  have hle : V04.size N (N-p) ≤ V04.size N x.1 + V04.size N x.2 + V04.size N x.2 := by
    unfold V04.size
    rw [← add_div,← add_div,← Real.log_mul ha.ne' hb.ne',
      ← Real.log_mul (mul_pos ha hb).ne' hb.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log h0 (by exact_mod_cast hu))
      (Real.log_natCast_nonneg _)
  linarith only [hl,h1,h2,hle]

theorem three_ordered (hn : threshold ≤ N) (hx : x ∈ keys N) (hp : p ∈ active N 3)
    (hd : modulus {x.1,x.2} ∣ N-p) : p ∈ BP03.orderedHits N x := by
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hd⟩,?_⟩,quotient_order hn hx hp hd⟩
  obtain ⟨_,hc,hq⟩ := cofactor hx hp hd
  obtain ⟨q,he⟩ := card_eq_one.mp hc
  rw [hq,he,prod_singleton]
  exact BP01.prime_of_mem_rest (mem_of_mem_erase (show q ∈ (rest N p).erase x.2 by simp [he]))

theorem four_shape (hx : x ∈ keys N) (hp : p ∈ active N 4)
    (hd : modulus {x.1,x.2} ∣ N-p) :
    ∃ t u : ℕ, t < u ∧ t.Prime ∧ u.Prime ∧ shifted ≤ V04.size N t ∧
      shifted ≤ V04.size N u ∧ t ≠ x.2 ∧ u ≠ x.2 ∧ (N-p) / (x.1*x.2) = t*u := by
  obtain ⟨_,hc,hq⟩ := cofactor hx hp hd
  obtain ⟨t,u,htu,he⟩ : ∃ t u, t < u ∧ (rest N p).erase x.2 = {t,u} := by
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp hc
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.trans (pair_comm _ _)⟩
  obtain ⟨ht',ht⟩ := mem_erase.mp (show t ∈ (rest N p).erase x.2 by simp [he])
  obtain ⟨hu',hu⟩ := mem_erase.mp (show u ∈ (rest N p).erase x.2 by simp [he])
  exact ⟨t,u,htu,BP01.prime_of_mem_rest ht,BP01.prime_of_mem_rest hu,BP02.rest_lower hp ht,
    BP02.rest_lower hp hu,ht',hu',by rw [hq,he,prod_pair htu.ne]⟩
end Shapes

def marked (N j : ℕ) (x : ℕ × ℕ) :=
  (active N j).filter fun p ↦ modulus {x.1,x.2} ∣ N-p

private theorem marked_sub {j : ℕ} (hj : j = 3 ∨ j = 4) : marked N j x ⊆ retained N x := by
  intro p h
  obtain ⟨hp,hd⟩ := mem_filter.mp h
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  refine mem_filter.mpr ⟨hv,hd,Or.inl ?_⟩
  rcases hj with rfl|rfl
  · exact mem_union_left _ hp
  · exact mem_union_right _ hp

theorem high_split (hn : threshold ≤ N) (hx : x ∈ keys N) (hs : 0.16675 ≤ V04.size N x.2) :
    retained N x = (BP03.orderedHits N x ∩ active N 3) ∪ marked N 4 x := by
  ext p
  constructor
  · intro hp
    obtain ⟨_,hd,hb⟩ := mem_filter.mp hp
    rcases hb with hb|hb
    · rcases mem_union.mp hb with h3|h4
      · exact mem_union_left _ (mem_inter.mpr ⟨three_ordered hn hx h3 hd,h3⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h4,hd⟩)
    exact (hs.not_gt hb.2).elim
  · intro hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨ho,h3⟩ := mem_inter.mp h
      exact marked_sub (Or.inl rfl) (mem_filter.mpr
        ⟨h3,(mem_filter.mp (mem_filter.mp (mem_filter.mp ho).1).1).2⟩)
    exact marked_sub (Or.inr rfl) h

theorem reduced_le (N : ℕ) (x : ℕ × ℕ) :
    ((retained N x).card:ℝ) ≤ Anchor57.actual N x := by
  rw [Anchor57.actual,← Prime55.count_eq,S14.count]
  exact Nat.cast_le.mpr (card_le_card fun _ hp ↦
    mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩)

theorem multi_only (hx : x ∈ keys N) (hp : p ∈ retained N x)
    (hb : p ∉ R66A13.both N) :
    p ∈ Base57.clean N ∧ 2 ≤ (start N p).card ∧ V04.size N x.2 < 0.16675 := by
  obtain ⟨_,hd,h⟩ := mem_filter.mp hp
  obtain ⟨hm,hu⟩ := h.resolve_left hb
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hm
  have ha : x.1 ∈ start N p := mem_filter.mpr ⟨(factors hx).1,
    dvd_trans (dvd_mul_right _ _) (divisor hx hd)⟩
  have h0 := card_pos.mpr ⟨_,ha⟩
  have h1 : (start N p).card ≠ 1 := fun e ↦ hs (mem_filter.mpr ⟨hc,e⟩)
  exact ⟨hc,by omega,hu⟩

/-- No term involving outside or unusedHits remains. The gain on the
previously sieved strips is kept as an independent, nonnegative credit. -/
def net (N : ℕ) : ℝ :=
  reduced N + (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) -
    Panel74.surplus N - 0.13074 * ((collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A76N11.missed N true - B76N03.missed N -
    B76N08.missed N - A77N08.missed N 0.22808 -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N -
    Window78.shortCredit N - A78N03.credit N 0.22808 - insideGain N

theorem net_eq (N : ℕ) : net N = Window78.shortNet N - gain N := by
  unfold Window78.shortNet Strip77.rest A77N08.remaining Rank75.credit net
  rw [outside_exact,gain_split]
  ring

theorem short_net (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - net N < ((Band59.short N).card:ℝ) := by
  rw [net_eq]
  exact short hn he

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - net N < (D b170 N:ℝ) :=
  (short_net hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))

#print axioms outside_exact
#print axioms four_shape
#print axioms high_split
#print axioms net_eq
#print axioms count

/-! Remove rank-four rows having two sides below 0.2945 on the whole
interval [0.16675,0.1953125). The residual charge after the missed-hit
credit is covered by the single large side, even for two simultaneous hits. -/
def block (N : ℕ) := A76N11.strip N true ∪ B76N03.strip N

private theorem block_data (hx : x ∈ block N) :
    x ∈ R70A01.panel N ∧ 0.16675 ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.1953125 := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨ha,_,hl,hu⟩ := mem_filter.mp h
    exact ⟨ha,hl,by linarith⟩
  obtain ⟨ha,hl,hu⟩ := mem_filter.mp h
  exact ⟨ha,by linarith,hu⟩

theorem block_sub (N : ℕ) : block N ⊆ outer N := by
  intro x hx
  obtain ⟨ha,_,hu⟩ := block_data hx
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have h := (BM19.band_size hr).1
  unfold ordinary at h
  have hpos : 0 < R70A04.price N x := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith only [hu])]
    exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨hp,hd,hl,by linarith only [hu]⟩⟩,hne⟩,hpos⟩,fun h ↦ ?_⟩,fun h ↦ ?_⟩
  · exact hu.not_ge (mem_filter.mp h).2.1
  · linarith only [hu,(mem_filter.mp h).2.1]

def targets (N : ℕ) (x : ℕ × ℕ) :=
  (BP18.cell N 2).filter fun p ↦ modulus {x.1,x.2} ∣ N-p

private theorem target_sub (N : ℕ) (x : ℕ × ℕ) : targets N x ⊆ marked N 4 x :=
  fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

def residualFour (N : ℕ) (x : ℕ × ℕ) := marked N 4 x \ targets N x

theorem four_split (N : ℕ) (x : ℕ × ℕ) :
    ((marked N 4 x).card:ℝ) = ((targets N x).card:ℝ) + ((residualFour N x).card:ℝ) := by
  rw [residualFour,card_sdiff_of_subset (target_sub N x),
    Nat.cast_sub (card_le_card (target_sub N x)),add_sub_cancel]

theorem four_misses (hx : x ∈ keys N) (hp : p ∈ marked N 4 x) :
    p ∉ BP03.orderedHits N x := by
  intro ho
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  obtain ⟨t,u,_,pt,pu,_,_,_,_,he⟩ := four_shape hx ha hd
  have hq := (mem_filter.mp (mem_filter.mp ho).1).2
  rw [he] at hq
  have hte := (Nat.prime_dvd_prime_iff_eq pt hq).mp (dvd_mul_right _ _)
  exact (Nat.ne_of_lt (by simpa only [mul_one] using
    Nat.mul_lt_mul_of_pos_left pu.one_lt pt.pos)) hte

private theorem misses (hx : x ∈ keys N) :
    ((marked N 4 x).card:ℝ) ≤ Anchor57.actual N x - BP03.orderedActual N x := by
  have h : marked N 4 x ⊆ ((V20.survivors N).filter
      (fun p ↦ modulus {x.1,x.2} ∣ N-p)) \ BP03.orderedHits N x := by
    intro p hp
    obtain ⟨hc,hd⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (marked_sub (Or.inr rfl) hp)).1,hd⟩,
      four_misses hx hp⟩
  have hs : BP03.orderedHits N x ⊆ (V20.survivors N).filter
      (fun p ↦ modulus {x.1,x.2} ∣ N-p) := fun _ hp ↦ (mem_filter.mp (mem_filter.mp hp).1).1
  rw [Anchor57.actual,← Prime55.count_eq,S14.count,BP03.orderedActual,
    ← Nat.cast_sub (card_le_card hs),← card_sdiff_of_subset hs]
  exact Nat.cast_le.mpr (card_le_card h)

private def remFee (N r q : ℕ) :=
  max 0 (1877/6000 - V04.size N r - V04.size N q) / (0.178 + V04.size N r)

private theorem rem_bound (hx : x ∈ block N) :
    R70A04.price N x - Panel74.residue N x ≤ remFee N x.1 x.2 := by
  have hu := (block_data hx).2.2
  have h := (BM19.band_size (factors (outer_sub N (block_sub N hx))).1).1
  unfold ordinary at h
  have hh : R70A01.fee N x - R70A04.price N x ≤ Panel74.residue N x := le_max_right _ _
  refine le_trans (b := R70A04.price N x - (R70A01.fee N x - R70A04.price N x))
    (sub_le_sub_left hh _) ?_
  unfold R70A01.fee BN11.price Base57.pay Base57.y R70A04.price R70A04.share R66A12.high remFee
  rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith),
    max_eq_right (show (0:ℝ) ≤ 0.2945 / 3 - 0 by norm_num),
    max_eq_right (show (0:ℝ) ≤ 0.2945 - V04.size N x.2 by linarith),
    ← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right (le_max_of_le_right (by linarith)) (by linarith)

private theorem two_fees (hp : p ∈ BP18.cell N 2) (hr : start N p = {r}) :
    (∑ q ∈ BP18.low N p, remFee N r q) ≤ R70A04.surplus N p := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hp
  have hf := (BP18.mem_active.mp ha).1
  have h := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold ordinary at h
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have la := (mem_filter.mp (show a ∈ BP18.low N p by simp [he])).2
  have lb := (mem_filter.mp (show b ∈ BP18.low N p by simp [he])).2
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (BP18.high N p).card = 1 by
    rw [BP18.high_card hf,hc])
  have heq := BP18.budget hf
  rw [BP18.highSum,hu,sum_singleton,BN19.anchorSum,hr,sum_singleton,BP18.lowSum,
    he,sum_pair hab] at heq
  have hm : u ∈ rest N p := (mem_sdiff.mp (show u ∈ BP18.high N p by simp [hu])).1
  have hs := single_le_sum (f := fun q ↦ max 0 (R66A12.high N q - 0.2945 / 3))
    (fun q _ ↦ le_max_left _ _) hm
  have hx := (BP19.size_lt_one (mem_filter.mp (R64A06.active_positive ha)).1).le
  rw [he,sum_pair hab,R70A04.surplus,R66A11.cap,hr,sum_singleton,remFee,remFee,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [h])
  have hu' := le_max_right (0:ℝ) (V04.size N u - 0.2945)
  have hu'' := le_max_right (0:ℝ) (R66A12.high N u - 0.2945/3)
  have hn := le_max_left (0:ℝ) (R66A12.high N u - 0.2945/3)
  change V04.size N u - 0.2945 ≤ R66A12.high N u at hu'
  rcases max_choice (0:ℝ) (1877/6000 - V04.size N r - V04.size N a) with h1|h1 <;>
    rcases max_choice (0:ℝ) (1877/6000 - V04.size N r - V04.size N b) with h2|h2 <;>
    rw [h1,h2] <;> linarith only [h,la,lb,heq,hs,hx,hu',hu'',hn]

private theorem row_covered (hp : p ∈ BP18.cell N 2) :
    (∑ x ∈ block N, if modulus {x.1,x.2} ∣ N-p then
      R70A04.price N x - Panel74.residue N x else 0) ≤ R70A04.surplus N p := by
  have ha := (mem_filter.mp hp).1
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data ha).2.2
  let S := (block N).filter fun x ↦ modulus {x.1,x.2} ∣ N-p
  have h (x : ℕ × ℕ) (hx : x ∈ S) : x.1 = r ∧ x.2 ∈ BP18.low N p := by
    obtain ⟨hb,hd⟩ := mem_filter.mp hx
    have hk := outer_sub N (block_sub N hb)
    have hm : x.1 ∈ start N p := mem_filter.mpr
      ⟨(factors hk).1,dvd_trans (dvd_mul_right _ _) (divisor hk hd)⟩
    rw [hr,mem_singleton] at hm
    exact ⟨hm,mem_filter.mpr ⟨(cofactor hk ha hd).1,by linarith only [(block_data hb).2.2]⟩⟩
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) :=
    fun x hx y hy he ↦ Prod.ext ((h x hx).1.trans (h y hy).1.symm) he
  have hsub : S.image Prod.snd ⊆ BP18.low N p := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (h x hx).2
  rw [← sum_filter]
  refine le_trans ?_ (two_fees hp hr)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ ?_))
  · rw [sum_image hinj]
    refine sum_le_sum fun x hx ↦ ?_
    have he := rem_bound (mem_filter.mp hx).1
    rwa [(h x hx).1] at he
  · have hl := (BM19.start_size (show r ∈ start N p by simp [hr])).1
    unfold ordinary at hl
    exact div_nonneg (le_max_left _ _) (by linarith)

def covered (N : ℕ) := ∑ x ∈ block N, R70A04.price N x * ((targets N x).card:ℝ)

def residualCredit (N : ℕ) :=
  ∑ x ∈ block N, Panel74.residue N x * ((residualFour N x).card:ℝ)

/-- Aggregate the return over rows before spending any part of the surplus. -/
theorem cover_two (N : ℕ) :
    covered N + residualCredit N ≤ Panel74.surplus N + A76N11.missed N true + B76N03.missed N := by
  have h : (∑ x ∈ block N,
      (R70A04.price N x - Panel74.residue N x) * ((targets N x).card:ℝ)) ≤
      Panel74.surplus N := by
    have hsub : BP18.cell N 2 ⊆ active N 4 := filter_subset _ _
    have hh := (sum_le_sum (s := BP18.cell N 2) (fun _ hp ↦ row_covered hp)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ hp _ ↦ (R70A04.surplus_pos hp).le))
    rw [sum_comm] at hh
    refine le_trans ?_ hh
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  have hd : Disjoint (A76N11.strip N true) (B76N03.strip N) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.2.not_ge (mem_filter.mp hy).2.1
  have hm : (∑ x ∈ block N, Panel74.residue N x * ((marked N 4 x).card:ℝ)) ≤
      A76N11.missed N true + B76N03.missed N := by
    unfold A76N11.missed B76N03.missed
    rw [← sum_union hd]
    exact sum_le_sum fun _ hx ↦ mul_le_mul_of_nonneg_left
      (misses (outer_sub N (block_sub N hx))) (le_max_left _ _)
  simp only [sub_mul,sum_sub_distrib] at h
  simp only [four_split,mul_add,sum_add_distrib] at hm
  unfold covered residualCredit
  linarith only [h,hm]
#print axioms cover_two

theorem last_cell (hn : threshold ≤ N) (hx : x ∈ block N) :
    residualFour N x = (BP18.cell N 1).filter fun p ↦ modulus {x.1,x.2} ∣ N-p := by
  ext p
  constructor
  · intro h
    obtain ⟨hm,ht⟩ := mem_sdiff.mp h
    obtain ⟨hp,hd⟩ := mem_filter.mp hm
    have hl : x.2 ∈ BP18.low N p := mem_filter.mpr
      ⟨(cofactor (outer_sub N (block_sub N hx)) hp hd).1,by linarith only [(block_data hx).2.2]⟩
    have h0 := card_pos.mpr ⟨_,hl⟩
    have h2 : (BP18.low N p).card ≠ 2 := fun he ↦ ht (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,he⟩,hd⟩)
    have hu := BP18.at_most_two hn (BP18.mem_active.mp hp).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by omega⟩,hd⟩
  · intro h
    obtain ⟨hc,hd⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1,hd⟩,fun ht ↦ ?_⟩
    exact (by decide : (1:ℕ) ≠ 2) ((mem_filter.mp hc).2.symm.trans
      (mem_filter.mp (mem_filter.mp ht).1).2)

/-- Both factors of the quotient in the last cell are at least N^0.2945. -/
theorem hard_pair (hn : threshold ≤ N) (hx : x ∈ block N) (hp : p ∈ residualFour N x) :
    ∃ t u : ℕ, t < u ∧ t.Prime ∧ u.Prime ∧ 0.2945 ≤ V04.size N t ∧
      0.2945 ≤ V04.size N u ∧ (N-p) / (x.1*x.2) = t*u := by
  rw [last_cell hn hx] at hp
  obtain ⟨hc,hd⟩ := mem_filter.mp hp
  obtain ⟨ha,hl⟩ := mem_filter.mp hc
  obtain ⟨hs,hcard,hq⟩ := cofactor (outer_sub N (block_sub N hx)) ha hd
  have hs' : x.2 ∈ BP18.low N p :=
    mem_filter.mpr ⟨hs,by linarith only [(block_data hx).2.2]⟩
  have he : BP18.low N p = {x.2} := by
    obtain ⟨q,hq⟩ := card_eq_one.mp hl
    rwa [show x.2 = q from mem_singleton.mp (hq ▸ hs')]
  have lower (q : ℕ) (hm : q ∈ (rest N p).erase x.2) :
      q.Prime ∧ 0.2945 ≤ V04.size N q := by
    have hq := mem_of_mem_erase hm
    refine ⟨BP01.prime_of_mem_rest hq,le_of_not_gt fun h ↦ ?_⟩
    have hh : q ∈ BP18.low N p := mem_filter.mpr ⟨hq,h⟩
    rw [he,mem_singleton] at hh
    exact (mem_erase.mp hm).1 hh
  obtain ⟨t,u,htu,hpair⟩ : ∃ t u, t < u ∧ (rest N p).erase x.2 = {t,u} := by
    obtain ⟨a,b,hab,h⟩ := card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨a,b,hh,h⟩
    · exact ⟨b,a,hh,h.trans (pair_comm _ _)⟩
  obtain ⟨pt,lt⟩ := lower t (by simp [hpair])
  obtain ⟨pu,lu⟩ := lower u (by simp [hpair])
  exact ⟨t,u,htu,pt,pu,lt,lu,by rw [hq,hpair,prod_pair htu.ne]⟩

def factor (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if V04.size N x.2 < 0.18375 then 0.60153954 else 0.42836467

theorem net_fee (hx : x ∈ block N) :
    R70A04.price N x - Panel74.residue N x ≤ factor N x * R70A04.price N x := by
  refine (rem_bound hx).trans ?_
  have hr := BM19.band_size (factors (outer_sub N (block_sub N hx))).1
  unfold ordinary at hr
  obtain ⟨_,hl,hu⟩ := block_data hx
  unfold remFee R70A04.price R70A04.share R66A12.high
  rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith),
    max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [hr.1])
  unfold factor
  split <;> apply max_le <;> linarith [hr.1]

#print axioms hard_pair
#print axioms net_fee

/-- Exact bill on the block. The first term uses only ordered active hits.
The second uses only the two large remaining primes of hard_pair. -/
def blockBill (N : ℕ) :=
  ∑ x ∈ block N, (R70A04.price N x * ((BP03.orderedHits N x ∩ active N 3).card:ℝ) +
    (R70A04.price N x - Panel74.residue N x) * ((residualFour N x).card:ℝ))

def capped (N : ℕ) :=
  ∑ x ∈ block N, R70A04.price N x * (BP03.orderedActual N x +
    factor N x * ((residualFour N x).card:ℝ))

def excess (N : ℕ) := Panel74.surplus N + A76N11.missed N true + B76N03.missed N -
  (covered N + residualCredit N)

theorem excess_nonneg (N : ℕ) : 0 ≤ excess N := sub_nonneg.mpr (cover_two N)

theorem block_bound (N : ℕ) : blockBill N ≤ capped N := by
  refine sum_le_sum fun x hx ↦ ?_
  have hk := outer_sub N (block_sub N hx)
  have h : ((BP03.orderedHits N x ∩ active N 3).card:ℝ) ≤ BP03.orderedActual N x :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  rw [mul_add,mul_left_comm (R70A04.price N x) (factor N x),← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h (mem_filter.mp hk).2.le)
    (mul_le_mul_of_nonneg_right (net_fee hx) (Nat.cast_nonneg _))

theorem block_exact (hn : threshold ≤ N) :
    (∑ x ∈ block N, R70A04.price N x * ((retained N x).card:ℝ)) =
      blockBill N + (covered N + residualCredit N) := by
  unfold blockBill covered residualCredit
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  have hk := outer_sub N (block_sub N hx)
  have hd : Disjoint (BP03.orderedHits N x ∩ active N 3) (marked N 4 x) :=
    disjoint_left.mpr fun _ h3 h4 ↦ four_misses hk h4 (mem_inter.mp h3).1
  rw [high_split hn hk (block_data hx).2.1,card_union_of_disjoint hd,Nat.cast_add,four_split]
  ring

def restCost (N : ℕ) : ℝ :=
  (∑ x ∈ outer N \ block N, R70A04.price N x * ((retained N x).card:ℝ)) +
    (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) -
    0.13074 * ((collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - B76N08.missed N - A77N08.missed N 0.22808 -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N -
    Window78.shortCredit N - A78N03.credit N 0.22808 - insideGain N

theorem splice (hn : threshold ≤ N) :
    Window78.shortNet N - gain N = restCost N + blockBill N - excess N := by
  rw [← net_eq]
  unfold net reduced restCost excess
  rw [sum_sdiff_eq_sub (block_sub N),block_exact hn]
  ring

theorem short_block (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - (restCost N + blockBill N - excess N) <
      ((Band59.short N).card:ℝ) := by
  rw [← splice hn]
  exact short hn he

theorem count_block (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - (restCost N + capped N) < (D b170 N:ℝ) := by
  have h := (short_block hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  linarith only [h,block_bound N,excess_nonneg N]

#print axioms block_bound
#print axioms splice
#print axioms short_block
#print axioms count_block

theorem block_eq (N : ℕ) :
    block N = (outer N).filter fun x ↦ 0.16675 ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.1953125 := by
  ext x
  refine ⟨fun h ↦ mem_filter.mpr ⟨block_sub N h,(block_data h).2⟩,fun h ↦ ?_⟩
  obtain ⟨ho,hl,hu⟩ := mem_filter.mp h
  have hkey := outer_sub N ho
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hkey).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,ha,_⟩ := V04.mem_band.mp hs
  have hpanel : x ∈ R70A01.panel N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,
      V04.mem_band.mpr ⟨hp,hd,ha,by linarith only [hu]⟩⟩,hne⟩,?_⟩
    unfold R70A01.level
    linarith only [(BM19.band_size hr).2,hu]
  rcases lt_or_ge (V04.size N x.2) 0.18375 with ha|ha
  · exact mem_union_left _ (mem_filter.mpr ⟨hpanel,Or.inl rfl,hl,ha⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hpanel,ha,hu⟩)

/-- All inactive rows with a high side give a full-price return. -/
def dropped (N : ℕ) (x : ℕ × ℕ) :=
  (inactive N).filter fun p ↦ modulus {x.1,x.2} ∣ N-p

theorem full_return (hs : 0.16675 ≤ V04.size N x.2) :
    (∑ p ∈ inactive N, saved N p x) = R70A04.price N x * ((dropped N x).card:ℝ) := by
  simp only [saved,part,high_zero _ hs,ite_self,sub_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

def freed (N : ℕ) := ∑ x ∈ outer N with 0.16675 ≤ V04.size N x.2 ∧ V04.size N x.2 ≤ 0.2945,
  ((dropped N x).card:ℝ)

theorem gain_floor (N : ℕ) : (589/1698) * freed N ≤ gain N := by
  rw [gain_split]
  refine le_trans ?_ (le_add_of_nonneg_right (insideGain_nn N))
  unfold freed outsideGain
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x ↦ 0.16675 ≤ V04.size N x.2 ∧ V04.size N x.2 ≤ 0.2945) (outer N))
    (fun x hx _ ↦ sum_nonneg fun p _ ↦ saved_nonneg p (outer_sub N hx)))
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨ho,hl,hu⟩ := mem_filter.mp hx
  rw [full_return hl]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hr := BM19.band_size (factors (outer_sub N ho)).1
  unfold ordinary at hr
  rw [R70A04.price,le_div_iff₀ (by linarith only [hr.1])]
  unfold R70A04.share R66A12.high
  rw [max_eq_left (sub_nonpos.mpr hu)]
  exact le_max_of_le_right (by linarith only [hr.2])

theorem count_freed (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - Window78.shortNet N + (589/1698) * freed N <
      (D b170 N:ℝ) := by
  linarith only [count hn he,net_eq N,gain_floor N]

#print axioms block_eq
#print axioms count_freed

/-- Spend the previously available label-seven base cap exactly once.
Only the ordered prime-quotient bill remains on that label. -/
def sixth (N : ℕ) :=
  ∑ x ∈ A76N11.strip N true, R70A04.price N x * (BP03.orderedActual N x +
    factor N x * ((residualFour N x).card:ℝ))
def orderedSeven (N : ℕ) :=
  ∑ x ∈ B76N03.strip N, R70A04.price N x * BP03.orderedActual N x
def offset (N : ℕ) := max 0 (A77N03.Left.base N - 0.076584186333421 * H N)

theorem seventh (N : ℕ) :
    capped N - offset N ≤ sixth N + 0.57163533 * orderedSeven N +
      0.03280595970593439663607 * H N := by
  have hd : Disjoint (A76N11.strip N true) (B76N03.strip N) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.2.not_ge (mem_filter.mp hy).2.1
  have hb : capped N ≤ sixth N +
      (0.57163533 * orderedSeven N + 0.42836467 * A77N03.Left.base N) := by
    unfold capped block
    rw [sum_union hd]
    refine add_le_add le_rfl ?_
    unfold orderedSeven A77N03.Left.base
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    have hk := outer_sub N (block_sub N (mem_union_right _ hx))
    have hs : ((residualFour N x).card:ℝ) ≤ Anchor57.actual N x - BP03.orderedActual N x := by
      exact le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) (misses hk)
    have he : factor N x = 0.42836467 := ite_eq_right (mem_filter.mp hx).2.1.not_gt
    rw [he,mul_left_comm (0.57163533:ℝ),mul_left_comm (0.42836467:ℝ) (R70A04.price N x),
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (mem_filter.mp hk).2.le
  unfold offset
  linarith only [hb,le_max_left (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N),
    le_max_right (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N)]

theorem count_seventh (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - (restCost N + offset N + sixth N +
        0.57163533 * orderedSeven N + 0.03280595970593439663607 * H N) <
      (D b170 N:ℝ) := by
  linarith only [count_block hn he,seventh N]

#print axioms gain_floor
#print axioms count_seventh
end Article169.A79N01
