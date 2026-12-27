import Tight89
import B89N17
import B89N20
import Fine89

/-! Cross the signed moment bound with the observed panel bill.
The peak is paid on the left-to-panel transition and returned on the
panel-to-blank transition. The profile includes the unused error once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A90N17
open Finset Real Charge55
open Cut87 (bill)
open Close86 (gap)
open A88N14 (unusedError)
open A86N11 (countPairs)
open A81N07 (stage)
open C86N01 (blank)
open C86N04 (peak)
open B89N17 (fringe fringe_bill)
open B89N12 (profile medium pairCharge)
open Tight89 (extra)
variable {N : ℕ}

theorem split_peak (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + bill N (peak N) + 0.0620016039864 * H N := by
  have hs : fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) + bill N (fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ fringe N = Panel87.middle N by
      ext p; simp [fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [fringe_bill hn he,h2,hx,hi,hr,hp',B89N05.Triangle.central hn he]

def peakSlack (N : ℕ) := 0.000098 * H N - bill N (peak N)
def midSlack (N : ℕ) := 0.084813365674 * H N - medium N
def pairSlack (N : ℕ) := 0.0507067888733172803005 * H N +
  0.1225 * A79N13.sideErr N - pairCharge N

theorem slacks (hn : threshold ≤ N) (he : Even N) :
    0 ≤ peakSlack N ∧ 0 ≤ midSlack N ∧ 0 ≤ pairSlack N := by
  refine ⟨sub_nonneg.mpr (B89N17.Peak.peak_bill hn he),
    sub_nonneg.mpr (A88N14.stage_price hn he),sub_nonneg.mpr ?_⟩
  rw [B89N12.pair_exact]
  exact A88N14.pairs hn he

def bonus (N : ℕ) := peakSlack N + unusedError N +
  max (extra N) (midSlack N + pairSlack N + 0.0000000000034827196995 * H N)

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.2474909292736 * H N + bonus N < Close87.net N + 0.178 * gap N := by
  unfold bonus peakSlack midSlack pairSlack
  rw [add_max,add_max,max_lt_iff]
  constructor
  · linarith only [split_peak hn he,Tight89.lower hn he]
  linarith only [split_peak hn he,B89N12.joint hn he]

theorem panel_nn (hn : threshold ≤ N) (he : Even N) :
    0.2474909292770827196995 * H N + peakSlack N + unusedError N + midSlack N + pairSlack N <
      Close87.net N + 0.178 * gap N := by
  unfold peakSlack midSlack pairSlack
  linarith only [split_peak hn he,B89N12.joint hn he]

open private Article169.B89N17.pair_caps from B89N17

theorem slope (hn : threshold ≤ N) (he : Even N) :
    0.2914982685634 * H N + peakSlack N + unusedError N + midSlack N + 0.1225 * A79N13.sideErr N <
      Close87.net N + 0.0935 * countPairs N + 0.178 * gap N := by
  obtain ⟨hd,hm⟩ := Article169.B89N17.pair_caps hn he
  have h := B89N12.joint hn he
  unfold pairCharge at h
  unfold countPairs peakSlack midSlack
  linarith only [h,hd,hm,split_peak hn he,P13.hpos (above hn)]

/-- Track the unspent first and third moment budgets and all mixed
savings. The two pair masses have distinct supports. -/
theorem two_moments (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + profile N - unusedError N + Tight89.margin N + bill N (peak N) +
      0.178 * countPairs N + 0.178 * C86N08.stagePairs N ≤
      0.89784018065045895 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨ht,fun h => by have := (mem_filter.mp h).2.2; omega⟩
  have hi : A88N11.inner N ⊆ A88N10.target N :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg hi fun _ hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hx : bill N (Cut87.plain N \ blank N) = C86N02.rest N - bill N (blank N) :=
    sum_sdiff_eq_sub hs
  have h := B89N12.side_joint hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hb := A88N11.panel_split N
  rw [B89N14.removed_eq hn] at hb
  unfold Close87.left at h
  unfold profile C86N08.singles B89N12.triples C86N08.stagePairs
  linarith only [h,hx,ht,hb,Tight89.zero hn he,P13.hpos (above hn)]

def stageSlack (N : ℕ) := 0.178 * (C86N08.stagePairs N + 0.13980338 * H N - countPairs N)

theorem doubled (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + profile N - unusedError N + Tight89.margin N + bill N (peak N) + stageSlack N +
      0.356 * countPairs N ≤ 0.92272518229045895 * H N := by
  unfold stageSlack
  linarith only [two_moments hn he]

theorem stage_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ stageSlack N :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (B89N17.stage_deficit hn he))

def gain (N : ℕ) := peakSlack N + unusedError N + B89N20.stageReturn N + 0.1225 * A79N13.sideErr N

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N :=
  add_nonneg (add_nonneg (add_nonneg (slacks hn he).1 (A88N14.unused_nn N))
    (B89N20.stage_nn hn he)) (mul_nonneg (by norm_num) (A79N13.sideErr_nonneg N))

theorem observed (hn : threshold ≤ N) (he : Even N) :
    0.291507659937163985 * H N + gain N <
      Close87.net N + 0.0935 * countPairs N + 0.178 * gap N := by
  have h := slope hn he
  unfold gain B89N20.stageReturn
  unfold midSlack medium at h
  linarith only [h]

theorem recovered (hn : threshold ≤ N) (he : Even N) :
    0.247500320651696396 * H N + peakSlack N + unusedError N + B89N20.recovered N <
      Close87.net N + 0.178 * gap N := by
  unfold peakSlack
  linarith only [B89N20.left hn he,split_peak hn he]

def receipts (N : ℕ) := profile N - unusedError N + Tight89.margin N + bill N (peak N) + stageSlack N

/-- Cancel the common pair term, retaining the stage deficit. Excess in the
medium price refund gets weight 356/93.5 relative to a profile refund. -/
theorem crossed (hn : threshold ≤ N) (he : Even N) :
    0.0935 * receipts N + 0.356 * gain N + 0.2625 * (0.25 * H N - Close87.net N) <
      0.048123077606527533165 * H N + 0.063368 * gap N := by
  unfold receipts
  linarith only [observed hn he,doubled hn he]

theorem quarter (hn : threshold ≤ N) (he : Even N)
    (hnet : Close87.net N ≤ 0.25 * H N)
    (h : countPairs N ≤ 0.44393219184 * H N ∨
      0.514685322 * H N ≤ receipts N + 3.80748 * gain N ∨
      0.002499679348303604 * H N ≤ peakSlack N + unusedError N + B89N20.recovered N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h
  · linarith only [h,hnet,observed hn he,gain_nn hn he,P13.hpos (above hn)]
  · linarith only [h,hnet,crossed hn he,gain_nn hn he,P13.hpos (above hn)]
  linarith only [h,hnet,recovered hn he]


/-! A second use of the pairs. A pair outside the stage has an anchor,
so it also certifies excess in the Chen first moment. Work on the full
survivor set, truncating at two before restricting to clean rows. -/
section Surplus
open C89N03 (M T T_ranks)
open Anchor57 (start)
open Base60 (b off)
open V04 (size)
open private Article169.R70A15.budget from R70A15
open private Article169.A77N16.W Article169.A77N16.w_max Article169.A77N16.loss
  Article169.A77N16.loss_nn Article169.A77N16.shared Article169.A77N16.exact0 from A77N16
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A76N13.family from A76N13
open private Article169.R71A12.family from R71A12
variable {p : ℕ}

def smallCount (N p : ℕ) :=
  ((N-p).primeFactors.filter fun q => size N q < 1/3).card
def surplus (N : ℕ) :=
  ∑ p ∈ V20.survivors N, ((smallCount N p - 2 : ℕ) : ℝ)

private theorem capped_clean (hn : threshold ≤ N) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * (D12 N : ℝ) + (M N - surplus N) + ((T N).card : ℝ) := by
  let f := smallCount N
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (min (f p) 2 : ℕ) + (if ¬ Two (N-p) ∧ f p < 2 then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · rw [ite_eq_left htwo, ite_eq_right (show ¬ (¬ Two (N-p) ∧ f p < 2) from fun h => h.1 htwo)]
      simp only [mul_one, add_zero]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [ite_eq_right htwo]
    by_cases hf : f p < 2
    · have ht : p ∈ T N := mem_filter.mpr ⟨hp, htwo, hf⟩
      have h1 : f p = 1 := (T_ranks hn ht).2
      rw [ite_eq_left (And.intro htwo hf), h1]
      norm_num
    rw [ite_eq_right (show ¬ (¬ Two (N-p) ∧ f p < 2) from fun h => hf h.2),
      min_eq_right (le_of_not_gt hf)]
    norm_num
  rw [sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ), sum_add_distrib,
    sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at h
  have hd : (((Base57.clean N).filter fun p => Two (N-p)).card : ℝ) ≤ (D12 N : ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, ((min (f p) 2 : ℕ) : ℝ)) ≤ M N - surplus N := by
    have eq : M N - surplus N = ∑ p ∈ V20.survivors N, ((min (f p) 2 : ℕ):ℝ) := by
      rw [sub_eq_iff_eq_add, surplus, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← Nat.cast_add]
      exact congrArg (Nat.cast (R:=ℝ)) (show f p = min (f p) 2 + (f p - 2) by omega)
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hm) le_rfl)

theorem capped (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card : ℝ) + surplus N ≤
      2 * (D12 N : ℝ) + M N + ((T N).card : ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith only [hcard, herr, capped_clean hn]

theorem chen_surplus (hn : threshold ≤ N) (he : Even N) :
    0.713986464858148740117 * H N + surplus N / 2 < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - M N at hm
  linarith only [ht,hm,capped hn,P13.hpos (above hn)]

private theorem cover (hp : p ∈ V20.survivors N) :
    (start N p).card + b N p ≤ smallCount N p := by
  have hlt : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hx : Disjoint (start N p) (off N p) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (BQ03.off_subset_rest hp g)).2 h
  rw [BQ01.card hp,← card_union_of_disjoint hx]
  refine card_le_card ?_
  intro q hq
  rcases mem_union.mp hq with h|h
  · exact mem_filter.mpr ⟨BM19.start_subset hlt h,by linarith only [(BM19.start_size h).2]⟩
  exact mem_filter.mpr ⟨(mem_sdiff.mp (BQ03.off_subset_rest hp h)).1,
    by linarith only [BQ03.off_size h]⟩

private theorem table : ∀ k ∈ range 12, ∀ j ∈ range 10, 100*k+120*j ≤ 1148 →
    25*k.choose 3 + 4*(k.choose 2*j) ≤ 50*k.choose 4 + 25*(k+j-2) ∧
    40*k.choose 3 + 5*(k.choose 2*j) + 4*j.choose 2 ≤
      80*k.choose 4 + 40*(k+j-2) + 4*(if k = 0 then j.choose 2 else 0) := by decide +kernel

private theorem row (hp : p ∈ V20.survivors N) :
    let k := (start N p).card
    let j := b N p
    let s := ((smallCount N p - 2 : ℕ):ℝ)
    (k.choose 3:ℝ) + (0.16/0.6142) * A77N16.incidence N p ≤ 2*k.choose 4 + s ∧
    (k.choose 3:ℝ) + (0.125/0.6142) * A77N16.incidence N p + 0.1*j.choose 2 ≤
      2*k.choose 4 + s + 0.1*(if k = 0 then (j.choose 2:ℝ) else 0) := by
  dsimp only
  have hb := Article169.R70A15.budget hp
  change 100*(start N p).card + 120*b N p ≤ 1148 at hb
  have h := table _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hb
  have h1 := (Nat.cast_le (α:=ℝ)).mpr h.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr h.2
  have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le_sub_right (cover hp) 2)
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hh := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hp] using hh
  push_cast at h1 h2
  constructor
  · linarith only [h1,ht,hw]
  split_ifs at h2 ⊢ <;> linarith only [h2,ht,hw]

theorem mixed_surplus (N : ℕ) :
    Base58.triples N + (0.16/0.6142)*A77N16.mixed N ≤ 2*Quartic70.fourth N + surplus N ∧
    Base58.triples N + (0.125/0.6142)*A77N16.mixed N + 0.1*countPairs N ≤
      2*Quartic70.fourth N + surplus N + 0.1*C86N08.stagePairs N := by
  rw [A86N11.pair_count,C86N08.stagePairs,stage,sum_filter]
  simp only [Base58.triples,A77N16.mixed,Quartic70.fourth,surplus,mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum fun _ hp => (row hp).1, sum_le_sum fun _ hp => (row hp).2⟩

open private Article169.A77N16.shared_nn from A77N16
/-- Charge the third layer only once, including both kinds of triples. -/
theorem moments (hn : threshold ≤ N) (he : Even N) :
    0.0038744067600056 * H N ≤ Base58.triples N - 2*Quartic70.fourth N ∧
    0.00868087868559275 * H N ≤ A77N16.mixed N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := A85N12.lower_error a hn he
  have hq := A85N12.quartic a hn he
  unfold A85N12.fee at ht hq
  have hp := P13.hpos (above hn)
  have hl := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hx (k : ℕ) : 0 ≤ A85N12.net a k := sum_nonneg fun _ _ => abs_nonneg _
  have hd := A85N12.split_net a
  have hc : Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) ≤
      0.00000000000603201 * H N := by
    linarith only [ht,hd,ha,hx 1,hx 2,hx 4,A81N18.Reserve.third_nn N,hp]
  constructor
  · linarith only [hc,Article169.A77N16.shared_nn N,Article169.A77N16.exact0 hn he,
      hq,ha,hd,hx 1,hx 2,hx 3,hp,hl]
  unfold Article169.A77N16.shared at hc
  linarith only [hc,Article169.A78N16.mixed_exact hn he,hl,hp,
    Article169.A77N16.loss_nn N (Triple67.window N),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.717054359047 * H N < (D12 N:ℝ) := by
  obtain ⟨hx,hy⟩ := moments hn he
  linarith only [hx,hy,(mixed_surplus N).1,chen_surplus hn he,P13.hpos (above hn)]

theorem chen_pairs (hn : threshold ≤ N) (he : Even N) :
    0.716807020432 * H N + 0.05 * (countPairs N - C86N08.stagePairs N) < (D12 N:ℝ) := by
  obtain ⟨hx,hy⟩ := moments hn he
  linarith only [hx,hy,(mixed_surplus N).2,chen_surplus hn he,P13.hpos (above hn)]

open private Article169.B76N16.sides Article169.B76N16.bounds Article169.B76N16.js
  Article169.B76N16.data Article169.B76N16.limits from B76N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
local notation "sideSet" => Article169.B76N16.sides

def marked (N : ℕ) := Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N

private theorem marked_lower (hn : threshold ≤ N) (he : Even N) :
    0.00040165319736 * H N ≤ marked N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := A85N12.lower_error a hn he
  unfold A85N12.fee Article169.A77N16.shared at ht
  have hp := P13.hpos (above hn)
  have hx (k : ℕ) : 0 ≤ A85N12.net a k := sum_nonneg fun _ _ => abs_nonneg _
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold marked
  linarith only [h3,h4,h5,ht,A85N12.split_net a,ha,hx 1,hx 2,hx 4,hp,
    A81N18.Reserve.third_nn N,div_nonneg hp.le (Real.log_natCast_nonneg N),
    Article169.A77N16.loss_nn N (Triple67.window N),
    Article169.A77N16.loss_nn N (Article169.R71A12.family N)]

private theorem wide_cover (hp : p ∈ V20.survivors N) :
    (start N p).card + (sideSet N p).card ≤ smallCount N p := by
  have hlt : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hx : Disjoint (start N p) (sideSet N p) := by
    refine disjoint_left.mpr fun q h g => ?_
    linarith only [(BM19.start_size h).2,(Article169.B76N16.limits g).1]
  rw [← card_union_of_disjoint hx]
  refine card_le_card ?_
  intro q hq
  rcases mem_union.mp hq with h|h
  · exact mem_filter.mpr ⟨BM19.start_subset hlt h,by linarith only [(BM19.start_size h).2]⟩
  obtain ⟨hl,hd,_,_⟩ := Article169.B76N16.data h
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp (mem_filter.mp hl).1).1,
    hd,Nat.sub_ne_zero_of_lt hlt⟩,by linarith only [(Article169.B76N16.limits h).2]⟩

theorem five_bands (hn : threshold ≤ N) :
    Base58.triples N + (0.16/0.6142)*A77N16.mixed N + 0.16 * marked N ≤
      2*Quartic70.fourth N + surplus N := by
  have hm : marked N = ∑ p ∈ V20.survivors N,
      ((start N p).card.choose 2:ℝ) * ((BQ16.countAt N p 3:ℝ) + BQ16.countAt N p 4 +
        BQ16.countAt N p 5) := by
    simp only [marked,mul_add,sum_add_distrib]
    rfl
  rw [hm]
  simp only [Base58.triples,A77N16.mixed,Quartic70.fourth,surplus,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hb := (Article169.B76N16.bounds hn hp).1
  have h := (table _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hb).1
  have h1 := (Nat.cast_le (α:=ℝ)).mpr h
  have ht := (Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le_sub_right (wide_cover hp) 2)
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hh := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hp] using hh
  rw [Article169.B76N16.js hp] at h1 ht
  push_cast at h1
  linarith only [ht,h1,hw]

theorem chen_five (hn : threshold ≤ N) (he : Even N) :
    0.7170864913028 * H N < (D12 N:ℝ) := by
  obtain ⟨hx,hy⟩ := moments hn he
  linarith only [hx,hy,marked_lower hn he,five_bands hn,chen_surplus hn he,P13.hpos (above hn)]

/-- Eliminate the off-stage pair difference between the profile and
the Chen inequality. Both pair counts disappear. -/
theorem crossed_chen (hn : threshold ≤ N) (he : Even N) :
    0.0935 * (profile N - unusedError N + Tight89.margin N + bill N (peak N) +
      0.178 * (0.13980338 + 20 * 0.716807020432) * H N) +
      0.356 * gain N + 0.2625 * (0.25 * H N - Close87.net N) <
    0.048123077606527533165 * H N + 0.063368 * gap N + 0.33286 * (D12 N:ℝ) := by
  have h := crossed hn he
  unfold receipts stageSlack at h
  linarith only [h,chen_pairs hn he]

theorem bad_mass (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.7170830520448 * H N < (B b170 N:ℝ) ∧
    0.716803581174 * H N + 0.05 * (countPairs N - C86N08.stagePairs N) < (B b170 N:ℝ) := by
  have h := chen_five hn he
  have h' := chen_pairs hn he
  rw [P01.split b170,Nat.cast_add] at h h'
  constructor <;> linarith only [h,h',hd]

theorem log_cut :
    log ((1-0.4776062390361)/0.4776062390361) ≤ 0.089635009564725 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4776062390361) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392612 * H N < (D 0.914264822296 N:ℝ) := by
  have h := chen_five hn he
  rw [P01.split 0.914264822296,Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.914264822296) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.914264822296 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p914264822296 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.914264822296 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)


/-- No pair count or stage-pair count enters this observable. -/
def collected (N : ℕ) :=
  profile N - unusedError N + Tight89.margin N + bill N (peak N)

theorem pair_free (hn : threshold ≤ N) (he : Even N) :
    0.192798910076390106835 * H N + 0.0935 * collected N + 0.356 * gain N +
      0.2625 * (0.25 * H N - Close87.net N) <
    0.33286 * (B b170 N:ℝ) + 0.396228 * gap N := by
  have h := crossed_chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold gap at h ⊢
  unfold collected
  linarith only [h]

/-- At a quarter, the second threshold uses the smaller of the two independent
upper bounds on the missing stage pairs. The two bounds are never added. -/
theorem quarter_free (hn : threshold ≤ N) (he : Even N)
    (hnet : Close87.net N ≤ 0.25 * H N)
    (h : min (0.048123077606527533165 * H N)
      (0.33286 * (B b170 N:ℝ) - 0.192798910076390106835 * H N) ≤
      0.0935 * collected N + 0.356 * gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases min_le_iff.mp h with h|h
  · have hc := crossed hn he
    unfold receipts at hc
    unfold collected at h
    linarith only [hc,h,hnet,stage_nonneg hn he]
  linarith only [pair_free hn he,h,hnet]

theorem quarter_cut (hn : threshold ≤ N) (he : Even N)
    (hnet : Close87.net N ≤ 0.25 * H N)
    (hb : (B b170 N:ℝ) ≤ 0.72 * H N)
    (h : 0.50118 * H N ≤ collected N + 3.80748 * gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply quarter_free hn he hnet
  refine (min_le_right _ _).trans ?_
  linarith only [h,hb,gain_nn hn he,P13.hpos (above hn)]

theorem panel_cut (hn : threshold ≤ N) (he : Even N)
    (hnet : Close87.net N ≤ 0.247500320651696396 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  linarith only [hnet,recovered hn he,(slacks hn he).1,A88N14.unused_nn N,B89N20.recovered_nn hn he]

#print axioms panel_cut
#print axioms quarter_cut

#print axioms chen_five
#print axioms one_plus_1p914264822296
end Surplus
end Article169.A90N17
