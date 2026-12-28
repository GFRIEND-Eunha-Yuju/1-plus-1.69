import Risk96
import A96N19

/-! A common price for both product directions, with a simultaneous
two-coordinate estimate for missing composite rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A97N19
open Real Finset
open A88N05 (region PrimeBand)
open Square94 (rest part)
open B95N17 (actual)
open A95N19 (priceMax)
variable {N : ℕ} {S T : Finset ℕ}

section Products
open Transfer95 (a P Ready test)
open B95N14 (top)
open B95N02 (selected)
open A96N12 (opp bin unused extraRows)
open A86N05 (kernel primitive)
open A90N09.Joint (payment weight mass)
open Product86 (exceptionSet)
open private Article169.B95N02.log_eq from B95N02
open private Article169.A94N20.eps from A94N20

theorem transfer (hn : threshold ≤ N) (he : Even N) (hs : Ready N S) :
    (∑ x ∈ region S (Transfer95.P N) N, test N x) ≤ priceMax N * (region S (Transfer95.P N) N).card + Transfer95.E N := by
  let T := Transfer95.P N
  have hc : A90N09.Joint.Flex.Compatible S T N := by
    intro q hq
    refine ⟨fun m hm ↦ hs.cop m hm q hq,?_⟩
    intro p hp
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hp
    exact (A90N09.Joint.Flex.eligible hn pr hl).2 q hq
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ A90N09.Joint.moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (A90N09.Joint.Flex.distribution S T hn (Transfer95.primeBand hn) hs.range hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [A90N09.Joint.Flex.collect] at h
  have hu : mass N + 8.000000000000000015 * (1/10^40) * CN N / log N ≤ priceMax N :=
    A95N19.upper_price hn he
  have z := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  rw [add_mul] at z
  have ht := sum_le_sum (s:=region S T N) fun x hx ↦ A90N09.Joint.Flex.dominates S T hn hx
  change (∑ x ∈ region S T N, test N x) ≤ _ at ht
  change (∑ x ∈ region S T N, test N x) ≤ priceMax N * (region S T N).card + H N / 10^241
  linarith only [z,ht,(abs_le.mp h).2,(abs_le.mp (A93N19.small_cost S T hn he)).2]

def coefficient : ℝ := 8.000000000000000000320000000000000041
def stripCost : ℝ := coefficient * 1.00000000000000000000000000000000001 *
    (primitive top - primitive a + Article169.A94N20.eps * kernel a) + 1/10^241

theorem eval_cost : stripCost < 10.022080890786895916250793008654 := by
  have h := Real.sum_range_sub_log_div_le (x:=(top-a)/(top+a-2*top*a))
    (by norm_num [top,a]) 66
  unfold stripCost
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [top])
    (by norm_num [a]) (by norm_num [top])]
  norm_num [sum_range_succ,a,top,coefficient,kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

/-- This sum includes every unused ordered pair as well as the whole pool. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) :
    ((selected N a top).card:ℝ) ≤ stripCost * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := A95N10.logpos hn
  have hp : 0 ≤ priceMax N := by unfold priceMax; positivity
  have h : ((selected N a top).card:ℝ) ≤ ∑ x ∈ B95N02.box N a top, test N x := by
    rw [selected,← sum_boole]
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_of_eq (Eq.symm (by assumption))
    · exact Transfer95.nn N x
  have ht : top ≤ 0.5 := by norm_num [top]
  have hl : a ≤ top := by norm_num [top,a]
  refine (h.trans (transfer hn he (B95N02.ready hn le_rfl ht))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (B95N02.box_bound hn le_rfl hl ht) hp) le_rfl).trans_eq ?_)
  unfold priceMax Transfer95.E stripCost coefficient H
  ring

theorem joint (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + (extraRows N:ℝ) < 10.022080890786895916250793008654 * H N := by
  have h : bin N a top ⊆ ((selected N a top).filter fun x => A95N14.product x ∈ bin N a top).image
      A95N14.product := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (A96N12.pool_cover hn hm)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,rfl⟩
  have hc : (bin N a top).card + (unused N a top).card ≤ (selected N a top).card :=
    (Nat.add_le_add_right ((card_le_card h).trans card_image_le) _).trans_eq
      (card_filter_add_card_filter_not (fun x => A95N14.product x ∈ bin N a top))
  have hf : (rest N).card + extraRows N ≤ (selected N a top).card := by
    have ha := card_sdiff_add_card_eq_card (A96N12.opp_sub hn)
    rw [A96N12.opp_card hn] at ha
    unfold extraRows
    omega
  rw [← Nat.cast_add]
  exact ((Nat.cast_le.mpr hf).trans (sieve hn he)).trans_lt
    (mul_lt_mul_of_pos_right eval_cost (P13.hpos (above hn)))

#print axioms joint
end Products

/-- The exact arithmetic identity avoids rounding any of the four
higher multiplicities. Only the tiny positive discrepancy remains. -/
def ground : ℝ := 6.9467736735346420699872206
theorem identity (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - Risk96.limit N + Risk96.rebates N =
      ((rest N).card:ℝ) + A96N12.recovered N + A96N12.positive N -
        (ground * H N - H N/10^150) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at h
  unfold Risk96.limit Risk96.rebates Risk96.release Pair95.quadLimit Pair95.limit
    Pair95.retained A96N12.spare ground
  linarith only [h]

theorem improved_gross (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + A96N12.recovered N <
      10.022080890786895916250793008654 * H N := by
  rw [A96N12.recovered,add_max,max_lt_iff]
  refine ⟨joint hn he,?_⟩
  linarith only [A95N19.shared_upper hn he,A95N19.dominates hn he,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - Risk96.limit N + Risk96.rebates N <
      3.075307217252253846263572408655 * H N := by
  rw [identity hn]
  unfold ground
  linarith only [improved_gross hn he,(A96N12.positive_range hn he).2,P13.hpos (above hn)]

#print axioms identity
#print axioms improved_gross
#print axioms gap

open A94N19 (back screened tight row opt rows swapped)
open Annulus94 (small tall)
open A95N11 (rate net)
open A96N11 (Block cell offer score partitions adjusted)
open A96N19 (lowPrice shellIdle)
open A93N11 (shell)
open Extent94 (box)
open C86N05 (rem)

variable {Dset : Finset Block}

/-- The two orientations are optimized independently on disjoint cells. -/
def blockHoles (N : ℕ) (f : ℕ × ℕ → ℝ) (b : Block) :=
  max (opt N b.1 b.2 f) (opt N b.2 b.1 f)

def grid (N : ℕ) (Dset : Finset Block) (f : ℕ × ℕ → ℝ) :=
  ∑ b ∈ Dset, blockHoles N f b

def fee (N : ℕ) (Dset : Finset Block) := ((Dset.card:ℝ) - 1) * (H N / 10^98)

def wideSurplus (N : ℕ) := (∑ x ∈ box N, net N x) + A96N11.best N
def shellSurplus (N : ℕ) :=
  lowPrice N * (shell N).card - (tight N).card + B95N11.bonus N

def baseReturn (N : ℕ) : ℝ := ((B95N17.bad N).card:ℝ) + (A93N10.hits N).card +
  (A95N18.supplement N).card + A95N19.exclusions N

theorem baseReturn_nn (N : ℕ) : 0 ≤ baseReturn N := by
  unfold baseReturn A95N19.exclusions
  positivity

theorem shell_floor (hn : threshold ≤ N) : shellIdle N ≤ shellSurplus N := by
  have h := A96N19.shell_debit_le hn
  unfold A96N19.shellDebit at h
  unfold shellIdle shellSurplus
  exact max_le (by linarith only [(max_le_iff.mp h).2])
    (le_add_of_nonneg_right (B95N11.bonus_nn N))

theorem net_swap (N : ℕ) (x : ℕ × ℕ) : net N x.swap = net N x := by
  have hb : back N x.swap = back N x := by
    simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  have hs : screened N x.swap ↔ screened N x := by
    simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  unfold net
  rw [hb]
  by_cases hx : screened N x
  · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
  rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]

theorem rows_floor (N : ℕ) (S T : Finset ℕ) :
    opt N S T (adjusted N) ≤ (∑ x ∈ region S T N, net N x) + offer N S T := by
  rw [← rows]
  unfold offer opt
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  unfold A96N11.bid
  rw [add_sub_cancel]
  exact max_le_max (le_max_left _ _) le_rfl |>.trans_eq (max_comm _ _)

theorem cell_floor (N : ℕ) (b : Block) :
    blockHoles N (adjusted N) b ≤ (∑ x ∈ cell N b, net N x) + score N b := by
  have h := rows_floor N b.2 b.1
  rw [swapped N _ _ _ (net_swap N)] at h
  unfold blockHoles score cell
  rw [add_max]
  exact max_le_max (rows_floor N _ _) h

theorem grid_floor (hp : Dset ∈ partitions N) :
    grid N Dset (adjusted N) - fee N Dset ≤ wideSurplus N := by
  have h := sum_le_sum (s:=Dset) fun b _ ↦ cell_floor N b
  rw [sum_add_distrib,A96N11.cell_sum hp] at h
  have hv := A96N11.value_le hp
  unfold A96N11.value at hv
  unfold grid fee wideSurplus
  linarith only [h,hv]

theorem wide_floor (hn : threshold ≤ N) :
    A96N19.both N (adjusted N) ≤ wideSurplus N := by
  simpa [grid,fee,A96N11.full,blockHoles,A96N19.both] using grid_floor (A96N11.full_mem hn)

theorem wide_nn (hn : threshold ≤ N) : 0 ≤ wideSurplus N :=
  (A96N19.both_nn N _).trans (wide_floor hn)

/-- The paid lower weights cancel the same screened products that occur
in the population. No upper triangular price is used in this equality. -/
theorem exact_risk (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - Risk96.limit N + baseReturn N +
      wideSurplus N + shellSurplus N/2 =
    lowPrice N * A95N19.area N - ground * H N + H N/10^150 := by
  have hw : wideSurplus N = lowPrice N * (box N).card + Composite94.saved N -
      ((Composite94.wide N).card:ℝ) + A96N11.best N := by
    unfold wideSurplus net lowPrice Composite94.wide Composite94.saved
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    ring
  have h := identity hn
  unfold Risk96.rebates A96N12.spare A96N11.supplement at h
  rw [hw]
  unfold baseReturn shellSurplus A95N19.area
  linarith only [h,A95N19.bill_eq hn]

section SharpArea
open A86N05 (primitive kernel)
open A76N09 (z)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
local notation "ω" => Article169.BE13.w

theorem endpoint : primitive 0.41175 - primitive (1/6) ≤ 1.252702253884378214645309667221052 := by
  have h := Real.sum_range_sub_log_div_le (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) 33
  have h₂ := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 37
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem weighted (hn : threshold ≤ N) :
    (∑ p ∈ small N, ω N p * kernel (z N p)) ≤ 1.252702253884378214645309667221053 := by
  have h := Article169.Ceiling94.abel hn (Subset.refl (small N)) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175)
    (by norm_num) (fun _ h ↦ (Wide94.facts hn h).2.1) (fun _ h ↦ (Wide94.facts hn h).2.2)
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn (Subset.refl (small N)) le_rfl
    (by norm_num : (1:ℝ)/6 ≤ 0.41175) (fun _ h ↦ (Wide94.facts hn h).2.1)
    (fun _ h ↦ (Wide94.facts hn h).2.2))) (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 10/log N * kernel (1/6) ≤ 1/10^36 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,he,hd,endpoint]

theorem volume (hn : threshold ≤ N) :
    ((Extent94.box N).card:ℝ) ≤ 1.252702253884378214645309667221054 * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := sum_le_sum (s:=small N) fun r hr ↦
    Ceiling94.partners_bound hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← Extent94.area,mul_right_comm] at h
  have hl := log_natCast_nonneg N
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (weighted hn) (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  linarith only [hv]

end SharpArea

theorem cost_area (hn : threshold ≤ N) :
    lowPrice N * A95N19.area N ≤
      6.946777112792642069987220831891164 * H N := by
  have h₁ := volume hn
  have h₂ := (Shell93.volume hn).2
  have h : A95N19.area N ≤ (1.252760111348361989433238722221054 * ((N:ℝ)/log N)) := by
    unfold A95N19.area
    linarith only [h₁,h₂]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp : 0 ≤ lowPrice N := by unfold lowPrice rate; positivity
  refine (mul_le_mul_of_nonneg_left h hp).trans ?_
  rw [show lowPrice N * (1.252760111348361989433238722221054 * ((N:ℝ)/log N)) = rate * 1.252760111348361989433238722221054 * H N by
    unfold lowPrice H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (P13.hpos (above hn)).le

def residual : ℝ := 0.000003439258000000000000231891165

theorem net_gap (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - Risk96.limit N + baseReturn N +
      wideSurplus N + shellSurplus N/2 < residual * H N := by
  rw [exact_risk hn]
  unfold residual ground
  linarith only [cost_area hn,P13.hpos (above hn)]

theorem grid_gap (hn : threshold ≤ N) (hp : Dset ∈ partitions N) :
    ((actual N).card:ℝ) - Risk96.limit N + baseReturn N +
      grid N Dset (adjusted N) + shellIdle N/2 < residual * H N + fee N Dset := by
  linarith only [net_gap hn,grid_floor hp,shell_floor hn]

theorem close_grid (hn : threshold ≤ N) (he : Even N) (hp : Dset ∈ partitions N)
    (hc : residual * H N + fee N Dset ≤
      baseReturn N + grid N Dset (adjusted N) + shellIdle N/2) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [hc,grid_gap hn hp,Risk96.margin hn he]

#print axioms exact_risk
#print axioms grid_floor
#print axioms wide_nn
#print axioms net_gap
#print axioms grid_gap
#print axioms close_grid

open A96N19 (excess shortfall tariff holes narrow unused)
open Annulus94 (support)
variable {t : ℝ}

theorem grid_singleton (N : ℕ) (t : ℝ) :
    grid N (A96N11.full N) (shortfall N t) = holes N t := by
  simp [grid,A96N11.full,blockHoles,holes,A96N19.both]

theorem block_identity (N : ℕ) (t : ℝ) (b : Block) :
    blockHoles N (shortfall N t) b + (∑ x ∈ cell N b, excess N t x) =
    blockHoles N (excess N t) b := by
  have h := A96N19.row_identity N t b.1 b.2
  have g := A96N19.row_identity N t b.2 b.1
  have es : ∀ x, excess N t x.swap = excess N t x := by
    intro x
    simp only [excess,A96N19.hit_swap]
  rw [swapped N _ _ _ es] at g
  unfold blockHoles cell
  rw [← max_add_add_right,h,g]

theorem grid_identity (hp : Dset ∈ partitions N) (t : ℝ) :
    ((A96N19.cells N).card:ℝ) + grid N Dset (shortfall N t) =
      tariff N t * (box N).card + grid N Dset (excess N t) := by
  have h := sum_congr (s₁:=Dset) rfl (fun b _ ↦ block_identity N t b)
  rw [sum_add_distrib,A96N11.cell_sum hp] at h
  unfold excess at h ⊢
  unfold A96N19.hit at h ⊢
  rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul] at h
  unfold grid A96N19.cells
  linarith only [h]

theorem block_price (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    opt N S T (excess N t) ≤ t * ((∑ x ∈ region S T N, back N x) + offer N S T) +
      (1-t) * (H N / 10^241) := by
  exact (A96N19.clipped hn he hs ht hb ht0 ht1).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (A96N11.rebate_le hn he S T)) ht0) le_rfl)

theorem block_upper (hn : threshold ≤ N) (he : Even N)
    (hp : Dset ∈ partitions N) {b : Block} (hb : b ∈ Dset)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blockHoles N (excess N t) b ≤ t * ((∑ x ∈ cell N b, back N x) + score N b) +
      (1-t) * (H N / 10^241) := by
  obtain ⟨hs,ht,ha,hb⟩ := A96N11.valid_block hn hp hb
  have h := block_price hn he hs ht hb ht0 ht1
  have g := block_price hn he ht hs ha ht0 ht1
  have es (x : ℕ × ℕ) : back N x.swap = back N x := by
    simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  rw [swapped N _ _ _ es] at g
  unfold blockHoles cell score
  exact max_le
    (h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) ht0) le_rfl))
    (g.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_right _ _)) ht0) le_rfl))

def gridCharge (N : ℕ) (Dset : Finset Block) (t : ℝ) :=
  t * (Composite94.saved N + A96N11.best N + fee N Dset) +
    (Dset.card:ℝ) * ((1-t)*(H N/10^241))

theorem grid_spend (hn : threshold ≤ N) (he : Even N) (hp : Dset ∈ partitions N)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    grid N Dset (excess N t) ≤ gridCharge N Dset t := by
  have h := sum_le_sum (s:=Dset) fun _ hb ↦ block_upper hn he hp hb ht0 ht1
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,A96N11.cell_sum hp,sum_const,nsmul_eq_mul] at h
  have hv := A96N11.value_le hp
  unfold A96N11.value at hv
  unfold grid gridCharge Composite94.saved fee
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hv]) ht0) le_rfl)

/-- Simultaneous two-dimensional clipping with one distribution payment
per cell. A cell may choose rows or columns after seeing its counts. -/
theorem grid_upper (hn : threshold ≤ N) (he : Even N) (hp : Dset ∈ partitions N)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((actual N).card:ℝ) + (B95N17.bad N).card + grid N Dset (shortfall N t) + narrow N <
      A96N19.bound t * H N + gridCharge N Dset t := by
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  unfold narrow unused A96N19.bound
  linarith only [hx,grid_identity hp t,grid_spend hn he hp ht0 ht1,
    A96N19.price_area hn ht0 ht1,A95N19.tight_charged hn he]

theorem refined_area (hn : threshold ≤ N) :
    priceMax N * (box N).card ≤
      coefficient * 1.252702253884378214645309667221054 * H N := by
  have h : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (mul_le_mul_of_nonneg_left (volume hn) (by unfold priceMax; positivity)).trans_eq ?_
  unfold priceMax coefficient H
  ring

theorem grid_raw (hn : threshold ≤ N) (he : Even N) (hp : Dset ∈ partitions N) :
    ((actual N).card:ℝ) + (B95N17.bad N).card + grid N Dset (shortfall N 0) + narrow N <
      10.0220808907868959158667930134 * H N + Dset.card * (H N/10^241) := by
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  have h := grid_identity hp 0
  have g := grid_spend hn he hp (t:=0) le_rfl (by norm_num)
  have e := refined_area hn
  unfold coefficient at e
  rw [show tariff N 0 = priceMax N by simp [tariff]] at h
  unfold gridCharge at g
  unfold narrow unused
  linarith only [hx,h,g,e,A95N19.tight_charged hn he,P13.hpos (above hn)]

theorem gross (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + (B95N17.bad N).card + holes N 0 + narrow N <
      10.022080890786895915866793013401 * H N := by
  have h := grid_raw hn he (A96N11.full_mem hn)
  rw [grid_singleton,A96N11.full,card_singleton,Nat.cast_one] at h
  linarith only [h,P13.hpos (above hn)]

#print axioms gross

theorem grid_clipped (hn : threshold ≤ N) (he : Even N) (hp : Dset ∈ partitions N) :
    ((actual N).card:ℝ) + (B95N17.bad N).card + grid N Dset (shortfall N (1/1477)) + narrow N <
      10.01999885845907827116 * H N + gridCharge N Dset (1/1477) := by
  have h := grid_upper hn he hp (t:=1/1477) (by norm_num) (by norm_num)
  unfold A96N19.bound A96N19.coeff rate at h
  linarith only [h,P13.hpos (above hn)]

#print axioms grid_identity
#print axioms grid_upper
#print axioms grid_raw
#print axioms grid_clipped

/-- Split at any first prime. Use row deficits to its left and
column deficits on the rest, so their supports cannot overlap. -/
def prefixRows (N c : ℕ) := (small N).filter fun p ↦ p ≤ c
def suffixRows (N c : ℕ) := (small N).filter fun p ↦ c < p
def splitGrid (N c : ℕ) : Finset Block :=
  {(prefixRows N c,tall N),(suffixRows N c,tall N)}

theorem split_mem (hn : threshold ≤ N) (c : ℕ) : splitGrid N c ∈ partitions N := by
  have h := A95N11.small_band hn
  have h₁ : PrimeBand (prefixRows N c) N := by
    refine ⟨fun _ hx ↦ h.point _ (mem_filter.mp hx).1,?_⟩
    intro r hr s hs q hq hrq hqs
    exact mem_filter.mpr ⟨h.between r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 q hq hrq hqs,
      hqs.trans (mem_filter.mp hs).2⟩
  have h₂ : PrimeBand (suffixRows N c) N := by
    refine ⟨fun _ hx ↦ h.point _ (mem_filter.mp hx).1,?_⟩
    intro r hr s hs q hq hrq hqs
    exact mem_filter.mpr ⟨h.between r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 q hq hrq hqs,
      lt_of_lt_of_le (mem_filter.mp hr).2 hrq⟩
  have ht : PrimeBand (tall N) N := A88N05.band_above hn (by norm_num)
  have hd : Disjoint (cell N (prefixRows N c,tall N)) (cell N (suffixRows N c,tall N)) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    have hl : x.1 ∈ prefixRows N c := (mem_product.mp (mem_filter.mp hx).1).1
    have hu : x.1 ∈ suffixRows N c := (mem_product.mp (mem_filter.mp hy).1).1
    exact (not_lt.mpr (mem_filter.mp hl).2) (mem_filter.mp hu).2
  rw [partitions,mem_filter,mem_powerset]
  refine ⟨?_,?_,?_,?_⟩
  · intro b hb
    simp only [splitGrid,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;>
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (Subset.refl _)⟩
  · intro b hb d hd' hbd
    simp only [splitGrid,mem_coe,mem_insert,mem_singleton] at hb hd'
    rcases hb with rfl|rfl <;> rcases hd' with rfl|rfl
    · exact (hbd rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hbd rfl).elim
  · ext x
    by_cases hle : x.1 ≤ c
    · simp [splitGrid,cell,prefixRows,suffixRows,Extent94.box,region,hle,not_lt.mpr hle]
    simp [splitGrid,cell,prefixRows,suffixRows,Extent94.box,region,hle,lt_of_not_ge hle]
  · intro b hb
    simp only [splitGrid,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact ⟨h₁,ht⟩
    exact ⟨h₂,ht⟩

theorem distinct (hn : threshold ≤ N) (c : ℕ) :
    (prefixRows N c,tall N) ≠ (suffixRows N c,tall N) := by
  have hp := P13.hpos (above hn)
  have hs := A96N11.scale hn
  have hb : (box N).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at hs
    linarith only [hp,hs]
  obtain ⟨x,hx⟩ := hb
  have hm : x.1 ∈ small N := (mem_product.mp (mem_filter.mp hx).1).1
  intro e
  have h : prefixRows N c = suffixRows N c := congrArg Prod.fst e
  have eq : x.1 ∈ prefixRows N c ↔ x.1 ∈ suffixRows N c := by rw [h]
  simp only [prefixRows,suffixRows,mem_filter,hm,true_and] at eq
  omega

def combined (N c : ℕ) (f : ℕ × ℕ → ℝ) :=
  opt N (prefixRows N c) (tall N) f + opt N (tall N) (suffixRows N c) f

theorem combined_le (hn : threshold ≤ N) (c : ℕ) (f : ℕ × ℕ → ℝ) :
    combined N c f ≤ grid N (splitGrid N c) f := by
  unfold grid splitGrid combined
  rw [sum_insert (by simpa using distinct hn c),sum_singleton]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem split_card (hn : threshold ≤ N) (c : ℕ) : (splitGrid N c).card = 2 := by
  exact card_pair (distinct hn c)

theorem two_axes (hn : threshold ≤ N) (he : Even N) (c : ℕ) :
    ((actual N).card:ℝ) + (B95N17.bad N).card + narrow N +
      max (holes N 0) (combined N c (shortfall N 0)) <
        10.022080890786895915866793013401 * H N := by
  rw [add_max,max_lt_iff]
  have h := grid_raw hn he (split_mem hn c)
  rw [split_card hn c,Nat.cast_ofNat] at h
  exact ⟨by linarith only [gross hn he],
    by linarith only [h,combined_le hn c (shortfall N 0),P13.hpos (above hn)]⟩

theorem two_axes_gap (hn : threshold ≤ N) (c : ℕ) :
    ((actual N).card:ℝ) - Risk96.limit N + baseReturn N + shellIdle N/2 +
      max (A96N19.both N (adjusted N)) (combined N c (adjusted N)) <
        residual * H N + H N/10^98 := by
  rw [add_max,max_lt_iff]
  have h := grid_gap hn (split_mem hn c)
  rw [fee,split_card hn c,Nat.cast_ofNat] at h
  exact ⟨by linarith only [net_gap hn,wide_floor hn,shell_floor hn,P13.hpos (above hn)],
    by linarith only [h,combined_le hn c (adjusted N)]⟩

#print axioms two_axes
#print axioms two_axes_gap

/-- This is the remaining credit after the exact lower-weight cancellation.
It is an alternative accounting of Risk96, so the old rebates are not added. -/
def earned (N : ℕ) := baseReturn N + wideSurplus N + shellSurplus N/2

theorem earned_nn (hn : threshold ≤ N) : 0 ≤ earned N := by
  have hs : 0 ≤ shellIdle N := le_max_left _ _
  unfold earned
  linarith only [baseReturn_nn N,wide_nn hn,shell_floor hn,hs]

theorem plain_gap (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - Risk96.limit N <
      0.000003439258000000000000231891165 * H N := by
  have h := earned_nn hn
  unfold earned at h
  exact lt_of_le_of_lt (by linarith only [h] :
    ((actual N).card:ℝ) - Risk96.limit N ≤
      ((actual N).card:ℝ) - Risk96.limit N + baseReturn N + wideSurplus N + shellSurplus N/2)
    (net_gap hn)

theorem residual_interval (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - Risk96.limit N + earned N ∈
      Set.Ioo (0.00000343925800000000000022176172 * H N) (residual * H N) := by
  unfold earned
  constructor
  · have h := exact_risk hn
    have hs := B95N11.shell_scale hn
    have hw := A96N11.scale hn
    unfold lowPrice A95N19.area ground rate at h
    unfold rate at hs
    linarith only [h,hs,hw,P13.hpos (above hn)]
  linarith only [net_gap hn]

/-- The original gross rebate is retained whenever it is stronger. -/
def improvedRebates (N : ℕ) :=
  max (Risk96.rebates N)
    ((3.075307217252253846263572408655 - residual) * H N + earned N)

theorem combined_gap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - Risk96.limit N + improvedRebates N <
      3.075307217252253846263572408655 * H N := by
  rw [improvedRebates,add_max,max_lt_iff]
  exact ⟨gap hn he,by linarith only [(residual_interval hn).2]⟩

theorem point (hn : threshold ≤ N) (he : Even N) (h : residual * H N ≤ earned N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,(residual_interval hn).2,Risk96.margin hn he]

theorem failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Risk96.limit N < ((actual N).card:ℝ) ∧
      ((actual N).card:ℝ) < Risk96.limit N + residual * H N ∧
      earned N < residual * H N := by
  have h := Risk96.margin hn he
  have hi := (residual_interval hn).2
  exact ⟨by linarith only [hd,h],by linarith only [hi,earned_nn hn],by linarith only [hd,h,hi]⟩

#print axioms plain_gap
#print axioms residual_interval
#print axioms combined_gap
#print axioms point
#print axioms failure
end Article169.A97N19
