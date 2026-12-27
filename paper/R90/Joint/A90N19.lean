import Tight89
import B89N19
import B89N20
import Fine89

/-! R90 task 19. Cancel the same pair moment before inserting numerical bounds.
The slack is local, so its restriction to an intersection is charged just once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A90N19
open Finset Real Charge55
open A81N07 (stage hits u)
open Unified77 (free)
open Base60 (b)
open C86N02 (latePay)
open B89N19 (exception shortfall)
open B89N15 (singles idle unmarked retained)
open Volume88 (sideRows)
open A86N11 (countPairs)
open Close86 (gap)
open private Article169.A81N07.free_sub from A81N07
variable {N p : ℕ}

def gainAt (N p : ℕ) : ℝ :=
  0.089 * b N p + 0.0141 * (b N p).choose 3 + max (-C86N02.row N p) 0 -
    ((if b N p = 1 ∧ u N p = 0 then (0.089:ℝ) else 0) +
      0.178 * ((b N p).choose 2:ℝ) + 0.05915 * hits N p +
      (if b N p = 0 then max (-C86N02.row N p) 0 else 0))

def gain (N : ℕ) := ∑ p ∈ free N, gainAt N p

theorem gainAt_nn (hn : threshold ≤ N) (hf : p ∈ free N) : 0 ≤ gainAt N p :=
  sub_nonneg.mpr (B89N15.signed_row hn hf)

theorem gain_nn (hn : threshold ≤ N) : 0 ≤ gain N :=
  sum_nonneg fun _ hp => gainAt_nn hn hp

open private Article169.BQ16.side_eq from Route60.Q16

theorem double_eq (hn : threshold ≤ N) (hf : p ∈ free N) (hb : b N p = 2) :
    gainAt N p = latePay N p + 0.0597 * u N p := by
    have hv := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
    have hc := Nat.choose_eq_zero_of_lt (show BQ16.countAt N p 2 < 3 by omega)
    have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have hu := Nat.cast_nonneg (α:=ℝ) (u N p)
    rw [gainAt,C86N02.row,hc]
    norm_num [hits,hb,Nat.choose]
    rw [max_eq_left (by linarith only [hl,hu])]
    ring

def doubles (N : ℕ) := (free N).filter fun p => b N p = 2 ∧ u N p = 0

theorem double_floor (hn : threshold ≤ N) :
    0.0935 * (doubles N).card ≤ gain N + shortfall N := by
  have hs : exception N ⊆ doubles N := by
    intro p hp
    obtain ⟨hf,hb,hu,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf,hb,hu⟩
  have h : (∑ _p ∈ doubles N, (0.0935:ℝ)) ≤
      ∑ p ∈ doubles N, (gainAt N p + if p ∈ exception N then 0.0935 - latePay N p else 0) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
    rw [double_eq hn hf hb,hu,Nat.cast_zero,mul_zero,add_zero]
    split
    · linarith
    next h =>
      rw [add_zero]
      by_contra! hl
      have hr : (N-p).primeFactorsList.length ≤ 4 := by
        by_contra! hr
        exact (B89N19.late_five hn hf hb hu hr).not_ge hl.le
      exact h (mem_filter.mpr ⟨hf,hb,hu,hr,hl⟩)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs] at h
  have hg : (∑ p ∈ doubles N, gainAt N p) ≤ gain N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hp _ => gainAt_nn hn hp
  unfold B89N19.shortfall
  linarith only [h,hg]

/-- Keep all slack in the B89N15 projection, including the rows with two sides. -/
theorem projection (hn : threshold ≤ N) :
    0.089 * ((sideRows N).card:ℝ) + idle N + 0.178 * countPairs N +
      0.05915 * (∑ p ∈ free N, hits N p) + unmarked N + A88N19.exterior N + gain N ≤
    0.089 * C86N08.singles N + 0.0141 * B76N18.cube N + C86N02.credit N := by
  have hs : free N ⊆ stage N := fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
  have hf : free N ⊆ V20.survivors N := hs.trans (filter_subset _ _)
  have hx : 0.178 * (∑ p ∈ V20.survivors N \ free N, ((b N p).choose 2:ℝ)) +
      A88N19.exterior N ≤ C86N02.outside N := by
    have hc : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [B89N19.exterior_eq]
    unfold C86N19.pairs C86N19.outside at *
    linarith only [hc]
  have hc : (∑ p ∈ free N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => Nat.cast_nonneg _
  have he := Nat.cast_add (R:=ℝ) (singles N \ sideRows N).card (sideRows N).card
  rw [card_sdiff_add_card_eq_card (B89N15.side_sub hn)] at he
  rw [sum_sdiff_eq_sub hf] at hx
  rw [idle,sum_sdiff_eq_sub hs,A88N19.panel_credit hn,A86N11.pair_count]
  unfold singles at he ⊢
  unfold C86N08.singles unmarked A88N19.dropped gain gainAt
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  linarith only [he,hx,hc]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + gain N + 0.178 * countPairs N ≤
      0.927449619663586756 * H N := by
  have hs : Cut87.bill N (sideRows N) - C86N02.credit N + idle N + unmarked N +
      A88N19.exterior N + gain N + 0.178 * countPairs N ≤ 0.421331607732289149 * H N := by
    linarith only [projection hn,B89N20.singles hn he,A86N11.incidence hn he,
      C86N03.cube_upper hn he,B89N15.shifted_bill hn he]
  have ht := B89N15.complementary N
  rw [Volume88.split hn] at ht
  unfold Tight89.credit retained
  have h := Reduce88.separate hn he
  unfold Panel87.credit at h
  linarith only [h,ht,hs,B89N15.idle_split hn,B89N15.low_bill hn he,
    B89N15.four_rebate hn he,B89N05.Triangle.central hn he,Tight89.zero hn he]

def netReceipts (N : ℕ) :=
  Tight89.credit N + A88N14.unusedError N + B89N14.rebate N + gain N

theorem rebate_floor (hn : threshold ≤ N) (he : Even N) :
    0.000009391373763985 * H N ≤ B89N14.rebate N := by
  have h := B89N20.stage_nn hn he
  unfold B89N20.stageReturn at h
  unfold B89N14.rebate
  linarith only [h,show 0 ≤ B89N14.balanceReturn N from sub_nonneg.mpr (B89N14.clipped_price hn he)]

theorem refund (hn : threshold ≤ N) (he : Even N) :
    netReceipts N < 0.540064431948292593 * H N + 0.178 * gap N := by
  unfold netReceipts
  linarith only [joint hn he,B89N14.direct hn he]

theorem receipts (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N + gain N + 0.178 * (countPairs N - 0.324132908 * H N) <
    0.560163428779586756 * H N + 0.178 * gap N := by
  unfold Tight89.receipts
  linarith only [joint hn he,Tight89.lower hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : 0.540055040574528608 * H N ≤
      Tight89.credit N + A88N14.unusedError N + gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  have hr := refund hn he
  unfold netReceipts at hr
  linarith only [h,hr,rebate_floor hn he]


open V04 (size)
open A79N07 (others triples)
open private Article169.A80N07.off_subset from A80N07
open private Article169.A81N07.mid_cnt Article169.A81N07.small_price from A81N07
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A18.limits from Next75A18

theorem side_size {q : ℕ} (hn : threshold ≤ N) (hq : q ∈ Base60.off N p) :
    size N q < 0.1345 := by
  have h := (mem_filter.mp hq).1
  rw [Article169.BQ01.other_eq] at h
  rcases mem_union.mp h with h|h
  · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h
    norm_num [Range52.edge,Tables.edges,List.getD] at ht
    linarith only [ht]
  have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h
  norm_num [Range52.edge,Tables.edges,List.getD] at ht
  linarith only [ht]

theorem double_fee (hn : threshold ≤ N) (hf : p ∈ free N) (hb : b N p = 2) :
    0.0555 ≤ Balance78.fee N p ∧ Balance78.fee N p ≤ 0.0845 := by
  rw [Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1] at hb
  unfold Balance78.fee
  generalize BQ16.countAt N p 1 = x, BQ16.countAt N p 2 = y at *
  have hx : x ≤ 2 := by omega
  have hy : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]

theorem unmarked_weight (hn : threshold ≤ N) (hf : p ∈ free N) (hu : u N p = 0) :
    Balance78.weight N p = 0.178 - latePay N p - Balance78.fee N p := by
  have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
  rw [Balance78.weight,C86N02.raw_split hn hf,C86N02.debit,card_eq_zero.mp hm,sum_empty,hu]
  norm_num

theorem positive (hn : threshold ≤ N) (hp : p ∈ exception N) :
    p ∈ Balance78.rows N ∧
    0.0935 - latePay N p ≤ Balance78.weight N p ∧
    Balance78.weight N p ≤ 0.1225 - latePay N p := by
  obtain ⟨hf,hb,hu,_,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hb'⟩ := double_fee hn hf hb
  have hw := unmarked_weight hn hf hu
  exact ⟨mem_filter.mpr ⟨hf,by linarith only [hw,hb',hl]⟩,
    by linarith only [ha,hb',hw],by linarith only [ha,hb',hw]⟩

/-- The positive triple rows at the actual Balance78 price pick up precisely
the rank-three part of the exception. No squarefree multiplicity is lost. -/
theorem split (hn : threshold ≤ N) :
    exception N ∩ triples N =
      (exception N).filter (fun p => (N-p).primeFactorsList.length = 3) ∧
    exception N \ triples N =
      (exception N).filter (fun p => (N-p).primeFactorsList.length = 4) := by
  constructor
  · ext p
    rw [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,(mem_filter.mp h.2).2⟩,
      fun h => ⟨h.1,mem_filter.mpr ⟨(positive hn h.1).1,h.2⟩⟩⟩
  ext p
  rw [mem_sdiff,mem_filter]
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨hp,(B89N19.exception_shape hn hp).2.2.1.resolve_left
      fun h => ht (mem_filter.mpr ⟨(positive hn hp).1,h⟩)⟩
  rintro ⟨hp,h4⟩
  exact ⟨hp,fun h => by have := (mem_filter.mp h).2; omega⟩

/-- Two side factors and one remaining prime. A positive late payment
forces the entire complement below the exponent 0.5635. -/
theorem tiny_of_pay (hn : threshold ≤ N) (hf : p ∈ free N) (hb : b N p = 2)
    (hr : (N-p).primeFactorsList.length = 3) (hl : 0 < latePay N p) :
    size N (N-p) < 0.5635 ∧ p ∈ Q18.u N := by
  have hc := Support77.clean hn hf
  have hv := (mem_inter.mp hc).1
  have hs := Article169.A80N07.off_subset hn hf
  have ho := (BQ01.card hv).symm.trans hb
  obtain ⟨hcard,hsum⟩ := BG19.clean_sizes hc
  have h1 : (others N p).card = 1 := by
    rw [others,card_sdiff_of_subset hs,hcard,hr,ho]
  obtain ⟨q,hq⟩ := card_eq_one.mp h1
  have hq' : 0 < Base57.pay N q := by
    have h : latePay N p ≤ ∑ r ∈ others N p, Base57.pay N r :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => BG01.pay_nonneg _ _
    rw [hq,sum_singleton] at h
    exact hl.trans_le h
  have hq0 : size N q < 0.2945 := by
    change 0 < max (0:ℝ) (0.2945 - size N q) at hq'
    exact sub_pos.mp ((lt_max_iff.mp hq').resolve_left (lt_irrefl _))
  have ht : (∑ r ∈ Base60.off N p, size N r) ≤ 2 * 0.1345 := by
    have h := sum_le_sum (s:=Base60.off N p) fun r hr => (side_size hn hr).le
    rw [sum_const,nsmul_eq_mul,ho] at h
    exact_mod_cast h
  rw [← sum_sdiff hs] at hsum
  change (∑ r ∈ others N p, size N r) + _ = _ at hsum
  rw [hq,sum_singleton] at hsum
  have hsz : size N (N-p) < 0.5635 := by linarith only [ht,hsum,hq0]
  refine ⟨hsz,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,?_⟩⟩
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN := (Nat.cast_pos (α:=ℝ)).mpr (zero_lt_one.trans (above hn))
  have hpos : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  by_contra! hg
  have hlog := log_lt_log hpos hg
  rw [size,div_lt_iff₀ hL] at hsz
  linarith only [hlog,hsz,D89N06.tiny_log_fine hn,hL]

def returnedTwo (N : ℕ) := (triples N).filter fun p => b N p = 2

theorem returned_sub (hn : threshold ≤ N) : returnedTwo N ⊆ doubles N := by
  intro p hp
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  obtain ⟨hf,hw⟩ := mem_filter.mp (mem_filter.mp ht).1
  refine mem_filter.mpr ⟨hf,hb,?_⟩
  by_contra hu
  have h : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.pos_of_ne_zero hu
  unfold Balance78.weight at hw
  linarith only [h,hw,(double_fee hn hf hb).1,Article169.A81N07.small_price hn hf]

theorem difference (hn : threshold ≤ N) :
    returnedTwo N \ exception N ⊆ Q18.u N := by
  intro p hp
  obtain ⟨ht,he⟩ := mem_sdiff.mp hp
  obtain ⟨hf,hb,hu⟩ := mem_filter.mp (returned_sub hn ht)
  have h3 := (mem_filter.mp (mem_filter.mp ht).1).2
  have hl : 0 < latePay N p := by
    by_contra! hl
    exact he (mem_filter.mpr ⟨hf,hb,hu,by omega,by linarith only [hl]⟩)
  exact (tiny_of_pay hn hf hb h3 hl).2

theorem intersection (_hn : threshold ≤ N) :
    returnedTwo N ∩ exception N = exception N ∩ triples N := by
  ext p
  rw [mem_inter,mem_inter]
  exact ⟨fun h => ⟨h.2,(mem_filter.mp h.1).1⟩,
    fun h => ⟨mem_filter.mpr ⟨h.2,(mem_filter.mp h.1).2.1⟩,h.1⟩⟩

theorem difference_bound (hn : threshold ≤ N) :
    ((returnedTwo N \ exception N).card:ℝ) ≤ H N / 10^101 := by
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (difference hn)), Q18.card_u_le hn,
    P13.hpos (above hn)]

/-- The switched Chen triples have exactly one small prime. -/
theorem chen_disjoint (hn : threshold ≤ N) : Disjoint (C89N03.T N) (exception N) := by
  refine disjoint_left.mpr fun p ht hp => ?_
  obtain ⟨hf,hb,_⟩ := mem_filter.mp hp
  have hs := Article169.A80N07.off_subset hn hf
  have hsub : Base60.off N p ⊆ (N-p).primeFactors.filter (fun q => size N q < 1/3) := by
    intro q hq
    exact mem_filter.mpr ⟨hs hq,(side_size hn hq).trans (by norm_num)⟩
  have h := card_le_card hsub
  rw [← BQ01.card (mem_inter.mp (Support77.clean hn hf)).1,hb,(C89N03.T_ranks hn ht).2] at h
  omega

theorem panel_disjoint (hn : threshold ≤ N) : Disjoint (A88N04.three N) (exception N) := by
  refine disjoint_left.mpr fun p ht hp => ?_
  have hb := (mem_filter.mp hp).2.1
  rcases (Panel87.shape hn (mem_filter.mp ht).1).2.2 with h|h <;> have := h.1 <;> omega

/-! Distinct prime marks in excess of two. The anchored 011 moment
has positive lower mass and is disjoint from all free exceptions. -/
open BQ16 (countAt)
open C89N03 (M T)
open private Article169.R70A15.budget from R70A15

def marks (N p : ℕ) := ((N-p).primeFactors.filter fun q => size N q < 1/3).card

theorem marks_lower (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    countAt N p 0 + countAt N p 1 ≤ marks N p := by
  let S (i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
  have hd : Disjoint (S 0) (S 1) := by
    refine disjoint_left.mpr fun q h₀ h₁ => ?_
    have h := (mem_filter.mp (mem_filter.mp h₀).1).2
    have h' := (mem_filter.mp (mem_filter.mp h₁).1).2
    omega
  change (S 0).card + (S 1).card ≤ _
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro q hq
  have hh (i : ℕ) (hi : i ≤ 1) (h : q ∈ S i) :
      q ∈ (N-p).primeFactors.filter fun q => size N q < 1/3 := by
    obtain ⟨hb,hq'⟩ := mem_filter.mp h
    have hpr := (Prime55.facts hn (mem_filter.mp hb).1).1
    have ht := Article169.Next75A18.limits hn (show i < 16 by omega) hb
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr,hq',(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩,?_⟩
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at ht <;> linarith only [ht]
  exact (mem_union.mp hq).elim (hh 0 (by decide)) (hh 1 le_rfl)

private theorem moment_table : ∀ k ∈ range 12, ∀ m ∈ range 10,
    100*k + 120*m ≤ 1148 →
      8 * (k * m.choose 2) ≤ 63 * (k+m-2) := by decide +kernel

def capped (N : ℕ) := ∑ p ∈ V20.survivors N, ((min (marks N p) 2:ℕ):ℝ)

theorem moment_gain (hn : threshold ≤ N) :
    8 * Fine66.tri N 0 1 + 63 * capped N ≤ 63 * M N := by
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      8 * ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ)) +
        63 * ((min (marks N p) 2:ℕ):ℝ) ≤ 63 * (marks N p:ℝ) := by
    have hb := Article169.R70A15.budget hp
    have hk : countAt N p 0 = (Anchor57.start N p).card := rfl
    have hm : countAt N p 1 ≤ b N p := by rw [Article169.BQ16.side_eq hp]; omega
    have hh := moment_table (countAt N p 0) (mem_range.mpr (by omega)) (countAt N p 1)
      (mem_range.mpr (by omega)) (by omega)
    have hl := marks_lower hn hp
    exact_mod_cast (show 8 * (countAt N p 0 * (countAt N p 1).choose 2) +
      63 * min (marks N p) 2 ≤ 63 * marks N p by omega)
  have ht := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  exact ht

theorem clean_cap (hn : threshold ≤ N) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * (D12 N : ℝ) + capped N + ((T N).card : ℝ) := by
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        ((min (marks N p) 2:ℕ) : ℝ) +
        (if ¬ Two (N-p) ∧ marks N p < 2 then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · rw [ite_eq_left htwo, ite_eq_right (show ¬ (¬ Two (N-p) ∧ marks N p < 2)
        from fun h => h.1 htwo)]
      simp only [mul_one, add_zero]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [ite_eq_right htwo]
    by_cases hf : marks N p < 2
    · have ht : p ∈ T N := mem_filter.mpr ⟨hp, htwo, hf⟩
      have h1 : marks N p = 1 := (C89N03.T_ranks hn ht).2
      rw [ite_eq_left (And.intro htwo hf), h1]
      norm_num
    rw [ite_eq_right (show ¬ (¬ Two (N-p) ∧ marks N p < 2) from fun h => hf h.2),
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
  have hm : (∑ p ∈ Base57.clean N, ((min (marks N p) 2:ℕ) : ℝ)) ≤ capped N :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hm) le_rfl)

theorem chen_cap (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * (D12 N : ℝ) + capped N + ((T N).card : ℝ) + 2 * H N / 10^107 := by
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
  linarith only [hcard, herr, clean_cap hn]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.71411405287468931154 * H N < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint_lower hn he
  change 6.0217767223887317 * H N <
    2 * ((V20.survivors N).card:ℝ) - M N at hm
  have hp := P13.hpos (above hn)
  linarith only [ht,hm,chen_cap hn,moment_gain hn,(B89N19.moments hn he).1,
    div_nonneg hp.le (log_natCast_nonneg N),hp]

theorem log_cut :
    log ((1-0.47769894179498)/0.47769894179498) ≤ 0.08926345630336 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47769894179498) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258 * H N < (D 0.9146045834881 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.9146045834881, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.9146045834881) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9146045834881 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p9146045834881 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9146045834881 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

/-! Uniform lower bound for the unused amount in the projection.
Only the actual rank-three and rank-four exceptional rows are debited. -/
def bonus (N : ℕ) := gain N +
  0.001935715 * ((∑ p ∈ free N, hits N p) - 0.152623892813 * H N)

def charge (N : ℕ) (S : Finset ℕ) :=
  ∑ p ∈ S, (0.063571428 - latePay N p)

private theorem price_table : ∀ x ∈ range 10, ∀ y ∈ range 8,
    1050*x + 1345*y ≤ 10000 → 2 ≤ x → (x = 2 → 1 ≤ y) →
    178000000 + 63571428*x.choose 2 + 57214285*(x*y) ≤
      89000000*x + 101714286*x.choose 3 + 178000000*y := by decide +kernel

theorem price (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.063571428 * (b N p).choose 2 ≤
      gainAt N p + 0.001935715 * hits N p + 0.087614286 * (b N p).choose 3 +
        if p ∈ exception N then 0.063571428 - latePay N p else 0 := by
  by_cases h : b N p = 2 ∧ u N p = 0
  · obtain ⟨hb,hu⟩ := h
    rw [double_eq hn hf hb]
    by_cases he : p ∈ exception N
    · rw [ite_eq_left he]
      norm_num [hits,hb,hu,Nat.choose]
    have hl : 0.0935 ≤ latePay N p := by
      by_contra! hl
      have hr : (N-p).primeFactorsList.length ≤ 4 := by
        by_contra! hr
        exact (B89N19.late_five hn hf hb hu hr).not_ge hl.le
      exact he (mem_filter.mpr ⟨hf,hb,hu,hr,hl⟩)
    rw [ite_eq_right he]
    norm_num [hits,hb,hu,Nat.choose]
    linarith only [hl]
  have hne : p ∉ exception N :=
    fun he => h ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).2.2.1⟩
  rw [ite_eq_right hne,add_zero]
  by_cases hx : b N p < 2
  · rw [Nat.choose_eq_zero_of_lt hx,Nat.cast_zero,mul_zero]
    have hg := gainAt_nn hn hf
    unfold hits
    positivity
  have hs := B89N20.support hn (mem_inter.mp (Support77.clean hn hf)).1
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (price_table (b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hs (by omega) (by omega))
  push_cast at ht
  have hm := le_max_left (-C86N02.row N p) 0
  have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  rw [gainAt,ite_eq_right (show ¬ (b N p = 1 ∧ u N p = 0) by omega),
    ite_eq_right (show b N p ≠ 0 by omega)]
  unfold hits
  unfold C86N02.row at hm ⊢
  linarith only [ht,hm,hl,Nat.cast_nonneg (α:=ℝ) ((BQ16.countAt N p 2).choose 3)]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    0.005125920970312207705 * H N ≤ bonus N + charge N (exception N) +
      0.063571428 * B89N19.stagePairs N := by
  have h := sum_le_sum (s:=free N) fun p hp => price hn hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show exception N ⊆ free N from filter_subset _ _)] at h
  have hs : free N ⊆ stage N := fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
  have ht : B89N19.stagePairs N + (∑ p ∈ free N, ((b N p).choose 2:ℝ)) =
      C86N08.stagePairs N := sum_sdiff (f:=fun p => ((b N p).choose 2:ℝ)) hs
  have hc : (∑ p ∈ free N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _)) fun _ _ _ => Nat.cast_nonneg _
  unfold bonus gain charge
  linarith only [h,ht,hc,C86N03.cube_upper hn he,C86N08.stage_lower hn he]

theorem bonus_joint (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + bonus N + 0.178 * countPairs N ≤
      0.927449619663586756 * H N := by
  have hs : Cut87.bill N (sideRows N) - C86N02.credit N + idle N + unmarked N +
      A88N19.exterior N + bonus N + 0.178 * countPairs N ≤ 0.421331607732289149 * H N := by
    unfold bonus
    linarith only [projection hn,B89N20.singles hn he,A86N11.incidence hn he,
      C86N03.cube_upper hn he,B89N15.shifted_bill hn he]
  have ht := B89N15.complementary N
  rw [Volume88.split hn] at ht
  unfold Tight89.credit retained
  have h := Reduce88.separate hn he
  unfold Panel87.credit at h
  linarith only [h,ht,hs,B89N15.idle_split hn,B89N15.low_bill hn he,
    B89N15.four_rebate hn he,B89N05.Triangle.central hn he,Tight89.zero hn he]

theorem charge_split (N : ℕ) :
    charge N (exception N) =
      charge N (exception N ∩ triples N) + charge N (exception N \ triples N) := by
  unfold charge
  exact (sum_inter_add_sum_sdiff _ _ _).symm

theorem charge_cap (N : ℕ) (S : Finset ℕ) :
    charge N S ≤ 0.063571428 * S.card := by
  rw [charge,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => sub_le_self _ (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)

theorem triple_charge (hn : threshold ≤ N) :
    charge N (exception N ∩ triples N) ≤ 0.063571428 * (returnedTwo N).card ∧
    0.063571428 * (returnedTwo N).card ≤ charge N (exception N ∩ triples N) + H N / 10^101 := by
  have hs : exception N ∩ triples N ⊆ returnedTwo N := by
    rw [← intersection hn]; exact inter_subset_left
  refine ⟨(charge_cap _ _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hs)) (by norm_num)),?_⟩
  let S := exception N ∩ triples N
  have he : (∑ p ∈ S, latePay N p) ≤ ∑ _p ∈ Q18.u N, (0.0935:ℝ) := by
    have h : (∑ p ∈ S, latePay N p) ≤
        ∑ p ∈ S, if p ∈ Q18.u N then (0.0935:ℝ) else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hex,ht⟩ := mem_inter.mp hp
      obtain ⟨hf,hb,_,_,hl⟩ := mem_filter.mp hex
      split
      · exact hl.le
      next hnot =>
        exact le_of_not_gt fun h => hnot (tiny_of_pay hn hf hb (mem_filter.mp ht).2 h).2
    rw [← sum_filter,filter_mem_eq_inter] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by norm_num)
  rw [sum_const,nsmul_eq_mul] at he
  have hcard : ((returnedTwo N \ exception N).card:ℝ) + (S.card:ℝ) = (returnedTwo N).card := by
    unfold S
    rw [← intersection hn,← Nat.cast_add,card_sdiff_add_card_inter]
  change _ ≤ charge N S + _
  rw [charge,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hcard,he,difference_bound hn,Q18.card_u_le hn,P13.hpos (above hn)]

def remainder (N : ℕ) :=
  0.063571428 * (returnedTwo N).card + charge N (exception N \ triples N) +
    0.063571428 * B89N19.stagePairs N

theorem uniform (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N + 0.178 * (countPairs N - 0.324132908 * H N) <
      0.555037507809274548295 * H N + remainder N + 0.178 * gap N ∧
    Tight89.credit N + A88N14.unusedError N <
      0.534929119604216400295 * H N + remainder N + 0.178 * gap N := by
  have h := paid hn he
  rw [charge_split] at h
  unfold remainder Tight89.receipts
  constructor <;> linarith only [h,(triple_charge hn).1,bonus_joint hn he,
    B89N14.direct hn he,rebate_floor hn he,Tight89.lower hn he]

end Article169.A90N19
#print axioms Article169.A90N19.gainAt_nn
#print axioms Article169.A90N19.gain_nn
#print axioms Article169.A90N19.double_eq
#print axioms Article169.A90N19.double_floor
#print axioms Article169.A90N19.projection
#print axioms Article169.A90N19.joint
#print axioms Article169.A90N19.rebate_floor
#print axioms Article169.A90N19.refund
#print axioms Article169.A90N19.receipts
#print axioms Article169.A90N19.point
#print axioms Article169.A90N19.side_size
#print axioms Article169.A90N19.double_fee
#print axioms Article169.A90N19.unmarked_weight
#print axioms Article169.A90N19.positive
#print axioms Article169.A90N19.split
#print axioms Article169.A90N19.tiny_of_pay
#print axioms Article169.A90N19.returned_sub
#print axioms Article169.A90N19.difference
#print axioms Article169.A90N19.intersection
#print axioms Article169.A90N19.difference_bound
#print axioms Article169.A90N19.chen_disjoint
#print axioms Article169.A90N19.panel_disjoint
#print axioms Article169.A90N19.marks_lower
#print axioms Article169.A90N19.moment_gain
#print axioms Article169.A90N19.clean_cap
#print axioms Article169.A90N19.chen_cap
#print axioms Article169.A90N19.chen
#print axioms Article169.A90N19.log_cut
#print axioms Article169.A90N19.count
#print axioms Article169.A90N19.explicit_count
#print axioms Article169.A90N19.one_plus_1p9146045834881
#print axioms Article169.A90N19.price
#print axioms Article169.A90N19.paid
#print axioms Article169.A90N19.bonus_joint
#print axioms Article169.A90N19.charge_split
#print axioms Article169.A90N19.charge_cap
#print axioms Article169.A90N19.triple_charge
#print axioms Article169.A90N19.uniform
