import Side75A20
import Side75A19

/-! Signed single-anchor ranks. Separate the stand-alone signed estimate
from the estimate that also spends the unused side panel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Next75A06
open Finset Sift Base59 Anchor57 BM19 R66A11 Side75A20 Charge55
open private Article169.Side75A19.in_row Article169.Side75A19.outside
  Article169.Side75A19.single_row from Side75A19
open private Article169.R66A12.row Article169.R66A12.high_le from R66A12
open private Article169.Refund74.per_prime from Refund74
variable {N p j : ℕ}

def edge (N : ℕ) : ℝ := 1 - V04.size N (max 1 (N-3))
def mass (N p : ℕ) : ℝ := 1 - V04.size N (N-p) + BP19.excess N p
def weight (N p : ℕ) : ℝ := boosted N p / cap N p
def rate (N j : ℕ) : ℝ := (1000/283) * edge N + (589/566) * ((j:ℝ)-5)

theorem cap_bounds (hp : p ∈ single N) : 0 < cap N p ∧ cap N p < 0.283 := by
  change 0 < 0.178 + BN19.anchorSum N p ∧ 0.178 + BN19.anchorSum N p < 0.283
  obtain ⟨hl,hu⟩ := BQ18.anchor_range hp
  constructor <;> linarith

theorem edge_pos (hn : 1 < N) : 0 < edge N := by
  have hl : (1:ℝ) < N := by exact_mod_cast hn
  rw [edge,sub_pos,V04.size,div_lt_one (Real.log_pos hl)]
  exact Real.log_lt_log (by exact_mod_cast (show 0 < max 1 (N-3) by omega))
    (by exact_mod_cast (show max 1 (N-3) < N by omega))

/-- Even N excludes the prime 2. The full logarithmic gap for p = 3
is retained, including the edge where the excess is zero. -/
theorem edge_le (he : Even N) (hp : p ∈ single N) :
    edge N ≤ 1 - V04.size N (N-p) := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  obtain ⟨hpr,hlt,hnd,_⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  have hn : p ≠ 2 := fun e ↦ hnd (e ▸ even_iff_two_dvd.mp he)
  have ht := hpr.two_le
  refine sub_le_sub_left ?_ _
  unfold V04.size
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast (show 0 < N-p by omega))
    (by exact_mod_cast (show N-p ≤ max 1 (N-3) by omega))) (Real.log_natCast_nonneg N)

theorem rate_pos (hn : 1 < N) (hj : 5 ≤ j) : 0 < rate N j := by
  have ht : (5:ℝ) ≤ j := by exact_mod_cast hj
  unfold rate
  linarith only [edge_pos hn,ht]

/-- Before the uniform relaxation the coefficient is exact. -/
theorem signed_exact (hp : p ∈ single N) :
    -weight N p = (mass N p + 0.2945 * (((N-p).primeFactorsList.length:ℝ)-5)) /
      cap N p := by
  rw [weight,← neg_div,BP19.point hp,mass]
  congr 1
  ring

theorem signed_point (hp : p ∈ single N) (hk : 5 ≤ (N-p).primeFactorsList.length) :
    (1000/283) * mass N p + (589/566) * (((N-p).primeFactorsList.length:ℝ)-5) <
      -weight N p := by
  have h : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  have hm : 0 < mass N p := add_pos_of_pos_of_nonneg
    (sub_pos.mpr (BP19.size_lt_one hp)) (BP19.excess_nonneg _ _)
  rw [signed_exact hp]
  refine lt_of_eq_of_lt (b := (mass N p + 0.2945 * (((N-p).primeFactorsList.length:ℝ)-5)) /
    0.283) (by ring) ?_
  exact div_lt_div_of_pos_left (by linarith only [hm,h]) (cap_bounds hp).1 (cap_bounds hp).2

theorem row_negative (he : Even N) (hp : p ∈ BQ18.row N j) (hj : 5 ≤ j) :
    weight N p < -rate N j - (1000/283) * BP19.excess N p := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  have h := signed_point hs (by omega)
  rw [hk,mass] at h
  unfold rate
  linarith only [h,edge_le he hs]

/-- Sum the high ranks without dropping the nonpositive terms at ranks 3,4. -/
theorem signed_split (N : ℕ) :
    signedCost N = (∑ p ∈ BQ18.row N 3, weight N p) +
      (∑ p ∈ BQ18.row N 4, weight N p) + ∑ p ∈ BP19.high N, weight N p := by
  change (∑ p ∈ higher N, weight N p) = _
  rw [higher,BQ18.row,BQ18.row,BP19.high,sum_filter,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> first | omega | ring

theorem low_le (hj : 3 ≤ j) :
    (∑ p ∈ BQ18.row N j, weight N p) ≤ rankWeight N j := by
  have eq : active N j = (BQ18.row N j).filter fun p ↦ 0 < boosted N p := by
    rw [active,BP13.once_eq,BQ18.row]
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨⟨hs,_⟩,hb⟩,hk⟩
      exact ⟨⟨hs,hk⟩,hb⟩
    · rintro ⟨⟨hs,hk⟩,hb⟩
      exact ⟨⟨⟨hs,hk.symm ▸ hj⟩,hb⟩,hk⟩
  rw [rankWeight,eq,sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  split
  · exact le_rfl
  · rename_i h
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (cap_bounds (mem_filter.mp hp).1).1.le

theorem signed_le (N : ℕ) :
    signedCost N ≤ rankWeight N 3 + rankWeight N 4 + ∑ p ∈ BP19.high N, weight N p := by
  rw [signed_split]
  exact add_le_add (add_le_add (low_le (by decide)) (low_le (by decide))) le_rfl

theorem high_fibres (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ BP19.high N, f p) = ∑ j ∈ Icc 5 9, ∑ p ∈ BQ18.row N j, f p := by
  unfold BP19.high BQ18.row
  rw [sum_fiberwise_eq_sum_filter (g := fun p ↦ (N-p).primeFactorsList.length)]
  refine sum_congr (filter_congr fun _ hp ↦ ?_) fun _ _ ↦ rfl
  rw [mem_Icc,and_iff_left (BQ18.single_rank hp)]

def counts (N : ℕ) : ℝ :=
  ∑ j ∈ Icc 5 9, rate N j * ((BQ18.row N j).card:ℝ)

theorem signed_counts (he : Even N) :
    signedCost N ≤ rankWeight N 3 + rankWeight N 4 - counts N -
      (1000/283) * ∑ p ∈ BP19.high N, BP19.excess N p := by
  refine (signed_le N).trans ?_
  rw [sub_sub,sub_eq_add_neg,high_fibres,high_fibres,counts,mul_sum,
    ← sum_add_distrib,← sum_neg_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j hj ↦ ?_)
  rw [mul_comm (rate N j),← nsmul_eq_mul,← sum_const,mul_sum,
    ← sum_add_distrib,← sum_neg_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  linarith only [row_negative he hp (mem_Icc.mp hj).1]

/-- The row price before clipping plus the signed saving returns
(0.2945 / 3) * 4 * (rank - 4). The excess cancels exactly. -/
def panelRate (j : ℕ) : ℝ := (1178/849) * ((j:ℝ)-4)

def panelRow (N p : ℕ) := Article169.R66A12.row N p (R70A04.price N)

private theorem share_eq (N q : ℕ) :
    R70A04.share N q = 0.2945 / 3 - R66A12.high N q +
      max 0 (R66A12.high N q - 0.2945 / 3) := by
  unfold R70A04.share
  rcases le_total (R66A12.high N q) (0.2945 / 3) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring

theorem panel_exact (hp : p ∈ single N) :
    (589 / 1500) * (((N-p).primeFactorsList.length:ℝ)-4) / cap N p +
      R70A04.surplus N p ≤ panelRow N p - weight N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have hu : (∑ q ∈ rest N p, R70A04.share N q) / cap N p ≤ panelRow N p :=
    Article169.Side75A19.in_row hp hr
  have hc : ((rest N p).card:ℝ) + 1 = (N-p).primeFactorsList.length := by
    exact_mod_cast (BQ18.exponents hp).1
  rw [le_sub_iff_add_le]
  refine le_trans ?_ hu
  rw [weight,R70A04.surplus,← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (cap_bounds hp).1.le
  simp only [share_eq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hc,BP19.point hp, Article169.R66A12.high_le N p]

theorem panel_point (hp : p ∈ BP19.high N) :
    panelRate (N-p).primeFactorsList.length + R70A04.surplus N p <
      panelRow N p - weight N p := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  have ht : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  refine lt_of_lt_of_le (add_lt_add_left ?_ _) (panel_exact hs)
  refine lt_of_eq_of_lt (b := 589 / 1500 * (((N-p).primeFactorsList.length:ℝ)-4) /
    0.283) (by unfold panelRate; ring) ?_
  exact div_lt_div_of_pos_left (by linarith only [ht]) (cap_bounds hs).1 (cap_bounds hs).2

theorem surplus_pos (hp : p ∈ single N) : 0 < R70A04.surplus N p :=
  div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr (BP19.size_lt_one hp))
    (sum_nonneg fun _ _ ↦ le_max_left _ _)) (cap_bounds hp).1

theorem five_uniform (hp : p ∈ BQ18.row N 5) :
    (1178/849:ℝ) < panelRow N p - weight N p := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  have h := panel_point (show p ∈ BP19.high N from mem_filter.mpr ⟨hs,hk.ge⟩)
  rw [hk,panelRate,Nat.cast_ofNat] at h
  linarith only [h,surplus_pos hs]

theorem signed_card (hn : threshold ≤ N) (he : Even N) :
    signedCost N ≤ ((active N 3).card:ℝ) + ((active N 4).card:ℝ) - counts N := by
  have h : 0 ≤ ∑ p ∈ BP19.high N, BP19.excess N p :=
    sum_nonneg fun _ _ ↦ BP19.excess_nonneg _ _
  linarith only [signed_counts he, rankWeight_le_card hn 3, rankWeight_le_card hn 4,h]

def panelCounts (N : ℕ) : ℝ :=
  ∑ j ∈ Icc 5 9, panelRate j * ((BQ18.row N j).card:ℝ)

theorem panel_counts_eq (N : ℕ) :
    panelCounts N = ∑ p ∈ BP19.high N, panelRate (N-p).primeFactorsList.length := by
  rw [high_fibres,panelCounts]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp ↦ congrArg panelRate (mem_filter.mp hp).2.symm

theorem high_aggregate (N : ℕ) :
    panelCounts N + (∑ p ∈ BP19.high N, R70A04.surplus N p) ≤
      (∑ p ∈ BP19.high N, panelRow N p) - ∑ p ∈ BP19.high N, weight N p := by
  rw [panel_counts_eq,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum fun _ hp ↦ (panel_point hp).le

/-- Single-anchor panel rows have zero multiple-anchor credit, so they can
be spent at full value simultaneously with the analytic mixed estimate. -/
theorem reserve (N : ℕ) :
    (∑ p ∈ Side75A19.cold N, panelRow N p) + (589/7641:ℝ) * Base60.missed N ≤
      Panel74.unused N := by
  have sub : Side75A19.cold N ⊆ V20.survivors N := fun _ hp ↦
    (mem_sdiff.mp (Article169.Side75A19.outside hp)).1
  have eq : Side75A19.cold N = (V20.survivors N).filter (fun p ↦ p ∈ Side75A19.cold N) := by
    ext p
    exact ⟨fun h ↦ mem_filter.mpr ⟨sub h,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  have ht : V20.survivors N \ R66A13.both N =
      (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
  rw [eq,sum_filter,Base60.missed,mul_sum,← sum_add_distrib,Panel74.unused,ht,sum_filter]
  simp only [ite_not,Base60.a]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases hc : p ∈ Side75A19.cold N
  · rw [ite_eq_left hc,ite_eq_right (mem_sdiff.mp (Article169.Side75A19.outside hc)).2,
      (mem_filter.mp (mem_filter.mp hc).1).2]
    simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
      Nat.cast_zero,zero_mul,mul_zero,add_zero,panelRow,le_refl]
  · rw [ite_eq_right hc,zero_add]
    exact Article169.Refund74.per_prime hp

def lowRefund (N : ℕ) : ℝ :=
  (589/1698) * ∑ p ∈ Side75A19.cold N \ BP19.high N, Side75A19.units N p

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    lowRefund N + (∑ p ∈ BP19.high N, panelRow N p) +
      0.000946797650831 * H N - (589/2547) * totalErr N ≤ Panel74.unused N := by
  have hs : lowRefund N ≤ ∑ p ∈ Side75A19.cold N \ BP19.high N, panelRow N p := by
    rw [lowRefund,mul_sum]
    exact sum_le_sum fun _ hp ↦ Article169.Side75A19.single_row (mem_sdiff.mp hp).1
  rw [sum_sdiff_eq_sub (Side75A19.high_subset N)] at hs
  linarith only [hs,reserve N,R71A12.mixed_lower hn he,P13.hpos (above hn)]

def saving (N : ℕ) : ℝ :=
  panelCounts N + (∑ p ∈ BP19.high N, R70A04.surplus N p) +
    lowRefund N + Panel74.surplus N

theorem saving_ge_counts (N : ℕ) : panelCounts N ≤ saving N := by
  have hh : 0 ≤ ∑ p ∈ BP19.high N, R70A04.surplus N p :=
    sum_nonneg fun _ hp ↦ (surplus_pos (mem_filter.mp hp).1).le
  have hl : 0 ≤ lowRefund N :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ le_max_of_le_left (Nat.cast_nonneg _))
  have hf : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  unfold saving
  linarith only [hh,hl,hf]

theorem signed_panel (hn : threshold ≤ N) (he : Even N) :
    signedCost N ≤ Reduction74.cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N - saving N := by
  unfold Reduction74.cost saving
  linarith only [signed_le N,high_aggregate N,Panel74.priced hn he,analytic hn he]

theorem debit (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N + saving N ≤ Reduction74.cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N := by
  linarith only [debit_signed hn,signed_panel hn he]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N + saving N <
        (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Sieve74.rank_floor hn he,debit hn he]


/-! An aggregate edge improvement. The smallest possible odd prime can
occur only once across all five high ranks. Use a common ordered lower
envelope, independently of which ranks the primes occupy. -/
def staircase (N k : ℕ) : ℝ :=
  ∑ i ∈ range k, (1 - V04.size N (max 1 (N-(2*i+3))))

private theorem odd_data (he : Even N) (hp : p ∈ single N) :
    3 ≤ p ∧ p % 2 = 1 ∧ p < N := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  obtain ⟨hpr,hlt,hnd,_⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  have hn : p ≠ 2 := fun e ↦ hnd (e ▸ even_iff_two_dvd.mp he)
  exact ⟨lt_of_le_of_ne hpr.two_le hn.symm, Nat.odd_iff.mp (hpr.odd_of_ne_two hn), hlt⟩

theorem staircase_le (he : Even N) (s : Finset ℕ) (hs : s ⊆ single N) :
    staircase N s.card ≤ ∑ p ∈ s, (1 - V04.size N (N-p)) := by
  induction s using Finset.induction_on_max with
  | empty => simp [staircase]
  | @insert p t h ih =>
    have hp := hs (mem_insert_self p t)
    obtain ⟨h3,ho,hn⟩ := odd_data he hp
    have ht : t ⊆ single N := (subset_insert _ _).trans hs
    have hcard : t.card ≤ (range ((p-3)/2)).card := by
      refine card_le_card_of_injOn (fun q ↦ (q-3)/2) ?_ ?_
      · intro q hq
        obtain ⟨hq3,hqo,_⟩ := odd_data he (ht hq)
        have hl := h q hq
        change (q-3)/2 ∈ range ((p-3)/2)
        exact mem_range.mpr (by omega)
      · intro q hq r hr heq
        obtain ⟨hq3,hqo,_⟩ := odd_data he (ht hq)
        obtain ⟨hr3,hro,_⟩ := odd_data he (ht hr)
        dsimp only at heq
        omega
    rw [card_range] at hcard
    have hm : p ∉ t := fun hpt ↦ (h p hpt).false
    rw [card_insert_of_notMem hm,staircase,sum_range_succ,sum_insert hm,add_comm
      (1 - V04.size N (N-p))]
    refine add_le_add (ih ht) (sub_le_sub_left ?_ _)
    unfold V04.size
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (show 0 < N-p by omega))
      (by exact_mod_cast (show N-p ≤ max 1 (N-(2*t.card+3)) by omega)))
      (Real.log_natCast_nonneg N)

theorem staircase_ge (N k : ℕ) : (k:ℝ) * edge N ≤ staircase N k := by
  rw [← nsmul_eq_mul,← card_range k,← sum_const,card_range,staircase]
  refine sum_le_sum fun i _ ↦ sub_le_sub_left ?_ _
  unfold V04.size
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast (show 0 < max 1 (N-(2*i+3)) by omega))
    (by exact_mod_cast (show max 1 (N-(2*i+3)) ≤ max 1 (N-3) by omega)))
    (Real.log_natCast_nonneg N)

def rankSteps (N : ℕ) : ℝ :=
  ∑ j ∈ Icc (5:ℕ) 9, ((j:ℝ)-5) * ((BQ18.row N j).card:ℝ)

theorem rankSteps_eq (N : ℕ) :
    rankSteps N = ∑ p ∈ BP19.high N, (((N-p).primeFactorsList.length:ℝ)-5) := by
  rw [high_fibres,rankSteps]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [(mem_filter.mp hp).2]

theorem signed_staircase (he : Even N) :
    signedCost N ≤ rankWeight N 3 + rankWeight N 4 -
      (589/566) * rankSteps N - (1000/283) * (staircase N (BP19.high N).card +
        ∑ p ∈ BP19.high N, BP19.excess N p) := by
  have hi := sum_le_sum (s := BP19.high N) fun p hp ↦
    (signed_point (mem_filter.mp hp).1 (mem_filter.mp hp).2).le
  unfold mass at hi
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_neg_distrib,← rankSteps_eq] at hi
  have ht := staircase_le he (BP19.high N) (filter_subset _ _)
  linarith only [hi,ht,signed_le N]

theorem saving_staircase (he : Even N) :
    panelCounts N + (1000/283) * staircase N (BP19.high N).card +
      lowRefund N + Panel74.surplus N ≤ saving N := by
  have ht := staircase_le he (BP19.high N) (filter_subset _ _)
  have hi : (1000/283) * (∑ p ∈ BP19.high N, (1 - V04.size N (N-p))) ≤
      ∑ p ∈ BP19.high N, R70A04.surplus N p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hs := (mem_filter.mp hp).1
    rw [R70A04.surplus,le_div_iff₀ (cap_bounds hs).1]
    have hm := mul_le_mul_of_nonneg_left (cap_bounds hs).2.le
      (sub_nonneg.mpr (BP19.size_lt_one hs).le)
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _))
    linarith only [hm]
  unfold saving
  linarith only [hi,ht]


theorem signed_panel_counts (hn : threshold ≤ N) (he : Even N) :
    signedCost N ≤ Reduction74.cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N -
      ∑ j ∈ Icc (5:ℕ) 9, ((1178/849) * ((j:ℝ)-4)) * ((BQ18.row N j).card:ℝ) :=
  (signed_panel hn he).trans (sub_le_sub_left (saving_ge_counts N) _)

/-! Sharpness only for the continuous relaxation. The test rows have
one exponent a and j-1 equal side exponents y, all below the clipping
threshold. They make no assertion about realized prime tuples. -/
def admissible (j : ℕ) (a y : ℝ) : Prop :=
  100/1149 ≤ a ∧ a < 0.105 ∧ 0.105 ≤ y ∧ y ≤ 0.2945 ∧
    a + ((j:ℝ)-1)*y < 1

/-- Each side pays an additional t in the numerator. Use t=0 for the
stand-alone saving and t=0.2945/3 for the returned side panel. -/
def model (j : ℕ) (t a y : ℝ) : ℝ :=
  (((j:ℝ)-1)*(0.2945-y+t) - (0.178+a)) / (0.178+a)

theorem model_best (hj : j ∈ Icc 5 9) {t c : ℝ} (ht : 0 ≤ t)
    (hc : ∀ a y : ℝ, admissible j a y → c ≤ model j t a y) :
    c ≤ (589/566) * ((j:ℝ)-5) + (1000/283)*((j:ℝ)-1)*t := by
  have hl : (5:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have hu : (j:ℝ) ≤ 9 := by exact_mod_cast (mem_Icc.mp hj).2
  let y := (0.895:ℝ)/((j:ℝ)-1)
  have hjp : 0 < (j:ℝ)-1 := by linarith only [hl]
  have hy : ((j:ℝ)-1)*y = 0.895 := mul_div_cancel₀ _ hjp.ne'
  have hy₁ : 0.105 ≤ y := (le_div_iff₀ hjp).mpr (by linarith only [hu])
  have hy₂ : y ≤ 0.2945 := (div_le_iff₀ hjp).mpr (by linarith only [hl])
  by_contra! hb
  have hct := mul_nonneg hjp.le ht
  have hcp : 0 < c+1 := by linarith only [hl,hct,hb]
  let d := 0.283*c - (0.2945*((j:ℝ)-5) + ((j:ℝ)-1)*t)
  have hd : 0 < d := by unfold d; linarith only [hb]
  let u := min (0.01:ℝ) (d / (2*(c+1)))
  have hu₀ : 0 < u := lt_min (by norm_num) (div_pos hd (by positivity))
  have hu₁ : u ≤ 0.01 := min_le_left _ _
  have hu₂ : u * (2*(c+1)) ≤ d :=
    (le_div_iff₀ (by positivity : 0 < 2*(c+1))).mp (min_le_right _ _)
  have ha : admissible j (0.105-u) y :=
    ⟨by linarith only [hu₁],by linarith only [hu₀],hy₁,hy₂,by linarith only [hy,hu₀]⟩
  have h := hc _ _ ha
  rw [model,le_div_iff₀ (by linarith only [hu₁] : 0 < 0.178+(0.105-u))] at h
  unfold d at hd hu₂
  linarith only [hd,hu₂,h,hy]

theorem signed_optimal (hj : j ∈ Icc 5 9) {c : ℝ}
    (hc : ∀ a y : ℝ, admissible j a y → c ≤ model j 0 a y) :
    c ≤ (589/566) * ((j:ℝ)-5) := by
  simpa only [mul_zero,add_zero] using model_best hj le_rfl hc

theorem panel_optimal (hj : j ∈ Icc 5 9) {c : ℝ}
    (hc : ∀ a y : ℝ, admissible j a y → c ≤ model j (0.2945/3) a y) :
    c ≤ panelRate j := by
  unfold panelRate
  linarith only [model_best hj (by norm_num : (0:ℝ) ≤ 0.2945/3) hc]

theorem model_point (hj : j ∈ Icc 5 9) {t a y : ℝ} (ht : 0 ≤ t)
    (h : admissible j a y) :
    (589/566) * ((j:ℝ)-5) + (1000/283)*((j:ℝ)-1)*t < model j t a y := by
  have hl : (5:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have hm := mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith only [hl]) ht
  have hd : 0 < 0.178+a := by linarith only [h.1]
  have hn : 0 ≤ 0.2945*((j:ℝ)-5) + ((j:ℝ)-1)*t := by linarith only [hl,hm]
  calc
    _ = (0.2945*((j:ℝ)-5) + ((j:ℝ)-1)*t) / 0.283 := by ring
    _ ≤ (0.2945*((j:ℝ)-5) + ((j:ℝ)-1)*t) / (0.178+a) :=
      div_le_div_of_nonneg_left hn hd (by linarith only [h.2.1])
    _ < model j t a y :=
      div_lt_div_of_pos_right (by linarith only [h.2.2.2.2]) hd

theorem model_iff (hj : j ∈ Icc 5 9) {t c : ℝ} (ht : 0 ≤ t) :
    (∀ a y : ℝ, admissible j a y → c ≤ model j t a y) ↔
      c ≤ (589/566) * ((j:ℝ)-5) + (1000/283)*((j:ℝ)-1)*t :=
  ⟨model_best hj ht, fun hc _ _ ha ↦ hc.trans (model_point hj ht ha).le⟩

theorem panelCounts_explicit (N : ℕ) :
    panelCounts N = (1178/849) * (((BQ18.row N 5).card:ℝ) +
      2 * (BQ18.row N 6).card + 3 * (BQ18.row N 7).card +
      4 * (BQ18.row N 8).card + 5 * (BQ18.row N 9).card) := by
  rw [panelCounts,show Icc (5:ℕ) 9 = {5,6,7,8,9} by decide]
  simp [panelRate]
  ring

#print axioms signed_counts
#print axioms signed_card
#print axioms five_uniform
#print axioms signed_panel_counts
#print axioms floor_count
#print axioms signed_staircase
#print axioms saving_staircase
#print axioms signed_optimal
#print axioms panel_optimal
#print axioms model_iff
#print axioms panelCounts_explicit
end Article169.Next75A06
