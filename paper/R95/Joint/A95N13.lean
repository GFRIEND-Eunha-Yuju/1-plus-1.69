import Focus94
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 70000000
open scoped Classical
namespace Article169.A95N13
open Real Finset Sift Charge55
open BD15 (rate)
open R70A12 (wide mult)
open private Article169.A94N03.bucket Article169.A94N03.prefix_eq
  Article169.A94N03.late13 Article169.A94N03.late14 Article169.A94N03.late15
  from A94N03
variable {N : ℕ}
open C89N02 (term)
open A94N13 (singles prices slack drift fees)
open A93N13 (upperTest)
open private Article169.BE15.by_level from Route56.E15
open private Article169.A79N17.delta from A79N17
open private Article169.A94N17.Micro.price Article169.A94N17.Micro.at_A
  Article169.A94N17.Micro.at_rat Article169.A94N17.Micro.log_bound
  Article169.A94N17.Micro.base Article169.A94N17.Micro.p0
  Article169.A94N17.Micro.rat Article169.A94N17.Micro.prim Article169.A94N17.Micro.R
  Article169.A94N17.Micro.A Article169.A94N17.Micro.B Article169.A94N17.Micro.K
  Article169.A94N17.Micro.U from A94N17

/- Evaluate the R94 polynomial at each rate drop, not just at its two end nodes. -/
section Prices
local notation "leftEnd" => Article169.A94N17.Micro.A
local notation "rightEnd" => Article169.A94N17.Micro.B
local notation "area" => Article169.A94N17.Micro.rat
  (Article169.A94N17.Micro.prim Article169.A94N17.Micro.R)
local notation "bucket" => Article169.A94N03.bucket

private theorem layer (hn : threshold ≤ N) (i : ℕ) (b l u z : ℚ) (hi : i ≤ 16)
    (hb : Range52.edge i = (b:ℝ)) (hl : leftEnd ≤ b) (hu : b ≤ rightEnd)
    (hlog : log ((b/leftEnd : ℚ):ℝ) ≤ (l:ℝ))
    (ha : area b - area leftEnd ≤ u)
    (hz : Article169.A94N17.Micro.base * ((l:ℝ) + 1/(leftEnd:ℝ)*(2/10^28)) +
        3.562144835980395970474 * ((u:ℝ) + 1/10^28) ≤ (z:ℝ)) :
    (∑ j ∈ range i, bucket N j) ≤ (z:ℝ) := by
  rw [(Article169.A94N03.prefix_eq hn i hi).2,hb,← Article169.A94N17.Micro.at_A]
  rw [Rat.cast_div] at hlog
  have hp := (Rat.cast_le (K:=ℝ)).mpr ha
  rw [Rat.cast_sub,← Article169.A94N17.Micro.at_rat,← Article169.A94N17.Micro.at_rat] at hp
  refine (Article169.A94N17.Micro.price hn ((Rat.cast_le (K:=ℝ)).mpr hl)
    ((Rat.cast_le (K:=ℝ)).mpr hu)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hlog _)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0]))
    (mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by norm_num))).trans hz

private theorem layer2 (hn : threshold ≤ N) :
    (∑ j ∈ range 2, bucket N j) ≤ 0.318830693411290361024 := by
  have h := layer hn 2 0.1195 0.31703818425009261884428
    0.000500728144599167881642 0.318830693411290361024 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer3 (hn : threshold ≤ N) :
    (∑ j ∈ range 3, bucket N j) ≤ 0.438389251779296369818 := by
  have h := layer hn 3 0.1345 0.43528601192042105810107
    0.000867763324433197014373 0.438389251779296369818 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer4 (hn : threshold ≤ N) :
    (∑ j ∈ range 4, bucket N j) ≤ 0.498827011519852543550 := by
  have h := layer hn 4 0.14275 0.49481666141464685919385
    0.001121950009574985192987 0.498827011519852543550 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer5 (hn : threshold ≤ N) :
    (∑ j ∈ range 5, bucket N j) ≤ 0.561141534889202954058 := by
  have h := layer hn 5 0.15175 0.55595624281813490461386
    0.001451312425837607673939 0.561141534889202954058 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer6 (hn : threshold ≤ N) :
    (∑ j ∈ range 6, bucket N j) ≤ 0.657890390258374530869 := by
  have h := layer hn 6 0.16675 0.65021749767426036045391
    0.002148917785999755632389 0.657890390258374530869 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer7 (hn : threshold ≤ N) :
    (∑ j ∈ range 7, bucket N j) ≤ 0.758831476671674212951 := by
  have h := layer hn 7 0.18375 0.74729795097147331867059
    0.003231952159235133075029 0.758831476671674212951 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer8 (hn : threshold ≤ N) :
    (∑ j ∈ range 8, bucket N j) ≤ 0.823314994479384231003 := by
  have h := layer hn 8 0.1953125 0.80832265280924789663322
    0.004202466834463234474318 0.823314994479384231003 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer10 (hn : threshold ≤ N) :
    (∑ j ∈ range 10, bucket N j) ≤ 0.856699499344113822808 := by
  have h := layer hn 10 0.2015 0.83951119426526493386377
    0.004818694860969482050651 0.856699499344113822808 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer11 (hn : threshold ≤ N) :
    (∑ j ∈ range 11, bucket N j) ≤ 0.951655857715204109366 := by
  have h := layer hn 11 0.21975 0.92621234944381363979897
    0.007135497029553235436122 0.951655857715204109366 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

private theorem layer12 (hn : threshold ≤ N) :
    (∑ j ∈ range 12, bucket N j) ≤ 1.002100985005655040243 := by
  have h := layer hn 12 0.22975 0.97071357411432369203650
    0.008803778821362623571817 1.002100985005655040243 (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel) (by decide +kernel)
    (Article169.A94N17.Micro.log_bound _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)
    (by norm_num [Article169.A94N17.Micro.base,Article169.A94N17.Micro.p0,Article169.A94N17.Micro.A])
  push_cast at h
  exact h

theorem integrated (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate (Tables.level N q) * term N q) ≤ 13.674552189868346497968 := by
  rw [← Article169.BE15.by_level hn (term N)]
  change (∑ i ∈ range 16, rate i * bucket N i) ≤ _
  have hp : (∑ j ∈ range 13, bucket N j) ≤ 1.059408079736948180949 := by
    rw [(Article169.A94N03.prefix_eq hn 13 (by decide)).2,show Range52.edge 13 = 0.24125 by
      norm_num [Range52.edge,Tables.edges,List.getD]]
    exact A94N17.Micro.early hn
  have h1 : bucket N 0 ≤ 0.188531765722322249108 := by
    unfold Article169.A94N03.bucket
    rw [A92N18.same_first hn]
    exact A94N17.Micro.prefix_grid hn
  have h2 := layer2 hn
  have h3 := layer3 hn
  have h4 := layer4 hn
  have h5 := layer5 hn
  have h6 := layer6 hn
  have h7 := layer7 hn
  have h8 := layer8 hn
  have h10 := layer10 hn
  have h11 := layer11 hn
  have h12 := layer12 hn
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd] at hp h2 h3 h4 h5 h6 h7 h8 h10 h11 h12 ⊢
  norm_num [rate,Duo55.fee,V20.debits,List.getD]
  linarith only [hp,h1,Article169.A94N03.late13 hn,Article169.A94N03.late14 hn,
    Article169.A94N03.late15 hn,h2,h3,h4,h5,h6,h7,h8,h10,h11,h12]
end Prices

/-- Exact singleton slack at the new integrated price. -/
theorem singleton_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + A79N17.singleCredit N + singles N ≤
      13.674552189868346497968 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * B76N17.singleErr N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (integrated hn) hbase) le_rfl)
  simp only [Duo55.singles,Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + _ + _ ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  unfold A79N17.singleCredit B76N17.singleErr singles
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := (Prime55.facts hn hq).1
  have hp : Ideal53.price true N q ordinary (wide N q) (T09.X N) =
      term N q * BE11.base N := by
    rw [Ideal53.price,Nat.totient_prime hq',Nat.cast_sub hq'.one_le,Nat.cast_one]
    unfold term R70A12.mult BE11.base
    ring
  unfold slack upperTest Article169.A79N17.delta excess
  rw [hp]
  unfold BE11.base
  exact le_of_eq (by ring)

#print axioms integrated
#print axioms singleton_price

/-- Increment relative to Rows94.retained, keeping the AP discrepancy signed. -/
def correction (N : ℕ) := singles N + prices N (slack N) - prices N (drift N)

theorem common (N : ℕ) :
    Rows94.retained N + correction N =
      A94N13.recovered N + A86N17.rest N + A86N17.pairCredit N := by
  unfold Rows94.retained correction A94N13.recovered
  ring

/- Reassemble Rows94.biasedCore once, replacing its singleton test by the
new integral with slack. Neither the former singleton savings nor the
R94 AP boost are charged on top of that test. -/
section Ledger
open A94N09 (scale_ge)
open private Article169.A94N09.Pool.reserve_price Article169.A94N09.Pool.cell
  Article169.A94N09.Pool.unit Article169.A94N09.Pool.fee_nn Article169.A94N09.price from A94N09
open private Article169.A94N03.side_explicit_local from A94N03
open private Article169.A94N03.tri01_local from A94N03
open private Article169.A94N03.tri10_local from A94N03
open private Article169.A94N03.cube1_local from A94N03
open private Article169.A94N03.tri12_local from A94N03
open private Article169.A94N03.tri20_local from A94N03
open private Article169.A94N03.tri21_local from A94N03
open A85N12 (Account)
open B90N11 (root joint_error)
open A93N09 (benchmark)
open A86N17 (rest pairCredit splitSaving saved)
open private Article169.A86N17.reserve_price from A86N17
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)
local notation "fee0" => Article169.Next75A17.fee

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000003017677789184115) * (T09.X N * Q11.density (small N ordinary)) +
      singles N + rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + A94N09.Pool.gain N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  have h1 := Article169.A94N09.Pool.cell hn he 1 (by decide)
  have h2 := Article169.A94N09.Pool.cell hn he 2 (by decide)
  norm_num [Article169.A94N09.Pool.unit,Article169.A94N09.price,List.getD] at h1 h2
  unfold A94N09.Pool.gain
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Article169.A94N09.Pool.reserve_price hn he,h00,h1,h2,
    Article169.A94N09.Pool.fee_nn N 1, Article169.A94N09.Pool.fee_nn N 4,scale_ge hn,P13.hpos (above hn),
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.A94N03.side_explicit_local hn he, Article169.A94N03.tri01_local hn he, Article169.A94N03.tri10_local hn he,
    Article169.A94N03.cube1_local hn he, Article169.A94N03.tri12_local hn he, Article169.A94N03.tri20_local hn he, Article169.A94N03.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- All AP payments use the same density factor as the signed row sum. -/
private theorem net (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    65.49475645939379343855 * (H N + H N / log N) +
      A94N13.recovered N + A94N09.Pool.gain N + fees N + R70A11.refund N + rest N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N +
      A86N17.splitSaving N + A93N09.gain N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  have h := A94N13.all_fees hn he
  have hb := A93N16.base_two hn he
  unfold BE11.base at h hb
  unfold A94N13.recovered fees A93N09.gain A86N17.splitSaving
  have hp := P13.hpos (above hn)
  linarith only [biasedCore a hn he,Article169.Next75A17.base_id N,h,hb,
    joint_error a hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    65.49476966288601821869 * H N + 65.49476966310290896554 * (H N / log N) +
      23.3191542 * plus00 N + A93N09.gain N + A94N13.recovered N + A94N09.Pool.gain N +
      fees N + R70A11.refund N + rest N + pairCredit N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := net a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N),
    A93N03.slack hn he,A93N03.pure_slack hn he]

end Ledger
#print axioms signed

open Article169.Angle Article169.Tables
open A93N10 (defect hits)
open A94N13 (lastErr negative variation)

/-- Unshared credit carried by the AP tariff. The signed term can be negative,
so its full adverse variation is budgeted before comparing the two R94 routes. -/
def paid (N : ℕ) :=
  singles N + prices N (slack N) + 0.7924528 * (lastErr N + negative N)

theorem paid_slot (hn : threshold ≤ N) (he : Even N) :
    3.9622641 * A93N13.overcount N + 0.7924528 * (lastErr N + negative N) ≤ paid N := by
  unfold paid
  linarith only [A94N13.slot18 hn he]

theorem paid_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ paid N := by
  have h1 : 0 ≤ lastErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ negative N := sum_nonneg fun _ _ ↦ sub_nonneg.mpr (le_abs_self _)
  linarith only [paid_slot hn he,A93N13.overcount_nonneg hn he,h1,h2]

theorem correction_ge (hn : threshold ≤ N) (he : Even N) :
    paid N - 0.0000000000007987924224 * H N ≤ correction N := by
  unfold paid correction
  linarith only [A94N13.disjoint_error N,A94N13.variation_le hn he]

/-- Relative to Rows93. The shared component Rows94.retained occurs only once. -/
def gain (N : ℕ) := Rows94.gain N + 0.00000144756023620068 * H N + correction N

/-- Equivalent form based on the AP route. Only the incremental integral
saving is added to that route, together with the independent mixed pairs. -/
theorem gain_eq (N : ℕ) :
    gain N = A94N13.boost N + A94N03.gain N + A94N09.Pool.gain N +
      0.00000021229265591175 * H N := by
  unfold gain Rows94.gain A94N13.boost
  linarith only [common N]

def limit (N : ℕ) := Rows93.limit N + gain N + A94N18.gain N

/-- Exact difference from the maximum used in Focus94. -/
theorem increment (N : ℕ) :
    limit N - Focus94.limit N =
      min (0.00000144756023620068 * H N + correction N)
        (0.00000021229265591175 * H N + A94N03.gain N + A94N09.Pool.gain N) := by
  unfold limit Focus94.limit
  have h := gain_eq N
  unfold gain at h ⊢
  rcases le_total (Rows94.gain N) (A94N13.boost N) with h'|h'
  · rw [max_eq_right h', min_eq_right (by linarith only [h,h'])]
    linarith only [h]
  · rw [max_eq_left h', min_eq_left (by linarith only [h,h'])]
    ring

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    Focus94.limit N + 0.0000014475594374082576 * H N +
      min (paid N) (0.0000718218538013424924 * H N) ≤ limit N := by
  have h := increment N
  have hs : 0.00007326941323875075 * H N ≤
      0.00000021229265591175 * H N + A94N03.gain N + A94N09.Pool.gain N := by
    unfold A94N03.gain A94N09.Pool.gain
    linarith only [A94N09.scale_ge hn,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
  have hm : 0.0000014475594374082576 * H N +
      min (paid N) (0.0000718218538013424924 * H N) ≤ limit N - Focus94.limit N := by
    rw [h]
    have hleft := min_le_left (paid N) (0.0000718218538013424924 * H N)
    have hright := min_le_right (paid N) (0.0000718218538013424924 * H N)
    apply le_min
    · linarith only [correction_ge hn he,hleft]
    · linarith only [hs,hright]
  linarith only [hm]

theorem floor_gain (hn : threshold ≤ N) (he : Even N) :
    Focus94.limit N + 0.0000014475594374082576 * H N ≤ limit N := by
  have hp := P13.hpos (above hn)
  exact (le_add_of_nonneg_right (le_min (paid_nn hn he) (by positivity :
    0 ≤ 0.0000718218538013424924 * H N))).trans (improvement hn he)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + Rows93.gain N + gain N +
      fees N + R70A11.refund N - 1.346819149488740 * H N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hlog : 0 < log N := by linarith only [K15.huge hn]
  have hl : H N / log N ≤ 1e-23 * H N := by
    rw [div_le_iff₀ hlog]
    linarith only [mul_le_mul_of_nonneg_left
      (show (1e23:ℝ) ≤ log N by linarith only [K15.huge hn]) hp.le]
  have h : (R - 18 * Pooled92.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N := by
    unfold Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain gain Rows94.gain A94N03.gain
  linarith only [signed hn he,common N,hp,hl]

/-- Only the five original angular ranks are left. The edge refund is independent
of the signed AP correction and is used once, as in Focus94. -/
theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hu : (OffDiagonal.count N:ℝ) = (Budget64.price + Budget64.edgeFee N) * H N := by
    rw [Budget64.edgeFee,add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have heq : Budget64.edgeFee N * H N = Pooled92.estimate N * H N +
      defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hl := A94N18.ledger_full hn
  unfold Sharp54.bill at hl
  unfold limit A94N18.gain Rows93.limit Rows93.cap Pooled92.cap Pooled92.room
  linarith only [hl,lower hn he,hu,heq,mul_lt_mul_of_pos_right A94N18.numerical hp,hp,
    A94N13.total_eq N]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * H N + (Focus94.limit N + 0.0000014475594374082576 * H N +
      min (paid N) (0.0000718218538013424924 * H N) - Rows93.ranks N) / 18 <
        (D b170 N:ℝ) := by
  rw [← Nero.e] at hn
  linarith only [ranked hn he,improvement hn he]

#print axioms common
#print axioms paid_slot
#print axioms gain_eq
#print axioms increment
#print axioms improvement
#print axioms floor_gain
#print axioms lower
#print axioms ranked
#print axioms explicit

open A94N13 (zone shortfall localCharge)
open private Article169.A94N13.zone_bound Article169.A94N13.early1
  Article169.A94N13.early5 Article169.A94N13.late Article169.A94N13.rate15 from A94N13

/-- Positive parts at individual primes. A negative discrepancy contributes
to the singleton shortfall but already reduces the signed AP bill. -/
theorem local_variation (hn : threshold ≤ N) (he : Even N) :
    localCharge N + 0.7924528 * lastErr N ≤
      correction N + 1.5849056 * variation N + 1.58490565 * negative N := by
  have hs : 3.1698113 * (∑ q ∈ zone N 19, slack N q) ≤ singles N := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Article169.A94N13.late hn)
      (fun q _ _ ↦ mul_nonneg (BD19.rate_nonneg _) (A94N13.slack_nn hn he q)))
    exact sum_le_sum fun q hq ↦ by rw [Article169.A94N13.rate15 hq]
  have h1 := Article169.A94N13.zone_bound hn he
    (Article169.A94N13.early1.trans Article169.A94N13.early5)
  have h5 := Article169.A94N13.zone_bound hn he Article169.A94N13.early5
  have h19 := Article169.A94N13.zone_bound hn he (k:=19) (Subset.refl _)
  have hd := A94N13.disjoint_error N
  unfold localCharge correction
  unfold prices at hd ⊢
  linarith only [hs,h1,h5,h19,hd]

theorem local_gain (hn : threshold ≤ N) (he : Even N) :
    Rows94.gain N + 0.0000014475578398233624 * H N + localCharge N +
      0.7924528 * lastErr N ≤ gain N := by
  have h : negative N ≤ 2 * variation N := by
    unfold negative variation
    rw [mul_sum]
    exact sum_le_sum fun q _ ↦ by linarith only [neg_le_abs (drift N q)]
  unfold gain
  linarith only [local_variation hn he,h,A94N13.variation_le hn he]

/-- The local AP correction also works with the live fibers. The conversion
uses the refund already included in Rows93.limit, so we return to Rows93.cap. -/
theorem ranked_live (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.cap N + Rows94.gain N + A94N18.gain N - 1.3468177019309001766376 * H N +
        0.7924528 * lastErr N - (Rows93.ranks N - A94N13.combined N)) / 18 <
      (D b170 N:ℝ) := by
  have h := ranked hn he
  unfold limit Rows93.limit at h
  linarith only [h,local_gain hn he,A94N13.one_refund N]

#print axioms local_variation
#print axioms local_gain
#print axioms ranked_live
end Article169.A95N13
