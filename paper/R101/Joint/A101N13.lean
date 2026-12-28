import High100
import A76N20
import A95N13

/-! AP tariffs and unused weights in the rank transfer. Keep the R100
third-moment bound unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A101N13
open Finset Real Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal localGain budgetGain)
open A94N13 (prices slack lastErr negative)
variable {N p : ℕ}

/-- No new estimate on the curvature. This is the unrounded AP coefficient
after charging the full existing reserve. -/
theorem fees (N : ℕ) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + prices N (slack N) +
      0.7924528 * (lastErr N + negative N) + localGain N + budgetGain N +
      A100N13.reserve N = 1.3468190413163446213438729514400047109568819885435287 * H N := by
  rw [A100N13.fees_exact]
  unfold A100N13.reserve
  ring

/-- A removed row has no positive weight. For one low mark, recover its
actual table debit. Multiple low marks are left alone. -/
def ticket (N p : ℕ) : ℝ :=
  if p ∈ V20.survivors N then
    match V20.low N (N-p) with
    | [i] => V20.debit i
    | _ => 0
  else 18

def singles (N : ℕ) :=
  ((primes N).filter fun p ↦ Two (N-p)).filter fun p ↦
    p ∈ V20.survivors N ∧ (V20.low N (N-p)).length = 1

def removed (N : ℕ) := ((primes N).filter fun p ↦ Two (N-p)) \ V20.survivors N

def tickets (N : ℕ) := ∑ p ∈ (primes N).filter (fun p ↦ Two (N-p)), ticket N p

theorem ticket_nn (N p : ℕ) : 0 ≤ ticket N p := by
  unfold ticket
  split
  · split
    · exact (V20.debit_bounds _).1
    · exact le_rfl
  · norm_num

theorem one (ht : Two (N-p)) :
    (if p ∈ pool N then V17.positive N (N-p) else 0) + ticket N p ≤ 18 := by
  have hw : V17.positive N (N-p) ≤ 18 := max_le (Tables.cap N _ ht) (by norm_num)
  by_cases hv : p ∈ V20.survivors N
  · obtain ⟨hp,hr⟩ := mem_filter.mp hv
    rw [ite_eq_left hp,ticket,ite_eq_left hv]
    match h : V20.low N (N-p) with
    | [] => exact (add_zero _).le.trans hw
    | [i] =>
      unfold V17.positive
      rw [F06.W_single hr h,max_eq_left (by linarith only [(V20.debit_bounds i).2])]
      exact (sub_add_cancel _ _).le
    | _::_::_ => exact (add_zero _).le.trans hw
  rw [ticket,ite_eq_right hv]
  by_cases hp : p ∈ pool N
  · have hr : ¬rough N (N-p) := fun h ↦ hv (mem_filter.mpr ⟨hp,h⟩)
    simp [hp,V17.positive,W,hr]
  · simp [hp]

/-- The entire negative remainder, the skipped two-factor rows and the
single-mark debit are disjoint from the live positive mass. -/
theorem transfer (N : ℕ) :
    Budget64.S N + J07a.credit N + A76N20.negative N + tickets N ≤
      18 * (D12 N:ℝ) + loss N (W N) := by
  let f := fun p ↦ if p ∈ pool N then V17.positive N (N-p) else 0
  have eq : ∑ p ∈ primes N, f p = ∑ p ∈ pool N, V17.positive N (N-p) := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show pool N ⊆ primes N from
      filter_subset _ _)]
  have h₁ := sum_le_sum (s:=(primes N).filter fun p ↦ Two (N-p))
    fun p hp ↦ one (mem_filter.mp hp).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (∑ p ∈ (primes N).filter (fun p ↦ ¬ Two (N-p)), f p) ≤ loss N (W N) := by
    refine sum_le_sum fun p _ ↦ ?_
    unfold f
    split
    · exact le_rfl
    · exact le_max_right _ _
  have h := sum_filter_add_sum_filter_not (primes N) (fun p ↦ Two (N-p)) f
  rw [A76N20.clipped_identity,← eq]
  unfold tickets D12
  unfold f at h h₂ ⊢
  linarith only [h₁,h₂,h]

#print axioms fees
#print axioms transfer

/-- A uniform lower price for a single low mark. -/
theorem single_floor (hp : p ∈ singles N) : 3.1698113 ≤ ticket N p := by
  obtain ⟨_,hv,hl⟩ := mem_filter.mp hp
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hl
  have hm : i ∈ V20.low N (N-p) := by simp [hi]
  have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hm).2
  have b : ∀ j ∈ range 16, 31698113 ≤ V20.debits.getD j 0 := by decide
  have ht : (31698113:ℝ) ≤ V20.debits.getD i 0 := by
    exact_mod_cast b i (mem_range.mpr hi')
  simp only [ticket,ite_eq_left hv,hi,V20.debit]
  linarith only [ht]

theorem tickets_floor (N : ℕ) :
    18 * ((removed N).card:ℝ) + 3.1698113 * ((singles N).card:ℝ) ≤ tickets N := by
  have sub : removed N ∪ singles N ⊆ (primes N).filter (fun p ↦ Two (N-p)) :=
    union_subset sdiff_subset (filter_subset _ _)
  have hd : Disjoint (removed N) (singles N) :=
    disjoint_left.mpr fun _ hp hq ↦ (mem_sdiff.mp hp).2 (mem_filter.mp hq).2.1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=ticket N) sub
    (fun p _ _ ↦ ticket_nn N p))
  rw [sum_union hd]
  refine add_le_add ?_ ?_
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp ↦ le_of_eq (by rw [ticket,ite_eq_right (mem_sdiff.mp hp).2])
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hp ↦ single_floor hp

def cash (N : ℕ) := A76N20.negative N + tickets N

theorem cash_floor (N : ℕ) :
    3.1698112 * ((A76N20.block15 N).card:ℝ) +
      (18 * ((removed N).card:ℝ) + 3.1698113 * ((singles N).card:ℝ)) ≤ cash N :=
  add_le_add (A76N20.block_credit N) (tickets_floor N)

theorem cash_nn (N : ℕ) : 0 ≤ cash N :=
  (by positivity : (0:ℝ) ≤ 3.1698112 * ((A76N20.block15 N).card:ℝ) +
    (18 * ((removed N).card:ℝ) + 3.1698113 * ((singles N).card:ℝ))).trans (cash_floor N)

/-- Interface before any lower estimate on the pooled sieve. -/
theorem net (hn : threshold ≤ N) :
    Budget64.S N + J07a.credit N + V17.saving N + R70A11.refund N +
      prices N (slack N) + 0.7924528 * (lastErr N + negative N) + localGain N +
      budgetGain N + A100N13.reserve N + cash N ≤
    18 * (D12 N:ℝ) + Rows93.ranks N +
      (1.3468190413163446213438729514400047109568819885435287 + 1e-100) * H N := by
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  unfold cash
  linarith only [transfer N,ht,fees N]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    65.49530249307397419812911104855999528904311801145647129 * H N +
      A98N14.returned N + gain N + Rank100.extra N + cash N <
    18 * (D12 N:ℝ) + Rows93.ranks N := by
  have hs := A100N03.signed_residual hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold Rank100.extra gain A98N14.returned diagonal A94N09.scale
  linarith only [net hn,hs,P13.hpos (above hn)]

#print axioms tickets_floor
#print axioms cash_floor
#print axioms cash_nn
#print axioms net
#print axioms joint


open private Article169.BE15.by_level from Route56.E15
open private Article169.A79N17.delta from A79N17

/-- Unused ideal singleton allowance. This sum and the AP sum use distinct
coefficients, even at a prime charged in both sums. -/
def rateReturn (N : ℕ) :=
  (13.674552189868346497968 -
    ∑ q ∈ G19.late N, BD15.rate (Tables.level N q) * C89N02.term N q) * BE11.base N

theorem rate_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rateReturn N :=
  mul_nonneg (sub_nonneg.mpr (A95N13.integrated hn))
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

theorem singleton_exact (hn : threshold ≤ N) :
    Duo55.singles N + A79N17.singleCredit N + A94N13.singles N + rateReturn N =
      13.674552189868346497968 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * B76N17.singleErr N := by
  have ht : Duo55.singles N + A79N17.singleCredit N + A94N13.singles N =
      (∑ q ∈ G19.late N, BD15.rate (Tables.level N q) * C89N02.term N q) * BE11.base N +
      14.8301887 * B76N17.singleErr N := by
    simp only [Duo55.singles,Band55.count_band]
    change (∑ i ∈ range 16, BD15.rate i * ∑ q ∈ J12a.band N i, S14.count N q) + _ + _ = _
    rw [Article169.BE15.by_level hn (S14.count N)]
    unfold A79N17.singleCredit B76N17.singleErr A94N13.singles
    rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    have hq' := (Prime55.facts hn hq).1
    have hp : Ideal53.price true N q ordinary (R70A12.wide N q) (T09.X N) =
        C89N02.term N q * BE11.base N := by
      rw [Ideal53.price,Nat.totient_prime hq',Nat.cast_sub hq'.one_le,Nat.cast_one]
      unfold C89N02.term R70A12.mult BE11.base
      ring
    unfold slack A93N13.upperTest Article169.A79N17.delta excess
    rw [hp]
    unfold BE11.base
    ring
  rw [ht]
  unfold rateReturn BE11.base
  ring
#print axioms rate_nn
#print axioms singleton_exact

open A97N03 (reserve_price shifted01 shifted02 shifted11 shifted12 shifted22)
open private Article169.A97N03.pair_cap from A97N03
open private Article169.A94N03.side_explicit_local Article169.A94N03.tri01_local
  Article169.A94N03.tri10_local Article169.A94N03.cube1_local
  Article169.A94N03.tri12_local Article169.A94N03.tri20_local
  Article169.A94N03.tri21_local from A94N03
open private Article169.Next75A17.fee Article169.Next75A17.base
  Article169.Next75A17.base_id Article169.Next75A17.full from Next75A17

/-- Separate the actual ordinary sift from all mixed errors. No change
to the price of any moment tile or to the upper AP fee. -/
theorem bare (hn : threshold ≤ N) (he : Even N) :
    12.75860831691546362003173 * Article169.Next75A17.base N +
    (12.575244644392431390981935312 / 3 + 0.000002913868158317131 -
      18 * 0.999778930155706 + 0.000000103809630866984) * BE11.base N +
    18 * Book52.sift N ordinary + A94N13.singles N + rateReturn N +
    A86N17.saved N + 11.6595771 * A93N09.excess N +
    0.0000939385159382529149778 * A94N09.scale N -
    21.4327002 * (B76N17.singleErr N + (A80N17.wideErr N + Next75A17.tripleErr N))
    ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
    change _ ≤ BQ16.diag N 0
    unfold A93N09.excess A93N09.benchmark
    exact le_of_eq (by ring)
  unfold A86N17.saved A86N17.splitSaving Next75A17.cap Budget64.S
    A78N06.tripleSlack A86N17.rest BE11.base
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he,h00,Article169.A97N03.pair_cap N,
    shifted01 hn he,shifted02 hn he,shifted11 hn he,shifted12 hn he,shifted22 hn he,
    Article169.A94N03.side_explicit_local hn he, Article169.A94N03.tri01_local hn he,
    Article169.A94N03.tri10_local hn he, Article169.A94N03.cube1_local hn he,
    Article169.A94N03.tri12_local hn he, Article169.A94N03.tri20_local hn he,
    Article169.A94N03.tri21_local hn he,singleton_exact hn,
    Article169.Next75A17.full hn he,(Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

def rootReturn (N : ℕ) :=
  Book52.sift N ordinary - (0.99977893016549134 * BE11.base N - 2e-61 * H N)

def mixedReturn (N : ℕ) :=
  (4.901e-12 + 2e-61) * H N -
    (B76N17.singleErr N + (A80N17.wideErr N + Next75A17.tripleErr N))

theorem root_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rootReturn N := by
  rw [rootReturn,sub_nonneg,Book52.sift,J11a.rough_eq hn]
  exact A95N17.root hn he

theorem mixed_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ mixedReturn N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  unfold mixedReturn
  linarith only [hm,ha,B90N11.joint_error a hn he,P13.hpos (above hn)]

def earned (N : ℕ) :=
  rateReturn N + A94N13.singles N + 18 * rootReturn N + 21.4327002 * mixedReturn N +
    5.1806113544 * (BE11.base N - 12.902338932367021202558811075889 * A94N09.scale N)

theorem earned_pos (hn : threshold ≤ N) (he : Even N) : 0 < earned N := by
  have hs : 0 ≤ A94N13.singles N := sum_nonneg fun q _ ↦
    mul_nonneg (BD19.rate_nonneg _) (A94N13.slack_nn hn he q)
  unfold earned A94N09.scale
  linarith only [hs,rate_nn hn he,root_nn hn he,mixed_nn hn he,A93N16.base_two hn he]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.84209751005446970680506666 * H N + 66.84209751015951137048526666 * (H N / log N) +
    A86N17.saved N + 11.6595771 * A93N09.excess N + earned N < Budget64.S N := by
  have h := bare hn he
  have hb := A93N16.base_two hn he
  unfold earned rootReturn mixedReturn
  unfold BE11.base at h hb ⊢
  unfold A94N09.scale at h ⊢
  linarith only [h,hb,Article169.Next75A17.base_id N,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms bare
#print axioms root_nn
#print axioms mixed_nn
#print axioms earned_pos
#print axioms ledger

/-- Increment over Rank100.extra. The singleton and AP coefficients on
the same progressions pay different occurrences in the two inequalities. -/
def bonus (N : ℕ) :=
  cash N + earned N + 0.00000134166004535528555124 * (H N / log N)

theorem bonus_pos (hn : threshold ≤ N) (he : Even N) : 0 < bonus N := by
  unfold bonus
  linarith only [cash_nn N,earned_pos hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- Direct assembly point for a stronger third moment. Neither the
curvature estimate nor the residual bound is used in this inequality. -/
def reference (N : ℕ) := 0.00000336567252405 * H N +
  0.00000336567742605 * (H N / log N) + A100N03.residual N

theorem joint_open (hn : threshold ≤ N) (he : Even N) :
    65.49530383474081479490876416 * H N + A98N14.returned N +
      gain N + Rank100.extra N + bonus N + 5.8856815 * (A78N06.tripleSlack N - reference N) <
    18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A98N14.returned gain Rank100.extra bonus diagonal A94N09.scale Rows94.retained reference
  linarith only [h,net hn,A93N03.pure_slack hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms joint_open

/-- The R100 residual is carried unchanged. -/
theorem improved (hn : threshold ≤ N) (he : Even N) :
    65.49530383474081479490876416 * H N + A98N14.returned N +
      gain N + Rank100.extra N + bonus N < 18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := joint_open hn he
  unfold reference at h
  linarith only [h,A100N03.slack_residual hn he]

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (13.07837622592148680508659286 * H N + Rank100.credits N + bonus N -
        A99N13.tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := improved hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold Rank100.credits A98N14.credit
  linarith only [h,A100N05.two hn he,P13.hpos (above hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.53526604592148680508659286 * H N + Rank100.credits N + bonus N -
        A99N13.tailDebt N - A100N02.remainder N) / 18 < (D b170 N:ℝ) := by
  linarith only [rank3 hn he,High100.reduced_bound hn he]

#print axioms bonus_pos
#print axioms improved
#print axioms rank3
#print axioms high

end Article169.A101N13
