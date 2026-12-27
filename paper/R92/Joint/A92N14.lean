import Close91
import B90N14
import B90N13

/-! Joint moment and survivor estimates. The stage surplus is a component
of the marked slack. The two lower bounds on the same pair fee compete. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A92N14
open Finset Real Charge55
open Close86 (gap)
open A86N11 (countPairs)
open Reduce88 (survivor)
open A90N14 (prefixCredit)
open A88N14 (unusedError)
open Ledger90 (receipts)
open B90N04 (discount slack errorPart)
open B90N14 (directExtra)
variable {N : ℕ}

def rest (N : ℕ) := slack N - 0.040 * (countPairs N - 0.32432058 * H N) -
    0.00002281075585056 * H N

theorem rest_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rest N := by
  unfold rest slack
  linarith only [B89N20.singles hn he,B90N14.stage hn he,B90N14.cube hn he,
    B90N14.incidence hn he,B89N08.collected_lower hn he,
    A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he]

def collected (N : ℕ) := receipts N + discount N + directExtra N + rest N

theorem collected_ge (hn : threshold ≤ N) (he : Even N) : receipts N ≤ collected N := by
  unfold collected
  linarith only [B90N04.discount_nn hn he,rest_nn hn he,
    show 0 ≤ directExtra N from le_max_left _ _]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    collected N + 0.040 * (countPairs N - 0.32432058 * H N) <
      0.50157993528109628925 * H N + 0.178 * gap N := by
  unfold collected receipts Tight89.credit rest
  linarith only [B90N04.common hn he,B90N04.zero hn he,B90N14.strongest hn he]

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.50157993528109628925 * H N + 0.178 * gap N := by
  linarith only [charged hn he,collected_ge hn he,(B90N14.pairs hn he).1]

def refund (N : ℕ) := A90N12.room N + 0.082 * A79N13.sideErr N +
    0.178 * A79N13.anchorErr N + prefixCredit N + directExtra N

theorem refund_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N := by
  unfold refund
  linarith only [A90N12.room_nn hn he,A79N13.sideErr_nonneg N,A79N13.anchorErr_nonneg N,
    A90N14.prefix_nn hn,show 0 ≤ directExtra N from le_max_left _ _]

theorem intermediate (hn : threshold ≤ N) (he : Even N) :
    0.16698782174665567159 * H N + refund N <
      Bill88.net N (survivor N) + 0.1485 * countPairs N + 0.178 * gap N := by
  have h := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,← le_sub_iff_add_le,B89N17.feeFloor,max_le_iff,max_le_iff] at h
  have hq : 0.070 * countPairs N - 0.000290372976 * H N ≤ B89N14.price N := by
    unfold B89N14.price
    unfold countPairs at h ⊢
    linarith only [h.2.1]
  have hd := B90N14.strongest hn he
  unfold A90N14.credit A90N14.returned B89N14.rebate at hd
  unfold refund A90N12.room B89N12.medium Bill88.net Bill88.reserve
  linarith only [hd,hq,A90N14.clipped_return hn he,A90N14.joint hn he,
    B90N10.prefix_cut hn he,B90N10.Four.quartic hn he]

/-- The same pair count occurs in both estimates. No independent
extremization of its two occurrences is needed. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    collected N + (80/297) * (0.111 * H N + refund N - Bill88.net N (survivor N)) <
      0.499471863734522371 * H N + (1 + 80/297) * 0.178 * gap N := by
  linarith only [charged hn he,intermediate hn he,P13.hpos (above hn)]

theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.111 * H N + refund N < Bill88.net N (survivor N) ∨
    collected N < 0.499471863734522371 * H N := by
  rcases lt_or_ge 0 (gap N) with hg|hg
  · exact .inl (sub_pos.mp hg)
  right
  rcases lt_or_ge (0.111 * H N + refund N) (Bill88.net N (survivor N)) with h|h
  · exact .inl h
  exact .inr (by linarith only [joint hn he,h,hg])

#print axioms rest_nn
#print axioms receipt_bound
#print axioms intermediate
#print axioms joint
#print axioms dichotomy

open B89N19 (exception shortfall weight)
open B90N13 (offReturn)
open Cut87 (bill)
open Unified77 (free)
open private Article169.C86N02.rate_nn from C86N02

/-- The anchor and stage exterior are charged at the full rate. On the
free support only the actual shortfall of a double can be missing. -/
theorem whole_pairs (hn : threshold ≤ N) :
    0.0935 * countPairs N + 0.0845 * C86N19.pairs N ≤
      0.178 * C86N19.pairs N + B89N19.surplus N + shortfall N := by
  have hs : free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hw : C86N19.pairs N + (∑ p ∈ free N, weight N p) = countPairs N := by
    rw [A86N11.pair_count]
    exact sum_sdiff (f:=weight N) hs
  have hp := sum_le_sum (s:=free N) fun p h => B89N19.stage_point hn h
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show exception N ⊆ free N from filter_subset _ _)] at hp
  unfold B89N19.surplus shortfall
  linarith only [hw,hp]

def independent (N : ℕ) :=
  0.178 * offReturn N + 0.0845 * C86N19.pairs N + 0.356 * A78N17.plus00 N +
  (0.356/3) * (B89N13.light N).card + unusedError N + 0.0115 * Fine66.cube N 2

theorem independent_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ independent N := by
  have h : 0 ≤ offReturn N := (A90N09.saved_nn hn).trans (B90N13.dominates hn)
  have hx : 0 ≤ C86N19.pairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold independent
  linarith only [h,hx,hc,A78N17.plus_nonneg N,A88N14.unused_nn N,
    Nat.cast_nonneg (α:=ℝ) (B89N13.light N).card]

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.000656265353307981888 * H N + independent N + 0.0935 * countPairs N ≤
      Bill88.reserve N + shortfall N := by
  have h := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at h
  have hs := B89N19.credit_eq hn
  unfold A88N19.exterior at hs
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  unfold independent Bill88.reserve Panel87.credit
  linarith only [whole_pairs hn,h,hs,hd,B90N13.off_bound hn he,B89N13.earned_lower hn he,
    A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem steep (hn : threshold ≤ N) (he : Even N) :
    0.16057874513565567159 * H N + refund N <
      Bill88.net N (survivor N) + 0.134 * countPairs N + 0.178 * gap N := by
  have h := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,← le_sub_iff_add_le,B89N17.feeFloor,max_le_iff,max_le_iff] at h
  have hq : 0.0845 * countPairs N - 0.006699449587 * H N ≤ B89N14.price N := by
    unfold B89N14.price
    unfold countPairs at h ⊢
    linarith only [h.2.2]
  have hd := B90N14.strongest hn he
  unfold A90N14.credit A90N14.returned B89N14.rebate at hd
  unfold refund A90N12.room B89N12.medium Bill88.net Bill88.reserve
  linarith only [hd,hq,A90N14.clipped_return hn he,A90N14.joint hn he,
    B90N10.prefix_cut hn he,B90N10.Four.quartic hn he]

/-- The two survivor estimates overlap. The weights add to one and
187/268 times the slope 0.134 is exactly 0.0935. -/
def combined (N : ℕ) := independent N + (187/268) * refund N +
  (81/268) * (A90N12.bonus N + prefixCredit N)

theorem combined_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ combined N := by
  unfold combined
  linarith only [independent_nn hn he,refund_nn hn he,A90N12.bonus_nn hn he,A90N14.prefix_nn hn]

theorem survivor_bill (hn : threshold ≤ N) (he : Even N) :
    0.142173007909327185 * H N + combined N <
      bill N (survivor N) + shortfall N + 0.178 * gap N := by
  have h := steep hn he
  have k := B90N10.survivor_sharp hn he
  unfold Bill88.net at h k
  unfold combined
  linarith only [h,k,reserve hn he,P13.hpos (above hn)]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.798724763535545983 * H N + (500/89) * combined N +
      (0.0845/0.178) * (exception N).card <
      ((survivor N ∪ exception N).card:ℝ) + gap N := by
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  rw [card_union_of_disjoint (B89N19.disjoint hn),Nat.cast_add]
  linarith only [survivor_bill hn he,Reduce88.subset_price hn ht,
    B89N19.shortfall_le N,P13.hpos (above hn)]

#print axioms whole_pairs
#print axioms reserve
#print axioms steep
#print axioms survivor_bill
#print axioms density
end Article169.A92N14
