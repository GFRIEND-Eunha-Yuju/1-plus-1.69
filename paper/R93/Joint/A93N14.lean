import A92N14
import A92N04
import A92N10

/-! Joint pricing of the actual free rows and the survivor bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A93N14
open Finset Real Charge55
open Close86 (gap)
open A86N11 (countPairs)
open Reduce88 (survivor)
open A90N14 (prefixCredit)
open A88N14 (unusedError)
open Ledger90 (receipts)
open B90N04 (discount slack)
open B90N14 (directExtra)
open A92N14 (collected rest refund independent)
open A92N04 (recovered spare)
open B89N19 (exception shortfall weight extra)
open A81N07 (hits u)
open Unified77 (free)
open Base60 (b)
open A90N04 (tariff cheap)
open B89N08 (lateMarks smallMarks)
open A88N02 (mixedPairs)
open Cut87 (bill)
open private Article169.B89N08.first_le from B89N08
open private Article169.C86N02.rate_nn from C86N02
variable {N p : ℕ}

/-- At (4,4) this inequality is exact. The two small rows need their actual spare. -/
private theorem cert :
    ∀ k ∈ range 10, ∀ v ∈ range 8, 1050*k + 1345*v ≤ 10000 → 1 ≤ v →
      ¬ (1 ≤ k ∧ k ≤ 2 ∧ v = 1) →
      453924*(k*v) + 1424000 ≤ 498464*k.choose 2 + 1424000*v := by decide +kernel

private theorem small (hn : threshold ≤ N) (hf : p ∈ free N)
    (hk : 1 ≤ b N p ∧ b N p ≤ 2 ∧ u N p = 1) :
    81 * 0.05604 * hits N p + 1.77536 * weight N p ≤
      81 * spare N p + 80 * (0.0845 * weight N p + 0.178 * ((u N p:ℝ) - 1)) := by
  have hs : p ∉ C86N03.single N := fun h ↦ by have := (C86N03.single_shape h).2; omega
  have hz : b N p ≠ 0 := by omega
  have hsmall : ((smallMarks N p).card:ℝ) ≤ 2 := by
    have := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    exact_mod_cast (show (smallMarks N p).card ≤ 2 by omega)
  have hx : 0.037397 * B89N08.cross N p ≤ C86N02.latePay N p := by
    unfold B89N08.cross
    linarith only [B89N08.late_floor hn hf,mul_le_mul_of_nonneg_right hsmall
      (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card),Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card]
  have hy : C86N02.latePay N p + 0.178 * (b N p).choose 2 ≤ max (-C86N02.row N p) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    unfold C86N02.row
    rw [hk.2.2,Nat.cast_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) ((BQ16.countAt N p 2).choose 3)]
  simp only [spare,cheap,hs,false_and,ite_false,ite_eq_right hz,hits,tariff,weight,hk.2.2]
  rcases (show b N p = 1 ∨ b N p = 2 by omega) with h|h <;>
    norm_num only [h,Nat.choose,Nat.cast_one,Nat.cast_zero] at hy ⊢ <;> linarith only [hy,hx]

theorem row (hn : threshold ≤ N) (hf : p ∈ free N) :
    81 * 0.05604 * hits N p + 1.77536 * (if 1 ≤ u N p then weight N p else 0) +
      80 * 0.0935 * weight N p ≤
    81 * spare N p + 80 * (extra N p + A88N13.rebate N p +
      (if p ∈ exception N then 0.0935 - C86N02.latePay N p else 0)) := by
  have hs := A92N04.spare_nn hn hf
  by_cases hv : 1 ≤ u N p
  · have hz : u N p ≠ 0 := by omega
    have he : p ∉ exception N := fun h ↦ hz (mem_filter.mp h).2.2.1
    rw [ite_eq_left hv,ite_eq_right he]
    have h : 81 * 0.05604 * hits N p + 1.77536 * weight N p ≤
        81 * spare N p + 80 * (0.0845 * weight N p + 0.178 * ((u N p:ℝ)-1)) := by
      by_cases hk : 1 ≤ b N p ∧ b N p ≤ 2 ∧ u N p = 1
      · exact small hn hf hk
      have := B89N08.feasible hn hf
      have hc := cert (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
        (by omega) hv hk
      have ht := (Nat.cast_le (α:=ℝ)).mpr hc
      push_cast at ht
      unfold weight hits
      linarith only [hs,ht]
    have hx : C86N02.latePay N p + 0.178 * weight N p - 0 ≤ extra N p := by
      unfold extra
      rw [ite_eq_right hz]
      exact le_max_left _ _
    have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
    unfold A88N13.rebate
    linarith only [hx,hl,h,le_max_left ((u N p:ℝ)-1) 0]
  have hr : 0 ≤ A88N13.rebate N p := mul_nonneg (by norm_num) (le_max_right _ _)
  rw [ite_eq_right hv,hits,show u N p = 0 by omega,Nat.cast_zero,mul_zero]
  linarith only [B89N19.stage_point hn hf,hs,hr]


/-- The same row appears in both sums. No upper bound on mixed pairs is needed. -/
theorem incidence (hn : threshold ≤ N) (he : Even N) :
    81 * 0.05604 * 0.152809892999 * H N + 1.77536 * mixedPairs N +
      80 * (0.0935 * countPairs N + 0.0845 * C86N19.pairs N) ≤
    81 * recovered N + 80 * (0.178 * C86N19.pairs N + B89N19.surplus N +
      A88N13.earned N + shortfall N) := by
  have hs : free N ⊆ V20.survivors N :=
    fun _ hf ↦ (mem_inter.mp (Support77.clean hn hf)).1
  have hw : C86N19.pairs N + (∑ p ∈ free N, weight N p) = countPairs N := by
    rw [A86N11.pair_count]
    exact sum_sdiff (f:=weight N) hs
  have hp := sum_le_sum (s:=free N) fun p h ↦ row hn h
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show exception N ⊆ free N from filter_subset _ _)] at hp
  unfold B89N19.surplus shortfall recovered A88N13.earned mixedPairs
  unfold weight at hp hw
  linarith only [hw,hp,B90N14.incidence hn he]

def outside (N : ℕ) := 0.178 * B90N13.offReturn N + 0.0845 * C86N19.pairs N +
  0.356 * A78N17.plus00 N + unusedError N + 0.0115 * Fine66.cube N 2

theorem outside_nn (hn : threshold ≤ N) : 0 ≤ outside N := by
  have h := (A90N09.saved_nn hn).trans (B90N13.dominates hn)
  have hx : 0 ≤ C86N19.pairs N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold outside
  linarith only [h,hx,hc,A78N17.plus_nonneg N,A88N14.unused_nn N]

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    81 * 0.05604 * 0.152809892999 * H N + 1.77536 * mixedPairs N +
      80 * (0.000324084133307981888 * H N + outside N + 0.0935 * countPairs N) ≤
    81 * recovered N + 80 * (Bill88.reserve N + shortfall N) := by
  have h := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at h
  have hs := B89N19.credit_eq hn
  unfold A88N19.exterior at hs
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ hq ↦ Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  unfold outside Bill88.reserve Panel87.credit
  linarith only [incidence hn he,h,hs,hd,B90N13.off_bound hn he,
    A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    collected N + recovered N + 0.04 * (countPairs N - 0.32432058 * H N) <
      0.50157993528109628925 * H N + 0.178 * gap N := by
  have ht : C86N03.triple N = A88N15.triples N := by
    ext p
    simp only [C86N03.triple,C86N03.single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold collected rest receipts Tight89.credit slack A90N04.gain
  linarith only [A92N04.account hn,h,A90N04.account hn,A90N14.joint hn he,
    B90N04.zero hn he,B90N14.strongest hn he]

/-- Only the bill of the removed set is spent. -/
def unspent (N : ℕ) := 0.076860708455107932 * H N - prefixCredit N -
  bill N (A92N10.removed N)

theorem unspent_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unspent N := by
  have h := (A92N10.exact_split N).1
  unfold Bill88.net at h
  unfold unspent
  linarith only [h,B90N10.prefix_cut hn he]

def tilt (N : ℕ) := B89N14.price N - 0.0845 * countPairs N + 0.006699449587 * H N

theorem tilt_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ tilt N := by
  have h := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,← le_sub_iff_add_le,B89N17.feeFloor,max_le_iff,max_le_iff] at h
  unfold tilt B89N14.price countPairs
  unfold countPairs at h
  linarith only [h.2.2]

theorem steep (hn : threshold ≤ N) (he : Even N) :
    0.16058269777433356159 * H N + refund N + unspent N + tilt N <
      Bill88.net N (survivor N) + 0.134 * countPairs N + 0.178 * gap N := by
  have hd := B90N14.strongest hn he
  unfold A90N14.credit A90N14.returned B89N14.rebate at hd
  have hx := (A92N10.exact_split N).1
  unfold Bill88.net at hx
  unfold refund unspent tilt A90N12.room B89N12.medium Bill88.net Bill88.reserve
  linarith only [hd,A90N14.clipped_return hn he,A90N14.joint hn he,hx,
    A92N10.Harmonic.quartic hn he]


/-- The two observed bills after deducting their respective credits. -/
def net (N : ℕ) := Bill88.net N (survivor N) - refund N - unspent N
def gross (N : ℕ) := bill N (survivor N) + shortfall N - refund N - unspent N -
  tilt N - outside N

/-- Both the second moment and the recovered charge cancel. The coefficient
of a mixed pair is strictly favourable. -/
theorem unified (hn : threshold ≤ N) (he : Even N) :
    81 * collected N + 1.77536 * mixedPairs N <
    28.112590105660695191010 * H N + 80 * gross N + 161 * 0.178 * gap N := by
  have h := steep hn he
  unfold Bill88.net at h
  unfold gross
  linarith only [charged hn he,reserve hn he,h]

theorem middle (hn : threshold ≤ N) (he : Even N) :
    0.16699177438533356159 * H N <
      net N + 0.1485 * countPairs N + 0.178 * gap N := by
  have h := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,← le_sub_iff_add_le,B89N17.feeFloor,max_le_iff,max_le_iff] at h
  have hq : 0.070 * countPairs N - 0.000290372976 * H N ≤ B89N14.price N := by
    unfold B89N14.price
    unfold countPairs at h ⊢
    linarith only [h.2.1]
  have ht := steep hn he
  unfold tilt at ht
  unfold net
  linarith only [ht,hq]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    collected N + recovered N + (80/297) * (0.111 * H N - net N) <
      0.499470799050703411 * H N + (377/297) * 0.178 * gap N := by
  linarith only [charged hn he,middle hn he,P13.hpos (above hn)]

/-- The mixed-pair cost from recovery is paid by the mixed-pair gain in unified.
The reference levels are the previous receipt threshold and the two bill levels. -/
def risk (N : ℕ) :=
  1.77536 * (80 * (net N - 0.112130201242259780 * H N)) +
  14.132448 * (80 * (gross N - 0.155438086952704990 * H N)) -
  (1.77536 * 297 + 14.132448 * 81) * (collected N - 0.499471863734522371 * H N)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0 < risk N + (1.77536 * 377 + 14.132448 * 161) * 0.178 * gap N := by
  unfold risk
  linarith only [unified hn he,charged hn he,middle hn he,A92N04.recovery hn he,
    P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N) (h : risk N ≤ 0) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact sub_pos.mp (show 0 < gap N by linarith only [margin hn he,h])

set_option linter.constructorNameAsVariable false in
/-- A failure above the old receipt threshold forces both strengthened bill
bounds simultaneously. The third inequality has no mixed-pair variable. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hc : 0.499471863734522371 * H N ≤ collected N) :
    0.111003952638677890 * H N + (297/80) * recovered N < net N ∧
    0.154307885710445210 * H N + 0.022192 * mixedPairs N < gross N ∧
    (0.112130201242259780 * H N < net N ∨
      0.155438086952704990 * H N < gross N) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp := P13.hpos (above hn)
  refine ⟨?_,?_,?_⟩
  · linarith only [charged hn he,middle hn he,hg,hc,hp]
  · linarith only [unified hn he,hg,hc,hp]
  have hr := margin hn he
  unfold risk at hr
  rcases lt_or_ge (0.112130201242259780 * H N) (net N) with h|h
  · exact .inl h
  exact .inr (by linarith only [hr,h,hc,hg])

#print axioms forced
end Article169.A93N14
