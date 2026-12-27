import Projection91
import B90N14

/-! Coupling the incidence slack and the two returns on a common medium charge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A92N04
open Finset Real Charge55
open A86N11 (countPairs)
open A88N14 (unusedError)
open B90N04 (slack discount)
open A90N14 (credit prefixCredit)
open A90N12 (bonus)
open Close86 (gap)
open B90N20 (Data actual witness)
open Projection91 (Extra record exampleData)
variable {N : ℕ}

/-- Keep the measured second moment. The other two improvements charge
different summands of slack. -/
theorem moments (hn : threshold ≤ N) (he : Even N) :
    0.00001530487585056 * H N + 0.04 * (C86N08.stagePairs N - 0.184517233 * H N)
      ≤ slack N := by
  unfold slack
  linarith only [B89N20.singles hn he,B90N14.cube hn he,B90N14.incidence hn he,
    B89N08.collected_lower hn he,A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he]

theorem pair_floor (hn : threshold ≤ N) (he : Even N) :
    0.00002281075585056 * H N + 0.04 * (countPairs N - 0.32432058 * H N) ≤ slack N := by
  linarith only [moments hn he,B90N14.stage hn he]

/-- Equality of the medium debit in the second branch of bonus and the
balance part of credit. Only the errors charged to this account can escape. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    0.07968246624497050399 * H N + credit N + unusedError N +
      0.0845 * A79N13.sideErr N ≤ bonus N + 0.178 * countPairs N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb : A90N12.room N + (0.077794654450961752 * H N + B89N14.balanceReturn N -
      0.178 * countPairs N) ≤ bonus N := add_le_add le_rfl (le_max_right _ _)
  unfold A90N12.room B89N12.medium at hb
  unfold credit B89N14.rebate
  linarith only [hb,A90N14.charged a hn he ha,P13.hpos (above hn)]

def joint (s : Data) (e : Extra) : Prop :=
  0.00002281075585056*s.h + 0.04*(s.pairs - 0.32432058*s.h) +
    2 * max 0 (0.07968246624497050399*s.h + s.c14 + s.unused - 0.178*s.pairs)
      ≤ e.credits + 2*e.bonus

theorem joint_actual (hn : threshold ≤ N) (he : Even N) : joint (actual N) (record N) := by
  have hb : max 0 (0.07968246624497050399*H N + credit N + unusedError N -
      0.178*countPairs N) ≤ bonus N :=
    max_le (A90N12.bonus_nn hn he) (by linarith only [shared hn he,A79N13.sideErr_nonneg N])
  simp only [joint,actual,record]
  linarith only [hb,pair_floor hn he,B90N04.discount_nn hn he,A90N14.prefix_nn hn]

theorem excluded : ¬ joint witness exampleData := by
  norm_num [joint,witness,exampleData,max_def]

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + 0.04 * (countPairs N - 0.32432058 * H N) <
      0.50157993528109628925 * H N + 0.178 * gap N := by
  linarith only [B90N04.simultaneous hn he,pair_floor hn he]

#print axioms moments
#print axioms pair_floor
#print axioms shared
#print axioms joint_actual
#print axioms excluded
#print axioms receipt_bound

open B90N20 (Detail observed sample)
open A90N13 (earned)
open A81N07 (stage)
open A86N09 (z)
open B89N10 (pool osc rough threeThree)

/-- The old minimum always takes the oscillating branch. Keep the
unspent positive mass and the cutoff charge on that same branch. -/
def parity (N : ℕ) := A90N10.positiveMass N - 0.039 * (threeThree N).card +
    ((z N:ℝ) + 1)/2 + H N / 10^21

theorem parity_pos (hn : threshold ≤ N) : 0 < parity N := by
  unfold parity
  linarith only [(A90N10.components hn).2,Nat.cast_nonneg (α:=ℝ) (z N),P13.hpos (above hn)]

theorem discount_lower (hn : threshold ≤ N) (he : Even N) : parity N ≤ discount N := by
  have hp := P13.hpos (above hn)
  have h : 0.1987505953082795175 * H N + pool N (osc N)/2 -
      0.039 * (threeThree N).card ≤ 0.397422462 * H N := by
    linarith only [A90N10.separated hn he,A90N10.outsideEven_nn N,
      B89N10.angular_floor hn,Nat.cast_nonneg (α:=ℝ) (B89N10.cross N).card,
      Nat.cast_nonneg (α:=ℝ) (threeThree N).card,hp]
  rw [discount,Tight89.margin,A90N10.simplify_price hn he,min_eq_right h]
  have hb := min_le_right (0.39566957506608981969 * H N - A90N01.crossFee N)
    (A90N10.signedPrice N)
  unfold parity
  have hs : A90N10.signedPrice N =
      (pool N (rough N) + pool N (osc N))/2 + ((z N:ℝ)+1) - A90N10.positiveMass N := rfl
  linarith only [hb,hs,B90N04.rough_cap hn he,hp]

/-- Subtraction of the two moments counts exterior pairs exactly,
including multiplicity. -/
theorem exterior_pairs (N : ℕ) :
    B89N19.anchorPairs N + C86N08.stagePairs N = countPairs N := by
  rw [A86N11.pair_count]
  exact sum_sdiff (f:=B89N19.weight N) (show stage N ⊆ V20.survivors N from filter_subset _ _)

/-- Use the actual exterior multiplicity in the reserve. The terms
already included in earned are removed from the surplus exactly once. -/
theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.508565454099303718 * H N + 0.178 * (earned N + countPairs N) +
      A88N08.outside N ≤ Bill88.reserve N + Tight89.extra N +
      0.178 * ((OffDiagonal.count N:ℝ) + C86N08.stagePairs N) := by
  have hc := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at hc
  have hx := B89N19.credit_eq hn
  rw [B89N19.partition hn] at hx
  unfold A88N19.exterior at hx
  unfold Bill88.reserve Panel87.credit A88N08.outside earned A90N13.bonus
    A90N13.sideReturn B89N13.units
  linarith only [hc,hx,exterior_pairs N,B89N13.earned_lower hn he]

def linked (s : Data) (t : Detail) (e : Extra) : Prop :=
  0.501200069655154278*s.h + 0.178*(t.earned + s.pairs) <
    e.credits + t.reserve + s.extra + 0.178*s.off + 0.138*t.stagePairs

theorem linked_actual (hn : threshold ≤ N) (he : Even N) :
    linked (actual N) (observed N) (record N) := by
  simp only [linked,actual,observed,record]
  linarith only [reserve hn he,moments hn he,discount_lower hn he,parity_pos hn,
    A88N08.outside_nn hn]

theorem linked_excluded : ¬ linked witness sample exampleData := by
  norm_num [linked,witness,sample,exampleData]

/-- Eliminate both pair counts and the reserve against the survivor
charge. This bound uses the raw positive bill. -/
theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.14673738490758877653 * H N + parity N + 0.04 * earned N +
      (20/89)*(credit N + prefixCredit N + A88N08.outside N) <
    discount N + slack N + (20/89)*(Cut87.bill N (Reduce88.survivor N) +
      Tight89.extra N) + 0.04*((OffDiagonal.count N:ℝ) + gap N) := by
  have hs := B90N10.survivor_pairs hn he
  unfold Bill88.net at hs
  linarith only [hs,reserve hn he,moments hn he,discount_lower hn he,P13.hpos (above hn)]

#print axioms parity_pos
#print axioms discount_lower
#print axioms exterior_pairs
#print axioms reserve
#print axioms linked_actual
#print axioms linked_excluded
#print axioms survivor

section Mixed
open Base60 (b)
open A81N07 (hits u)
open Unified77 (free)
open B89N08 (lateMarks smallMarks)
open C86N03 (single)
open A85N11 (adjusted)
open A90N04 (tariff cheap)
open private Article169.A90N04.entry Article169.A90N04.off_stage from A90N04
open private Article169.B89N08.first_le from B89N08
open private Article169.A81N07.free_sub from A81N07
variable {p : ℕ}

/-- Joint residual of the marked row, before replacing any moments by bounds. -/
def spare (N p : ℕ) :=
  tariff (b N p) + (if p ∈ single N then A90N04.Ordered.excess N p else 0) +
    max (-C86N02.row N p) 0 -
  ((if p ∈ single N then adjusted N p else 0) + cheap N p +
    0.178 * (b N p).choose 2 + 0.05296 * hits N p + 0.037397 * B89N08.cross N p +
    (if b N p = 0 then max (-C86N02.row N p) 0 else 0))

theorem spare_nn (hn : threshold ≤ N) (hf : p ∈ free N) : 0 ≤ spare N p :=
  sub_nonneg.mpr (Article169.A90N04.entry hn hf)

/-- Four or more side marks force at most four medium marks. With at
most three side marks the late payment covers the full cross charge. -/
theorem mixed_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.017844 * hits N p ≤ spare N p +
      0.047584 * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) := by
  by_cases hu : 1 ≤ u N p
  · rw [ite_eq_left hu]
    have hr := B89N08.feasible hn hf
    by_cases hk : 4 ≤ b N p
    · have hv : (u N p:ℝ) ≤ 4 := by exact_mod_cast (show u N p ≤ 4 by omega)
      have hc : 3 * (b N p:ℝ) ≤ 2 * (b N p).choose 2 := by
        have hm : b N p ≤ 9 := by omega
        interval_cases b N p <;> norm_num [Nat.choose]
      unfold hits
      linarith only [spare_nn hn hf,hc,mul_le_mul_of_nonneg_left hv
        (Nat.cast_nonneg (α:=ℝ) (b N p))]
    by_cases hz : b N p = 0
    · simp only [hits,hz,Nat.cast_zero,zero_mul,mul_zero]
      exact add_nonneg (spare_nn hn hf) (by positivity)
    have hs : p ∉ single N := fun h => by have := (C86N03.single_shape h).2; omega
    have hl := B89N08.late_floor hn hf
    have hsmall : ((smallMarks N p).card:ℝ) ≤ 3 := by
      have := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
      exact_mod_cast (show (smallMarks N p).card ≤ 3 by omega)
    have hx : 0.037397 * B89N08.cross N p ≤ C86N02.latePay N p := by
      unfold B89N08.cross
      linarith only [hl,mul_le_mul_of_nonneg_right hsmall
        (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card),Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card]
    have hv : 1 ≤ (u N p:ℝ) := by exact_mod_cast hu
    have hm : (u N p:ℝ) + b N p ≤ 8 := by
      exact_mod_cast (show u N p + b N p ≤ 8 by omega)
    have hy : 0.178 * ((u N p:ℝ)-1) + C86N02.latePay N p +
        0.178 * (b N p).choose 2 ≤ max (-C86N02.row N p) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      unfold C86N02.row
      linarith only [Nat.cast_nonneg (α:=ℝ) ((BQ16.countAt N p 2).choose 3)]
    simp only [spare,cheap,hs,false_and,ite_false,ite_eq_right hz]
    unfold hits tariff
    have hnz : 1 ≤ b N p := by omega
    have htop : b N p ≤ 3 := by omega
    interval_cases b N p <;> norm_num only [Nat.choose] at hy hm ⊢ <;>
      linarith only [hy,hv,hm,hx]
  rw [ite_eq_right hu,mul_zero,add_zero,hits,show u N p = 0 by omega,Nat.cast_zero,mul_zero,mul_zero]
  exact spare_nn hn hf

def recovered (N : ℕ) := ∑ p ∈ free N, spare N p

theorem recovery (hn : threshold ≤ N) (he : Even N) :
    0.002726739730674156 * H N ≤ recovered N + 0.047584 * A88N02.mixedPairs N := by
  have h := sum_le_sum (s:=free N) fun _ hp => mixed_row hn hp
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter] at h
  unfold recovered A88N02.mixedPairs
  linarith only [h,B90N14.incidence hn he]

#print axioms spare_nn
#print axioms mixed_row
#print axioms recovery

theorem account (hn : threshold ≤ N) :
    Cut87.bill N (single N) - Panel87.credit N + B89N15.retained N + A90N04.giveBack N +
      0.178 * countPairs N + 0.05296 * (∑ p ∈ free N, hits N p) +
      0.037397 * (∑ p ∈ free N, B89N08.cross N p) + recovered N ≤
    (∑ p ∈ single N, A90N04.Ordered.excess N p) + 0.109 * C86N08.singles N -
      0.040 * C86N08.stagePairs N + 0.02934 * B76N18.cube N + 0.000000000001 * H N := by
  have hf : free N ⊆ stage N := (Article169.A81N07.free_sub hn).trans inter_subset_left
  have hv := hf.trans (show stage N ⊆ V20.survivors N from filter_subset _ _)
  have hx : C86N19.pairs N + ∑ p ∈ free N, ((b N p).choose 2:ℝ) = countPairs N := by
    rw [A86N11.pair_count]
    exact sum_sdiff (f:=B89N19.weight N) hv
  have he := B89N19.exterior_eq N
  have hz : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hi : (free N).filter (· ∈ single N) = single N := by
    refine filter_mem_eq_inter.trans (inter_eq_right.mpr ?_)
    exact fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ht := Article169.A90N04.off_stage hn
  rw [sum_sdiff_eq_sub hf (f:=fun p => tariff (b N p))] at ht
  have ht' : (∑ p ∈ stage N, tariff (b N p)) ≤ 0.109 * C86N08.singles N -
      0.040 * C86N08.stagePairs N + 0.02934 * B76N18.cube N := by
    simp only [tariff,sum_add_distrib,sum_sub_distrib,← mul_sum,C86N08.singles,C86N08.stagePairs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
      (by norm_num))
  rw [Panel87.credit,A88N19.panel_credit hn]
  unfold Cut87.bill B89N15.retained A90N04.giveBack B89N15.unmarked A88N19.dropped recovered spare
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,hi]
  linarith only [ht,ht',hx,he,hz]

theorem enhanced (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + recovered N <
      0.50160274603694684925 * H N + 0.178 * gap N := by
  have ht : C86N03.triple N = A88N15.triples N := by
    ext p
    simp only [C86N03.triple,single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold Ledger90.receipts Tight89.credit slack A90N04.gain
  linarith only [account hn,h,A90N04.account hn,A90N14.joint hn he,
    B90N04.zero hn he,B90N04.direct hn he]

theorem mixed_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N <
      0.49887600630627269325 * H N + 0.047584 * A88N02.mixedPairs N + 0.178 * gap N := by
  linarith only [recovery hn he,enhanced hn he]

#print axioms account
#print axioms enhanced
#print axioms mixed_bound
end Mixed

/-- The mixed pair charge already occurs in the side ledger. -/
theorem paid_mixed (hn : threshold ≤ N) (he : Even N) :
    A88N02.mixedPairs N + (500/89)*(Tight89.extra N + unusedError N) +
      2 * A78N17.plus00 N ≤ earned N := by
  have hm : 0 ≤ A88N02.markedLate N :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hs : 0 ≤ B89N13.sideExcess N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold earned A90N13.bonus B89N13.units
  linarith only [hm,hs,Nat.cast_nonneg (α:=ℝ) (B89N13.light N).card,A90N13.side_nn N,
    A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def room (s : Data) (t : Detail) :=
  t.earned - (500/89)*(s.extra + s.unused) - 2*s.plus

/-- Both ceilings refer to exactly the same credits. -/
def capped (s : Data) (t : Detail) (e : Extra) : Prop :=
  s.receipts + e.credits <
    min (0.50160274603694684925*s.h)
      (0.49887600630627269325*s.h + 0.047584*room s t) + 0.178*s.gap

theorem capped_actual (hn : threshold ≤ N) (he : Even N) :
    capped (actual N) (observed N) (record N) := by
  have ha := B90N04.simultaneous hn he
  have hb := mixed_bound hn he
  unfold Ledger90.receipts gap at ha hb
  simp only [capped,room,Data.receipts,Data.gap,actual,observed,record]
  rw [min_add,lt_min_iff]
  constructor
  · linarith only [ha]
  linarith only [hb,paid_mixed hn he]

theorem high_branch (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    Ledger90.receipts N + discount N + slack N < 0.5 * H N ∨
    (0.02362125281034185335 * H N < A88N02.mixedPairs N ∧
     0.02362125281034185335 * H N < room (actual N) (observed N)) := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  right
  rcases lt_or_ge (Ledger90.receipts N + discount N + slack N) (0.5 * H N) with g|g
  · exact .inl g
  have hq : 0.02362125281034185335 * H N < A88N02.mixedPairs N := by
    linarith only [g,h,mixed_bound hn he,P13.hpos (above hn)]
  refine .inr ⟨hq,?_⟩
  simp only [room,actual,observed]
  linarith only [hq,paid_mixed hn he]

#print axioms paid_mixed
#print axioms capped_actual
#print axioms high_branch

end Article169.A92N04
