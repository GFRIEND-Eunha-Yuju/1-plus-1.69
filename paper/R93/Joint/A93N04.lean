import A92N04
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A93N04
open Finset Real Charge55 BQ16
open A92N04 (spare recovered)
open Base60 (b)
open A81N07 (u stage hits)
open Unified77 (free)
open B89N08 (lateMarks smallMarks)
open C86N03 (single)
open A90N04 (tariff cheap)
open B90N04 (slack discount)
open Close86 (gap)
open private Article169.A81N07.rank_price Article169.A81N07.free_sub from A81N07
open private Article169.B89N15.debit_floor from B89N15
open private Article169.B89N08.first_le from B89N08
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.R70A16.cube1_local Article169.R70A16.tri12_local
  Article169.R70A16.tri21_local from R70A16
open private Article169.A78N13.triple_debits Article169.A78N13.codeErr
  Article169.A78N13.cube2_local from A78N13
variable {N p : ℕ}
open private Article169.A90N04.off_stage Article169.A90N04.one_value from A90N04
open A86N11 (countPairs)

/-- Prices in ten-millionths. Only the mixed summand may be charged
against the two incidences. Keep the second-band cubic separately. -/
def Valid (a x m : ℕ) : Prop :=
  ∀ k ∈ range 10, ∀ v ∈ range 8, ∀ l ∈ range 6,
    1050*k + 1345*v + 1667*l ≤ 10000 → 0 < k → 2 ≤ k+v+l →
    let debit := 400000*k.choose 2 + (529600+a)*(k*v) + (373970+x)*(k*l)
    let rhs := 1090000*k + 293400*k.choose 3 + m*(if 1 ≤ v then k.choose 2 else 0)
    1780000 + debit ≤ rhs + 1780000*v + 1157500*l ∨
    11780000 + debit ≤ rhs + 1050000*k + 3125000*v

private theorem basic : Valid 0 5 0 := by unfold Valid; decide +kernel
private theorem improved : Valid 178440 28200 475840 := by unfold Valid; decide +kernel
private theorem steep : Valid 560400 28200 2288870 := by unfold Valid; decide +kernel

variable {a x m : ℕ}
private theorem price (hc : Valid a x m) (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : 0 < b N p) (ht : 2 ≤ b N p + u N p + (lateMarks N p).card) :
    A88N08.value N p + (0.05296 + (a:ℝ)/10^7) * hits N p +
      (0.037397 + (x:ℝ)/10^7) * B89N08.cross N p ≤
      tariff (b N p) + (m:ℝ)/10^7 * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hs
  have hr := B89N08.feasible hn hf
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Article169.B89N08.first_le hn hs))
    (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card))
    (show (0:ℝ) ≤ 0.037397 + (x:ℝ)/10^7 by positivity)
  have h := hc (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
    (lateMarks N p).card (mem_range.mpr (by omega)) hr hb ht
  unfold A88N08.value tariff hits B89N08.cross
  rcases h with h|h
  · have hi := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at hi
    linarith only [hi,hx,B89N08.late_floor hn hf]
  have hi := (Nat.cast_le (α:=ℝ)).mpr h
  have he' := congrArg (Nat.cast (R:=ℝ)) he
  push_cast at hi he'
  linarith only [hi,hx,he',C86N02.raw_split hn hf,Article169.A81N07.rank_price hn hf,
    Article169.B89N15.debit_floor hn p,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

theorem row (hc : Valid a x m) (hn : threshold ≤ N) (hf : p ∈ free N) :
    (a:ℝ)/10^7 * hits N p + (x:ℝ)/10^7 * B89N08.cross N p +
      0.0115 * (countAt N p 2).choose 3 ≤ spare N p +
      (m:ℝ)/10^7 * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) := by
  have he := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  by_cases hb : b N p = 0
  · have hz := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    have hp := A92N04.spare_nn hn hf
    simp only [hits,B89N08.cross,hb,show (smallMarks N p).card = 0 by omega,
      show countAt N p 2 = 0 by omega,Nat.cast_zero,zero_mul,mul_zero,
      Nat.choose_zero_succ,ite_self,add_zero]
    exact hp
  by_cases ht : 2 ≤ b N p + u N p + (lateMarks N p).card
  · have hpay : (if p ∈ single N then A85N11.adjusted N p else 0) ≤
        C86N02.row N p + max (-C86N02.row N p) 0 := by
      split
      · next hp => rw [Article169.A90N04.one_value hn hp]; exact le_add_of_nonneg_right (le_max_right _ _)
      linarith only [le_max_left (-C86N02.row N p) 0]
    have hh : cheap N p = 0 := by
      refine ite_eq_right fun h => ?_
      obtain ⟨h1,h2⟩ := C86N03.single_shape h.1
      omega
    have hw : 0 ≤ if p ∈ single N then A90N04.Ordered.excess N p else 0 := by
      split
      · exact le_max_right _ _
      exact le_rfl
    have hs := price hc hn hf (by omega) ht
    unfold A88N08.value at hs
    rw [spare,hh,ite_eq_right hb]
    unfold C86N02.row at hpay ⊢
    linarith only [hpay,hs,hw]
  have hz : (countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hits,B89N08.cross,show u N p = 0 by omega,show (lateMarks N p).card = 0 by omega,hz]
  simp only [Nat.cast_zero,mul_zero,add_zero,ite_eq_right (by decide : ¬1 ≤ (0:ℕ))]
  exact A92N04.spare_nn hn hf

#print axioms row

/- Reopen the exterior term in A92N04.account before discarding its cube. -/
theorem account (hn : threshold ≤ N) :
    Cut87.bill N (single N) - Panel87.credit N + B89N15.retained N + A90N04.giveBack N +
      0.178 * countPairs N + 0.05296 * (∑ p ∈ free N, hits N p) +
      0.037397 * (∑ p ∈ free N, B89N08.cross N p) + recovered N +
      0.0115 * B89N19.cubes N (C86N19.outside N) ≤
    (∑ p ∈ single N, A90N04.Ordered.excess N p) + 0.109 * C86N08.singles N -
      0.040 * C86N08.stagePairs N + 0.02934 * B76N18.cube N + 0.000000000001 * H N := by
  have hf : free N ⊆ stage N := (Article169.A81N07.free_sub hn).trans inter_subset_left
  have hv := hf.trans (show stage N ⊆ V20.survivors N from filter_subset _ _)
  have hx : C86N19.pairs N + ∑ p ∈ free N, ((b N p).choose 2:ℝ) = countPairs N := by
    rw [A86N11.pair_count]
    exact sum_sdiff (f:=B89N19.weight N) hv
  have he := B89N19.exterior_eq N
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
  linarith only [ht,ht',hx,he]

theorem enhanced (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + recovered N +
      0.0115 * B89N19.cubes N (C86N19.outside N) <
      0.50160274603694684925 * H N + 0.178 * gap N := by
  have ht : C86N03.triple N = A88N15.triples N := by
    ext p
    simp only [C86N03.triple,single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold Ledger90.receipts Tight89.credit slack A90N04.gain
  linarith only [account hn,h,A90N04.account hn,A90N14.joint hn he,
    B90N04.zero hn he,B90N04.direct hn he]

/-- The exterior and free portions constitute one complete cube. -/
theorem ledger (hc : Valid a x m) (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + 0.0115 * Fine66.cube N 2 +
        (a:ℝ)/10^7 * (0.152809892999 * H N) + (x:ℝ)/10^7 * (0.00694599 * H N) <
      0.50160274603694684925 * H N + (m:ℝ)/10^7 * A88N02.mixedPairs N + 0.178 * gap N := by
  have h := sum_le_sum (s:=free N) fun _ hp => row hc hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at h
  have hf : free N ⊆ stage N := (Article169.A81N07.free_sub hn).trans inter_subset_left
  have hv := hf.trans (show stage N ⊆ V20.survivors N from filter_subset _ _)
  have hcub : B89N19.cubes N (C86N19.outside N) +
      (∑ p ∈ free N, ((countAt N p 2).choose 3:ℝ)) = Fine66.cube N 2 :=
    sum_sdiff (f:=fun p => ((countAt N p 2).choose 3:ℝ)) hv
  have ha := mul_le_mul_of_nonneg_left (B90N14.incidence hn he)
    (show (0:ℝ) ≤ (a:ℝ)/10^7 by positivity)
  have hx := mul_le_mul_of_nonneg_left (B89N08.collected_lower hn he)
    (show (0:ℝ) ≤ (x:ℝ)/10^7 by positivity)
  have ht := enhanced hn he
  unfold recovered at ht
  unfold A88N02.mixedPairs
  linarith only [h,hcub,ha,hx,ht]

theorem strict (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + 0.0115 * Fine66.cube N 2 <
      0.50160274256395184925 * H N + 0.178 * gap N := by
  have h := ledger basic hn he
  push_cast at h
  linarith only [h]

theorem mixed_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + 0.0115 * Fine66.cube N 2 <
      0.49885641861447269325 * H N + 0.047584 * A88N02.mixedPairs N + 0.178 * gap N := by
  have h := ledger improved hn he
  push_cast at h
  linarith only [h]

theorem low_mixed (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N + 0.0115 * Fine66.cube N 2 <
      0.49301969194148288925 * H N + 0.228887 * A88N02.mixedPairs N + 0.178 * gap N := by
  have h := ledger steep hn he
  push_cast at h
  linarith only [h]

#print axioms ledger
#print axioms strict
#print axioms mixed_bound
#print axioms low_mixed

open private Article169.R70A16.loss from R70A16

/-- Price the three remaining types at the full rate and the second-band
cube at the reduced rate. The common error is charged only once. -/
theorem weighted (hn : threshold ≤ N) (he : Even N) :
    0.02934 * B76N18.cube N - 0.0115 * Fine66.cube N 2 ≤
      0.00200050823 * H N := by
  have hg : Article169.A78N13.codeErr N 3 + Article169.A78N13.codeErr N 2 +
      Article169.A78N13.codeErr N 1 + Article169.A78N13.codeErr N 0 ≤
      6.033e-12 * H N := (Article169.A78N13.triple_debits N).trans (B90N14.errors hn he).2
  unfold Article169.A78N13.codeErr at hg
  have hz : 0 ≤ Article169.R70A16.loss N (fun k => k = 0) := by
    unfold Article169.R70A16.loss
    refine sum_nonneg fun _ _ => ?_
    split
    · exact abs_nonneg _
    exact le_rfl
  rw [B76N18.cube_eq]
  change 0.02934 * (Fine66.cube N 1 + Fine66.tri N 1 2 + Fine66.tri N 2 1 +
    Fine66.cube N 2) - 0.0115 * Fine66.cube N 2 ≤ _
  linarith only [hg,hz,Article169.R70A16.cube1_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.R70A16.tri21_local hn he,Article169.A78N13.cube2_local hn he,P13.hpos (above hn)]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    0.00012947491 * H N + 0.04 * (countPairs N - 0.32432058 * H N) ≤
      slack N + 0.0115 * Fine66.cube N 2 := by
  unfold slack
  linarith only [weighted hn he,B89N20.singles hn he,B90N14.incidence hn he,
    B89N08.collected_lower hn he,A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he,
    B90N14.stage hn he,P13.hpos (above hn)]

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + 0.04 * (countPairs N - 0.32432058 * H N) <
      0.50147326766 * H N + 0.178 * gap N := by
  linarith only [strict hn he,floor hn he,P13.hpos (above hn)]

#print axioms weighted
#print axioms floor
#print axioms receipt_bound

/-- Test the half-H branch on the original ledger, without including
the cubic credit in the branch condition. -/
theorem high_branch (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    Ledger90.receipts N + discount N + slack N < 0.5 * H N ∨
    0.03049674 * H N + 0.05024 * Fine66.cube N 2 < A88N02.mixedPairs N := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  right
  rcases lt_or_ge (Ledger90.receipts N + discount N + slack N) (0.5 * H N) with g|g
  · exact .inl g
  right
  have hz : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [low_mixed hn he,h,g,hz,P13.hpos (above hn)]

#print axioms high_branch
end Article169.A93N04
