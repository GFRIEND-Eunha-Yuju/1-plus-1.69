import Overlap93
import A93N04

/-! Price the two incidences against the same marked portion of the reserve.
The coefficient 3736/6675 is forced by the feasible row (4,4,0).
No upper estimate for mixed pairs or for the exceptional doubles is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A94N14
open Finset Real Charge55
open A92N04 (spare recovered)
open Base60 (b)
open A81N07 (u stage hits)
open Unified77 (free)
open B89N08 (lateMarks smallMarks)
open C86N03 (single)
open A90N04 (tariff cheap)
open B90N04 (slack discount)
open Close86 (gap)
open A86N11 (countPairs)
open A92N14 (collected)
open Reduce88 (survivor)
open Cut87 (bill)
open B89N15 (unmarked)
open private Article169.A90N04.one_value from A90N04
open private Article169.B89N08.first_le from B89N08
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.C86N02.rate_nn from C86N02
variable {N p : ℕ}

/-- The first branch pays from the residual alone. The second also uses
the negative part of the row after removing its second-band cubic. -/
private theorem table :
    ∀ k ∈ range 10, ∀ v ∈ range 8, ∀ l ∈ range 6,
    1050*k + 1345*v + 1667*l ≤ 10000 → 0 < k → 2 ≤ k+v+l →
    let cost := 178000 + 40000*k.choose 2 + 109000*(k*v) + 46750*(k*l)
    let base := 109000*k + 29340*k.choose 3 + 178000*v + 115750*l
    cost ≤ base ∨ 6675*cost + 3736*178000 ≤
      6675*base + 3736*(178000*k.choose 2 + 178000*v + 115750*l) := by decide +kernel

def marked (N p : ℕ) :=
  max (-C86N02.row N p) 0 - (if b N p = 0 then max (-C86N02.row N p) 0 else 0)

theorem row (hn : threshold ≤ N) (hf : p ∈ free N) :
    6675 * (0.05604 * hits N p + 0.009353 * B89N08.cross N p) +
      10411 * 0.0115 * (BQ16.countAt N p 2).choose 3 ≤
      6675 * spare N p + 3736 * marked N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hs
  have hsm := Article169.B89N08.first_le hn hs
  have h0 := A92N04.spare_nn hn hf
  by_cases hb : b N p = 0
  · simp only [marked,hits,B89N08.cross,hb,show (smallMarks N p).card = 0 by omega,
      show BQ16.countAt N p 2 = 0 by omega, Nat.choose_zero_succ, Nat.cast_zero,
      ite_true,sub_self,zero_mul,mul_zero,add_zero]
    linarith only [h0]
  rw [marked,ite_eq_right hb,sub_zero]
  have hnneg : 0.0115 * (BQ16.countAt N p 2).choose 3 ≤ max (-C86N02.row N p) 0 := by
    rw [B89N19.free_eq hn hf]
    have h : 0 ≤ A88N13.rebate N p := mul_nonneg (by norm_num) (le_max_right _ _)
    linarith only [h,show 0 ≤ B89N19.extra N p from le_max_right _ _]
  by_cases ht : 2 ≤ b N p + u N p + (lateMarks N p).card
  · have hp : (if p ∈ single N then A85N11.adjusted N p else 0) ≤
        C86N02.row N p + max (-C86N02.row N p) 0 := by
      split
      · next h => rw [Article169.A90N04.one_value hn h]; exact le_add_of_nonneg_right (le_max_right _ _)
      linarith only [le_max_left (-C86N02.row N p) 0]
    have hh : cheap N p = 0 := by
      refine ite_eq_right fun h ↦ ?_
      obtain ⟨h1,h2⟩ := C86N03.single_shape h.1
      omega
    have hw : 0 ≤ if p ∈ single N then A90N04.Ordered.excess N p else 0 := by
      split
      · exact le_max_right _ _
      exact le_rfl
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hsm)
      (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card)
    have hr := B89N08.feasible hn hf
    have hc := table (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      (lateMarks N p).card (mem_range.mpr (by omega)) hr (by omega) ht
    have hm := le_max_left (-C86N02.row N p) 0
    rw [spare,hh,ite_eq_right hb]
    unfold C86N02.row at hp hm hnneg ⊢
    unfold hits B89N08.cross tariff
    rcases hc with h|h <;> have h' := (Nat.cast_le (α:=ℝ)).mpr h <;> push_cast at h' <;>
      linarith only [h',hp,hx,hw,hnneg,hm,B89N08.late_floor hn hf]
  have hz : (BQ16.countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hits,B89N08.cross,show u N p = 0 by omega,show (lateMarks N p).card = 0 by omega,hz]
  simp only [Nat.cast_zero,mul_zero,add_zero]
  linarith only [h0,le_max_right (-C86N02.row N p) 0]


/-- The debit on the exterior is accounted for separately from the negative
part on marked free rows. The cubic has the same coefficient on both sets. -/
def buffer (N : ℕ) := unmarked N + A88N19.exterior N + Balance87.credit N +
  A88N14.unusedError N + 0.178 * C86N19.pairs N

theorem incidence (hn : threshold ≤ N) (he : Even N) :
    6675 * 0.00862843224813396 * H N + 10411 * 0.0115 * Fine66.cube N 2 +
      3736 * buffer N ≤
    6675 * (recovered N + 0.0115 * B89N19.cubes N (C86N19.outside N)) +
      3736 * Bill88.reserve N := by
  have hf : free N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hc : B89N19.cubes N (C86N19.outside N) +
      (∑ p ∈ free N, ((BQ16.countAt N p 2).choose 3:ℝ)) = Fine66.cube N 2 :=
    sum_sdiff (f:=fun p ↦ ((BQ16.countAt N p 2).choose 3:ℝ)) hf
  have h := sum_le_sum (s:=free N) fun _ hp ↦ row hn hp
  simp only [marked,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_filter] at h
  rw [Bill88.reserve,Panel87.credit,A88N19.panel_credit hn,B89N19.exterior_eq]
  unfold buffer recovered unmarked A88N19.dropped
  linarith only [h,hc,B90N14.incidence hn he,B89N08.collected_lower hn he]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    collected N + recovered N + 0.0115 * B89N19.cubes N (C86N19.outside N) +
      0.04 * countPairs N < 0.51455275848109628925 * H N + 0.178 * gap N := by
  have ht : C86N03.triple N = A88N15.triples N := by
    ext p
    simp only [C86N03.triple,C86N03.single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold collected A92N14.rest Ledger90.receipts Tight89.credit slack A90N04.gain
  linarith only [A93N04.account hn,h,A90N04.account hn,A90N14.joint hn he,
    B90N04.zero hn he,B90N14.strongest hn he]

/-- No exceptional-double shortfall, no mixed-pair remainder, and no
separate upper bound on the reserve. -/
theorem adjoint (hn : threshold ≤ N) (he : Even N) :
    6675 * (collected N + 0.04 * countPairs N) + 3736 * buffer N +
      10411 * 0.0115 * Fine66.cube N 2 <
    6675 * 0.50592432623296232925 * H N + 3736 * Bill88.reserve N +
      6675 * 0.178 * gap N := by
  linarith only [incidence hn he,charged hn he]

def external (N : ℕ) := 0.356 * A78N17.plus00 N + 0.178 * B89N19.anchorPairs N

theorem buffer_floor (hn : threshold ≤ N) (he : Even N) :
    0.508233272879303718 * H N + external N + unmarked N + A88N14.unusedError N ≤
      buffer N + 0.178 * (OffDiagonal.count N:ℝ) := by
  have h := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at h
  have hd : 0 ≤ ∑ p ∈ stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ hq ↦ Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  have hs : 0 ≤ B89N19.stagePairs N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold buffer external A88N19.exterior
  linarith only [h,hd,hs,B89N19.partition hn,A88N14.saved_nn hn he,
    A79N13.anchorErr_nonneg N,A88N14.unused_nn N,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/- In the scalar projection the exterior pair count is the actual
difference of the two observed second moments. -/
open B90N20 (Data Detail actual observed)
def reserveTest (s : Data) (t : Detail) : Prop :=
  0.508233272879303718 * s.h + 0.356 * s.plus + 0.178 * (s.pairs - t.stagePairs) ≤
    t.reserve + 0.178 * s.off

theorem projection (hn : threshold ≤ N) (he : Even N) :
    reserveTest (actual N) (observed N) := by
  have hd : unmarked N ≤ A88N19.dropped N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ le_max_right _ _
  have hc : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h := buffer_floor hn he
  unfold buffer external at h
  simp only [reserveTest,actual,observed,Bill88.reserve,Panel87.credit,A88N19.panel_credit hn,
    B89N19.exterior_eq]
  have hu : 0 ≤ unmarked N := sum_nonneg fun _ _ ↦ le_max_right _ _
  linarith only [hd,hc,h,hu,A92N04.exterior_pairs N,A88N14.unused_nn N]

theorem reject_adjusted : ¬ reserveTest A93N11.adjusted Model92.corrected := by
  norm_num [reserveTest,A93N11.adjusted,Mixed92.costs,A92N20.repair,B90N20.witness,
    Model92.corrected,B90N20.sample]


/-- After charging the excess already paid on the removed prefix, its
effective price per row is 0.1285 - (28/69) * 0.0195. -/
def capacity (N : ℕ) :=
  0.15 * (survivor N).card +
  (0.1285 - 28/69 * 0.0195) * (((A88N04.three N).card:ℝ) - (survivor N).card)

theorem capacity_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (C86N04.peak N) + Bill88.reserve N ≤
      capacity N + 0.13931371406104881 * H N + A88N14.unusedError N := by
  obtain ⟨h,hc⟩ := A92N10.exact_split N
  have hs := A92N10.signed hn he
  have hp := (le_max_left _ _).trans (A92N10.paid_lower N)
  unfold Bill88.net at h hs
  unfold capacity Close87.net Bill88.reserve
  linarith only [h,hc,hs,hp,A92N10.prefix_cap hn,B89N17.separate hn,
    A92N10.Harmonic.quartic hn he]

/-- No survivor bill, reserve, excess, shell or wave coordinate occurs
in this test. Those coordinates can be changed arbitrarily. -/
def room (s : Data) (t : Detail) :=
  0.15 * t.small + (0.1285 - 28/69 * 0.0195) * (t.big - t.small) + 0.178 * s.off -
    (0.368919558818254908 * s.h + 0.356 * s.plus +
     0.178 * (s.pairs - t.stagePairs) + s.net + s.peak)

def space (N : ℕ) := room (actual N) (observed N)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Bill88.reserve N + unmarked N ≤ buffer N + space N := by
  have h := buffer_floor hn he
  have k := capacity_bound hn he
  unfold capacity at k
  unfold external at h
  simp only [space,room,actual,observed]
  linarith only [h,k,A92N04.exterior_pairs N]

theorem lower (hn : threshold ≤ N) :
    buffer N + 0.0115 * Fine66.cube N 2 ≤ Bill88.reserve N := by
  have h := sum_le_sum (s:=free N) fun p hp ↦
    show (if b N p = 0 then max (-C86N02.row N p) 0 else 0) +
        0.0115 * (BQ16.countAt N p 2).choose 3 ≤ max (-C86N02.row N p) 0 from by
      split
      · next h =>
        have := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hp)).1
        rw [Nat.choose_eq_zero_of_lt (show BQ16.countAt N p 2 < 3 by omega),
          Nat.cast_zero,mul_zero,add_zero]
      rw [B89N19.free_eq hn hp]
      have hr : 0 ≤ A88N13.rebate N p := mul_nonneg (by norm_num) (le_max_right _ _)
      linarith only [hr,show 0 ≤ B89N19.extra N p from le_max_right _ _]
  rw [sum_add_distrib,← sum_filter,← mul_sum] at h
  have hf : free N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hc : B89N19.cubes N (C86N19.outside N) +
      (∑ p ∈ free N, ((BQ16.countAt N p 2).choose 3:ℝ)) = Fine66.cube N 2 :=
    sum_sdiff (f:=fun p ↦ ((BQ16.countAt N p 2).choose 3:ℝ)) hf
  rw [Bill88.reserve,Panel87.credit,A88N19.panel_credit hn,B89N19.exterior_eq]
  unfold buffer unmarked A88N19.dropped
  linarith only [h,hc]

theorem room_nonneg (hn : threshold ≤ N) (he : Even N) :
    0 ≤ room (actual N) (observed N) := by
  have hu : 0 ≤ unmarked N := sum_nonneg fun _ _ ↦ le_max_right _ _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  change 0 ≤ space N
  linarith only [upper hn he,lower hn,hu,hc]

/-- The R93 window repair is still short by over 0.00674208 in this
projection, even if all coordinates omitted from room are subsequently changed. -/
theorem reject_window :
    room A93N11.adjusted Model92.corrected < -0.006742080557385342 := by
  norm_num [room,A93N11.adjusted,Mixed92.costs,A92N20.repair,B90N20.witness,
    Model92.corrected,B90N20.sample]

theorem reject_family (f g : ℝ) :
    room (A92N20.repair f g) Model92.corrected < -0.006742080557385342 := by
  norm_num [room,A92N20.repair,B90N20.witness,Model92.corrected,B90N20.sample]

/-- The high receipt level in A93N14 imposes a strict, larger minimum
on the very same room. This form is unconditional, with the gap retained. -/
theorem cross (hn : threshold ≤ N) (he : Even N) :
    6675 * (collected N + 0.04 * countPairs N) + 3736 * unmarked N +
      10411 * 0.0115 * Fine66.cube N 2 <
    6675 * 0.50592432623296232925 * H N + 3736 * space N +
      6675 * 0.178 * gap N := by
  linarith only [adjoint hn he,upper hn he]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    collected N < 0.499471863734522371 * H N ∨
    0.011649734390501412 * H N + unmarked N +
      (10411/3736) * 0.0115 * Fine66.cube N 2 +
      (267/3736) * (countPairs N - 0.32432058 * H N) < space N := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  right
  exact or_iff_not_imp_left.mpr fun hc ↦ by
    linarith only [cross hn he,h,not_lt.mp hc,P13.hpos (above hn)]


/-- Interpolate the adjoint with the marked ledger to cancel the middle
slope 0.1485 exactly. Both coefficients of the two remainders are positive. -/
def credit (N : ℕ) :=
  unmarked N + A88N14.unusedError N + 0.356 * A78N17.plus00 N + A92N14.refund N +
  (10411/3736) * 0.0115 * Fine66.cube N 2 +
  (297/80 - 6675/3736) *
    (recovered N + 0.0115 * B89N19.cubes N (C86N19.outside N))

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  have h : 0 ≤ recovered N := sum_nonneg fun _ hp ↦ A92N04.spare_nn hn hp
  have hu : 0 ≤ unmarked N := sum_nonneg fun _ _ ↦ le_max_right _ _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hx : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold credit
  linarith only [h,hu,hc,hx,A88N14.unused_nn N,A78N17.plus_nonneg N,A92N14.refund_nn hn he]

theorem prefix_gain (hn : threshold ≤ N) (he : Even N) :
    0.000127033121672210 * H N ≤ A93N14.unspent N := by
  have h := (A92N10.exact_split N).1
  unfold Bill88.net at h
  unfold A93N14.unspent
  linarith only [h,A93N05.prefix_cut hn he]

def excess (N : ℕ) := collected N - 0.499471863734522371 * H N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.634836730049151955 * H N + (297/80) * excess N + credit N <
      bill N (survivor N) + 0.178 * (OffDiagonal.count N:ℝ) + 0.838825 * gap N := by
  have hm := A93N14.middle hn he
  unfold A93N14.net Bill88.net at hm
  have hb := buffer_floor hn he
  unfold external at hb
  unfold credit excess
  linarith only [hm,hb,adjoint hn he,charged hn he,prefix_gain hn he,
    B89N19.pair_floor hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    P13.hpos (above hn)]

/-- Removing the exceptional doubles, both pair moments and the actual
reserve leaves just the survivor count and the off-diagonal count. -/
theorem counts (hn : threshold ≤ N) (he : Even N) :
    0.569686730049151955 * H N + (297/80) * excess N + credit N +
      28/69 * A92N10.paid N <
      0.15 * (survivor N).card + 0.178 * (OffDiagonal.count N:ℝ) + 0.838825 * gap N := by
  have h := A92N10.signed hn he
  unfold Bill88.net at h
  linarith only [h,joint hn he]

/-- Every overlap payment is retained once, including the local positive parts. -/
def obstruction (N : ℕ) :=
  0.15 * (survivor N).card +
  0.089 * (A90N09.Joint.mass N * (B90N09.box N).card - Overlap93.recovered N) -
  (0.178 * (A93N10.hits N).card + 0.089 * (A93N10.singles N).card +
    (297/80) * excess N + credit N + 28/69 * A92N10.paid N)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    0.569686730049151954 * H N < obstruction N + 0.838825 * gap N := by
  unfold obstruction
  linarith only [counts hn he,Overlap93.bound hn he,A93N10.exact_mass hn,
    A93N10.lost_bound hn,P13.hpos (above hn)]

theorem quantitative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.569686730049151954 * H N - obstruction N) / 0.838825 < (D b170 N:ℝ) := by
  have h := combined hn he
  have k : (0.569686730049151954 * H N - obstruction N) / 0.838825 < gap N := by
    apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.838825)).mpr
    linarith only [h]
  unfold gap at k
  linarith only [k]

theorem high_counts (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    collected N < 0.499471863734522371 * H N ∨
    0.569686730049151955 * H N <
      0.15 * (survivor N).card + 0.178 * (OffDiagonal.count N:ℝ) := by
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  right
  apply or_iff_not_imp_left.mpr
  intro hc
  have hp := (le_max_right _ _).trans (A92N10.paid_lower N)
  have hx : 0 ≤ excess N := sub_nonneg.mpr (not_lt.mp hc)
  linarith only [h,hp,hx,counts hn he,credit_nn hn he]

/- Reopen both R93 bills at the same N. The late incidence and exterior
cubic survive the cancellation of mixed pairs. -/
open private Article169.A93N04.improved from A93N04

theorem recovery (hn : threshold ≤ N) (he : Even N) :
    0.002746327422474156 * H N + 0.0115 * Fine66.cube N 2 ≤
    recovered N + 0.0115 * B89N19.cubes N (C86N19.outside N) +
      0.047584 * A88N02.mixedPairs N := by
  have h := sum_le_sum (s:=free N) fun _ hp ↦ A93N04.row Article169.A93N04.improved hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at h
  push_cast at h
  have hf : free N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hc : B89N19.cubes N (C86N19.outside N) +
      (∑ p ∈ free N, ((BQ16.countAt N p 2).choose 3:ℝ)) = Fine66.cube N 2 :=
    sum_sdiff (f:=fun p ↦ ((BQ16.countAt N p 2).choose 3:ℝ)) hf
  unfold A88N02.mixedPairs recovered
  linarith only [h,hc,B90N14.incidence hn he,B89N08.collected_lower hn he]

theorem risk_margin (hn : threshold ≤ N) (he : Even N) :
    0.010328235740672256 * H N + 6.06374208 * Fine66.cube N 2 +
      13.164375312 * B89N19.cubes N (C86N19.outside N) <
    A93N14.risk N + 524.145002944 * gap N := by
  have hc : 81 * collected N + 1.77536 * A88N02.mixedPairs N +
      81 * 0.0115 * B89N19.cubes N (C86N19.outside N) <
      28.112590105660695191010 * H N + 80 * A93N14.gross N + 161 * 0.178 * gap N := by
    have h := A93N14.steep hn he
    unfold Bill88.net at h
    unfold A93N14.gross
    linarith only [charged hn he,A93N14.reserve hn he,h]
  unfold A93N14.risk
  linarith only [hc,charged hn he,A93N14.middle hn he,recovery hn he,P13.hpos (above hn)]

theorem risk_test (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      0.010328235740672256 * H N < A93N14.risk N := by
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hx : 0 ≤ B89N19.cubes N (C86N19.outside N) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases lt_or_ge 0 (gap N) with h|h
  · exact .inl (sub_pos.mp h)
  exact .inr (by linarith only [h,hc,hx,risk_margin hn he])

#print axioms quantitative
#print axioms high_counts
#print axioms high
#print axioms room_nonneg
#print axioms reject_window
#print axioms risk_test
end Article169.A94N14
