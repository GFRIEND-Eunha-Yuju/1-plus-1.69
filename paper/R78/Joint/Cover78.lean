import Net78
import A78N13

/-! A quantitative alternative away from short representations. A strict
positive lower bound holds after paying every row of rank at least five.
The remaining rows are disjoint from the target and must still be bounded. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Cover78
open Finset Sift BQ16 Tables Base57 Charge55 Filter Balance78
open private Article169.BQ12.incl from Route60.Q12
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A78N13.main_bounds Article169.A78N13.nn
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.debit
  Article169.A78N13.pair_debits Article169.A78N13.cube2_local
  Article169.A78N13.codeErr Article169.A78N13.code_nn Article169.A78N13.triple_debits
  Article169.A78N13.joint from A78N13
open private Article169.A77N04.tailFee Article169.A77N04.tail_nn from A77N04
variable {N p : ℕ}

theorem upper (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.033186046309568886 * H N + 0.084500000000000845 * R70A12.markedErr N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have ht := Article169.A78N13.triple_debits N
  have ha := Article169.A78N13.code_nn N 3
  have hb := Article169.A78N13.code_nn N 2
  have hc := Article169.A78N13.code_nn N 1
  have hd := Article169.A78N13.code_nn N 0
  unfold Article169.A78N13.codeErr at ht ha hb hc hd
  rw [spent_eq]
  linarith only [h1,h2,h3,Article169.A78N13.pair_debits N,Article169.A78N13.cube2_local hn he,
    ht,ha,hb,hc,hd,Article169.A78N13.joint hn he,P13.hpos (above hn),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),
    Article169.A78N13.nn N (Article169.A78N13.same N 2)]

theorem geometry (hn : threshold ≤ N) (hp : p ∈ rows N) :
    p ∈ primes N ∧ Squarefree (N-p) ∧ ¬ Two (N-p) ∧
    ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) ∧
    (∀ r ∈ (N-p).primeFactors, 0.105 ≤ V04.size N r) ∧
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 3 + Base60.b N p ∧
    countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 1 := by
  have ⟨hb,hk⟩ := labels hn hp
  obtain ⟨hf,ht⟩ := mem_filter.mp hp
  have hcap := raw_cap hn hf
  have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  unfold Balance78.weight at ht
  have hr := BG09.score_rank (Support77.clean hn hf)
  obtain ⟨hl,hz⟩ := mem_filter.mp hf
  obtain ⟨hc,hrough,hn2⟩ := mem_filter.mp hl
  have hs := Article169.BQ12.incl hn hl
  have hlow := (Pricing.live_rank hn hl).1
  refine ⟨(mem_sdiff.mp hc).1,(Exceptions.conditions hc hrough).2.2.2.2,hn2,
      by omega,?_,hb,?_,?_⟩
  · intro r h
    by_contra! hbad
    have he : level N r = 0 := (Q01.level_zero_iff N r).mpr
      (show V04.size N r < 21/200 by linarith only [hbad])
    have hm : 0 ∈ V20.low N (N-p) := by
      rw [V20.low,List.mem_filter,marks,List.mem_insertionSort]
      exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
        (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
          Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
    have h0 : (V20.low N (N-p)).count 0 = 0 := (BN01.band_card hs (by decide : 0 < 16)).symm.trans hz
    exact (List.count_pos_iff.mpr hm).ne' h0
  · by_contra! ha
    have h4 : (4:ℝ) ≤ (N-p).primeFactorsList.length := by
      exact_mod_cast (show 4 ≤ (N-p).primeFactorsList.length by omega)
    rw [Article169.BQ16.side_eq hs] at ha
    have hu := Exact78.side_cap N p
    rw [show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega] at hu
    unfold Exact78.raw at ht
    push_cast at hu
    linarith only [hr,hu,h4,ht,hfee]
  · by_contra! ha
    have hi : (2:ℝ) ≤ (countAt N p 3:ℝ) + countAt N p 4 + countAt N p 5 +
        countAt N p 6 + countAt N p 7 := by
      exact_mod_cast (show 2 ≤ countAt N p 3 + countAt N p 4 + countAt N p 5 +
        countAt N p 6 + countAt N p 7 by omega)
    unfold Clip76.tail at hcap
    linarith only [hi,hcap,ht,hfee,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 6)]

theorem disjoint (hn : threshold ≤ N) : Disjoint (Reduced77.target N) (rows N) := by
  refine disjoint_left.mpr fun p hp hu ↦ ?_
  have h := (geometry hn hu).2.2.1
  rcases (mem_filter.mp hp).2 with hpr|⟨r,q,hr,hq,ho,he,_⟩
  · exact h (Or.inl hpr)
  exact h (Or.inr ⟨r,q,hr,hq,ho,he⟩)

def net (N : ℕ) := (500/89) * (charge N - rebate N) - 2 * A78N17.plus00 N

theorem other (hn : threshold ≤ N) (he : Even N) :
    5.32854206061723927 * H N + 5.53573939858681188 * (H N / Real.log N) -
      4.475 * totalErr N - net N - (OffDiagonal.count N:ℝ) <
      ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold net
  linarith only [Reduced77.split hn,Exact78.book hn,Net78.lower hn he,R71A10.explicit_sharp hn he,
    separate hn,upper hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A77N09.gain N - net N < ((Reduced77.other N).card:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [other hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem support : ∀ᶠ N : ℕ in atTop, Even N →
    0.07510365193186996 * H N + A77N09.gain N <
      (((Reduced77.other N ∪ rows N).card):ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,eventual] with N hn h he
  have hs : Disjoint (Reduced77.other N) (rows N) := (disjoint hn).mono_left sdiff_subset
  rw [card_union_of_disjoint hs,Nat.cast_add]
  have hb := h he
  unfold net at hb
  have hi : 0 ≤ ∑ p ∈ rows N, Balance78.fee N p := sum_nonneg fun _ _ ↦ by unfold Balance78.fee; positivity
  have ht : 0 ≤ ∑ p ∈ rows N, Clip76.tail N p := sum_nonneg fun _ _ ↦ by unfold Clip76.tail; positivity
  linarith only [hb,hi,ht,charge_cap hn,rebate_nonneg N,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms support
end Article169.Cover78
