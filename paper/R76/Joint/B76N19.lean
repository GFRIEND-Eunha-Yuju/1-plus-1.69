import A76N06
import Next75A19
import Side75A15

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.B76N19
open Finset Filter Tables Sift Angle Pricing Charge55 BQ16 A76N06
open R66A20 (word)
open private Article169.R66A20.cost Article169.R66A20.stripCode from R66A20
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.incl Article169.BQ12.counts from Route60.Q12
open private Article169.Next75A10.encode from Next75A10
open private Article169.A76N06.unitsDue Article169.A76N06.point from A76N06
variable {N p : ℕ}

private def test (t : List ℕ) : Bool :=
  let s := t.filter (· < 14)
  let v := Article169.BG12.fast s
  let m := Duo55.hits s
  if m < 3 then true else
  decide (max v 0 + (if t.length = 5 ∧ 0 < v then 15849054 else 0) +
    28528299 * (m.choose 3 : ℤ) ≤ (Article169.A76N06.unitsDue s : ℤ))

private def Checked (k : ℕ) :=
  (X01.enum Article169.R66A20.cost k 1000000 0).all test = true

set_option maxHeartbeats 1200000000 in
private theorem check5 : Checked 5 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check6 : Checked 6 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check7 : Checked 7 := by unfold Checked; decide +kernel

open private Article169.BN16.length_le from Route58.N16
open private Article169.BQ16.side_eq from Route60.Q16

def mass (N p : ℕ) : ℝ := ((Base60.h N p).choose 3 : ℝ)

private theorem inside (h : p ∈ rows N) :
    V17.positive N (N-p) + bonus N p + 2.8528299 * mass N p ≤ due N p := by
  have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
  by_cases hb : Base60.h N p < 3
  · simpa only [mass,Nat.choose_eq_zero_of_lt hb,Nat.cast_zero,mul_zero,add_zero] using
      (show V17.positive N (N-p) + bonus N p ≤ due N p from Article169.A76N06.point h)

  obtain ⟨hp,hk⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hc : Checked (N-p).primeFactorsList.length := by
    rcases (show (N-p).primeFactorsList.length = 5 ∨ (N-p).primeFactorsList.length = 6 ∨
      (N-p).primeFactorsList.length = 7 by omega) with e|e|e
    · rw [e]; exact check5
    · rw [e]; exact check6
    · rw [e]; exact check7
  have ht := List.all_eq_true.mp hc _ (Article169.Next75A10.encode hp rfl)
  simp only [test,Article169.R66A20.stripCode,List.length_map,(X08.budget hp).1] at ht
  have hb' : ¬ Duo55.hits (word N p) < 3 := by rw [hh]; exact hb
  change (if Duo55.hits (word N p) < 3 then true else decide
    (max (Article169.BG12.fast (word N p)) 0 +
    (if (N-p).primeFactorsList.length = 5 ∧ 0 < Article169.BG12.fast (word N p)
    then 15849054 else 0) + 28528299 * ((Duo55.hits (word N p)).choose 3 : ℤ)
      ≤ (Article169.A76N06.unitsDue (word N p) : ℤ))) = true at ht
  rw [ite_eq_right hb',decide_eq_true_eq,hh] at ht
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have h16 : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hw : W N (N-p) ≤ (Article169.BG12.fast (word N p) : ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hp).2.1,V20.units_low]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Article169.BP12.envelope hs h16)
      (by norm_num)
  have ha := (Int.cast_le (R := ℝ)).mpr ht
  rw [Int.cast_add,Int.cast_add,Int.cast_max] at ha
  push_cast [apply_ite] at ha
  have hu' := le_max_left (Article169.BG12.fast (word N p) : ℝ) 0
  have hz := le_max_right (Article169.BG12.fast (word N p) : ℝ) 0
  unfold V17.positive bonus due mass
  by_cases hv : 0 < W N (N-p)
  · have hx : 0 < Article169.BG12.fast (word N p) := by
      exact_mod_cast (show (0:ℝ) < Article169.BG12.fast (word N p) by linarith only [hv,hw])
    rw [max_eq_left hv.le]
    by_cases he : (N-p).primeFactorsList.length = 5 <;>
      simp only [he,hx,hv,and_self,false_and,ite_true,ite_false] at ha ⊢ <;>
      linarith only [ha,hu',hw]
  · rw [max_eq_right (le_of_not_gt hv),ite_eq_right (fun h ↦ hv h.2)]
    split at ha <;> linarith only [ha,hz]

private theorem cap (hp : p ∈ V20.survivors N) : Base60.h N p ≤ 11 :=
  (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)

private theorem base (_hp : p ∈ V20.survivors N) :
    4.7547165 * ((Base60.h N p).choose 2:ℝ) ≤ due N p := by
  have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
  have h : 47547165 * (Base60.h N p).choose 2 ≤ Article169.A76N06.unitsDue (word N p) := by
    rw [Article169.A76N06.unitsDue,hh]
    omega
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hr
  unfold due
  linarith only [hr]

def outside (N : ℕ) := ∑ p ∈ V20.survivors N \ rows N, mass N p

theorem unused_lower (hn : threshold ≤ N) :
    1.5849055 * outside N + 4.7547165 * Side75A15.activeHits N ≤ unused N := by
  have hs : Side75A15.positiveMarked N ⊆ V20.survivors N \ rows N := by
    intro p hp
    have h := (mem_filter.mp hp).1
    have hl := (mem_filter.mp (BQ19.positive_subset N h)).2
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp (mem_filter.mp h).1).1).1, ?_⟩
    intro hr
    have := (mem_Ico.mp (mem_filter.mp hr).2).1
    omega
  have heq : ((V20.survivors N \ rows N).filter fun p ↦ p ∈ Side75A15.positiveMarked N) =
      Side75A15.positiveMarked N := by
    ext p
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨hs h,h⟩⟩
  unfold unused
  rw [Side75A15.active_count hn, ← heq, ← sum_boole, outside, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ le_trans ?_ (base (mem_sdiff.mp hp).1)
  unfold mass
  split
  · rename_i hm
    obtain ⟨hx,hy⟩ := mem_filter.mp hm
    have hz : Base60.a N p = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
    have h1 := Side75A15.positive_at_most_one hn hx
    have h2 := BQ07.a_add_b (mem_sdiff.mp hp).1
    rw [show Base60.h N p = 2 by omega]
    norm_num [Nat.choose]
  · have h := cap (mem_sdiff.mp hp).1
    generalize Base60.h N p = k at h ⊢
    interval_cases k <;> norm_num [Nat.choose]

private theorem cubic : ∀ a b : Fin 12, a.val + b.val ≤ 11 →
    a.val.choose 3 + a.val.choose 2 * b.val + a.val * b.val.choose 2 ≤
      (a.val + b.val).choose 3 := by decide +kernel

theorem mass_lower (hn : threshold ≤ N) (he : Even N) :
    0.021792018511937 * H N - 9 * totalErr N ≤ ∑ p ∈ V20.survivors N, mass N p := by
  refine le_trans (b := Base58.triples N + Base60.missed N + Fine66.tri N 0 1) ?_ ?_
  · linarith only [R71A13.triples hn he,R71A12.mixed_lower hn he,Next75A19.mixed_lower hn he]
  rw [Base58.triples,Base60.missed,Fine66.tri,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have ht := cap hp
  have h := BQ07.a_add_b hp
  have h1 : countAt N p 1 ≤ Base60.b N p := by
    rw [Article169.BQ16.side_eq hp]
    omega
  have hc := cubic ⟨Base60.a N p,by omega⟩ ⟨Base60.b N p,by omega⟩ (by dsimp; omega)
  dsimp only at hc
  rw [h] at hc
  have hm := Nat.mul_le_mul_left (Base60.a N p) (Nat.choose_le_choose 2 h1)
  have hx := (Nat.cast_le (α := ℝ)).mpr ((Nat.add_le_add_left hm _).trans hc)
  push_cast at hx
  exact hx

def kept (N : ℕ) := unused N - 1.5849055 * outside N

theorem kept_lower (hn : threshold ≤ N) :
    4.7547165 * Side75A15.activeHits N ≤ kept N := by
  unfold kept
  linarith only [unused_lower hn]

theorem ranks_improved (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + kept N +
      1.2679244 * (∑ p ∈ rows N, mass N p) ≤
      18.63792571001 * H N + 407.4245307 * totalErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  have hi : (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N +
      2.8528299 * (∑ p ∈ rows N, mass N p) ≤ ∑ p ∈ rows N, due N p := by
    unfold reduced
    rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
      (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
    change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + _ ≤ _
    rw [refund,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    rw [← add_assoc,V17.residual_add_min]
    exact inside hp
  have hb := A76N06.budget hn he
  have hm := mass_lower hn he
  rw [← sum_sdiff hs] at hb hm
  unfold kept unused outside
  linarith only [hb,hm,hi,P13.hpos (above hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + refund N + kept N + R70A11.refund N +
      1.2679244 * (∑ p ∈ rows N, mass N p) ≤
      19.98492417678 * H N + 412.1792475 * totalErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low
  linarith only [ranks_improved hn he,R70A11.all_fees hn he]

open private Article169.R66A13.hits from R66A13

/-- The marked singleton contribution not collected here is located
exactly in the complementary singleton incidence of Side75A15. -/
theorem unused_mixed (hn : threshold ≤ N) (he : Even N) :
    1.5849055 * outside N + 4.7547165 * (0.349504333776 * H N +
      BQ14.correction N - 9 * totalErr N - 22 * (H N / 10^150)) ≤
      unused N + 4.7547165 * Side75A15.unusedHits N := by
  linarith only [unused_lower hn,Side75A15.split_hits N,Article169.R66A13.hits hn he]

theorem high_marked (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + refund N + 4.7547165 * ((Side75A15.positiveMarked N).card : ℝ) +
      R70A11.refund N ≤ 19.98492417678 * H N + 412.1792475 * totalErr N := by
  have hm : 0 ≤ ∑ p ∈ rows N, mass N p :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hk := kept_lower hn
  rw [Side75A15.active_count hn] at hk
  linarith only [high hn he,hk,hm]

#print axioms high
#print axioms high_marked
#print axioms unused_mixed
end Article169.B76N19
