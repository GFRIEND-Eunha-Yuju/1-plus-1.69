import Close76

/-! Combine the nonanchored set with the negative part of the score before
taking moments. The 02 coefficient vanishes. Keep payments exceeding the
two band endpoints on the actual long complements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A77N18
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N04.no_anchor from B76N04
open private Article169.A76N18.counts Article169.A76N18.pairCost
  Article169.A76N18.cross_upper Article169.A76N18.diag_upper
  Article169.A76N18.base_nn from A76N18
variable {N p : ℕ}

def poly (k x y : ℕ) : ℤ :=
  345 * (k:ℤ) + 4800 * ((x:ℤ)+y) + 5340 * k.choose 2 +
  450 * (k:ℤ) * x + 360 * x.choose 2 - 90 * (x:ℤ)*y - 540 * y.choose 2 -
  5340 * k.choose 3 - 450 * (x:ℤ) * k.choose 2 - 360 * (k:ℤ) * x.choose 2 -
  5070 * x.choose 3 - 4620 * (y:ℤ) * x.choose 2 - 4170 * (x:ℤ) * y.choose 2 -
  3720 * y.choose 3

theorem certificate : ∀ k x y : Fin 12, k.val + x.val + y.val ≤ 11 →
    poly k.val x.val y.val ≤ max (0:ℤ)
      (5685 * (k.val:ℤ) + 5250 * x.val + 4800 * y.val - 5340) +
      4800 * (if k.val = 0 ∧ 1 ≤ x.val+y.val ∧ x.val+y.val ≤ 2 then 1 else 0) := by
  decide +kernel

def baseline (N p : ℕ) : ℝ :=
  max 0 (0.175 * countAt N p 1 + 0.16 * countAt N p 2 - 0.178)

def gain (N p : ℕ) := max 0 (-score N p) - baseline N p
def credit (N : ℕ) := ∑ p ∈ A76N18.long N, gain N p
def debit (N p : ℕ) := (0.16 - gain N p) / 0.178
def net (N : ℕ) := ∑ p ∈ A76N18.long N, debit N p

theorem net_eq (N : ℕ) :
    net N = (80/89) * (A76N18.long N).card - (500/89) * credit N := by
  rw [net,credit]
  simp only [debit,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

private theorem tail_nn (N p : ℕ) : 0 ≤ Clip76.tail N p := by unfold Clip76.tail; positivity

theorem gain_nonneg (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : 0 ≤ gain N p := by
  unfold gain baseline score
  refine sub_nonneg.mpr (max_le_max le_rfl ?_)
  linarith only [Clip76.payment hn hp,tail_nn N p,Nat.cast_nonneg (α := ℝ) (countAt N p 0)]

theorem credit_nonneg (hn : threshold ≤ N) : 0 ≤ credit N :=
  sum_nonneg fun _ hp => gain_nonneg hn (B76N18.support hp).1

private def floorPay (N p : ℕ) : ℝ :=
  max 0 (0.1895 * countAt N p 0 + 0.175 * countAt N p 1 + 0.16 * countAt N p 2 - 0.178)

private theorem pay (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    floorPay N p + (1/2:ℝ) * (countAt N p 0:ℝ) * Clip76.tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) + B76N04.extra N p +
      (if p ∈ A76N18.long N then gain N p else 0) ≤ max 0 (-score N p) := by
  by_cases hz : countAt N p 0 = 0
  · have h : floorPay N p = baseline N p := by simp [floorPay,baseline,hz]
    rw [h,Article169.B76N04.no_anchor hz,hz]
    simp only [show (0:ℕ).choose 3 = 0 by decide,Nat.cast_zero,mul_zero,zero_mul,add_zero,sub_zero]
    split
    · unfold gain; linarith
    · rw [add_zero]; exact sub_nonneg.mp (gain_nonneg hn hp)
  have ho : p ∉ A76N18.long N := fun hl => hz (B76N18.support hl).2.1
  have h1 : 1 ≤ (countAt N p 0:ℝ) := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
  have hc := Clip76.charge hp
  rw [ite_eq_right hz] at hc
  have hu : 0 ≤ 0.1895 * (countAt N p 0:ℝ) + 0.175 * countAt N p 1 + 0.16 * countAt N p 2 - 0.178 := by
    linarith only [h1,Nat.cast_nonneg (α := ℝ) (countAt N p 1),Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
  rw [ite_eq_right ho,floorPay,max_eq_right hu]
  refine le_trans ?_ (le_max_right _ _)
  unfold score
  linarith only [hc,B76N04.payment hn hp]

theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (poly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
      (1/2:ℝ) * (countAt N p 0:ℝ) * Clip76.tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) + B76N04.extra N p +
      (if p ∈ A76N18.long N then gain N p else 0) ≤
      max 0 (-score N p) + 0.16 * (if p ∈ A76N18.narrow N then (1:ℝ) else 0) := by
  have hb := Clip76.cap hp
  have hx := certificate ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_add,Int.cast_max] at h
  push_cast at h
  have hiff : p ∈ A76N18.narrow N ↔ countAt N p 0 = 0 ∧ 1 ≤ countAt N p 1 + countAt N p 2 ∧
      countAt N p 1 + countAt N p 2 ≤ 2 := by
    rw [A76N18.narrow,mem_filter,Article169.BQ16.side_eq hp,and_iff_right hp]
    rfl
  simp only [← hiff] at h
  have hm : max (0:ℝ) (5685 * (countAt N p 0:ℝ) + 5250 * countAt N p 1 +
      4800 * countAt N p 2 - 5340) = 30000 * floorPay N p := by
    unfold floorPay
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 30000),mul_zero]
    congr 1
    ring
  linarith only [pay hn hp,h,hm]

/-- The complete incidence formula, with no charge for the mixed 02 pair. -/
theorem moments (hn : threshold ≤ N) :
    (345 * J12a.bandCount N 0 + 4800 * (J12a.bandCount N 1 + J12a.bandCount N 2) +
      5340 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      450 * cross N 0 1 + 360 * diag N 1 - 90 * cross N 1 2 - 540 * diag N 2 -
      5340 * Base58.triples N - 450 * Fine66.tri N 1 0 - 360 * Fine66.tri N 0 1 -
      5070 * Fine66.cube N 1 - 4620 * Fine66.tri N 2 1 - 4170 * Fine66.tri N 1 2 -
      3720 * BP12.third N (J12a.band N 2)) / 30000 +
    (0.15175 * block N 3 + 0.14275 * block N 4 +
      0.12775 * block N 5 + 0.11075 * block N 6 + 0.0991875 * block N 7) / 2 -
    0.379375 * Base58.triples N + B76N04.anchorExtra N + credit N ≤
      Clip76.refund N + 0.16 * ((A76N18.narrow N).card:ℝ) := by
  have hl : A76N18.long N ⊆ V20.survivors N := fun _ hp => (B76N18.support hp).1
  have hc : credit N =
      ∑ p ∈ V20.survivors N, if p ∈ A76N18.long N then gain N p else 0 := by
    rw [← sum_filter,show (V20.survivors N).filter (· ∈ A76N18.long N) = A76N18.long N by
      ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hl h)]]
    rfl
  have hd : ((A76N18.narrow N).card:ℝ) =
      ∑ p ∈ V20.survivors N, if p ∈ A76N18.narrow N then (1:ℝ) else 0 := by
    have hs : A76N18.narrow N ⊆ V20.survivors N := filter_subset _ _
    rw [sum_boole,show (V20.survivors N).filter (· ∈ A76N18.narrow N) = A76N18.narrow N by
      ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hs h)]]
  rw [hc,hd,Article169.A76N18.counts,Article169.A76N18.counts,Article169.A76N18.counts,
    BQ13.block_hits N (by decide : 3 ≠ 0), BQ13.block_hits N (by decide : 4 ≠ 0),
    BQ13.block_hits N (by decide : 5 ≠ 0), BQ13.block_hits N (by decide : 6 ≠ 0),
    BQ13.block_hits N (by decide : 7 ≠ 0)]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,BP12.third,
    B76N04.anchorExtra,Clip76.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_le_sum fun p hp => ?_
  have h := point hn hp
  unfold poly Clip76.tail at h
  push_cast at h
  simp only [Base60.a,start,countAt] at h ⊢
  linarith only [h]

open Next75A17 (pairErr tripleErr)
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.price00
  Article169.Next75A17.pair11 from Next75A17
open private Article169.B76N17.improvedRate Article169.B76N17.lower from B76N17
open private Article169.Side75A17.tri01_local Article169.Side75A17.tri10_local
  Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri21_local from Side75A17
open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open private Article169.Shared76.pairs from Shared76
local notation "fee₀" => Article169.Next75A17.fee
local notation "loss₀" => Article169.R70A16.loss

private theorem pairs (N : ℕ) :
    (5340 * fee₀ N 0 + 450 * fee₀ N 1 + 360 * fee₀ N 2) / 30000 +
    (0.14275 * fee₀ N 14 + 0.12775 * fee₀ N 15 + 0.11075 * fee₀ N 16 +
      0.0991875 * fee₀ N 17) / 2 ≤ 0.178 * pairErr N := by
  have hf (k : ℕ) : 0 ≤ fee₀ N k := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Article169.Shared76.pairs N,hf 1,hf 2,hf 4,hf 5,hf 8]

private theorem triples (N : ℕ) :
    450 * loss₀ N (fun k => k = 9) + 360 * loss₀ N (fun k => k = 6) +
    5070 * loss₀ N (fun k => k = 3) + 4620 * loss₀ N (fun k => k = 2) +
    4170 * loss₀ N (fun k => k = 1) ≤ 5070 * tripleErr N := by
  simp only [Article169.R70A16.loss,tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  simp only [ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 6 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 1 by omega)]
  linarith only [hx]

local notation "pc" => Article169.A76N18.pairCost
private theorem pair_cost (hn : threshold ≤ N) (he : Even N) :
    90 * cross N 1 2 + 540 * diag N 2 ≤
      (90 * 0.248850144584 + 540 * 0.121129273383) * H N + 1890 * totalErr N := by
  have n : 12.902353 * (90 * pc 1 2 + 540 * (pc 2 2 / 2)) ≤
      (90 * 0.248850144584 + 540 * 0.121129273383:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr n
  push_cast at hc
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [hb,mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.diag_upper hn he (by decide : 2 < 3)]

/-- Price only after the overlap and the clipped score have been added. -/
theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.62523283606378791 * H N + 0.62022764686713994 * (H N / Real.log N) -
      1.622625 * totalErr N - 0.029467798085293 * R70A12.markedErr N -
      0.178 * pairErr N - 0.169 * tripleErr N - 0.557375 * Base58.triples N +
      credit N < Clip76.refund N + 0.16 * ((A76N18.narrow N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  have h1 := A76N18.label1 hn he
  have h2 := A76N18.label2 hn he
  unfold BE11.base at ha hg h1 h2
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Article169.B76N17.lower hn he (by decide : 4 ≤ 4) (by decide)
  have h5 := Article169.B76N17.lower hn he (by decide : 4 ≤ 5) (by decide)
  have h6 := Article169.B76N17.lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := Article169.B76N17.lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [Article169.B76N17.improvedRate,Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      fee₀ N 0 ≤ ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  linarith only [hp,hm,div_nonneg hp.le (Real.log_natCast_nonneg N),moments hn,ha,hg,h1,h2,
    h3,h4,h5,h6,h7,h00,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair11 hn he,
    Article169.Side75A17.tri01_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri21_local hn he,
    Article169.Side75A17.tri12_local hn he,BP12.pure hn he,pair_cost hn he,pairs N,triples N]

open A76N18 in
private theorem split (hn : threshold ≤ N) :
    ((narrow N).card:ℝ) ≤ (A76N18.short N).card + ((long N).card:ℝ) + 2 * (H N / 10^150) := by
  have hs : narrow N ⊆ A76N18.clean N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hc⟩)
  have h : (narrow N).card ≤ (A76N18.clean N).card + (V20.survivors N \ Base57.clean N).card :=
    (card_le_card hs).trans (card_union_le _ _)
  have hu : (A76N18.clean N).card ≤ (A76N18.short N).card + (long N).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    rcases lt_or_ge (N-p).primeFactorsList.length 3 with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hi⟩)
  have hv : ((narrow N).card:ℝ) ≤ (A76N18.short N).card + ((long N).card:ℝ) +
      ((V20.survivors N \ Base57.clean N).card:ℝ) := by exact_mod_cast (show
        (narrow N).card ≤ (A76N18.short N).card + (long N).card +
          (V20.survivors N \ Base57.clean N).card by omega)
  exact hv.trans (add_le_add le_rfl (BN09.exceptional_card hn))

private theorem errors (hn : threshold ≤ N) (he : Even N) :
    0.178 * pairErr N + 0.169 * tripleErr N -
      (0.178 - 0.029467798085293) * R70A12.markedErr N ≤
      0.02946779808530 * totalErr N := by
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Next75A17.joint_error hn he,ht,hm,R70A12.marked_le N]

theorem joined (hn : threshold ≤ N) (he : Even N) :
    5.62840939798358 * H N + 5.61051169949068 * (H N / Real.log N) -
      57.497 * totalErr N - Short76.cost N - net N <
      Clip76.mass N + ((Band59.short N).card:ℝ) + (80/89) * (A76N18.short N).card := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  rw [net_eq,Clip76.mass,div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [lower hn he,errors hn he,split hn,Clip76.clean_sum hn,Clip76.signed hn he,
    Fusion76.before hn he,R71A10.explicit_sharp hn he,hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def bill (N : ℕ) := Short76.cost N + Clip76.burden N + net N

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.62840939798358 * H N + 5.61051169949068 * (H N / Real.log N) -
      57.497 * totalErr N - bill N < (D b170 N:ℝ) := by
  unfold bill
  linarith only [joined hn he,Clip76.combine hn]

theorem bill_le (hn : threshold ≤ N) : bill N ≤ Short76.combined N := by
  rw [bill,net_eq,Short76.combined]
  linarith only [credit_nonneg hn]

theorem uniform (hn : threshold ≤ N) (he : Even N) :
    5.1311666966050163 * H N + 5.61051169949068 * (H N / Real.log N) -
      64.294 * totalErr N - Short76.cost N - Clip76.burden N -
      0.710094 * ((A76N18.long N).card:ℝ) + (500/89) * credit N < (D b170 N:ℝ) := by
  have h := combined hn he
  rw [bill,net_eq] at h
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,B76N18.long_upper hn he,P13.hpos (above hn),ht]
#print axioms combined
#print axioms uniform

/-! Reprice the overlap at 0.1246. Both 12 and 22 now enter with
positive signs, so we use lower bounds and share all pair errors. -/
open private Article169.Next75A17.pair02 Article169.Next75A17.pair12
  Article169.Next75A17.pair22 from Next75A17
open private Article169.Side75A17.side_explicit_local
  Article169.Side75A17.tri20_local from Side75A17

def poly70 (k x y : ℕ) : ℤ :=
  345 * (k:ℤ) + 3738 * ((x:ℤ)+y) + 5340 * k.choose 2 +
  1512 * (k:ℤ) * x + 1062 * (k:ℤ) * y + 1422 * x.choose 2 + 972 * (x:ℤ)*y + 522 * y.choose 2 -
  5340 * k.choose 3 - 1512 * (x:ℤ) * k.choose 2 - 1062 * (y:ℤ) * k.choose 2 -
  450 * (k:ℤ) * x.choose 2 - 972 * (k:ℤ) * (x+y).choose 2 -
  5070 * x.choose 3 - 4620 * (y:ℤ) * x.choose 2 - 4170 * (x:ℤ) * y.choose 2 -
  3720 * y.choose 3

theorem certificate70 : ∀ k x y : Fin 12, k.val + x.val + y.val ≤ 11 →
    poly70 k.val x.val y.val ≤ max (0:ℤ)
      (5685 * (k.val:ℤ) + 5250 * x.val + 4800 * y.val - 5340) +
      3738 * (if k.val = 0 ∧ 1 ≤ x.val+y.val ∧ x.val+y.val ≤ 2 then 1 else 0) := by
  decide +kernel

theorem point70 (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (poly70 (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
      (1/2:ℝ) * (countAt N p 0:ℝ) * Clip76.tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) + B76N04.extra N p +
      (if p ∈ A76N18.long N then gain N p else 0) ≤
      max 0 (-score N p) + 0.1246 * (if p ∈ A76N18.narrow N then (1:ℝ) else 0) := by
  have hb := Clip76.cap hp
  have hx := certificate70 ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_add,Int.cast_max] at h
  push_cast at h
  have hiff : p ∈ A76N18.narrow N ↔ countAt N p 0 = 0 ∧ 1 ≤ countAt N p 1 + countAt N p 2 ∧
      countAt N p 1 + countAt N p 2 ≤ 2 := by
    rw [A76N18.narrow,mem_filter,Article169.BQ16.side_eq hp,and_iff_right hp]
    rfl
  simp only [← hiff] at h
  have hm : max (0:ℝ) (5685 * (countAt N p 0:ℝ) + 5250 * countAt N p 1 +
      4800 * countAt N p 2 - 5340) = 30000 * floorPay N p := by
    unfold floorPay
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 30000),mul_zero]
    congr 1
    ring
  linarith only [pay hn hp,h,hm]

theorem moments70 (hn : threshold ≤ N) :
    (345 * J12a.bandCount N 0 + 3738 * (J12a.bandCount N 1 + J12a.bandCount N 2) +
      5340 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      1512 * cross N 0 1 + 1062 * cross N 0 2 + 1422 * diag N 1 + 972 * cross N 1 2 + 522 * diag N 2 -
      5340 * Base58.triples N - 1512 * Fine66.tri N 1 0 - 1062 * Fine66.tri N 2 0 -
      450 * Fine66.tri N 0 1 - 972 * BQ14.sideTriples N -
      5070 * Fine66.cube N 1 - 4620 * Fine66.tri N 2 1 - 4170 * Fine66.tri N 1 2 -
      3720 * BP12.third N (J12a.band N 2)) / 30000 +
    (0.15175 * block N 3 + 0.14275 * block N 4 +
      0.12775 * block N 5 + 0.11075 * block N 6 + 0.0991875 * block N 7) / 2 -
    0.379375 * Base58.triples N + B76N04.anchorExtra N + credit N ≤
      Clip76.refund N + 0.1246 * ((A76N18.narrow N).card:ℝ) := by
  have hl : A76N18.long N ⊆ V20.survivors N := fun _ hp => (B76N18.support hp).1
  have hc : credit N =
      ∑ p ∈ V20.survivors N, if p ∈ A76N18.long N then gain N p else 0 := by
    rw [← sum_filter,show (V20.survivors N).filter (· ∈ A76N18.long N) = A76N18.long N by
      ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hl h)]]
    rfl
  have hd : ((A76N18.narrow N).card:ℝ) =
      ∑ p ∈ V20.survivors N, if p ∈ A76N18.narrow N then (1:ℝ) else 0 := by
    have hs : A76N18.narrow N ⊆ V20.survivors N := filter_subset _ _
    rw [sum_boole,show (V20.survivors N).filter (· ∈ A76N18.narrow N) = A76N18.narrow N by
      ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hs h)]]
  rw [hc,hd,Article169.A76N18.counts,Article169.A76N18.counts,Article169.A76N18.counts,
    BQ13.block_hits N (by decide : 3 ≠ 0), BQ13.block_hits N (by decide : 4 ≠ 0),
    BQ13.block_hits N (by decide : 5 ≠ 0), BQ13.block_hits N (by decide : 6 ≠ 0),
    BQ13.block_hits N (by decide : 7 ≠ 0)]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,BP12.third,BQ14.sideTriples,
    B76N04.anchorExtra,Clip76.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_le_sum fun p hp => ?_
  have h := point70 hn hp
  rw [Article169.BQ16.side_eq hp]
  unfold poly70 Clip76.tail at h
  push_cast at h
  simp only [Base60.a,start,countAt] at h ⊢
  linarith only [h]

private theorem pairs70 (N : ℕ) :
    (5340 * fee₀ N 0 + 1512 * fee₀ N 1 + 1062 * fee₀ N 4 + 1422 * fee₀ N 2 +
      972 * fee₀ N 5 + 522 * fee₀ N 8) / 30000 +
    (0.14275 * fee₀ N 14 + 0.12775 * fee₀ N 15 + 0.11075 * fee₀ N 16 +
      0.0991875 * fee₀ N 17) / 2 ≤ 0.178 * pairErr N := by
  have hf (k : ℕ) : 0 ≤ fee₀ N k := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Article169.Shared76.pairs N,hf 1,hf 2,hf 4,hf 5,hf 8]

private theorem triples70 (N : ℕ) :
    1512 * loss₀ N (fun k => k = 9) + 1062 * loss₀ N (fun k => k = 8) +
    450 * loss₀ N (fun k => k = 6) + 972 * loss₀ N (fun k => 4 ≤ k ∧ k ≤ 6) +
    5070 * loss₀ N (fun k => k = 3) + 4620 * loss₀ N (fun k => k = 2) +
    4170 * loss₀ N (fun k => k = 1) ≤ 5070 * tripleErr N := by
  simp only [Article169.R70A16.loss,tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  simp only [ite_eq_right (show ¬(4 ≤ k ∧ k ≤ 6) by omega),ite_eq_right (show k ≠ 8 by omega),
    ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 6 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 1 by omega)]
  linarith only [hx]

theorem lower70 (hn : threshold ≤ N) (he : Even N) :
    0.5371561265827396 * H N + 0.5292240600315366 * (H N / Real.log N) -
      1.347225 * totalErr N - 0.029467798085293 * R70A12.markedErr N -
      0.178 * pairErr N - 0.169 * tripleErr N - 0.557375 * Base58.triples N +
      credit N < Clip76.refund N + 0.1246 * ((A76N18.narrow N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  have h1 := A76N18.label1 hn he
  have h2 := A76N18.label2 hn he
  unfold BE11.base at ha hg h1 h2
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Article169.B76N17.lower hn he (by decide : 4 ≤ 4) (by decide)
  have h5 := Article169.B76N17.lower hn he (by decide : 4 ≤ 5) (by decide)
  have h6 := Article169.B76N17.lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := Article169.B76N17.lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [Article169.B76N17.improvedRate,Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      fee₀ N 0 ≤ ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  linarith only [hp,hm,div_nonneg hp.le (Real.log_natCast_nonneg N),moments70 hn,ha,hg,h1,h2,
    h3,h4,h5,h6,h7,h00,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair11 hn he,
    Article169.Next75A17.pair02 hn he,Article169.Next75A17.pair12 hn he,
    Article169.Next75A17.pair22 hn he,Article169.Side75A17.side_explicit_local hn he,
    Article169.Side75A17.tri20_local hn he,Article169.Side75A17.tri01_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri21_local hn he,
    Article169.Side75A17.tri12_local hn he,BP12.pure hn he,pairs70 N,triples70 N]


def bill70 (N : ℕ) := Short76.cost N + Clip76.burden N +
  0.7 * ((A76N18.long N).card:ℝ) - (500/89) * credit N

theorem combined70 (hn : threshold ≤ N) (he : Even N) :
    5.13359642337094 * H N + 5.09925559367268 * (H N / Real.log N) -
      55.95 * totalErr N - bill70 N + (80/89 - 0.7) * ((A76N18.short N).card:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hu := Clip76.combine hn
  rw [Clip76.mass,div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num] at hu
  unfold bill70
  linarith only [lower70 hn he,errors hn he,split hn,Clip76.clean_sum hn,Clip76.signed hn he,
    Fusion76.before hn he,R71A10.explicit_sharp hn he,hp,ht,hu,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms combined70

/-! Pay off all complements of rank at least five. The only possible
shortfall is 0.0021 on a repeated label 1, absorbed by its pair bound.
The remaining support also excludes labels 3 and 4. -/

private theorem endpoints (hp : p ∈ A76N18.long N) :
    0.16 ≤ 0.175 * (countAt N p 1:ℝ) + 0.16 * countAt N p 2 ∧
    baseline N p ≤ 0.1699 + 0.0021 * ((countAt N p 1).choose 2:ℝ) := by
  obtain ⟨hv,_,h1,h2⟩ := B76N18.support hp
  rw [Article169.BQ16.side_eq hv] at h1 h2
  unfold baseline
  generalize countAt N p 1 = x at *
  generalize countAt N p 2 = y at *
  -- Expand the endpoints after the two counts have been fixed.
  have hx : x ≤ 2 := by omega
  have hy : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | norm_num [Nat.choose]

theorem tail_gain (hn : threshold ≤ N) (hp : p ∈ A76N18.long N) :
    Clip76.tail N p - 0.018 ≤ gain N p := by
  have h := Clip76.payment hn (B76N18.support hp).1
  have h1 := (endpoints hp).1
  have h2 := le_max_right (0:ℝ) (-score N p)
  unfold score at h2
  rw [gain,baseline,le_sub_iff_add_le,add_max,score]
  exact max_le (by linarith only [h,h1,h2,Nat.cast_nonneg (α := ℝ) (countAt N p 0)])
    (by linarith only [h,h2,Nat.cast_nonneg (α := ℝ) (countAt N p 0)])

theorem five (hp : p ∈ A76N18.long N) (hr : 5 ≤ (N-p).primeFactorsList.length) :
    0.1246 - gain N p ≤ 0.0021 * ((countAt N p 1).choose 2:ℝ) := by
  have hc : p ∈ Base57.clean N := (mem_inter.mp (mem_filter.mp hp).1).2
  have h : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hr
  unfold gain
  linarith only [h,BG09.score_rank hc,(endpoints hp).2,le_max_right (0:ℝ) (-score N p)]

def left (N : ℕ) := (A76N18.long N).filter fun p =>
  (N-p).primeFactorsList.length ≤ 4 ∧ gain N p < 0.1246

def rest (N : ℕ) := ∑ p ∈ left N, (0.1246 - gain N p) / 0.178

theorem support (hn : threshold ≤ N) (hp : p ∈ left N) :
    (N-p).primeFactorsList.length ∈ Icc 3 4 ∧ countAt N p 3 = 0 ∧ countAt N p 4 = 0 ∧
      countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 1 := by
  obtain ⟨hl,hr,hg⟩ := mem_filter.mp hp
  have h : Clip76.tail N p < 0.1426 := by linarith only [tail_gain hn hl,hg]
  have hrow : 0.14275 * ((countAt N p 3 + countAt N p 4:ℕ):ℝ) +
      0.0991875 * ((countAt N p 5 + countAt N p 6 + countAt N p 7:ℕ):ℝ) < 0.1426 := by
    push_cast
    unfold Clip76.tail at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 5),Nat.cast_nonneg (α := ℝ) (countAt N p 6)]
  generalize ex : countAt N p 3 + countAt N p 4 = x at hrow
  generalize ey : countAt N p 5 + countAt N p 6 + countAt N p 7 = y at hrow
  have hx : x < 1 := by exact_mod_cast (show (x:ℝ) < 1 by
    linarith only [hrow,Nat.cast_nonneg (α := ℝ) y])
  have hy : y < 2 := by exact_mod_cast (show (y:ℝ) < 2 by
    linarith only [hrow,Nat.cast_nonneg (α := ℝ) x])
  exact ⟨mem_Icc.mpr ⟨(mem_filter.mp hl).2,hr⟩,by omega,by omega,by omega⟩

theorem rest_upper (hn : threshold ≤ N) :
    rest N ≤ 0.7 * ((left N).card:ℝ) := by
  refine le_trans (sum_le_sum (g := fun _ => (0.7:ℝ)) fun p hp => ?_) ?_
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.178)]
    linarith only [gain_nonneg hn (B76N18.support (mem_filter.mp hp).1).1]
  rw [sum_const,nsmul_eq_mul,mul_comm]

private theorem reduce :
    0.7 * ((A76N18.long N).card:ℝ) - (500/89) * credit N ≤
      rest N + (21/1780) * diag N 1 := by
  have hs : A76N18.long N ⊆ V20.survivors N := fun _ hp => (B76N18.support hp).1
  have hd : (∑ p ∈ A76N18.long N, ((countAt N p 1).choose 2:ℝ)) ≤ diag N 1 :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num)))
  rw [rest,left,sum_filter,credit,mul_comm 0.7,← nsmul_eq_mul,← sum_const,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h0 := Nat.cast_nonneg (α := ℝ) ((countAt N p 1).choose 2)
  split
  · rw [div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
    linarith only [h0]
  · rename_i h
    by_cases hr : 5 ≤ (N-p).primeFactorsList.length
    · linarith only [five hp hr]
    have hg : 0.1246 ≤ gain N p := le_of_not_gt (fun hh => h ⟨by omega,hh⟩)
    linarith only [hg,h0]

private theorem diag1 (hn : threshold ≤ N) (he : Even N) :
    diag N 1 ≤ 0.128287915972038 * H N + 3 * totalErr N := by
  have n : 12.902353 * (pc 1 1 / 2) ≤ (0.128287915972038:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr n
  push_cast at hc
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [hb,mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    Article169.A76N18.diag_upper hn he (by decide : 1 < 3)]

theorem restricted (hn : threshold ≤ N) (he : Even N) :
    5.13208291424992 * H N + 5.09925559367268 * (H N / Real.log N) -
      55.986 * totalErr N - Short76.cost N - Clip76.burden N - rest N +
      (80/89 - 0.7) * ((A76N18.short N).card:ℝ) < (D b170 N:ℝ) := by
  have h := combined70 hn he
  unfold bill70 at h
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,reduce (N := N),diag1 hn he,P13.hpos (above hn),ht]

#print axioms support
#print axioms restricted
#print axioms rest_upper

/-- Only label 2 alone can leave a positive debit in the presence of label 5. -/
theorem five_support (hn : threshold ≤ N) (hp : p ∈ left N) (h5 : 1 ≤ countAt N p 5) :
    countAt N p 1 = 0 ∧ countAt N p 2 = 1 := by
  obtain ⟨hl,_,hg⟩ := mem_filter.mp hp
  obtain ⟨hv,_,h1,h2⟩ := B76N18.support hl
  rw [Article169.BQ16.side_eq hv] at h1 h2
  have ht : 0.12775 ≤ Clip76.tail N p := by
    have h5' : (1:ℝ) ≤ countAt N p 5 := by exact_mod_cast h5
    unfold Clip76.tail
    linarith only [h5',Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 4),Nat.cast_nonneg (α := ℝ) (countAt N p 6),
      Nat.cast_nonneg (α := ℝ) (countAt N p 7)]
  by_contra ho
  have hu : 0.175 ≤ 0.175 * (countAt N p 1:ℝ) + 0.16 * countAt N p 2 := by
    by_cases hx : 1 ≤ countAt N p 1
    · have hx' : (1:ℝ) ≤ countAt N p 1 := by exact_mod_cast hx
      linarith only [hx',Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
    have hy : (2:ℝ) ≤ countAt N p 2 := by exact_mod_cast (show 2 ≤ countAt N p 2 by omega)
    linarith only [hy,Nat.cast_nonneg (α := ℝ) (countAt N p 1)]
  have h := Clip76.payment hn hv
  have hi := le_max_right (0:ℝ) (-score N p)
  unfold gain baseline score at hg
  unfold score at hi
  rcases le_total (0:ℝ) (0.175 * (countAt N p 1:ℝ) + 0.16 * countAt N p 2 - 0.178)
    with he|he
  · rw [max_eq_right he] at hg
    linarith only [h,ht,hg,hi,Nat.cast_nonneg (α := ℝ) (countAt N p 0)]
  rw [max_eq_left he] at hg
  linarith only [hu,h,ht,hg,hi,Nat.cast_nonneg (α := ℝ) (countAt N p 0)]

def incidences (N i : ℕ) := ∑ p ∈ left N, (countAt N p i : ℝ)

theorem positioned (hn : threshold ≤ N) :
    rest N + (0.10975 * incidences N 5 + 0.09275 * incidences N 6 +
      0.0811875 * incidences N 7) / 0.178 ≤ 0.7 * ((left N).card:ℝ) := by
  rw [mul_comm 0.7,← nsmul_eq_mul,← sum_const]
  simp only [rest,incidences,mul_sum,← sum_add_distrib,sum_div]
  refine sum_le_sum fun p hp => ?_
  rw [← add_div,div_le_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  have h := (support hn hp).2.2.2
  have hl := (mem_filter.mp hp).1
  by_cases hz : countAt N p 5 + countAt N p 6 + countAt N p 7 = 0
  · rw [show countAt N p 5 = 0 by omega,show countAt N p 6 = 0 by omega,
      show countAt N p 7 = 0 by omega]
    push_cast
    linarith only [gain_nonneg hn (B76N18.support hl).1]
  have he : (countAt N p 5:ℝ) + countAt N p 6 + countAt N p 7 = 1 := by
    exact_mod_cast (show countAt N p 5 + countAt N p 6 + countAt N p 7 = 1 by omega)
  have ht := tail_gain hn hl
  unfold Clip76.tail at ht
  linarith only [ht,he,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
    Nat.cast_nonneg (α := ℝ) (countAt N p 4)]

theorem middle (hn : threshold ≤ N) (he : Even N) :
    4.668635728332969 * H N + 5.09925559367268 * (H N / Real.log N) -
      (55.986 + Middle76.error) * totalErr N - Middle76.charge N -
      Clip76.burden N - rest N + (80/89 - 0.7) * ((A76N18.short N).card:ℝ) < (D b170 N:ℝ) := by
  linarith only [restricted hn he,Middle76.reduce hn he]

#print axioms five_support
#print axioms positioned
#print axioms middle

/-- With the original Fusion76 leading coefficient, a position-only
bound on the surviving long rows. Each row incurs at most one discount. -/
def charge (N : ℕ) : ℝ := 0.69966 * ((left N).card:ℝ) -
  (0.10975 * incidences N 5 + 0.09275 * incidences N 6 + 0.0811875 * incidences N 7) / 0.178

theorem charge_le (N : ℕ) : charge N ≤ 0.69966 * ((A76N18.long N).card:ℝ) := by
  have hi (i : ℕ) : 0 ≤ incidences N i := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs : ((left N).card:ℝ) ≤ (A76N18.long N).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  refine le_trans (sub_le_self _ (div_nonneg ?_ (by norm_num))) (mul_le_mul_of_nonneg_left hs (by norm_num))
  linarith only [hi 5,hi 6,hi 7]

theorem replacement (hn : threshold ≤ N) (he : Even N) :
    5.1311666966050163 * H N + 5.09925559367268 * (H N / Real.log N) -
      56 * totalErr N - Short76.cost N - Clip76.burden N - charge N +
      (80/89 - 0.7) * ((A76N18.short N).card:ℝ) < (D b170 N:ℝ) := by
  have hs : ((left N).card:ℝ) ≤ (A76N18.long N).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := positioned hn
  rw [div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num] at h
  rw [charge,div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [h,restricted hn he,hs,B76N18.long_upper hn he,P13.hpos (above hn),ht]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    5.1311666966050163 * H N + 5.09925559367268 * (H N / Real.log N) -
      56 * totalErr N - (Short76.cost N + Clip76.burden N +
      0.69966 * ((A76N18.long N).card:ℝ)) < (D b170 N:ℝ) := by
  linarith only [replacement hn he,charge_le N,Nat.cast_nonneg (α := ℝ) (A76N18.short N).card]

#print axioms replacement
#print axioms direct
end Article169.A77N18
