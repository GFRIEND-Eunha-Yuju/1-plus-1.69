import A76N18
import Positive76
import A76N15


/-! The nonanchored route. Separate the actual multiplicities before taking
any sieve bounds. A pair within a band counts once, as does a mixed pair. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B76N18
open Finset Real Sift Filter Charge55 BQ16 A76N18
open private Article169.A76N18.pairCost Article169.A76N18.base_nn
  Article169.A76N18.diag_upper Article169.A76N18.cross_upper
  Article169.A76N18.missed Article169.A76N18.counts from A76N18
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BN16.length_le from Route58.N16
variable {N p : ℕ}

def single (N : ℕ) := (long N).filter fun p => Base60.b N p = 1
def dual (N : ℕ) := (long N).filter fun p => 2 ≤ Base60.b N p

theorem support (hp : p ∈ long N) : p ∈ V20.survivors N ∧ Base60.a N p = 0 ∧
    1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2 :=
  mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1

theorem split_long (N : ℕ) :
    ((long N).card : ℝ) = (single N).card + ((dual N).card : ℝ) := by
  have h : long N = single N ∪ dual N := by
    ext p
    simp only [single,dual,mem_union,mem_filter]
    constructor
    · intro hp
      have h1 := (support hp).2.2.1
      by_cases he : Base60.b N p = 1
      · exact Or.inl ⟨hp,he⟩
      exact Or.inr ⟨hp,by omega⟩
    exact fun h => h.elim And.left And.left
  have hd : Disjoint (single N) (dual N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hq).2
    omega
  rw [h,card_union_of_disjoint hd,Nat.cast_add]

private theorem limit (hp : p ∈ V20.survivors N) : Base60.a N p + Base60.b N p ≤ 11 := by
  rw [BQ07.a_add_b hp]
  exact (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)

def cube (N : ℕ) := ∑ p ∈ V20.survivors N, ((Base60.b N p).choose 3 : ℝ)

private theorem pair_check : ∀ z ∈ range 12, ∀ b ∈ range 12, z + b ≤ 11 →
    z * b.choose 2 + 3 * b.choose 3 ≤ 9 * b.choose 2 := by decide +kernel

theorem dual_charge (N : ℕ) :
    9 * ((dual N).card:ℝ) + BQ14.sideTriples N + 3 * cube N ≤ 9 * Base60.sidePairs N := by
  have hsub : dual N ⊆ V20.survivors N := fun _ hp => (support (mem_filter.mp hp).1).1
  have hd : ((dual N).card:ℝ) = ∑ p ∈ V20.survivors N, if p ∈ dual N then (1:ℝ) else 0 := by
    rw [sum_boole,show (V20.survivors N).filter (· ∈ dual N) = dual N by
      ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hsub h)]]
  rw [hd]
  simp only [BQ14.sideTriples,cube,Base60.sidePairs,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases h : p ∈ dual N
  · obtain ⟨hl,h2⟩ := mem_filter.mp h
    have h3 := le_antisymm (support hl).2.2.2 h2
    norm_num [h,(support hl).2.1,h3,Nat.choose]
  rw [ite_eq_right h,mul_zero,zero_add]
  have h1 := limit hp
  exact_mod_cast pair_check (Base60.a N p) (mem_range.mpr (by omega))
    (Base60.b N p) (mem_range.mpr (by omega)) h1

local notation "pc" => Article169.A76N18.pairCost

theorem pair_upper (hn : threshold ≤ N) (he : Even N) :
    Base60.sidePairs N ≤ 0.498267333938286 * H N + 9 * totalErr N := by
  rw [BQ16.sidePairs_eq]
  have n : 12.902353 * (pc 1 1 / 2 + pc 1 2 + pc 2 2 / 2) ≤ (0.498267333938286:ℚ) :=
    by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr n
  push_cast at hc
  linarith only [Article169.A76N18.diag_upper hn he (by decide : 1 < 3),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he)]

theorem dual_basic (hn : threshold ≤ N) (he : Even N) :
    ((dual N).card:ℝ) ≤ 0.498267333938286 * H N + 9 * totalErr N := by
  have ht : 0 ≤ BQ14.sideTriples N := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc : 0 ≤ cube N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [ht,hc,dual_charge N,pair_upper hn he]
private theorem band_upper (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16)
    {u : ℚ} (hc : 0 ≤ BE15.budget i) (hu : 12.902353 * BE15.budget i ≤ u) :
    J12a.bandCount N i ≤ (u:ℝ) * H N + 3 * totalErr N := by
  have h := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h
  refine (Integrated56.price hn he hi).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he)
    (show (0:ℝ) ≤ BE15.budget i by exact_mod_cast hc)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le

private theorem band1 (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 1 ≤ 1.681548761579 * H N + 3 * totalErr N := by
  have h := band_upper hn he (by decide : 1 < 16) (u := 1.681548761579)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

private theorem band2 (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 2 ≤ 1.543016297722 * H N + 3 * totalErr N := by
  have h := band_upper hn he (by decide : 2 < 16) (u := 1.543016297722)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h


private theorem cube_check : ∀ x ∈ range 12, ∀ y ∈ range 12, x+y ≤ 11 →
    (x+y).choose 3 = x.choose 3 + x*y.choose 2 + y*x.choose 2 + y.choose 3 := by decide +kernel

theorem cube_eq (N : ℕ) : cube N = Fine66.cube N 1 + Fine66.tri N 1 2 +
    Fine66.tri N 2 1 + BP12.third N (J12a.band N 2) := by
  change cube N = Fine66.cube N 1 + Fine66.tri N 1 2 + Fine66.tri N 2 1 + Fine66.cube N 2
  simp only [cube,Fine66.cube,Fine66.tri,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := limit hp
  rw [Article169.BQ16.side_eq hp] at h ⊢
  exact_mod_cast cube_check (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega)) (by omega)

theorem cube_upper (hn : threshold ≤ N) (he : Even N) :
    cube N ≤ 0.072298438099715 * H N + 12 * totalErr N := by
  rw [cube_eq]
  linarith only [R70A16.cube1 hn he,R70A16.tri12 hn he,R70A16.tri21 hn he,BP12.pure hn he]

def mass (N : ℕ) := J12a.bandCount N 1 + J12a.bandCount N 2

private theorem mass_eq (N : ℕ) :
    mass N = ∑ p ∈ V20.survivors N, (Base60.b N p:ℝ) := by
  rw [mass,Article169.A76N18.counts,Article169.A76N18.counts,← sum_add_distrib]
  exact sum_congr rfl fun p hp => by rw [Article169.BQ16.side_eq hp,Nat.cast_add]

theorem first_upper (hn : threshold ≤ N) (he : Even N) :
    mass N + Base60.missed N ≤ Base60.mixed N + 2.782390474229686 * H N + 18 * totalErr N := by
  rw [mass,Article169.A76N18.missed,BQ16.mixed_eq]
  linarith only [band1 hn he,band2 hn he,R70A16.tri10 hn he,R70A16.tri20 hn he,
    R66A08.pair01 hn he,R66A08.pair02 hn he]

theorem second_lower (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N + 0.18459589742903373 * H N ≤ Base60.sidePairs N + 12 * totalErr N := by
  rw [BQ16.sidePairs_eq]
  linarith only [R71A09.side_explicit hn he,Rect64.pair11 hn he,
    Rect64.pair12 hn he,Rect64.pair22 hn he]

private def Valid (k d e : ℕ) : Prop :=
  ∀ z ∈ range 12, ∀ b ∈ range 12, z + b ≤ 11 →
    d * b.choose 2 + k * (z*b) ≤
      k*b + k*(z.choose 2*b) + d*(z*b.choose 2) + e*b.choose 3

private theorem unweighted : Valid 2 2 1 := by unfold Valid; decide +kernel
private theorem weighted : Valid 3 4 3 := by unfold Valid; decide +kernel
private theorem hits : Valid 1 0 0 := by unfold Valid; decide +kernel

private theorem ind {S : Finset ℕ} (hs : S ⊆ V20.survivors N) :
    (S.card:ℝ) = ∑ p ∈ V20.survivors N, if p ∈ S then (1:ℝ) else 0 := by
  rw [sum_boole,show (V20.survivors N).filter (· ∈ S) = S by
    ext q; simp only [mem_filter,and_iff_right_of_imp (fun h => hs h)]]

/-- The dual carrier has weight 2k-d, including both diagonal classes. -/
private theorem charge (N : ℕ) {k d e : ℕ} (cert : Valid k d e) :
    (k:ℝ) * (long N).card + d * Base60.sidePairs N + k * Base60.mixed N + k * ((dual N).card:ℝ) ≤
      k * mass N + k * Base60.missed N + d * BQ14.sideTriples N + e * cube N +
      d * ((dual N).card:ℝ) := by
  rw [ind (show long N ⊆ V20.survivors N from fun _ hp => (support hp).1),
    ind (show dual N ⊆ V20.survivors N from fun _ hp => (support (mem_filter.mp hp).1).1),mass_eq]
  simp only [Base60.sidePairs,Base60.mixed,Base60.missed,BQ14.sideTriples,cube,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hl : p ∈ long N
  · obtain ⟨_,hz,h1,h2⟩ := support hl
    rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with hb|hb <;>
      norm_num [dual,hl,hz,hb,Nat.choose]
    linarith
  have hd : p ∉ dual N := fun h => hl (mem_filter.mp h).1
  simp only [ite_eq_right hl,ite_eq_right hd,mul_zero,zero_add,add_zero]
  have h := limit hp
  exact_mod_cast cert (Base60.a N p) (mem_range.mpr (by omega))
    (Base60.b N p) (mem_range.mpr (by omega)) h

theorem long_upper (hn : threshold ≤ N) (he : Even N) :
    ((long N).card:ℝ) ≤ 2.63394379585050977 * H N + 36 * totalErr N := by
  have h := charge N unweighted
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  linarith only [h,first_upper hn he,second_lower hn he,cube_upper hn he]

theorem weighted_upper (hn : threshold ≤ N) (he : Even N) :
    3 * ((single N).card:ℝ) + 2 * ((dual N).card:ℝ) ≤
      7.82568314727206808 * H N + 138 * totalErr N := by
  have h := charge N weighted
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  linarith only [h,split_long N,first_upper hn he,second_lower hn he,cube_upper hn he]

theorem hits_upper (hn : threshold ≤ N) (he : Even N) :
    ((single N).card:ℝ) + 2 * ((dual N).card:ℝ) ≤
      2.782390474229686 * H N + 18 * totalErr N := by
  have h := charge N hits
  norm_num at h
  linarith only [h,split_long N,first_upper hn he]

theorem tri_le (N : ℕ) : Fine66.tri N 0 1 ≤ BQ14.sideTriples N := by
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.choose_le_choose 2 (Next75A15.one_le_side hp))

open private Article169.A76N15.value Article169.A76N15.local_eq
  Article169.A76N15.value_pos from A76N15
local notation "v15" => Article169.A76N15.value

/-- A positive strip contribution has one or two anchors. Charge the
unused part of the factor nine to that strip, without double counting. -/
private theorem strip_point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    9 * (if p ∈ dual N then (1:ℝ) else 0) +
      (Base60.a N p:ℝ) * ((Base60.b N p).choose 2:ℝ) + 8 * v15 N p ≤
      9 * ((Base60.b N p).choose 2:ℝ) := by
  have h1 := limit hp
  have hs : A76N15.smallCount N p ≤ Base60.a N p :=
    card_le_card (filter_subset_filter _ (A76N15.low_sub hn))
  by_cases hd : p ∈ dual N
  · obtain ⟨hl,h2⟩ := mem_filter.mp hd
    have hz := (support hl).2.1
    have h0 := Nat.eq_zero_of_le_zero (hs.trans_eq hz)
    rw [ite_eq_left hd,hz,Article169.A76N15.value,Article169.A76N15.local_eq hn,h0,
      le_antisymm (support hl).2.2.2 h2]
    norm_num [Nat.choose]
  rw [ite_eq_right hd,mul_zero,zero_add]
  by_cases hv : 0 < v15 N p
  · obtain ⟨h0,ha,_⟩ := (Article169.A76N15.value_pos hn hp hv).1
    change Base60.a N p ≤ 2 at ha
    have hc : ((A76N15.sideCount N p).choose 2:ℝ) ≤ ((Base60.b N p).choose 2:ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 (A76N15.side_le hn hp))
    rw [Article169.A76N15.value,Article169.A76N15.local_eq hn,h0,one_mul]
    change (Base60.a N p:ℝ) * _ + 8 * ((1 - (((Base60.a N p:ℝ) - 1 +
      (((1:ℕ):ℝ) - 1)) / 2)) * _) ≤ _
    rcases (show Base60.a N p = 1 ∨ Base60.a N p = 2 by omega) with h|h <;>
      rw [h] <;> push_cast <;> linarith only [hc,Nat.cast_nonneg (α := ℝ) ((Base60.b N p).choose 2)]
  have h := pair_check (Base60.a N p) (mem_range.mpr (by omega))
    (Base60.b N p) (mem_range.mpr (by omega)) h1
  have ht : (Base60.a N p:ℝ) * ((Base60.b N p).choose 2:ℝ) ≤
      9 * ((Base60.b N p).choose 2:ℝ) := by
    exact_mod_cast (Nat.le_add_right _ _).trans h
  linarith only [ht,le_of_not_gt hv]

theorem dual_credit (hn : threshold ≤ N) :
    9 * ((dual N).card:ℝ) + BQ14.sideTriples N + 8 * A76N15.balance N ≤
      9 * Base60.sidePairs N := by
  rw [ind (show dual N ⊆ V20.survivors N from fun _ hp => (support (mem_filter.mp hp).1).1),
    A76N15.balance_eq hn]
  simp only [Base60.sidePairs,BQ14.sideTriples,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hp => strip_point hn hp

theorem dual_upper (hn : threshold ≤ N) (he : Even N) :
    ((dual N).card:ℝ) + 0.00022327902961 * (H N / Real.log N) <
      0.498043352686448 * H N + (284/15) * totalErr N := by
  have hp := P13.hpos (above hn)
  linarith only [dual_credit hn,pair_upper hn he,tri_le N,Next75A19.mixed_lower_log hn he,
    A76N15.positive_box hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem dual_low_error (hn : threshold ≤ N) (he : Even N) :
    ((dual N).card:ℝ) < 0.49804405490867 * H N + (28/3) * totalErr N := by
  have hc : 0 ≤ cube N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [dual_charge N,pair_upper hn he,tri_le N,Next75A19.mixed_lower hn he,
    P13.hpos (above hn),hc]

private theorem refund_check : ∀ z ∈ range 12, ∀ b ∈ range 12, z+b ≤ 11 →
    45*b + 9*(z.choose 2*b) + 13*(z*b.choose 2) ≤
      45*(if z = 0 ∧ 1 ≤ b ∧ b ≤ 2 then 1 else 0) + 45*b.choose 2 + 45*(z*b) :=
  by decide +kernel

private theorem refund_point {z b : ℕ} (hl : z+b ≤ 11) :
    45*(b:ℝ) + 9*((z.choose 2:ℝ)*b) + 13*((z:ℝ)*b.choose 2) ≤
      45*(if z = 0 ∧ 1 ≤ b ∧ b ≤ 2 then (1:ℝ) else 0) + 45*(b.choose 2:ℝ) + 45*((z:ℝ)*b) := by
  have hh := refund_check z (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) hl
  have h := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at h
  exact h

theorem refund (N : ℕ) :
    45 * mass N + 9 * Base60.missed N + 13 * BQ14.sideTriples N ≤
      45 * ((narrow N).card:ℝ) + 45 * Base60.sidePairs N + 45 * Base60.mixed N := by
  rw [mass_eq]
  have h := sum_le_sum (s := V20.survivors N) fun p hp => refund_point (limit hp)
  simpa only [narrow,Base60.missed,BQ14.sideTriples,Base60.sidePairs,Base60.mixed,
    sum_add_distrib,← mul_sum,sum_boole] using h

theorem narrow_refined (hn : threshold ≤ N) (he : Even N) :
    1.965641468 * H N - 21.6 * totalErr N + 13/45 * BQ14.sideTriples N ≤
      ((narrow N).card:ℝ) := by
  have h := refund N
  rw [mass,BQ16.sidePairs_eq,BQ16.mixed_eq] at h
  have hnum : (1.963184938:ℚ) ≤ 12.9023388 *
      (0.990329 * 0.129356020 + 0.986453 * 0.118247826 - pc 0 1 - pc 0 2 -
      pc 1 1 / 2 - pc 2 2 / 2 - pc 1 2) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast at hc
  have hb : 12.9023388 * H N ≤ BE11.base N := BG08.base_lower hn he
  linarith only [h,label1 hn he,label2 hn he,
    Article169.A76N18.cross_upper hn he (by decide : 0 < 3) (by decide : 1 < 3) (by decide),
    Article169.A76N18.cross_upper hn he (by decide : 0 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.diag_upper hn he (by decide : 1 < 3),Article169.A76N18.diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),hb,R71A12.mixed_lower hn he]

theorem short_single (hn : threshold ≤ N) (he : Even N) :
    1.468178640790554 * H N + 0.00080380450661 * (H N / Real.log N) -
      41.4 * totalErr N - (single N).card < ((short N).card:ℝ) := by
  have hs : narrow N ⊆ clean N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hc⟩)
  have h : (narrow N).card ≤ (clean N).card + (V20.survivors N \ Base57.clean N).card :=
    (card_le_card hs).trans (card_union_le _ _)
  have hu : (clean N).card ≤ (short N).card + (long N).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    rcases lt_or_ge (N-p).primeFactorsList.length 3 with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hi⟩)
  have hv : ((narrow N).card:ℝ) ≤ (short N).card + ((long N).card:ℝ) +
      ((V20.survivors N \ Base57.clean N).card:ℝ) := by exact_mod_cast (show
        (narrow N).card ≤ (short N).card + (long N).card +
          (V20.survivors N \ Base57.clean N).card by omega)
  have hp := P13.hpos (above hn)
  linarith only [hv,narrow_refined hn he,BN09.exceptional_card hn,hp,split_long N,
    dual_credit hn,pair_upper hn he,tri_le N,Next75A19.mixed_lower_log hn he,
    A76N15.positive_box hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem statement_of_single (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((single N).card:ℝ) + 41.4 * totalErr N ≤
      1.468175201532554 * H N + 0.00080380450661 * (H N / Real.log N)) :
    Statement312 := by
  intro N he hn
  have hs : ((short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr ((Nat.le_add_left _ _).trans
      (lower_count hn (by norm_num [A76N18.index,b170])))
  linarith only [h N he hn,short_single hn he,hs]

theorem eventual_bounds : ∀ᶠ N : ℕ in atTop, Even N →
    ((dual N).card:ℝ) < 0.498043352686449 * H N ∧
    ((long N).card:ℝ) < 2.63394379585051 * H N ∧
    3 * ((single N).card:ℝ) + 2 * ((dual N).card:ℝ) < 7.825683147272069 * H N ∧
    1.468178640790553 * H N - (single N).card < ((short N).card:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hu hn he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact ⟨by linarith only [dual_upper hn he,hu,hp,hq],
    by linarith only [long_upper hn he,hu,hp],
    by linarith only [weighted_upper hn he,hu,hp],
    by linarith only [short_single hn he,hu,hp,hq]⟩

#print axioms dual_upper
#print axioms long_upper
#print axioms hits_upper
#print axioms statement_of_single
#print axioms eventual_bounds
end Article169.B76N18
