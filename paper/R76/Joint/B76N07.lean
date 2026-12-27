import A76N07
import A76N16
import A76N18
import Positive76

/-! Separate the vanishing normalized slack on full rank-three rows from
the unused endpoint allowance in the clipped Richert refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.B76N07
open Finset Anchor57 Base59 Charge55 BQ16 Clip76
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ19.exchange_one from Route60.Q19
open private Article169.A76N18.cross_upper Article169.A76N18.pairCost from A76N18
variable {N p : ℕ}

def quiet (N : ℕ) := (V20.survivors N).filter fun p =>
  countAt N p 0 = 1 ∧ countAt N p 1 + countAt N p 2 = 0

def other (N : ℕ) := quiet N \ Side75A07.full N

def gap (N p : ℕ) : ℝ := ∑ r ∈ start N p, (0.105 - V04.size N r)

def floorRow (N p : ℕ) : ℝ :=
  (poly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
    (1/2:ℝ) * (countAt N p 0:ℝ) * Clip76.tail N p -
    0.379375 * ((countAt N p 0).choose 3:ℝ)

def spare (N p : ℕ) : ℝ := max 0 (-Base57.score N p) - floorRow N p

theorem normalized_zero (hn : threshold ≤ N) (hp : p ∈ Side75A07.full N) :
    Recovery67.extra N p = 0 := by
  obtain ⟨ha,hw⟩ := mem_filter.mp hp
  have hv := R64A06.active_positive ha
  rw [Recovery67.extra,R66A11.slack,ite_eq_left hv,(R66A11.normalized hn hv).1,
    hw,(BP01.active_data ha).2.2]
  norm_num [Nat.choose]

theorem full_data (hn : threshold ≤ N) (hp : p ∈ Side75A07.full N) :
    p ∈ quiet N ∧ Clip76.tail N p = 0 ∧
    Base57.cost N p = 0.1895 + gap N p := by
  obtain ⟨hs,hc⟩ := mem_filter.mp (A76N07.full_unit hp)
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have hk : countAt N p 0 = 1 := (mem_filter.mp hs).2
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hs).2
  rw [BM19.boosted,R66A11.cap,hr,card_singleton,Nat.cast_one,one_mul,sum_singleton] at hc
  have hl := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at hl
  have hm := Clip76.payment hn hv
  rw [hk,Nat.cast_one] at hm
  have ht : ((countAt N p 1 + countAt N p 2 + countAt N p 3 + countAt N p 4 +
      countAt N p 5 + countAt N p 6 + countAt N p 7 : ℕ):ℝ) < 1 := by
    push_cast
    unfold Clip76.tail at hm
    linarith only [hm,hc,hl,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
      Nat.cast_nonneg (α := ℝ) (countAt N p 2),Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 4),Nat.cast_nonneg (α := ℝ) (countAt N p 5),
      Nat.cast_nonneg (α := ℝ) (countAt N p 6)]
  have hz : countAt N p 1 + countAt N p 2 + countAt N p 3 + countAt N p 4 +
      countAt N p 5 + countAt N p 6 + countAt N p 7 < 1 := by exact_mod_cast ht
  refine ⟨mem_filter.mpr ⟨hv,hk,by omega⟩,?_,?_⟩
  · simp [Clip76.tail,show countAt N p 3 = 0 by omega,show countAt N p 4 = 0 by omega,
      show countAt N p 5 = 0 by omega,show countAt N p 6 = 0 by omega,show countAt N p 7 = 0 by omega]
  · rw [gap,hr,sum_singleton]
    linarith only [hc]

theorem gap_nn (N p : ℕ) : 0 ≤ gap N p :=
  sum_nonneg fun _ hr => sub_nonneg.mpr (BM19.start_size hr).2.le

theorem full_exact (hn : threshold ≤ N) (hp : p ∈ Side75A07.full N) :
    spare N p = gap N p ∧ 0 < gap N p := by
  obtain ⟨hq,ht,hc⟩ := full_data hn hp
  obtain ⟨_,hk,hz⟩ := mem_filter.mp hq
  have h : 0 < gap N p := sum_pos (fun _ hr => sub_pos.mpr (BM19.start_size hr).2)
    (card_pos.mp (show 0 < (start N p).card from by change 0 < countAt N p 0; omega))
  refine ⟨?_,h⟩
  rw [spare,Base57.score,hc,max_eq_right (by linarith only [h] :
    0 ≤ -(0.178 - (0.1895 + gap N p))),floorRow,hk,ht,
    show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega]
  norm_num [poly,Nat.choose]
  ring

theorem split_full (hn : threshold ≤ N) :
    Disjoint (Side75A07.full N) (other N) ∧
    (∑ p ∈ quiet N, gap N p) =
      (∑ p ∈ Side75A07.full N, spare N p) + ∑ p ∈ other N, gap N p := by
  have hs : Side75A07.full N ⊆ quiet N := fun _ hp => (full_data hn hp).1
  refine ⟨disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp,?_⟩
  rw [sum_congr rfl (fun _ hp => (full_exact hn hp).1),other,sum_sdiff_eq_sub hs]
  ring

theorem quiet_zero (hp : p ∈ quiet N) :
    Base60.b N p = 0 ∧ (countAt N p 1).choose 2 = 0 ∧
    ∀ i : ℕ, (Base60.a N p).choose 2 * countAt N p i = 0 := by
  obtain ⟨hv,hk,hz⟩ := mem_filter.mp hp
  change Base60.a N p = 1 at hk
  rw [Article169.BQ16.side_eq hv]
  refine ⟨hz,Nat.choose_eq_zero_of_lt (by omega),fun i => ?_⟩
  rw [hk,Nat.choose_eq_zero_of_lt (by decide),zero_mul]


/-- Multi-anchor and singleton collision supports are removed as sets,
not as extra copies of the rank refund in A76N16. -/
def used (N : ℕ) := (V20.survivors N).filter fun p =>
  2 ≤ countAt N p 0 ∨ 0 < Base60.b N p

theorem apart (N : ℕ) : Disjoint (quiet N) (used N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hk := (mem_filter.mp hp).2.1
  have hz := (quiet_zero hp).1
  have hu := (mem_filter.mp hq).2
  omega

theorem full_apart (hn : threshold ≤ N) : Disjoint (Side75A07.full N) (used N) :=
  Disjoint.mono_left (fun _ hp => (full_data hn hp).1) (apart N)

private theorem charge (k j : ℕ) (hb : k+j ≤ 11) :
    (if k = 1 then (1:ℝ) else 0) + (2/9) * ((k.choose 2:ℝ) * j) ≤
      (if k = 1 ∧ j = 0 then (1:ℝ) else 0) + (k:ℝ)*j := by
  by_cases hj : j = 0
  · simp [hj]
  by_cases hk : k = 1
  · subst k
    have h : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    simpa [Nat.choose,hj] using h
  have hu : k ≤ 10 := by omega
  have hm : (2/9:ℝ) * (k.choose 2:ℝ) ≤ k := by
    interval_cases k <;> norm_num [Nat.choose]
  simpa [hk,mul_assoc] using mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg j : (0:ℝ) ≤ j)

theorem isolated (N : ℕ) :
    J12a.bandCount N 0 - Anchor57.block N 0 + (2/9) * Base60.missed N ≤
      ((quiet N).card:ℝ) + (cross N 0 1 + cross N 0 2) := by
  refine le_trans (add_le_add (BN07.isolate N) le_rfl) ?_
  rw [Base60.missed,quiet,cross,cross,← sum_boole,← sum_boole,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [Article169.BQ16.side_eq hp,← mul_add,← Nat.cast_add]
  exact charge (countAt N p 0) (countAt N p 1 + countAt N p 2)
    (by have := Clip76.cap hp; omega)

theorem quiet_lower (hn : threshold ≤ N) (he : Even N) :
    1.1549 * H N + 1.152 * (H N / Real.log N) - (15 + 2/3) * totalErr N <
      ((quiet N).card:ℝ) := by
  have hnum : Article169.A76N18.pairCost 0 1 + Article169.A76N18.pairCost 0 2 ≤
      0.06 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast at hc
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  have hl := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have h0 : 0 ≤ BE11.base N := (by positivity : (0:ℝ) ≤
    12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N))).trans hb
  linarith only [hp,hl,isolated N,hb,R70A14.anchors hn he,BN07.block_upper hn he,
    mul_le_mul_of_nonneg_right hc h0,R71A12.mixed_lower hn he,
    Article169.A76N18.cross_upper hn he (by decide : 0 < 3) (by decide : 1 < 3) (by decide),
    Article169.A76N18.cross_upper hn he (by decide : 0 < 3) (by decide : 2 < 3) (by decide)]

theorem upper_premium (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ∑ r ∈ start N p, BQ19.premium N r) ≤
      0.001936 * H N + 0.016635 * totalErr N := by
  rw [← Article169.BQ19.exchange_one]
  have hn0 : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N)
    (Sift.positive_density he _).le
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [BQ19.premium_bound hn he,hu,
    mul_le_mul_of_nonneg_left (BQ19.moment hn) hn0,P13.hpos (above hn)]

theorem subset_gap (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ} (hs : T ⊆ quiet N) :
    0.005545 * (T.card:ℝ) - 0.001936 * H N - 0.016635 * totalErr N ≤
      ∑ p ∈ T, gap N p := by
  have h : (∑ p ∈ T, ∑ r ∈ start N p, BQ19.premium N r) ≤
      0.001936 * H N + 0.016635 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg (show T ⊆ V20.survivors N from hs.trans (filter_subset _ _))
      (fun _ _ _ => sum_nonneg fun _ _ => le_max_left _ _)).trans (upper_premium hn he)
  have hl : (∑ _p ∈ T, (0.005545:ℝ)) ≤ ∑ p ∈ T,
      (gap N p + ∑ r ∈ start N p, BQ19.premium N r) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨r,hr⟩ := card_eq_one.mp (show (start N p).card = 1 from (mem_filter.mp (hs hp)).2.1)
    rw [gap,hr,sum_singleton,sum_singleton,BQ19.premium]
    linarith only [le_max_right (0:ℝ) (V04.size N r - 0.099455)]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hl
  linarith only [h,hl]

theorem full_lower (hn : threshold ≤ N) (he : Even N) :
    0.005545 * ((Side75A07.full N).card:ℝ) - 0.001936 * H N - 0.016635 * totalErr N ≤
      ∑ p ∈ Side75A07.full N, spare N p := by
  rw [sum_congr rfl (fun _ hp => (full_exact hn hp).1)]
  exact subset_gap hn he (fun _ hp => (full_data hn hp).1)

theorem disjoint_lower (hn : threshold ≤ N) (he : Even N) :
    0.0044679 * H N + 0.0063878 * (H N / Real.log N) - 0.10351 * totalErr N <
      (∑ p ∈ Side75A07.full N, spare N p) + ∑ p ∈ other N, gap N p := by
  rw [← (split_full hn).2]
  have hp := P13.hpos (above hn)
  have h0 : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [quiet_lower hn he,subset_gap hn he (Subset.refl (quiet N)),
    hp,h0,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms full_lower
#print axioms disjoint_lower

open Base57
open private Article169.Next75A18.limits from Next75A18
open private Article169.BQ16.hits from Route60.Q16

/-- Refine Paid76.payment only at index zero, keeping every actual
anchor exponent. All other band endpoint payments are unchanged. -/
theorem payment_exact_anchor (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + 0.175 * countAt N p 1 +
      0.16 * countAt N p 2 + Clip76.tail N p + gap N p ≤ Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  have get (i : ℕ) (hi : i < 16) (c : ℝ) (hc : c ≤ 0.2945 - Range52.edge (i+1)) :
      c * (countAt N p i:ℝ) ≤ row i := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ le_trans ?_ (le_max_right _ _)
    have h := (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2
    unfold y
    linarith only [hc,h]
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  simp only [sum_range_succ,sum_range_zero,zero_add,Clip76.tail]
  have h0 : 0.1895 * (countAt N p 0:ℝ) + gap N p = row 0 := by
    change 0.1895 * ((start N p).card:ℝ) + gap N p = _
    rw [mul_comm,← nsmul_eq_mul,← sum_const,gap,← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [BM19.start_pay hr]
    ring
  have h1 := get 1 (by decide) 0.175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h2 := get 2 (by decide) 0.16 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h3 := get 3 (by decide) 0.15175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h4 := get 4 (by decide) 0.14275 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h5 := get 5 (by decide) 0.12775 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h6 := get 6 (by decide) 0.11075 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h7 := get 7 (by decide) 0.0991875 (by norm_num [Range52.edge,Tables.edges,List.getD])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]


theorem point_gap (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    floorRow N p + gap N p ≤ max 0 (-Base57.score N p) := by
  by_cases hk : countAt N p 0 = 0
  · have hs : start N p = ∅ := card_eq_zero.mp hk
    rw [gap,hs,sum_empty,add_zero]
    exact Clip76.point hn hp
  have hk1 : (1:ℝ) ≤ countAt N p 0 :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hb := Clip76.cap hp
  have hx := Clip76.check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_max] at h
  push_cast at h
  have hc := Clip76.charge hp
  rw [ite_eq_right hk] at hc
  refine le_trans ?_ (le_max_right _ _)
  unfold floorRow Base57.score
  rcases le_max_iff.mp h with h|h <;>
    linarith only [h,hk1,hc,payment_exact_anchor hn hp,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
      Nat.cast_nonneg (α := ℝ) (countAt N p 2)]

def extraAll (N : ℕ) := ∑ p ∈ V20.survivors N, gap N p

theorem extra_lower (hn : threshold ≤ N) (he : Even N) :
    0.01143 * H N + 0.01336 * (H N / Real.log N) - 0.03327 * totalErr N <
      extraAll N := by
  have hw : 0.005545 * J12a.bandCount N 0 ≤ extraAll N +
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, BQ19.premium N r := by
    rw [← BM13.count,extraAll,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const,gap,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    unfold BQ19.premium
    linarith only [le_max_right (0:ℝ) (V04.size N r - 0.099455)]
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [hw,hb,hp,R70A14.anchors hn he,upper_premium hn he,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem separate (hn : threshold ≤ N) :
    extraAll N = (∑ p ∈ Side75A07.full N, spare N p) +
      (∑ p ∈ other N, gap N p) + (∑ p ∈ used N, gap N p) := by
  rw [← (split_full hn).2,← sum_union (apart N)]
  symm
  refine sum_subset ?_ ?_
  · exact union_subset (filter_subset _ _) (filter_subset _ _)
  · intro p hp hx
    have h0 : countAt N p 0 = 0 := by
      have hz := Article169.BQ16.side_eq hp
      have h1 : ¬ (countAt N p 0 = 1 ∧ countAt N p 1 + countAt N p 2 = 0) :=
        fun he => hx (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩))
      have h2 : ¬ (2 ≤ countAt N p 0 ∨ 0 < Base60.b N p) :=
        fun he => hx (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩))
      omega
    rw [gap,show start N p = ∅ from card_eq_zero.mp h0,sum_empty]

#print axioms point_gap
#print axioms extra_lower
#print axioms separate

/-- Reindex Refund76.moments and Positive76.explicit_refund before the
pointwise inequality, so that a spare term is credited exactly once. -/
private theorem exact_floor (_hn : threshold ≤ N) :
    (345 * J12a.bandCount N 0 +
      5340 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      5250 * cross N 0 1 + 4800 * cross N 0 2 + 5160 * diag N 1 + 3880 * cross N 1 2 +
      3730 * diag N 2 -
      2130 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) -
      1750 * BQ14.sideTriples N - 3210 * Base58.triples N -
      1280 * Fine66.tri N 0 1 - 3120 * Fine66.tri N 1 0 - 2940 * Fine66.cube N 1 -
      2670 * Fine66.tri N 2 0 - 830 * Fine66.tri N 2 1) / 30000 +
    (0.15175 * block N 3 + 0.14275 * block N 4 +
      0.12775 * block N 5 + 0.11075 * block N 6 + 0.0991875 * block N 7) / 2 -
    0.379375 * Base58.triples N = ∑ p ∈ V20.survivors N, floorRow N p := by
  have he : J12a.bandCount N 0 = ∑ p ∈ V20.survivors N, ((start N p).card:ℝ) := by
    have h := BM01.start_sum N
    simp only [sum_const,nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  rw [he,BQ13.block_hits N (by decide : 3 ≠ 0),
    BQ13.block_hits N (by decide : 4 ≠ 0),
    BQ13.block_hits N (by decide : 5 ≠ 0),
    BQ13.block_hits N (by decide : 6 ≠ 0),
    BQ13.block_hits N (by decide : 7 ≠ 0)]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,BQ14.sideTriples,
    mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Article169.BQ16.side_eq hp, Article169.BQ16.hits,
    ← BN01.band_card hp (by decide : 0 < 16), ← BN01.band_card hp (by decide : 1 < 16),
    ← BN01.band_card hp (by decide : 2 < 16)]
  unfold floorRow poly Clip76.tail
  push_cast
  simp only [Base60.a,start,countAt,Nat.add_assoc]
  ring

theorem explicit_floor (hn : threshold ≤ N) (he : Even N) :
    0.188765191452045464 * H N + 0.06565081548605266 * (H N / Real.log N) -
      6.72990625 * totalErr N < ∑ p ∈ V20.survivors N, floorRow N p := by
  have hp := P13.hpos (above hn)
  have ha := R70A14.anchors hn he
  unfold BE11.base at ha
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Pair74.lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := Pair74.lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := Pair74.lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := Pair74.lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N), exact_floor hn,
    ha,R71A08.base_tight hn he,h3,h4,h5,h6,h7,
    R71A08.anchor_full_tight hn he,R66A08.pair01 hn he,R66A08.pair02 hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    R71A11.explicit_all_refined hn he,R71A09.side_explicit hn he,R71A10.explicit_sharp hn he,
    R70A16.tri01 hn he,R70A16.tri10 hn he,R70A16.cube1 hn he,
    R70A16.tri20 hn he,R70A16.tri21 hn he]


theorem refund_exact (N : ℕ) :
    Clip76.refund N = (∑ p ∈ V20.survivors N, floorRow N p) +
      ∑ p ∈ V20.survivors N, spare N p := by
  unfold spare Clip76.refund
  rw [sum_sub_distrib]
  ring

theorem refund_improved (hn : threshold ≤ N) (he : Even N) :
    0.188765191452045464 * H N + 0.06565081548605266 * (H N / Real.log N) -
      6.72990625 * totalErr N + extraAll N < Clip76.refund N := by
  have h := sum_le_sum (s := V20.survivors N) fun p hp => point_gap hn hp
  rw [sum_add_distrib,← extraAll,← Clip76.refund] at h
  exact lt_of_lt_of_le (add_lt_add_left (explicit_floor hn he) _) h

theorem mass_extra (hn : threshold ≤ N) (he : Even N) :
    2.57280609998515233 * H N + 1.881 * (H N / Real.log N) + R70A12.markedErr N -
      55.663 * totalErr N + (500/89) * extraAll N < Clip76.mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Clip76.mass
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [Clip76.clean_sum hn,refund_improved hn he,Clip76.signed hn he,hp,ht,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem mass_improved (hn : threshold ≤ N) (he : Even N) :
    2.637 * H N + 1.956 * (H N / Real.log N) + R70A12.markedErr N -
      55.85 * totalErr N < Clip76.mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [mass_extra hn he,extra_lower hn he,hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.636999999999 * H N < Clip76.mass N ∧
    2.636999999999 * H N < ((Base57.candidates N).card:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  suffices h : 2.636999999999 * H N < Clip76.mass N from ⟨h,h.trans_le (Clip76.cap_mass N)⟩
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),hm,mass_improved hn he,
    Band55.small_error hn hb]

#print axioms normalized_zero
#print axioms full_exact
#print axioms quiet_zero
#print axioms full_apart
#print axioms refund_improved
#print axioms mass_improved
#print axioms eventual

def mixedSupport (N i : ℕ) := (V20.survivors N).filter fun p =>
  0 < (Base60.a N p).choose 2 * countAt N p i

def support011 (N : ℕ) := (V20.survivors N).filter fun p =>
  0 < Base60.a N p * (countAt N p 1).choose 2

def reserved (N : ℕ) := (mixedSupport N 1 ∪ mixedSupport N 2) ∪
  (mixedSupport N 3 ∪ mixedSupport N 4) ∪ support011 N

theorem reserved_apart (N : ℕ) : Disjoint (quiet N) (reserved N) := by
  refine disjoint_left.mpr fun p hp hr => ?_
  obtain ⟨_,h1,hm⟩ := quiet_zero hp
  simp only [reserved, mixedSupport, support011, mem_union, mem_filter, hm, h1,
    mul_zero, lt_self_iff_false, and_false, or_self] at hr

theorem unpriced_lower (hn : threshold ≤ N) (he : Even N) :
    0.0044679 * H N + 0.0063878 * (H N / Real.log N) - 0.10351 * totalErr N <
      ∑ p ∈ V20.survivors N \ reserved N, gap N p := by
  apply lt_of_lt_of_le (disjoint_lower hn he)
  rw [← (split_full hn).2]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => gap_nn _ _)
  exact fun _ hp => mem_sdiff.mpr ⟨(mem_filter.mp hp).1,
    fun h => disjoint_left.mp (reserved_apart N) hp h⟩

#print axioms unpriced_lower
end Article169.B76N07
