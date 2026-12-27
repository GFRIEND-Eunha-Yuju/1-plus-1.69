import Close75

/-! The 03 and 04 residual prices pay only for an ordered prime quotient.
Keep the positive weight lost when the sieve replaces this test by divisibility.
The refund below comes from the residue term, not the R66A12 pair bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.A76N19
open Finset Sift Anchor57 Charge55 Panel74 Base59
open BQ16 (countAt)
open private Article169.Next75A18.limits from Next75A18
open private Article169.BP03.shape Article169.BP03.recover from Route59.P03
variable {N i p : ℕ} {z : ℕ × ℕ}

def rate (i : ℕ) : ℝ := if i = 3 then 15777/609044 else 69471/1218088

def raw (N i : ℕ) := ∑ z ∈ pairs N i, residue N z * Anchor57.actual N z
def ordered (N i : ℕ) := ∑ z ∈ pairs N i, residue N z * BP03.orderedActual N z
def refund (N i : ℕ) := raw N i - ordered N i
def row (N p i : ℕ) :=
  ∑ z ∈ pairs N i with z.1 ∣ N-p ∧ z.2 ∣ N-p, residue N z

def eligible (N p : ℕ) : Prop :=
  (start N p).card ≠ 1 ∨ p ∈ single N \ active N 3

private theorem bounds (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4)
    (hz : z ∈ pairs N i) :
    0.1345 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.15175 ∧
    (i = 4 → 0.14275 ≤ V04.size N z.2) := by
  have h := Article169.Next75A18.limits hn (show i < 16 by omega)
    (mem_product.mp (mem_filter.mp hz).1).2
  rcases hi with rfl|rfl <;> norm_num [Range52.edge,Tables.edges,List.getD] at h ⊢ <;>
    constructor <;> first | linarith only [h] | constructor <;> linarith only [h]

private theorem region (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) (hz : z ∈ pairs N i) :
    z ∈ BM11.region N shifted 0.45649 := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have hf := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hqN : z.2 < N := hf.2.2.trans_le (show Cut.z N 0.2945 ≤ N from
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  obtain ⟨hl,hu,_⟩ := bounds hn hi hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hqN,hf.1⟩,(mem_filter.mp (mem_filter.mp hq).1).2,
    by unfold shifted; linarith only [hl],by linarith only [hu]⟩⟩,hne⟩

/-- Here the positive part is strictly active on the whole rectangle. -/
theorem exact_residue (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) (hz : z ∈ pairs N i) :
    residue N z = (V04.size N z.1 + V04.size N z.2 - 161/750) /
      (0.178 + V04.size N z.1) ∧ rate i ≤ residue N z := by
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp hz).1).1).1
  unfold ordinary at hr
  obtain ⟨hl,hu,h4⟩ := bounds hn hi hz
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hr]
  have ht : V04.size N z.2 ≤ 0.2945 := by linarith only [hu]
  have eq : residue N z = (V04.size N z.1 + V04.size N z.2 - 161/750) /
      (0.178 + V04.size N z.1) := by
    unfold Panel74.residue R70A01.fee R70A04.price BN11.price Base57.pay Base57.y
      R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr ht),max_eq_right (sub_nonneg.mpr ht),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),← sub_div]
    rw [max_eq_right (div_nonneg (by linarith only [hr,hl]) hd.le)]
    congr 1
    ring
  refine ⟨eq,?_⟩
  rw [eq,le_div_iff₀ hd]
  rcases hi with rfl|rfl
  · norm_num [rate]
    linarith only [hr,hl]
  · norm_num [rate]
    linarith only [hr,h4 rfl]

private theorem rejected (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4)
    (hz : z ∈ pairs N i) (hp : eligible N p) : p ∉ BP03.orderedHits N z := by
  intro ho
  have hr := region hn hi hz
  rcases hp with hk|hs
  · exact hk (by rw [(Article169.BP03.shape hr ho).2,card_singleton])
  · exact (mem_sdiff.mp hs).2 (Article169.BP03.recover hn hr ho
      (mem_filter.mp (mem_sdiff.mp hs).1).1)

/-- Exchange the actual weights with the rows without an independence assumption. -/
theorem transpose (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    (∑ p ∈ V20.survivors N, if eligible N p then row N p i else 0) ≤ refund N i := by
  let T := (V20.survivors N).filter fun p ↦ eligible N p
  rw [← sum_filter,refund,raw,ordered,← sum_sub_distrib]
  simp only [row,sum_filter (s := pairs N i)]
  rw [sum_comm]
  refine sum_le_sum fun z hz ↦ ?_
  let U := (T.filter fun p ↦ z.1 ∣ N-p ∧ z.2 ∣ N-p)
  have hd : Disjoint U (BP03.orderedHits N z) :=
    disjoint_left.mpr fun _ hp ↦ rejected hn hi hz (mem_filter.mp (mem_filter.mp hp).1).2
  have hs : U ∪ BP03.orderedHits N z ⊆
      (V20.survivors N).filter (fun p ↦ z.1 ∣ N-p ∧ z.2 ∣ N-p) := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    obtain ⟨hv,hm⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1
    rw [modulus,prod_pair (mem_filter.mp hz).2] at hm
    exact mem_filter.mpr ⟨hv,(dvd_mul_right _ _).trans hm,(dvd_mul_left _ _).trans hm⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hd] at h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← mul_sub,BM01.actual_eq hz]
  apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
  rw [BP03.orderedActual,le_sub_iff_add_le]
  exact_mod_cast h

/- Keep the full divisibility sum until after applying the existing affine
majorants. This is the same error budget for both labels, charged once. -/
open private Article169.Next75A18.term Article169.Next75A18.error
  Article169.Next75A18.bound Article169.Next75A18.point Article169.Next75A18.estimate
  Article169.Next75A18.joint_error from Next75A18
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.BN15.local_pos from Route58.N15
open private Article169.Side75A18.pair from Side75A18
open Next75A18 (strip)
private theorem sieve (hn : threshold ≤ N) (he : Even N) (hi : i = 3 ∨ i = 4) :
    raw N i ≤
      BE11.base N * (∑ z ∈ pairs N i, Article169.Next75A18.term N i z) + 505/3396 * Article169.Next75A18.error N i := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [raw,Article169.Next75A18.error,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hne := (mem_filter.mp hz).2
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hprice := Article169.R64A03.price_pair he pr pq hne hlev
  have ho := ha.trans (add_le_add hprice le_rfl)
  obtain ⟨hp,hm⟩ := Article169.Next75A18.point hn hi hz
  refine (mul_le_mul_of_nonneg_left ho (show 0 ≤ residue N z from le_max_left _ _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Article169.BN15.local_pos hn hr))
    (Article169.BN15.local_pos hn hq)) hb
  exact le_trans (le_of_eq (by unfold Z13.a; ring)) h

private theorem raw_upper (hn : threshold ≤ N) (he : Even N) (hi : i = 3 ∨ i = 4) :
    raw N i ≤ BE11.base N * Article169.Next75A18.bound i + 505/3396 * Article169.Next75A18.error N i := by
  exact (sieve hn he hi).trans (add_le_add (mul_le_mul_of_nonneg_left (Article169.Next75A18.estimate hn hi)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)) le_rfl)
private theorem ordered_upper (hn : threshold ≤ N) :
    Next75A18.mass N ≤ ordered N 3 + ordered N 4 := by
  have h3 : (strip N).filter (fun z => V04.size N z.2 < 0.14275) ⊆ pairs N 3 := by
    intro z hz
    obtain ⟨hs,hu⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  have h4 : (strip N).filter (fun z => ¬ V04.size N z.2 < 0.14275) ⊆ pairs N 4 := by
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hs
    apply Article169.Side75A18.pair hn hp (by decide)
    · norm_num [Range52.edge,Tables.edges,List.getD] at hl ⊢
      exact hl
    · norm_num [Range52.edge,Tables.edges,List.getD] at hu ⊢
      exact hu
  rw [Next75A18.mass,← sum_filter_add_sum_filter_not (strip N) (fun z => V04.size N z.2 < 0.14275)]
  exact add_le_add
    (sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ ↦ mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    (sum_le_sum_of_subset_of_nonneg h4 fun _ _ _ ↦ mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))

theorem strip_refund (hn : threshold ≤ N) (he : Even N) :
    Next75A18.mass N + refund N 3 + refund N 4 ≤
      0.030993933687 * H N + 505/1132 * totalErr N := by
  have hr := add_le_add (raw_upper hn he (Or.inl rfl)) (raw_upper hn he (Or.inr rfl))
  norm_num [Article169.Next75A18.bound] at hr
  have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  unfold refund
  linarith only [hr,hb,ordered_upper hn,Article169.Next75A18.joint_error hn he,P13.hpos (above hn)]

private theorem budget (hp : p ∈ V20.survivors N) (hi : i = 3 ∨ i = 4) :
    100 * (start N p).card + 154 * countAt N p i ≤ 1148 := by
  have aux (s : List ℕ) : 100 * s.count 0 + 154 * s.count i ≤ (s.map X08.pr).sum := by
    induction s with
    | nil => simp
    | cons a s h =>
      rw [List.map_cons,List.sum_cons,List.count_cons,List.count_cons]
      have hi0 : i ≠ 0 := by omega
      have hc : 154 ≤ X08.pr i := by rcases hi with rfl|rfl <;> decide
      by_cases ha : a = 0
      · subst a
        simp [Ne.symm hi0,show X08.pr 0 = 100 by rfl]
        omega
      by_cases hb : a = i
      · subst a
        simp [hi0]
        omega
      simp [ha,hb]
      omega
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  rw [Anchor57.start,countAt,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (show i < 16 by omega)]
  exact Nat.le_of_lt_succ ((aux _).trans_lt hc)

def singles (N i : ℕ) := ∑ p ∈ single N \ active N 3, (countAt N p i:ℝ)
def marked (N i : ℕ) := ∑ p ∈ V20.survivors N,
    ((start N p).card.choose 2 : ℝ) * countAt N p i

private theorem incidence (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) (p : ℕ) :
    rate i * ((start N p).card * (countAt N p i:ℝ)) ≤ row N p i := by
  have he := congrArg Finset.card (BQ13.pair_support N p (show i ≠ 0 by omega))
  rw [card_product] at he
  rw [row,countAt,← Nat.cast_mul,← he,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun z hz ↦ (exact_residue hn hi (mem_filter.mp hz).1).2

def singleWeight (N i : ℕ) := ∑ p ∈ single N \ active N 3, row N p i

theorem weighted (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    rate i * singles N i ≤ singleWeight N i := by
  rw [singles,mul_sum,singleWeight]
  refine sum_le_sum fun p hp ↦ ?_
  have h := incidence hn hi p
  rwa [(mem_filter.mp (mem_sdiff.mp hp).1).2,Nat.cast_one,one_mul] at h

/-- At most nine anchors coexist with any side in these two bands.
The singleton and second factorial moment are disjoint even on exceptions. -/
theorem refund_lower (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    singleWeight N i + rate i * (marked N i / 4) ≤ refund N i := by
  have he : single N \ active N 3 =
      (V20.survivors N).filter fun p ↦ p ∈ single N \ active N 3 := by
    ext p
    exact ⟨fun hp ↦ mem_filter.mpr
      ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,hp⟩,fun h ↦ (mem_filter.mp h).2⟩
  have hr : 0 ≤ rate i := by unfold rate; split <;> norm_num
  rw [singleWeight,he,sum_filter,marked,sum_div,mul_sum,← sum_add_distrib]
  refine le_trans ?_ (transpose hn hi)
  refine sum_le_sum fun p hp ↦ ?_
  have hh := incidence hn hi p
  by_cases hk : (start N p).card = 1
  · simp only [hk,Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
      Nat.cast_zero,zero_mul,zero_div,mul_zero,add_zero,eligible,ne_eq,not_true_eq_false,false_or,le_refl]
  rw [ite_eq_right (show p ∉ single N \ active N 3 from fun h ↦
    hk (mem_filter.mp (mem_sdiff.mp h).1).2),zero_add,ite_eq_left (show eligible N p from Or.inl hk)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) hh
  by_cases hz : countAt N p i = 0
  · simp [hz]
  have hb := budget hp hi
  have h9 : (start N p).card ≤ 9 := by omega
  have hc : ((start N p).card.choose 2:ℝ) ≤ 4 * (start N p).card := by
    generalize (start N p).card = k at h9 ⊢
    interval_cases k <;> norm_num [Nat.choose]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (countAt N p i))]

def gain (N : ℕ) := singleWeight N 3 + singleWeight N 4

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    gain N + 0.0000022014392075 * H N - (3/4)*(rate 3 + rate 4)*totalErr N ≤
      refund N 3 + refund N 4 := by
  have h3 := refund_lower hn (Or.inl rfl)
  have h4 := refund_lower hn (Or.inr rfl)
  change singleWeight N 3 + rate 3 * (Side75A13.missed003 N / 4) ≤ _ at h3
  change singleWeight N 4 + rate 4 * (Next75A02.missed004 N / 4) ≤ _ at h4
  unfold gain
  norm_num [rate] at h3 h4 ⊢
  linarith only [h3,h4,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,P13.hpos (above hn)]

open Close75 (middle)
theorem remove_edges (hn : threshold ≤ N) (he : Even N) :
    Count75.cost N + refund N 3 + refund N 4 ≤ middle N + 0.042147435687 * H N +
      (104/283 + 505/1132) * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter, filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.15175 ≤
      (∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
        Panel74.residue N x * BP03.orderedActual N x) + Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Count75.cost Reduction74.cost middle
  linarith only [h,hx,Next75A01.joint_saved hn he,Next75A18.split N,strip_refund hn he,Next75A05.high_corner hn he]

theorem exact_count (hn : threshold ≤ N) (he : Even N) :
    0.5862955021873807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      middle N + refund N 3 + refund N 4 < (D b170 N:ℝ) := by
  have h := remove_edges hn he
  unfold Count75.cost at h
  linarith only [h,Rank75.floor_count hn he]

theorem mid_count (hn : threshold ≤ N) (he : Even N) :
    0.5862977036265882 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132 + (3/4)*(rate 3 + rate 4)) *
        totalErr N - middle N + gain N < (D b170 N:ℝ) := by
  linarith only [exact_count hn he,analytic hn he]

#print axioms analytic
#print axioms mid_count

/-- A double hit outside labels 1 and 2 forces a genuinely negative singleton.
In particular the active rank-three quotient is absent. -/
theorem cold (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4)
    (hs : p ∈ single N) (hc : 2 ≤ countAt N p i) : BM19.boosted N p < -0.0025 := by
  let b := (J12a.band N i).filter fun q ↦ q ∣ N-p
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have hb : b ⊆ rest N p := by
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(Prime55.facts hn (mem_filter.mp hq).1).1,hd,(zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩,?_⟩
    intro ha
    have ht := (mem_filter.mp hq).2.symm.trans (mem_filter.mp (mem_filter.mp ha).1).2
    omega
  have he : (b.card:ℝ) * 0.14275 ≤
      ∑ q ∈ rest N p, max 0 (0.2945 - V04.size N q) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ ↦ le_max_left _ _))
    refine sum_le_sum fun q hq ↦ le_max_of_le_right ?_
    have hu := (Article169.Next75A18.limits hn (show i < 16 by omega)
      (mem_filter.mp hq).1).2
    rcases hi with rfl|rfl <;> norm_num [Range52.edge,Tables.edges,List.getD] at hu <;>
      linarith only [hu]
  have hk : (2:ℝ) ≤ b.card := Nat.ofNat_le_cast.mpr hc
  linarith only [he,hk,BQ18.side_weight hs,(BQ18.anchor_range hs).2]

/-- The two orientations cost at most four times the actual pair incidence.
When there is a unique anchor at most five eighths are needed. -/
private theorem trade (a c : ℕ) (h : 100*a + 154*c ≤ 1148) :
    ((a.choose 2 : ℝ)*c + (a:ℝ)*c.choose 2) / 4 ≤ (a:ℝ)*c := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hc : c = 0
  · simp [hc]
  have hl : (a:ℝ) + c ≤ 10 := by exact_mod_cast (show a+c ≤ 10 by omega)
  rw [Nat.cast_choose_two,Nat.cast_choose_two]
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (a:ℝ)*c by positivity)]

def cleanTri (N i : ℕ) := ∑ p ∈ Base57.clean N,
  ((start N p).card:ℝ) * ((countAt N p i).choose 2:ℝ)

theorem two_moments (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    (3/8) * singleWeight N i + rate i * ((marked N i + cleanTri N i) / 4) ≤ refund N i := by
  have he : single N \ active N 3 =
      (V20.survivors N).filter fun p ↦ p ∈ single N \ active N 3 := by
    ext p
    exact ⟨fun hp ↦ mem_filter.mpr
      ⟨(mem_inter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1,hp⟩,fun h ↦ (mem_filter.mp h).2⟩
  have hd : Base57.clean N = (V20.survivors N).filter fun p ↦ p ∈ Base57.clean N := by
    ext p
    exact ⟨fun h ↦ mem_filter.mpr ⟨(mem_inter.mp h).1,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  have hr : 0 ≤ rate i := by unfold rate; split <;> norm_num
  rw [singleWeight,he,sum_filter,marked,cleanTri,hd,sum_filter,← sum_add_distrib,
    sum_div,mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans ?_ (transpose hn hi)
  refine sum_le_sum fun p hp ↦ ?_
  have hh := incidence hn hi p
  have hb := budget hp hi
  by_cases hk : (start N p).card = 1
  · simp only [hk,Nat.choose_eq_zero_of_lt (by decide : 1 < 2),Nat.cast_zero,
      zero_mul,zero_add,Nat.cast_one,one_mul,eligible,ne_eq,not_true_eq_false,false_or] at hh ⊢
    by_cases hs : p ∈ single N \ active N 3
    · have hc := (mem_filter.mp (mem_sdiff.mp hs).1).1
      rw [ite_eq_left hs,ite_eq_left hc]
      have h6 : countAt N p i ≤ 6 := by omega
      have hc' : ((countAt N p i).choose 2:ℝ) ≤ (5/2)*(countAt N p i:ℝ) := by
        generalize countAt N p i = k at h6 ⊢
        interval_cases k <;> norm_num [Nat.choose]
      linarith only [hh,mul_le_mul_of_nonneg_left hc' hr]
    rw [ite_eq_right hs]
    by_cases hcl : p ∈ Base57.clean N
    · have hc : countAt N p i < 2 := by
        by_contra! he'
        have hsing : p ∈ single N := mem_filter.mpr ⟨hcl,hk⟩
        have ha : p ∈ active N 3 := by
          by_contra hbad
          exact hs (mem_sdiff.mpr ⟨hsing,hbad⟩)
        linarith only [cold hn hi hsing he',(mem_filter.mp (R64A06.active_positive ha)).2]
      rw [ite_eq_left hcl,Nat.choose_eq_zero_of_lt hc]
      simp
    · simp [hcl]
  rw [ite_eq_right (show p ∉ single N \ active N 3 from fun h ↦
    hk (mem_filter.mp (mem_sdiff.mp h).1).2),mul_zero,zero_add,
    ite_eq_left (show eligible N p from Or.inl hk)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) hh
  refine le_trans ?_ (trade _ _ hb)
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num)
  split
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Restore the actual survivor moments, charging the exceptional set explicitly. -/
theorem full_tri (hn : threshold ≤ N) (hi : i = 3 ∨ i = 4) :
    Fine66.tri N 0 i - 60 * (H N / 10^150) ≤ cleanTri N i := by
  have bound (a c : ℕ) (h : 100*a + 154*c ≤ 1148) : a * c.choose 2 ≤ 30 := by
    have hc : c ≤ 7 := by omega
    interval_cases c <;> norm_num [Nat.choose] at h ⊢ <;> omega
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hx := sum_le_sum (s := V20.survivors N \ Base57.clean N)
    (f := fun p ↦ ((start N p).card:ℝ) * ((countAt N p i).choose 2:ℝ))
    (g := fun _ ↦ (30:ℝ)) fun p hp ↦
      (by exact_mod_cast bound _ _ (budget (mem_sdiff.mp hp).1 hi))
  rw [sum_sdiff_eq_sub hs,sum_const,nsmul_eq_mul] at hx
  change Fine66.tri N 0 i - cleanTri N i ≤ _ at hx
  linarith only [hx,BN09.exceptional_card hn]

def oriented (N : ℕ) := (3/8) * gain N +
  (rate 3 / 4) * (Fine66.tri N 0 3 - 60 * (H N / 10^150)) +
  (rate 4 / 4) * (Fine66.tri N 0 4 - 60 * (H N / 10^150))

theorem oriented_lower (hn : threshold ≤ N) (he : Even N) :
    oriented N + 0.0000022014392075 * H N - (3/4)*(rate 3 + rate 4)*totalErr N ≤
      refund N 3 + refund N 4 := by
  have h3 := two_moments hn (Or.inl rfl)
  have h4 := two_moments hn (Or.inr rfl)
  change _ + rate 3 * ((Side75A13.missed003 N + cleanTri N 3)/4) ≤ _ at h3
  change _ + rate 4 * ((Next75A02.missed004 N + cleanTri N 4)/4) ≤ _ at h4
  unfold oriented gain
  norm_num [rate] at h3 h4 ⊢
  linarith only [h3,h4,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,
    P13.hpos (above hn),full_tri hn (Or.inl rfl),full_tri hn (Or.inr rfl)]

def errorCoeff : ℝ := 32426499581/1195675000 + 9 + 104/283 + 505/1132 +
  (3/4)*(rate 3 + rate 4)

/-- The two lower refunds are alternatives. The maximum avoids reusing a singleton. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    0.5862977036265882 * H N + 0.628453822193705 * (H N / Real.log N) -
      errorCoeff * totalErr N - middle N + max (gain N) (oriented N) < (D b170 N:ℝ) := by
  rcases le_total (oriented N) (gain N) with h|h
  · rw [max_eq_left h]
    exact mid_count hn he
  rw [max_eq_right h,errorCoeff]
  linarith only [exact_count hn he,oriented_lower hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hD : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.5862942643685882 * H N + 0.628453822193705 * (H N / Real.log N) <
      middle N - max (gain N) (oriented N) + errorCoeff * totalErr N := by
  linarith only [count hn he,hD]

#print axioms exact_residue
#print axioms cold
#print axioms two_moments
#print axioms count
#print axioms obstruction
end Article169.A76N19
