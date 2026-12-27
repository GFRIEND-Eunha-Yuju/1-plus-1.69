import Projection91
import B90N03

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.A92N03
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09 (edge refund)
open A90N09.Coupled (band pairWave)
open A90N09.Joint (payment)
open A88N05 (region survivors abovePrimes)
open C86N05 (rem)
open B90N09 (mass rank box rough primeMass)
variable {N : ℕ}

theorem floor_mass (hn : threshold ≤ N) (he : Even N) :
    3.95568 * H N ≤ mass N := B90N03.Lower.floor hn he

theorem locate (hn : threshold ≤ N) (he : Even N) :
    3.95568 * H N + 2 * pairWave N 2 ≤ pairWave N 4 + 4 * rank N 3 ∧
    3.95568 * H N + 4 * pairWave N 3 + 12 * rank N 5 ≤
      3 * pairWave N 4 + 12 * rank N 4 ∧
    3.95568 * H N + 3 * pairWave N 4 ≤ 2 * pairWave N 6 + 12 * rank N 5 := by
  obtain ⟨a,b⟩ := B90N09.low_modes hn
  have c := B90N09.four_six hn
  have d := floor_mass hn he
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c,d]

theorem projected_ranks (hn : threshold ≤ N) (he : Even N)
    (h2 : 2.32 * H N ≤ pairWave N 2) (h3 : 4.72 * H N ≤ pairWave N 3)
    (h4 : pairWave N 4 = 7.12 * H N) (h6 : pairWave N 6 ≤ 11.92 * H N) :
    0.36892 * H N ≤ rank N 3 ∧ 0.245946666666666666 * H N ≤ rank N 4 ∧
    0.122973333333333333 * H N ≤ rank N 5 ∧
    1.186759999999999999 * H N ≤ ((B90N03.composites N).card:ℝ) := by
  obtain ⟨a,b,c⟩ := locate hn he
  have hp := P13.hpos (above hn)
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hp,a,b,c,h2,h3,h4,h6,B90N03.composite_trade hn he]

theorem fourth_charge (hn : threshold ≤ N) (he : Even N) :
    11.86704 * H N + 4 * B90N03.falsePlus N ≤ pairWave N 4 + 4 * refund N edge := by
  have h := B90N03.unused_nn hn
  unfold B90N03.unused at h
  linarith only [h,B90N03.negative_floor hn he]

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    ¬ (pairWave N 4 ≤ B90N20.witness.w4 * H N ∧
       refund N edge ≤ 0.1 * H N) := by
  rintro ⟨h,g⟩
  change pairWave N 4 ≤ 7.12 * H N at h
  linarith only [fourth_charge hn he,B90N03.falsePlus_nn N,h,g,P13.hpos (above hn)]

#print axioms locate
#print axioms projected_ranks
#print axioms fourth_charge
#print axioms excluded


/-- Round the true exponent b/(1+b) upwards for the reverse implication. -/
def inner : ℝ := 0.411764013840016282373
abbrev strip (N : ℕ) := abovePrimes N inner
abbrev inside (N : ℕ) := region (strip N) (strip N) N
abbrev genuine (N : ℕ) := survivors (strip N) (strip N) N

theorem sorted_cap (hn : threshold ≤ N) :
    (C89N05.badPairs N inner).card ≤ B b170 N := by
  rw [← C89N05.outputs_card_eq, C89N05.outputs_eq_image]
  apply card_le_card
  intro p hp
  obtain ⟨⟨r,t⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,ht,hl,hord,hm,hp⟩ := C89N05.mem_badPairs.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩,
    r,t,hr,ht,hord,Nat.sub_sub_self hm,?_⟩
  · exact Nat.sub_lt (zero_lt_one.trans (above hn)) (Nat.mul_pos hr.pos ht.pos)
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hr' := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have ht' := Nat.cast_pos (α:=ℝ) |>.mpr ht.pos
  have h1 := log_lt_log (rpow_pos_of_pos hN _) hl
  rw [log_rpow hN] at h1
  have h2 := log_le_log (mul_pos hr' ht') (show (r:ℝ)*t ≤ N by exact_mod_cast hm)
  rw [log_mul hr'.ne' ht'.ne'] at h2
  rw [← log_lt_log_iff (rpow_pos_of_pos ht' _) hr', log_rpow ht']
  unfold inner at h1
  unfold b170
  linarith only [h1,h2,log_natCast_nonneg N]

theorem genuine_cap (hn : threshold ≤ N) :
    (genuine N).card ≤ 2 * B b170 N := by
  let T := C89N05.badPairs N inner
  have hu : genuine N ⊆ T ∪ T.image Prod.swap := by
    intro x hx
    rcases le_total x.1 x.2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨x.swap,mem_filter.mpr ⟨C89N05.swap_mem hx,h⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (sorted_cap hn) (card_image_le.trans (sorted_cap hn))))

theorem volume (hn : threshold ≤ N) :
    0.713355602171342324 * ((N:ℝ) / log N) ≤ ((inside N).card:ℝ) := by
  have ha : 0.41175 ≤ inner := by norm_num [inner]
  rw [inside,strip,C89N05.region_eq_band hn ha]
  have hl : 0.3566778010856711621 ≤ log ((1-inner)/inner) := by
    let x : ℝ := 1 - 2 * inner
    have h := Real.sum_range_le_log_div (by norm_num [x,inner] : 0 ≤ x) (by norm_num [x,inner]) 14
    rw [show (1+x)/(1-x) = (1-inner)/inner by norm_num [x,inner]] at h
    norm_num [sum_range_succ,x,inner] at h ⊢
    linarith only [h]
  have ht : 120/log N ≤ 120/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hl,ht])
    (show 0 ≤ (N:ℝ)/log N by positivity)).trans (A86N05.band_lower hn ha (by norm_num [inner]))

open B90N03.Lower (lw Compatible units switched payment_eq lower)

theorem interior_floor (hn : threshold ≤ N) (he : Even N) :
    3.95568236462536198 * H N ≤ ∑ x ∈ inside N, rough N x := by
  have ha : 0.41175 ≤ inner := by norm_num [inner]
  have hb := A88N05.band_above hn (show 0.166633 ≤ inner by norm_num [inner])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Compatible (strip N) (strip N) N :=
    fun _ h => ⟨fun _ hm => units hn ha hm h,fun _ ht => units hn ha ht h⟩
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_left (volume hn)
    (by positivity : 0 ≤ 5.545175999999 * CN N / log N)
  rw [show 5.545175999999 * CN N / log N * (0.713355602171342324 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.713355602171342324 * H N by unfold H; ring] at hh
  have hs := hh.trans (switched _ _ hn he hb hr hc)
  have hw : (∑ p ∈ inside N, payment N (lw N) p) ≤ ∑ p ∈ inside N, rough N p := by
    refine sum_le_sum fun x hx => ?_
    rw [payment_eq _ _ hn hx]
    exact lower hn _
  linarith! only [hs,hw,P13.hpos (above hn)]

theorem inside_sub (hn : threshold ≤ N) : inside N ⊆ box N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have sub : strip N ⊆ band N := by
    intro p hp
    obtain ⟨h,hp,hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,hp,(rpow_le_rpow_of_exponent_le hN
      (by norm_num [edge,inner] : edge ≤ inner)).trans_lt hq⟩
  intro x hx
  obtain ⟨h,hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp h).1,sub (mem_product.mp h).2⟩,hm⟩

theorem rejected (hn : threshold ≤ N) (he : Even N) :
    3.95568236462536198 * H N ≤
      2 * (B b170 N:ℝ) + B90N03.negative N + B90N03.falsePlus N := by
  have hs : inside N \ genuine N ⊆ B90N03.failed N := by
    intro x hx
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨inside_sub hn hr,fun h => hf (mem_filter.mpr ⟨hr,(mem_filter.mp h).2⟩)⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f:=rough N) hs
    (fun x _ _ => B90N09.rough_nn N x)
  have hu : (∑ x ∈ genuine N, rough N x) ≤ 2 * (B b170 N:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ genuine N, (1:ℝ) := sum_le_sum fun x _ => by
        unfold rough siftInd
        split <;> norm_num
      _ = ((genuine N).card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast genuine_cap hn
  have eq := sum_sdiff (f:=rough N) (show genuine N ⊆ inside N from filter_subset _ _)
  rw [add_assoc,B90N03.split_mass]
  change _ ≤ _ + ∑ x ∈ B90N03.failed N, rough N x
  linarith only [interior_floor hn he,eq,hl,hu]

#print axioms genuine_cap
#print axioms interior_floor
#print axioms rejected


/-- A separate application of the upper sieve to the actual cutoff difference.
The full upper and lower counts can have unrelated sieve errors. -/
abbrev fringe (N : ℕ) := band N \ strip N
abbrev margin (N : ℕ) := region (fringe N) (band N) N

theorem margin_volume (hn : threshold ≤ N) :
    ((margin N).card:ℝ) ≤ 0.0000000000000000004 * ((N:ℝ) / log N) := by
  have hsub : margin N ⊆ box N \ inside N := by
    intro x hx
    obtain ⟨hs,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_product.mp hs
    obtain ⟨hl,hout⟩ := mem_sdiff.mp hl
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hp⟩,
      fun h => hout (mem_product.mp (mem_filter.mp h).1).1⟩
  have hc : ((margin N).card:ℝ) + (inside N).card ≤ (box N).card := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card hsub) _).trans_eq
      (card_sdiff_add_card_eq_card (inside_sub hn))
  have ht : 90/log N ≤ 90/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hh := mul_le_mul_of_nonneg_right (show 2 * log ((1-edge)/edge) + 90/log N ≤
      0.7133556021713423244 by linarith only [ht,A90N09.edge_log])
      (show 0 ≤ (N:ℝ)/log N by positivity)
  have hu : ((box N).card:ℝ) ≤ _ := (C89N05.region_card hn
    (show 0.41175 ≤ edge by norm_num [edge]) (by norm_num [edge])).trans hh
  linarith only [hu,hc,volume hn]

theorem margin_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ margin N, rough N x) ≤ 0.00000000000000000321 * H N := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hf : fringe N ⊆ band N := sdiff_subset
  have hc : A90N09.Joint.Flex.Compatible (fringe N) (band N) N :=
    fun _ h => ⟨fun _ hm => A90N09.units hn ha (hf hm) h,fun _ ht => A90N09.units hn ha ht h⟩
  have hs : (∑ x ∈ margin N, rough N x) ≤
      ∑ x ∈ margin N, payment N (A90N09.Joint.weight N) x :=
    sum_le_sum fun _ hx => A90N09.Joint.Flex.dominates _ _ hn hx
  have hu := hs.trans (A90N09.Joint.Flex.switched _ _ hn he hb (hf.trans hr) hc)
  have hv := mul_le_mul_of_nonneg_left (margin_volume hn) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (0.0000000000000000004 * ((N:ℝ) / log N)) =
    8.000000000000000016 * 0.0000000000000000004 * H N by unfold A90N09.rate H; ring] at hv
  linarith only [hu,hv,P13.hpos (above hn),mul_le_mul_of_nonneg_right
    (A90N09.rate_le N) (Nat.cast_nonneg (α:=ℝ) (margin N).card)]

theorem annulus (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N \ inside N, rough N x) ≤ 0.00000000000000000642 * H N := by
  have hs : box N \ inside N ⊆ margin N ∪ (margin N).image Prod.swap := by
    intro x hx
    obtain ⟨hb,ho⟩ := mem_sdiff.mp hx
    obtain ⟨hp,hm⟩ := mem_filter.mp hb
    obtain ⟨hr,ht⟩ := mem_product.mp hp
    by_cases h : x.1 ∈ strip N
    · have h' : x.2 ∉ strip N := fun h2 => ho (mem_filter.mpr ⟨mem_product.mpr ⟨h,h2⟩,hm⟩)
      exact mem_union_right _ (mem_image.mpr ⟨x.swap,mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨ht,h'⟩,hr⟩,(Nat.mul_comm x.2 x.1).trans_le hm⟩,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hr,h⟩,ht⟩,hm⟩)
  have heq : (∑ x ∈ (margin N).image Prod.swap, rough N x) = ∑ x ∈ margin N, rough N x := by
    have hi : Set.InjOn (fun x : ℕ × ℕ => x.swap) (↑(margin N) : Set (ℕ × ℕ)) := by
      intro x _ y _ e
      exact congrArg Prod.swap e
    rw [sum_image hi]
    refine sum_congr rfl fun x _ => ?_
    change siftInd _ (N - x.2*x.1) = siftInd _ (N - x.1*x.2)
    rw [Nat.mul_comm]
  have hu : (∑ x ∈ margin N ∪ (margin N).image Prod.swap, rough N x) +
      (∑ x ∈ margin N ∩ (margin N).image Prod.swap, rough N x) =
        (∑ x ∈ margin N, rough N x) + (∑ x ∈ (margin N).image Prod.swap, rough N x) :=
    sum_union_inter
  rw [heq] at hu
  have hp : 0 ≤ ∑ x ∈ margin N ∩ (margin N).image Prod.swap, rough N x :=
    sum_nonneg fun x _ => B90N09.rough_nn _ _
  apply (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => B90N09.rough_nn N x)).trans
  linarith only [hu,hp,margin_cost hn he]

/-- A two-sided identification of the prime mass up to the cost of
rounding the exponent and the exceptional rows. -/
theorem prime_ceiling (hn : threshold ≤ N) (he : Even N) :
    primeMass N ≤ 2 * (B b170 N:ℝ) + 0.00000000000000000642 * H N := by
  have hs : genuine N ⊆ B90N09.good N := by
    intro x hx
    exact mem_filter.mpr ⟨inside_sub hn (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have ht : B90N09.good N \ genuine N ⊆ box N \ inside N := by
    intro x hx
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hr).1,fun h => hf (mem_filter.mpr ⟨h,(mem_filter.mp hr).2⟩)⟩
  have hl := (sum_le_sum_of_subset_of_nonneg (f:=rough N) ht
    (fun x _ _ => B90N09.rough_nn N x)).trans (annulus hn he)
  have hu : (∑ x ∈ genuine N, rough N x) ≤ 2 * (B b170 N:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ genuine N, (1:ℝ) := sum_le_sum fun x _ => by
        unfold rough siftInd
        split <;> norm_num
      _ = ((genuine N).card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast genuine_cap hn
  unfold primeMass
  linarith only [hu,hl,sum_sdiff (f:=rough N) hs]

#print axioms margin_cost
#print axioms annulus
#print axioms prime_ceiling


open B90N03 (composites negative falsePlus)

def evenRows (N : ℕ) := (composites N).filter fun x =>
  (rem N x).primeFactorsList.length ≠ 3

theorem even_spec (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ evenRows N) :
    1 < rem N x ∧ ¬ (rem N x).Prime ∧
    A90N09.Coupled.wave N 2 (rem N x) = -1 ∧ A90N09.Coupled.wave N 4 (rem N x) = -1 := by
  obtain ⟨hc,h3⟩ := mem_filter.mp hx
  obtain ⟨hb,hg,hp,h4⟩ := B90N03.spec hc
  obtain ⟨_,hm,ht⟩ := mem_filter.mp (mem_filter.mp hc).1
  have hl := B90N03.cap hn hb ht
  unfold B90N03.plus at hm
  have hv : (rem N x).primeFactorsList.length % 2 ≠ 1 := by omega
  refine ⟨hg,hp,?_,h4⟩
  unfold B90N03.test at ht
  rw [A90N09.Coupled.wave,ht,A90N09.Coupled.phase,ite_eq_right hv,one_mul]

theorem split_minus (N : ℕ) :
    ((evenRows N).card:ℝ) + rank N 3 = ((composites N).card:ℝ) := by
  have hsub : composites N ⊆ box N := fun _ hx => (B90N03.spec hx).1
  have ht : rank N 3 = (((composites N).filter fun x =>
      (rem N x).primeFactorsList.length = 3).card:ℝ) := by
    unfold rank
    rw [← sum_boole]
    symm
    apply Eq.trans _ (sum_subset hsub ?_)
    · refine sum_congr rfl fun x hx => ?_
      have hv : rough N x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2.2
      rw [hv]
    intro x hx hn
    split
    next h3 =>
      by_contra ht
      have hv : B90N03.test N x = 1 := by
        unfold rough siftInd at ht
        unfold B90N03.test siftInd
        split <;> simp_all
      have hp : ¬(rem N x).Prime := by
        intro hp
        simp [Nat.primeFactorsList_prime hp] at h3
      have hg : 1 < rem N x := by
        by_contra! h
        interval_cases h' : rem N x <;> simp at h3
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,
        fun he => hp (mem_filter.mp he).2⟩,by simp [B90N03.plus,h3],hv⟩,hg⟩)
    rfl
  rw [ht,evenRows,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

theorem fifth (hn : threshold ≤ N) : falsePlus N = rank N 5 := by
  have h := B90N09.identity hn (k:=4) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_four hn] at h
  norm_num only [Nat.cast_ofNat] at h
  have a : pairWave N 4 = 3 * primeMass N + 3 * falsePlus N - negative N :=
    B90N03.signed hn
  have b : mass N = negative N + falsePlus N + primeMass N := B90N03.rough_eq N
  linarith only [h,a,b]

/-- Each row is used once. Rank three is negative only at phase four.
The two formulas retain the cost of the positive composite phases. -/
theorem phase_caps (hn : threshold ≤ N) (he : Even N) :
    pairWave N 2 + ((evenRows N).card:ℝ) ≤ 2 * (B b170 N:ℝ) +
      rank N 3 + rank N 5 + 0.00000000000000000642 * H N ∧
    pairWave N 4 + ((composites N).card:ℝ) ≤ 6 * (B b170 N:ℝ) +
      3 * rank N 5 + 0.00000000000000001926 * H N := by
  have a : pairWave N 4 = 3 * primeMass N + 3 * falsePlus N - negative N :=
    B90N03.signed hn
  have b : mass N = negative N + falsePlus N + primeMass N := B90N03.rough_eq N
  constructor <;> linarith only [a,b,(B90N09.low_modes hn).1,prime_ceiling hn he,
    (B90N03.boundary hn).1,split_minus N,fifth hn]

theorem composite_floor (hn : threshold ≤ N) (he : Even N) :
    3.955682364625361979 * H N ≤ 2 * (B b170 N:ℝ) +
      ((evenRows N).card:ℝ) + rank N 3 + rank N 5 ∧
    3.955682364625361979 * H N ≤ 2 * (B b170 N:ℝ) +
      ((composites N).card:ℝ) + rank N 5 ∧
    3.95568236462536198 * H N ≤ 2 * (B b170 N:ℝ) + refund N edge := by
  have hu := B90N03.unused_nn hn
  unfold B90N03.unused at hu
  refine ⟨?_,?_,?_⟩ <;> linarith only [hu,rejected hn he,(B90N03.boundary hn).2,
    split_minus N,fifth hn,P13.hpos (above hn)]

theorem full_floor (hn : threshold ≤ N) (he : Even N) :
    3.95568236462536198 * H N ≤ mass N :=
  (interior_floor hn he).trans (sum_le_sum_of_subset_of_nonneg (inside_sub hn)
    (fun x _ _ => B90N09.rough_nn N x))

theorem phase_debits (hn : threshold ≤ N) (he : Even N) :
    3.955682364625361979 * H N ≤ pairWave N 2 + 2 * ((evenRows N).card:ℝ) ∧
    11.867047093876085939 * H N ≤ pairWave N 4 + 4 * ((composites N).card:ℝ) := by
  have h : pairWave N 4 + 4 * negative N = 3 * mass N := B90N03.exact_negative hn
  constructor <;> linarith only [h,full_floor hn he,(B90N09.low_modes hn).1,
    (B90N03.boundary hn).2,split_minus N,P13.hpos (above hn)]

theorem witness_cost (hn : threshold ≤ N) (he : Even N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N)
    (h2 : pairWave N 2 ≤ 2.32 * H N) (h4 : pairWave N 4 = 7.12 * H N) :
    0.817841182312680989 * H N ≤ ((evenRows N).card:ℝ) ∧
    1.186761773469021484 * H N ≤ ((composites N).card:ℝ) ∧
    0.368920591156340488 * H N ≤ rank N 5 ∧
    1.55568236462536198 * H N ≤ refund N edge ∧
    pairWave N 6 ≤ 10.444317635374638059 * H N := by
  obtain ⟨u,v⟩ := phase_debits hn he
  have h := B90N09.identity hn (k:=6) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_six hn le_rfl] at h
  norm_num only [Nat.cast_ofNat] at h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h,hb,h2,h4,u,v,(phase_caps hn he).2,
    (composite_floor hn he).2.2,prime_ceiling hn he,full_floor hn he,P13.hpos (above hn)]

#print axioms even_spec
#print axioms split_minus
#print axioms phase_caps
#print axioms composite_floor
#print axioms phase_debits
#print axioms witness_cost


/- The two least factors of a five-factor false positive produce a
semiprime modulus with room left below the distribution level. -/
open V04 (size)
open A90N09.Joint (moduli)
def tags (N : ℕ) := (moduli N).filter fun q =>
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a * b = q ∧
    B90N09.cut ≤ size N a ∧ size N a ≤ 0.2 ∧
    size N b ≤ 0.20833333333333333334 ∧ size N a + size N b ≤ 0.4

theorem tag_mem (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N)
    {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
    (hd : a*b ∣ rem N x) (h1 : B90N09.cut ≤ size N a) (h2 : size N a ≤ 0.2)
    (h3 : size N b ≤ 0.20833333333333333334) (h4 : size N a + size N b ≤ 0.4) :
    a*b ∈ tags N := by
  have hN := show (1:ℝ) < N by exact_mod_cast (above hn)
  have hl := log_pos hN
  have hp := zero_lt_one.trans hN
  have ht : ((a*b:ℕ):ℝ) ≤ (N:ℝ)^(0.4:ℝ) := by
    rw [← log_le_log_iff (Nat.cast_pos.mpr (Nat.mul_pos ha.pos hb.pos))
      (rpow_pos_of_pos hp _),Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr ha.ne_zero)
      (Nat.cast_ne_zero.mpr hb.ne_zero),log_rpow hp]
    unfold size at h4
    rw [← add_div] at h4
    exact (div_le_iff₀ hl).mp h4
  have hq : a*b ≤ A90N09.Joint.Q N :=
    Nat.le_floor (ht.trans (rpow_le_rpow_of_exponent_le hN.le (by norm_num)))
  have small (r : ℕ) (hr : r.Prime) (hd : r ∣ a*b) : log r ≤ 0.41175 * log N := by
    rcases hr.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hr ha).mp h]
      linarith only [(div_le_iff₀ hl).mp h2,hl]
    rw [(Nat.prime_dvd_prime_iff_eq hr hb).mp h]
    linarith only [(div_le_iff₀ hl).mp h3,hl]
  have cop (r : ℕ) (hr : r.Prime) (hrd : r ∣ a*b) : r.Coprime N := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hn'
    obtain ⟨hxy,hp'⟩ := mem_filter.mp hx
    obtain ⟨ht,hm⟩ := mem_product.mp hxy
    have he := Nat.dvd_sub hn' (hrd.trans hd)
    unfold rem at he
    rw [Nat.sub_sub_self hp'] at he
    have big (p : ℕ) (h : p ∈ band N) (hd' : r ∣ p) : False := by
      have hg := log_lt_log (rpow_pos_of_pos hp _) (mem_filter.mp h).2.2
      rw [log_rpow hp,← (Nat.prime_dvd_prime_iff_eq hr (mem_filter.mp h).2.1).mp hd'] at hg
      unfold edge at hg
      linarith only [hg,small r hr hrd,hl]
    exact (hr.dvd_mul.mp he).elim (big _ ht) (big _ hm)
  have hc := Nat.coprime_mul_iff_left.mpr
    ⟨cop a ha (dvd_mul_right _ _),cop b hb (dvd_mul_left _ _)⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.mul_pos ha.pos hb.pos,hq⟩,hc⟩,Product85.smooth_of_factors small⟩,
    a,b,ha,hb,hab,rfl,h1,h2,h3,h4⟩

theorem five_tag (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ B90N03.fives N) :
    ∃ q ∈ tags N, q ∣ rem N x := by
  obtain ⟨hf,h5,ht⟩ := mem_filter.mp hx
  have hb : x ∈ box N := (mem_sdiff.mp hf).1
  have hr : rough N x ≠ 0 := by change B90N03.test N x ≠ 0; rw [ht]; norm_num
  let n := rem N x
  have hz : n ≠ 0 := by
    change n.primeFactorsList.length = 5 at h5
    intro h
    simp [h] at h5
  obtain ⟨a,b,c,d,e,heq⟩ : ∃ a b c d e, n.primeFactorsList = [a,b,c,d,e] := by
    change n.primeFactorsList.length = 5 at h5
    match h : n.primeFactorsList with
    | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp [h] at h5
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  have hp := Nat.prod_primeFactorsList hz
  have hv := A90N07.log_prod N n.primeFactorsList (hp.symm ▸ hz)
  rw [hp,heq] at hv
  rw [heq] at hs hp
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hv
  have ha : a ∈ n.primeFactorsList := by simp [heq]
  have hb' : b ∈ n.primeFactorsList := by simp [heq]
  have pa := Nat.prime_of_mem_primeFactorsList ha
  have pb := Nat.prime_of_mem_primeFactorsList hb'
  have hab := (List.pairwise_cons.mp hs).1 b (by simp)
  have mono {p q : ℕ} (h : p.Prime) (hpq : p ≤ q) : size N p ≤ size N q :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr h.pos)
      (Nat.cast_le.mpr hpq)) (log_natCast_nonneg N)
  have h1 := B90N09.factor_size hn hb hr ha
  have h2 := mono pa hab
  have h3 := mono pb ((List.pairwise_cons.mp hs.tail).1 c (by simp))
  have h4 := mono pb ((List.pairwise_cons.mp hs.tail).1 d (by simp))
  have h5' := mono pb ((List.pairwise_cons.mp hs.tail).1 e (by simp))
  have hu : size N n ≤ 1 := by
    have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
    rw [size,div_le_iff₀ hl,one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hd : a*b ∣ n := ⟨c*d*e,by simpa [mul_assoc] using hp.symm⟩
  refine ⟨a*b,tag_mem hn hb pa pb hab hd h1 ?_ ?_ ?_,hd⟩
  all_goals unfold B90N09.cut at h1
  all_goals linarith only [h1,h2,h3,h4,h5',hv,hu]

#print axioms tag_mem
#print axioms five_tag


def taggedAP (N q : ℕ) :=
  (A88N05.onAP (band N) (band N) N q).filter fun x => rough N x = 1

def taggedRows (N : ℕ) := (tags N).biUnion (taggedAP N)

/-- Use a union for the incidence test, so a row with several choices of
semiprime divisor is counted only once. -/
theorem tagged_bound (hn : threshold ≤ N) :
    rank N 5 ≤ ((taggedRows N).card:ℝ) ∧
    ((taggedRows N).card:ℝ) ≤ ∑ q ∈ tags N, ((taggedAP N q).card:ℝ) := by
  have hs : B90N03.fives N ⊆ taggedRows N := by
    intro x hx
    obtain ⟨q,hq,hd⟩ := five_tag hn hx
    have hb : x ∈ box N := (mem_sdiff.mp (mem_filter.mp hx).1).1
    refine mem_biUnion.mpr ⟨q,hq,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hb,?_⟩,(mem_filter.mp hx).2.2⟩⟩
    rw [ZMod.natCast_eq_natCast_iff]
    exact ((Q10.dvd_sub_iff_modEq (mem_filter.mp hb).2).mp hd).symm
  rw [← fifth hn,B90N03.falsePlus_eq hn]
  refine ⟨Nat.cast_le.mpr (card_le_card hs),?_⟩
  unfold taggedRows
  exact_mod_cast (card_biUnion_le (s:=tags N) (t:=taggedAP N))

def allComposite (N : ℕ) := composites N ∪ B90N03.fives N

theorem distinct (N : ℕ) : Disjoint (composites N) (B90N03.fives N) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := (mem_filter.mp (mem_filter.mp hx).1).2.1
  exact h (by simp [B90N03.plus,(mem_filter.mp hy).2.1])

theorem actual_composites (hn : threshold ≤ N) (he : Even N) :
    3.955682364625361979 * H N - 2 * (B b170 N:ℝ) ≤ ((allComposite N).card:ℝ) ∧
    ((allComposite N).card:ℝ) ≤ refund N edge ∧
    ∀ x ∈ allComposite N, x ∈ box N ∧ rough N x = 1 ∧
      1 < rem N x ∧ ¬(rem N x).Prime := by
  have h := (composite_floor hn he).2.1
  have hu := B90N03.unused_nn hn
  unfold B90N03.unused at hu
  have hc : ((allComposite N).card:ℝ) = ((composites N).card:ℝ) + falsePlus N := by
    rw [allComposite,card_union_of_disjoint (distinct N),Nat.cast_add,B90N03.falsePlus_eq hn]
  refine ⟨by linarith only [h,hc,fifth hn],by linarith only [hu,hc,(B90N03.boundary hn).1],?_⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨hb,hg,hp,_⟩ := B90N03.spec h
    exact ⟨hb,(mem_filter.mp (mem_filter.mp h).1).2.2,hg,hp⟩
  obtain ⟨hf,h5,ht⟩ := mem_filter.mp h
  obtain ⟨hb,hp⟩ := mem_sdiff.mp hf
  refine ⟨hb,ht,?_,fun h => hp (mem_filter.mpr ⟨hb,h⟩)⟩
  by_contra! hg
  interval_cases rem N x <;> simp at h5

theorem fourth_local (hn : threshold ≤ N) (he : Even N) :
    pairWave N 4 + ((composites N).card:ℝ) ≤ 6 * (B b170 N:ℝ) +
        3 * ((taggedRows N).card:ℝ) + 0.00000000000000001926 * H N ∧
    3.955682364625361979 * H N - 2 * (B b170 N:ℝ) - ((taggedRows N).card:ℝ) ≤
        ((composites N).card:ℝ) := by
  constructor <;> linarith only [(phase_caps hn he).2,(composite_floor hn he).2.1,
    (tagged_bound hn).1]

theorem witness_tags (hn : threshold ≤ N) (he : Even N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N)
    (h4 : 7.12 * H N ≤ pairWave N 4) :
    0.368920591156340488 * H N ≤ ((taggedRows N).card:ℝ) := by
  linarith only [(fourth_local hn he).1,(phase_debits hn he).2,hb,h4,P13.hpos (above hn)]

#print axioms tagged_bound
#print axioms actual_composites
#print axioms fourth_local
#print axioms witness_tags


/-- Lower bounds for both sides of phase four in terms of different
observables. No upper restriction on phase four is needed here. -/
theorem independent_ranks (hn : threshold ≤ N) (he : Even N) :
    3.95568236462536196 * H N + pairWave N 3 ≤
      6 * (B b170 N:ℝ) + 3 * rank N 4 ∧
    3.95568236462536195 * H N + pairWave N 4 ≤
      8 * (B b170 N:ℝ) + 4 * rank N 5 := by
  have h := B90N09.identity hn (k:=4) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_four hn] at h
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith only [h,(B90N09.low_modes hn).2,full_floor hn he,
    prime_ceiling hn he,P13.hpos (above hn)]

theorem rank_four_debit (N : ℕ) : rank N 4 ≤ ((evenRows N).card:ℝ) := by
  have hs : evenRows N ⊆ box N :=
    fun _ hx => (B90N03.spec (mem_filter.mp hx).1).1
  unfold rank
  rw [← sum_subset hs (by
    intro x hx ho
    split
    next h4 =>
      by_contra ht
      have hv : B90N03.test N x = 1 := by
        unfold rough siftInd at ht
        unfold B90N03.test siftInd
        split <;> simp_all
      have hp : ¬(rem N x).Prime := by
        intro hp
        simp [Nat.primeFactorsList_prime hp] at h4
      have hg : 1 < rem N x := by
        by_contra! h
        interval_cases rem N x <;> simp at h4
      exact ho (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,
        fun he => hp (mem_filter.mp he).2⟩,by simp [B90N03.plus,h4],hv⟩,hg⟩,by omega⟩)
    rfl)]
  apply le_trans (b:=∑ _x ∈ evenRows N, (1:ℝ))
  · exact sum_le_sum fun x _ => by unfold rough siftInd; split_ifs <;> norm_num
  simp

theorem simultaneous (hn : threshold ≤ N) (he : Even N)
    (hb : (B b170 N:ℝ) ≤ 1.2 * H N) (h3 : 4.72 * H N ≤ pairWave N 3)
    (h4 : 7.12 * H N ≤ pairWave N 4) :
    0.49189412154178732 * H N ≤ ((evenRows N).card:ℝ) ∧
    0.368920591156340487 * H N ≤ rank N 5 := by
  obtain ⟨a,b⟩ := independent_ranks hn he
  constructor <;> linarith only [a,b,hb,h3,h4,rank_four_debit N,P13.hpos (above hn)]

#print axioms independent_ranks
#print axioms rank_four_debit
#print axioms simultaneous

#print axioms floor_mass
#print axioms sorted_cap
#print axioms volume
#print axioms inside_sub
#print axioms margin_volume
#print axioms fifth
#print axioms full_floor
#print axioms distinct
end Article169.A92N03
