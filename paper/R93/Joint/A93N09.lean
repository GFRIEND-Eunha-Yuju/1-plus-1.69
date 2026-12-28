import Pooled92

/-! Actual diagonal counts in the pooled row. Keep the full excess on the
00 cell when substituting the mixed ledger of B90N11. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 70000000
open scoped Classical
namespace Article169.A93N09
open Finset Real Sift Charge55
open A85N12 (Account)
open B90N11 (root singleton_price joint_error)
variable {N p : ℕ}
open A86N17 (rest pairCredit splitSaving saved)
open private Article169.A86N17.reserve_price Article169.A86N17.local_loss from A86N17
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)
local notation "fee0" => Article169.Next75A17.fee
def benchmark (N : ℕ) := 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary))
def excess (N : ℕ) := BQ16.diag N 0 + fee0 N 0 - benchmark N - 2 * plus00 N

theorem excess_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ excess N := by
  unfold excess benchmark
  linarith only [price00 hn he]

/- The ledger elimination follows B90N11.biasedCore, substituting equality
on the 00 cell in place of its one-sided bound. -/
private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold excess benchmark; exact le_of_eq (by ring)
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Article169.A86N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    Article169.A86N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * excess N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841536565495886736 * H N + 66.841536565540872863 * (H N / log N) +
      saved N + 11.6595771 * excess N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms signed

/-- The correction is additional to Pooled92.saved, including its plus00. -/
def gain (N : ℕ) := 11.6595771 * excess N + 9.7723229 * wideErr N

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N := by
  have hw : 0 ≤ wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold gain
  linarith only [excess_nonneg hn he,hw]

theorem strengthened (hn : threshold ≤ N) (he : Even N) :
    66.841546145623182611 * H N + Pooled92.saved N + gain N < Budget64.S N := by
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := signed hn he
  unfold saved at h
  unfold Pooled92.saved gain
  linarith only [h,A86N17.rest_nn hn,hs,A79N17.singleCredit_nonneg N,
    A86N17.pairCredit_nonneg N,A92N11.slack hn he,A92N11.pure_slack hn he,
    P13.hpos (above hn)]

open Angle Tables
theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (Pooled92.fee N - gain N / H N / 18) ∧
      Budget64.rowFee N < Pooled92.fee N - gain N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : 66.841546145623182611 <
      (Budget64.S N - Pooled92.saved N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [strengthened hn he]
  rw [sub_div,sub_div] at h
  have hs : Budget64.rowFee N < Pooled92.fee N - gain N / H N / 18 := by
    unfold Pooled92.fee Budget64.rowFee R
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

open Pricing
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Pooled92.cap N + gain N - Top.total N) / 18 <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hx : (R - 18 * Pooled92.fee N) * H N + gain N < Budget64.S N := by
    rw [← lt_sub_iff_add_lt,← lt_div_iff₀ hp,sub_div]
    have hs := (rows hn he).2
    unfold Budget64.rowFee at hs
    linarith only [hs]
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (Pooled92.estimate_bounds hn he).2)
  unfold Pooled92.cap Pooled92.room
  linarith only [ht,hx,hu,Ledger65.balance hn false,hp]

#print axioms rows
#print axioms margin

open Anchor57 (start)
open private Article169.A90N08.marginal from A90N08
open private Article169.A81N17.cell_nn from A81N17

theorem fee_le (N : ℕ) : fee0 N 0 ≤ wideErr N := by
  have h : fee0 N 0 ≤ pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hc := Article169.A81N17.cell_nn N
  linarith only [h,Article169.A90N08.marginal N,hc 0 8,hc 0 9,hc 0 10]

theorem fee_small (hn : threshold ≤ N) (he : Even N) :
    fee0 N 0 ≤ 4.901e-12 * H N := by
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [fee_le N,B90N06.corrected hn he,hs,ht,P13.hpos (above hn)]

/-- Rows with at least one 00 pair, counted once each. -/
def occupied (N : ℕ) := (Base57.clean N).filter fun p => 2 ≤ (start N p).card

theorem disjoint_bad (hn : threshold ≤ N) :
    Disjoint (occupied N) (A90N13.badRows N) := by
  refine disjoint_left.mpr fun p hu hb => ?_
  obtain ⟨hc,hs⟩ := mem_filter.mp hu
  obtain ⟨_,r,q,hr,hq,_,e,_⟩ := mem_filter.mp hb
  have hl : (N-p).primeFactorsList.length = 2 := by
    rw [e,(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq]
  have hh := B90N07.miss_one hn hc (y:=0.1345) (by rw [hl]; norm_num)
  have hk := B90N07.pack_le (mem_inter.mp hc).1
  unfold B90N07.pack at hk
  omega

theorem distinct_bound (hn : threshold ≤ N) :
    BQ16.diag N 0 ≤ ((occupied N).card:ℝ) + 2 * Base58.triples N + H N / 10^107 := by
  let s := (V20.survivors N).filter fun p => 2 ≤ (start N p).card
  have h : BQ16.diag N 0 ≤ (s.card:ℝ) + 2 * Base58.triples N := by
    change (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) ≤ _
    unfold s Base58.triples
    rw [← sum_boole,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hl := B90N07.pack_le hp
    unfold B90N07.pack at hl
    have hf := B90N07.marks_le hp 0.1345
    have hh := B90N07.size_limit hn hp
    have ht : ∀ i ∈ range 12, i.choose 2 ≤ (if 2 ≤ i then 1 else 0) + 2 * i.choose 3 := by
      decide +kernel
    have hv := ht (start N p).card (mem_range.mpr (by omega))
    split_ifs at hv ⊢ <;> exact_mod_cast hv
  have hs : s \ occupied N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hp
    obtain ⟨hv,hk⟩ := mem_filter.mp hu
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun he => ho (mem_filter.mpr
      ⟨mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨hpr,he⟩⟩,hk⟩)
  have ho : occupied N ⊆ s := fun p hp =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have herr : ((s \ occupied N).card:ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Exceptions.removed_card hn)
  have heq : ((s \ occupied N).card:ℝ) + ((occupied N).card:ℝ) = (s.card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card ho
  linarith only [h,herr,heq]

#print axioms disjoint_bad
#print axioms distinct_bound

open private Article169.BN17.first_sub from Route58.N17
open private Article169.A92N11.k from A92N11
open A92N11 (err error first_bound rad)
local notation "k₃" => Article169.A92N11.k

/-- The benchmark is for multiplicities. Only two copies of the pure
third moment need be deducted to count distinct rows. -/
theorem population (hn : threshold ≤ N) (he : Even N) :
    0.17156110148 * (H N + H N / log N) + 2 * plus00 N + excess N <
      ((occupied N).card:ℝ) := by
  have hu : (∑ t ∈ (J12a.band N 0).powersetCard 3, err N t) ≤ 4.902e-12 * H N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) (error hn he)
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
  have hh : Base58.triples N ≤
      k₃ * 0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
    rw [Base58.triples,BM17.anchor_eq]
    refine le_trans ?_ (add_le_add (first_bound hn he) hu)
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (rad N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := P13.hpos (above hn)
  unfold Article169.A92N11.k at hh
  unfold excess benchmark
  linarith only [distinct_bound hn,fee_small hn he,hh,D89N01.Density.base_tight hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem separated (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + 0.17156110148 * (H N + H N / log N) + 2 * plus00 N + excess N <
      ((A90N13.badRows N ∪ occupied N).card:ℝ) := by
  rw [card_union_of_disjoint (disjoint_bad hn).symm,Nat.cast_add]
  change _ < (B b170 N:ℝ) + _
  linarith only [population hn he]

#print axioms population
#print axioms separated

/- Propagate the same 00 correction through the pair estimate of A92N06
and Best92. The pooled and counting branches are alternatives. -/
section Count
open A92N06 (mix03 cell_le)
open Best92 (reserve)
open private Article169.A77N17.rectangle Article169.A77N17.rate Article169.A77N17.pair
  Article169.A77N17.pairMass Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.A90N08.disjoint_tags Article169.A90N08.marginal from A90N08
open private Article169.A85N04.widened from A85N04
theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    1.710753537229264 * H N + 4 * A78N17.plus00 N + 2 * excess N - 3 * A80N17.wideErr N ≤ A90N08.pairs N := by
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hp := P13.hpos (above hn)
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + excess N - fee0 N 0 = BQ16.diag N 0 := by unfold excess benchmark; ring
  unfold A90N08.pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,D89N01.Density.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),h00,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,mix03 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    Article169.A90N08.disjoint_tags N,Article169.A90N08.marginal N,Article169.A85N04.widened N,
    cell_le (N:=N) 3 (by decide)]
open A90N18 (Y)
open Reverse92 (score)
open Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y_lt joint_product)
open A92N18 (scored)
open A92N16 (recovery)
theorem shared (hn : threshold ≤ N) (he : Even N) :
    (2 * 0.999778930155677 - 1.475380470444727869391 - 0.188531767166932454/3) * BE11.base N +
      (1.710753537229264/3 - 5.04e-13 - 4e-61 - 4.900001e-12) * H N +
      4/3 * A78N17.plus00 N + 2/3 * excess N ≤ scored N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold scored
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (A92N18.grid hn) hbase,
    A92N18.first hn he,pair_price hn he,B90N06.corrected hn he,h1,h3]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.522531937311758456 * H N + 5.95228075823478884 * (H N / log N) + 4/3 * A78N17.plus00 N + 2/3 * excess N < scored N := by
  have h := shared hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.532971647325989145102 * H N + 2 * reserve N + 2/3 * excess N + 2 * H N / 10^107 < score N := by
  unfold score reserve
  have h := anchor hn he
  unfold scored at h
  linarith only [h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    A92N06.boost hn he,Union92.combined hn,Union92.crowded_le hn,A92N08.short_bound hn he,B90N08.cross_lower hn he,
    A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem fresh (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + reserve N + excess N / 3 < ((B90N16.fresh N).card:ℝ) := by
  have h := lower hn he
  unfold score at h
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem count00 (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + reserve N + excess N / 3 + (B90N16.spare N).card < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add,add_comm ((B90N16.spare N).card:ℝ)]
  exact add_lt_add_left (fresh hn he) _
theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.053130221491652246551 * H N + reserve N + excess N / 3 + (B90N16.spare N).card <
      (D b170 N:ℝ) + A90N09.Coupled.pairWave N 4 / 8 := by
  have h := count00 hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

theorem bad_required (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.766482384404994572551 * H N + reserve N + excess N / 3 +
      (B90N16.spare N).card < (B b170 N:ℝ) ∧
    Pooled92.cap N + gain N < Top.total N := by
  have h := count00 hn he
  rw [P01.split b170,Nat.cast_add] at h
  constructor <;> linarith only [h,hd,margin hn he]

#print axioms count00
#print axioms wave
#print axioms bad_required
end Count
open private Article169.BQ16.diag_eq from Route60.Q16
open private Article169.BM17.in_early from Route57.M17
open private Article169.Next75A17.fee_bound Article169.Next75A17.same from Next75A17

/-- L1 deviation of the actual sifted pair counts from their local prices.
This measures variation before cancellation between moduli. -/
def variation (N : ℕ) := ∑ t ∈ (J12a.band N 0).powersetCard 2,
  |V04.restricted N ordinary (fun _ => 1) (modulus t) -
    Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)|

private theorem local_cost (x y z : ℝ) (h : y ≤ x) :
    |x-z| + 2 * max 0 (y-z) + z ≤ x + 2 * |y-z| := by
  rcases le_total 0 (y-z) with h₁|h₁
  · rw [max_eq_right h₁,abs_of_nonneg h₁,abs_of_nonneg (by linarith : 0 ≤ x-z)]
    linarith
  rw [max_eq_left h₁,abs_of_nonpos h₁]
  rcases le_total 0 (x-z) with h₂|h₂
  · rw [abs_of_nonneg h₂]; linarith
  rw [abs_of_nonpos h₂]; linarith

theorem variation_bound (hn : threshold ≤ N) (he : Even N) :
    variation N ≤ excess N + fee0 N 0 := by
  let S := (J12a.band N 0).powersetCard 2
  have hs : S ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (ht hx),hc⟩
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ Article169.Next75A17.fee N 0 :=
    Article169.Next75A17.fee_bound (fun _ hx ↦ mem_union_left _ (hs hx)) (Article169.Next75A17.same N 0)
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  have hv : variation N + 2 * plus00 N +
      (∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)) ≤
      BQ16.diag N 0 + 2 * ∑ t ∈ S, BG08.loss N (BE07.radius N) t := by
    rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
    unfold variation plus00 S
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    exact local_cost _ _ _ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).1
  unfold excess benchmark
  linarith only [hv,hm,herr]

theorem gain_variation (hn : threshold ≤ N) (he : Even N) :
    9.7723229 * variation N + 1.8872542 * excess N ≤ gain N := by
  unfold gain
  linarith only [variation_bound hn he,fee_le N]

theorem variation_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pooled92.cap N + 9.7723229 * variation N + 1.8872542 * excess N - Top.total N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [margin hn he,gain_variation hn he]

#print axioms variation_margin

/-- The new population is disjoint even from all two-factor rows.
It must enter by repricing, never by adding its cardinality to D. -/
theorem not_two (hn : threshold ≤ N) (hp : p ∈ occupied N) : ¬ Two (N-p) := by
  intro h
  obtain ⟨hc,hs⟩ := mem_filter.mp hp
  have ht := B90N07.short (N-p) h
  have hh := B90N07.miss_one hn hc (y:=0.1345) (by
    have hb : ((N-p).primeFactorsList.length:ℝ) ≤ 2 := by exact_mod_cast ht
    linarith only [hb])
  have hk := B90N07.pack_le (mem_inter.mp hc).1
  unfold B90N07.pack at hk
  omega

#print axioms not_two
#print axioms gain_nn
#print axioms gain_variation

/-- Positive discrepancies of actual counts, with the same density and
the same set of moduli as plus00. -/
def actualPlus (N : ℕ) := ∑ t ∈ (J12a.band N 0).powersetCard 2,
  max 0 (V04.restricted N ordinary (fun _ => 1) (modulus t) -
    Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))

private theorem local_positive (x y z : ℝ) (h : y ≤ x) :
    max 0 (x-z) + max 0 (y-z) + z ≤ x + |y-z| := by
  rcases le_total 0 (y-z) with h₁|h₁
  · rw [max_eq_right h₁,abs_of_nonneg h₁,max_eq_right (by linarith : 0 ≤ x-z)]
    linarith
  rw [max_eq_left h₁,abs_of_nonpos h₁]
  rcases le_total 0 (x-z) with h₂|h₂
  · rw [max_eq_right h₂]; linarith
  rw [max_eq_left h₂]; linarith

theorem sandwich (hn : threshold ≤ N) (he : Even N) :
    actualPlus N - excess N ≤ plus00 N ∧
    plus00 N ≤ min (actualPlus N) (4.901e-12 * H N) := by
  let S := (J12a.band N 0).powersetCard 2
  have hs : S ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (ht hx),hc⟩
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ Article169.Next75A17.fee N 0 :=
    Article169.Next75A17.fee_bound (fun _ hx ↦ mem_union_left _ (hs hx)) (Article169.Next75A17.same N 0)
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  constructor
  · have hv : actualPlus N + plus00 N +
        (∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)) ≤
        BQ16.diag N 0 + ∑ t ∈ S, BG08.loss N (BE07.radius N) t := by
      rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
      unfold actualPlus plus00 S
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      exact local_positive _ _ _ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus t) (BE07.radius N t)).1
    unfold excess benchmark
    linarith only [hv,hm,herr]
  refine le_min ?_ (le_trans ?_ (herr.trans (fee_small hn he)))
  · unfold plus00 actualPlus
    exact sum_le_sum fun t _ => max_le_max le_rfl (sub_le_sub
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1 le_rfl)
  · unfold plus00 S
    exact sum_le_sum fun t _ => max_le (abs_nonneg _) (le_abs_self _)

theorem actual_count (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + (actualPlus N + plus00 N) / 3 +
    Union92.liftSum N / 36 + A92N16.recovery N (B90N16.tailS N) (Tail90.tailT N) / 6 +
    (B90N16.spare N).card < (D b170 N:ℝ) + (B b170 N:ℝ) := by
  have h := count00 hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold Best92.reserve at h
  linarith only [h,(sandwich hn he).1]

#print axioms sandwich
#print axioms actual_count
end Article169.A93N09
