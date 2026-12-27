import R64A16
import R64A03
import Route60.Q05

/-! Two nested collision counts and the unpriced part of the single-anchor rank window. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.R66A15
open Finset Base59 Base60 Shift59 BQ18 R64A16 Duo55
open private Article169.BQ14.Cover Article169.BQ14.first_cover Article169.BQ14.scaled
  Article169.BQ14.value Article169.BQ14.transpose Article169.BQ14.moment
  Article169.BQ14.support Article169.BQ14.mainSum from Route60.Q14
open private Article169.BN05.covers Article169.BN05.tile_band from Route58.N05
open private Article169.BQ13.off_split from Route60.Q13

variable {N p j : ℕ}

private theorem bandCover (hn : threshold ≤ N) :
    Article169.BQ14.Cover N (J12a.band N 1) (range 6 \ range 3) := by
  have he : J12a.band N 1 ⊆ early N := by
    intro q hq
    obtain ⟨hr,hl⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hr,by omega⟩
  refine ⟨sdiff_subset.trans (range_mono (by decide)),he,fun q hq ↦ ?_⟩
  obtain ⟨i,hi,ht⟩ := Article169.BN05.covers hn (he hq)
  have hl := (mem_filter.mp (Article169.BN05.tile_band hn (mem_range.mp hi) ht)).2
  have hu := (mem_filter.mp hq).2
  exact ⟨i,mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h ↦ by
    have := mem_range.mp h
    omega⟩,ht⟩

private theorem numeric :
    Article169.BQ14.value (range 3) (range 6 \ range 3) ≤ 0.005423111944294 := by
  decide +kernel

/-- A triple with both non-anchor primes in band 1. Each unordered pair is counted once. -/
theorem first_collisions (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ Base59.single N, ((Direct60.bandHits N p 1).card.choose 2 : ℝ)) ≤
      0.034985452333 * H N := by
  have hs := Article169.BQ14.first_cover hn
  have ht := bandCover hn
  have hd : Disjoint (J12a.band N 0) (J12a.band N 1) := by
    refine disjoint_left.mpr fun q hq hr ↦ ?_
    have h := (mem_filter.mp hq).2
    have g := (mem_filter.mp hr).2
    omega
  have hm : Article169.BQ14.mainSum N (J12a.band N 0) (J12a.band N 1) ≤ 0.034985452332 * H N :=
    Article169.BQ14.scaled hn he hs ht hd numeric (by norm_num) (by norm_num)
  have hu := BM17.sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
  have hv : Base59.single N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  calc
    _ ≤ Article169.BQ14.moment N (J12a.band N 0) (J12a.band N 1) := by
      unfold Article169.BQ14.moment
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv fun _ _ _ ↦ by positivity)
      refine sum_le_sum fun p hp ↦ ?_
      change _ ≤ ((Anchor57.start N p).card : ℝ) * _
      rw [(mem_filter.mp hp).2,Nat.cast_one,one_mul]
      exact le_rfl
    _ ≤ _ := by
      rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
      refine (hu.trans (add_le_add hm le_rfl)).trans ?_
      linarith only [Band55.small_error hn hb,P13.hpos (above hn)]

/-- Exact slack in k ≤ 1 + choose k 2. Both missing and third or later hits contribute. -/
def slack (k : ℕ) : ℝ := if k = 0 then 1 else ((k-1).choose 2 : ℝ)

private theorem slack_eq (k : ℕ) : (k:ℝ) + slack k = 1 + (k.choose 2:ℝ) := by
  cases k with
  | zero => norm_num [slack]
  | succ k =>
    simp only [slack,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ,
      Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    ring

/-- All corrections are nonnegative on single-anchor complements. -/
def extra (N p : ℕ) : ℝ :=
  BN19.anchorSum N p - 100/1149 +
    0.16 * slack (Base60.b N p) + 0.015 * slack (Direct60.bandHits N p 1).card

theorem extra_nonneg (hp : p ∈ Base59.single N) : 0 ≤ extra N p := by
  have hs (k : ℕ) : 0 ≤ slack k := by unfold slack; split <;> positivity
  exact add_nonneg (add_nonneg (sub_nonneg.mpr (anchor_range hp).1)
    (mul_nonneg (by norm_num) (hs _))) (mul_nonneg (by norm_num) (hs _))

def collisionCost (N p : ℕ) : ℝ :=
  0.16 * ((Base60.b N p).choose 2 : ℝ) +
    0.015 * ((Direct60.bandHits N p 1).card.choose 2 : ℝ)

theorem row_floor (N j : ℕ) :
    rankCost N j + (∑ p ∈ row N j, extra N p) ≤
      (∑ p ∈ row N j, saving N p) + ∑ p ∈ row N j, collisionCost N p := by
  rw [rankCost,mul_comm _ ((row N j).card : ℝ),← nsmul_eq_mul,← sum_const,
    ← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  unfold extra saving collisionCost paid
  rw [(mem_filter.mp hp).2]
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith only [slack_eq (Base60.b N p),slack_eq (Direct60.bandHits N p 1).card]

/-- Benefit over the old rank window, beyond the cheaper pair bound. -/
def improvement (N : ℕ) := ∑ j ∈ Icc 5 9, ∑ p ∈ row N j, extra N p

theorem improvement_nonneg (N : ℕ) : 0 ≤ improvement N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ hp ↦ extra_nonneg (mem_filter.mp hp).1

theorem recovery_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ j ∈ Icc 5 9, rankCost N j) + improvement N ≤
      recovery N + 0.022877819019715 * H N := by
  have h := sum_le_sum (s := Icc 5 9) (fun j _ ↦ row_floor N j)
  rw [sum_add_distrib,sum_add_distrib,← recovery,← improvement] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold row
  rw [sum_fiberwise_eq_sum_filter (g := fun p ↦ (N-p).primeFactorsList.length)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun p _ _ ↦ by unfold collisionCost; positivity) ?_
  unfold collisionCost
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [Direct60.collisions hn he hb,first_collisions hn he hb]

theorem rank_window (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
      (∑ j ∈ Icc 5 9, rankCost N j) + improvement N < 1.142592270237590 * H N := by
  linarith only [recovery_floor hn he hb,size_window hn he hb]

theorem count_of_ranks (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hr : 0.409298751585528800768060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
        (∑ j ∈ Icc 5 9, rankCost N j) + improvement N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply R64A03.count hn he hb _ (by norm_num [Band59.index,b170])
  linarith only [Article169.R66A15.rank_window hn he hb,hr]

theorem count_of_sizes (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hr : 0.409298751585528800768060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
        ∑ j ∈ Icc 5 9, rankCost N j) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count_of_ranks hn he hb (hr.trans (le_add_of_nonneg_right (improvement_nonneg N)))

/-! An independent lower bound using the *upper* sieve for the payments. -/

open Sift Charge55
open Anchor57 (pairs block start actual)
open private Article169.BQ05.rate Article169.BQ05.tile_rate from Route60.Q05
open private Article169.BN05.fee Article169.BN05.budget Article169.BN05.piece
  Article169.BN05.coeffs Article169.BN05.grid Article169.BN05.entry Article169.BN05.weight
  Article169.BN05.tile Article169.BN05.tile_early Article169.BN05.rectangle
  Article169.BN05.entry_nonneg Article169.BN05.pair_point Article169.BN05.gap_bounds
  Article169.BN05.gap Article169.BN05.edge Article169.BN05.spanQ from Route58.N05
open private Article169.BF15.main from Route56.F15
open private Article169.BM15.discrepancy from Route57.M15

variable {i k : ℕ}

private def tax (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0.178 + x else if k = 1 then 0.175 else 0.16

private def taxQ (k i : ℕ) : ℚ :=
  if k = 0 then 0.178 + Article169.BN05.edge (i+1) else if k = 1 then 0.175 else 0.16

private def cell (k i j : ℕ) : ℚ :=
  if i / 3 = 0 ∧ j / 3 = k then
    taxQ k i * (Article169.BN05.budget i j / Article169.BN05.fee i j) else 0

private def price (k : ℕ) := ∑ i ∈ range 9, ∑ j ∈ range 9, cell k i j

set_option maxHeartbeats 12000000 in
private theorem price_cert : price 0 + price 1 + price 2 ≤ 0.018980640693904 := by
  decide +kernel

private theorem tax_bounds {r : ℕ} (hr : r ∈ J12a.band N 0) (k : ℕ) :
    0 ≤ tax k (V04.size N r) ∧ tax k (V04.size N r) ≤ 1 := by
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  unfold tax
  split_ifs <;> constructor <;> linarith only [hl,hu]

private theorem tax_tile (hn : threshold ≤ N) (hi : i < 9) {r : ℕ}
    (hr : r ∈ Article169.BN05.tile N i) (k : ℕ) :
    tax k (V04.size N r) ≤ (taxQ k i:ℝ) := by
  have h := (Article169.BN05.gap_bounds hn hi hr).2
  unfold Article169.BN05.gap Article169.BN05.spanQ at h
  rw [Rat.cast_sub] at h
  unfold tax taxQ V04.size
  split_ifs <;> push_cast <;> linarith only [h]

private theorem grid_cell (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) (k : ℕ) :
    (∑ x ∈ J12a.band N 0 ×ˢ J12a.band N k, tax k (V04.size N x.1) *
      (Article169.BN05.entry N x (i,j) / Article169.BQ05.rate N x)) ≤ (cell k i j:ℝ) := by
  let T := Article169.BN05.tile N i ×ˢ Article169.BN05.tile N j
  let S := J12a.band N 0 ×ˢ J12a.band N k
  have ht (x : ℕ × ℕ) (hx : x ∈ T) : x ∈ S ↔ i / 3 = 0 ∧ j / 3 = k := by
    have hp := mem_filter.mp (Article169.BN05.tile_band hn hi (mem_product.mp hx).1)
    have hq := mem_filter.mp (Article169.BN05.tile_band hn hj (mem_product.mp hx).2)
    simp only [S,mem_product,J12a.band,mem_filter,hp.1,hq.1,hp.2,hq.2,true_and]
  change (∑ x ∈ S, tax k (V04.size N x.1) *
    ((if x ∈ T then Article169.BN05.piece N i j x else 0) / Article169.BQ05.rate N x)) ≤ _
  simp only [ite_div,zero_div,mul_ite,mul_zero,← sum_filter]
  by_cases h : i / 3 = 0 ∧ j / 3 = k
  · have he : S.filter (· ∈ T) = T := by
      ext x
      rw [mem_filter,and_iff_right_of_imp (fun hx ↦ (ht x hx).mpr h)]
    have hf := (Article169.BN05.coeffs hi hj).1
    have hz : 0 ≤ (taxQ k i:ℝ) := by
      have hq : ∀ t ∈ range 9, 0 ≤ Article169.BN05.edge (t+1) := by decide +kernel
      have ha := hq i (mem_range.mpr hi)
      apply Rat.cast_nonneg.mpr
      unfold taxQ
      split_ifs <;> positivity
    rw [he,cell,ite_eq_left h,Rat.cast_mul,Rat.cast_div]
    have hw : (∑ x ∈ T, Article169.BN05.piece N i j x / (Article169.BN05.fee i j:ℝ)) ≤
        (Article169.BN05.budget i j:ℝ) / (Article169.BN05.fee i j:ℝ) := by
      rw [← Finset.sum_div,sum_product,sum_comm]
      exact div_le_div_of_nonneg_right (Article169.BN05.rectangle hn hi hj) hf
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hz)
    rw [mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [Article169.BQ05.tile_rate hn hi hj hx]
    have hg := Article169.BN05.entry_nonneg hn x (i,j)
      (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩)
    change 0 ≤ if x ∈ T then Article169.BN05.piece N i j x else 0 at hg
    rw [ite_eq_left hx] at hg
    exact mul_le_mul_of_nonneg_right (tax_tile hn hi (mem_product.mp hx).1 k)
      (div_nonneg hg hf)
  · have he : S.filter (· ∈ T) = ∅ :=
      filter_eq_empty_iff.mpr fun x hs hx ↦ h ((ht x hx).mp hs)
    rw [he,sum_empty,cell,ite_eq_right h,Rat.cast_zero]

private def weight (N k : ℕ) (x : ℕ × ℕ) :=
  tax k (V04.size N x.1) * (Article169.BN05.weight N x / Article169.BQ05.rate N x)

private theorem grid_sum (hn : threshold ≤ N) (k : ℕ) :
    (∑ x ∈ J12a.band N 0 ×ˢ J12a.band N k, weight N k x) ≤ (price k:ℝ) := by
  unfold weight Article169.BN05.weight Article169.BN05.grid price
  simp only [Finset.sum_div,mul_sum,Rat.cast_sum]
  rw [sum_comm,sum_product]
  exact sum_le_sum fun _ hi ↦ sum_le_sum fun _ hj ↦
    grid_cell hn (mem_range.mp hi) (mem_range.mp hj) k

private theorem early_sub (hk : k < 3) : J12a.band N k ⊆ early N := by
  intro q hq
  obtain ⟨hr,hl⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hr,by omega⟩

private theorem rate_pos (hk : k < 3) {x : ℕ × ℕ}
    (hx : x ∈ J12a.band N 0 ×ˢ J12a.band N k) : 0 < Article169.BQ05.rate N x := by
  have h : ∀ t : Fin 3, 0 < Base58.tariff [0,t.val] := by decide +kernel
  rw [Article169.BQ05.rate,(mem_filter.mp (mem_product.mp hx).1).2,
    (mem_filter.mp (mem_product.mp hx).2).2]
  exact div_pos (Int.cast_pos.mpr (h ⟨k,hk⟩)) (by norm_num)

private def charged (N k : ℕ) :=
  ∑ x ∈ pairs N k, tax k (V04.size N x.1) * actual N x

private theorem block_tax (hn : threshold ≤ N) (he : Even N) (hk : k < 3) :
    charged N k ≤ BE11.base N * (price k:ℝ) + 6 * totalErr N := by
  have hz : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : (∑ x ∈ pairs N k, weight N k x) ≤ (price k:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (grid_sum hn k)
    intro x hx _
    exact mul_nonneg (tax_bounds (mem_product.mp hx).1 k).1
      (div_nonneg (sum_nonneg (Article169.BN05.entry_nonneg hn x)) (rate_pos hk hx).le)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw hz)
    (BM15.error hn he (show k < 16 by omega)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have h := Article169.BN05.pair_point hn he (early_sub (by decide) hp) (early_sub hk hq) hne
  rw [BN04.pair hne] at h
  have hu : Article169.BF15.main N {x.1,x.2} ≤
      BE11.base N * (Article169.BN05.weight N x / Article169.BQ05.rate N x) := by
    rw [← mul_div_assoc,le_div_iff₀ (rate_pos hk hm),mul_comm]
    exact h
  have ha : actual N x ≤ Article169.BF15.main N {x.1,x.2} +
      Article169.BM15.discrepancy N {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (BE07.radius N {x.1,x.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨hl,hc⟩ := tax_bounds hp k
  refine (mul_le_mul_of_nonneg_left ha hl).trans ?_
  rw [mul_add,weight,mul_left_comm (BE11.base N)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hl)
    (mul_le_of_le_one_left (abs_nonneg _) hc)

/-- Total duplicate-anchor and mixed-band costs, on one common density. -/
private theorem tax_sum (hn : threshold ≤ N) (he : Even N) :
    charged N 0 + 0.175 * block N 1 + 0.16 * block N 2 ≤
      BE11.base N * 0.018980640693904 + 18 * totalErr N := by
  have h1 := block_tax hn he (by decide : 1 < 3)
  have h2 := block_tax hn he (by decide : 2 < 3)
  have h : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hv := mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr price_cert) h
  push_cast at hv
  simp only [charged,tax,ite_true,ite_false,show (1:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,← mul_sum] at h1 h2
  unfold block
  linarith only [h1,h2,hv,block_tax hn he (by decide : 0 < 3)]

open private Article169.R64A03.weighted Article169.R64A03.integral0 from R64A03

private def gross (N : ℕ) :=
  ∑ r ∈ J12a.band N 0, (0.178 + V04.size N r) * S14.count N r

private theorem gross_bound (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * (5372585408485546321910638158189/105049240000000000000000000000000:ℝ)
      - 0.849 * totalErr N ≤ gross N := by
  have h := Article169.R64A03.weighted hn he (by norm_num) (Article169.R64A03.integral0 hn)
  rw [Base58.bonus,BM19.boosted_mass,BM01.mass hn,Band55.count_band] at h
  unfold gross
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h]

private theorem front (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.4149760588139 * H N + 0.566 * (H N / 10^150) <
      gross N - charged N 0 - 0.175 * block N 1 - 0.16 * block N 2 := by
  linarith only [gross_bound hn he,tax_sum hn he,AnchorPrice57.scale hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

private def credit (N p : ℕ) := 0.178 + BN19.anchorSum N p

private theorem transpose_gross (N : ℕ) :
    gross N = ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, (0.178 + V04.size N r) := by
  simp only [start,sum_filter,gross]
  rw [sum_comm (s := V20.survivors N)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private theorem transpose_tax (N : ℕ) :
    charged N 0 = ∑ p ∈ V20.survivors N, ∑ r ∈ start N p,
      (0.178 + V04.size N r) * (((start N p).erase r).card:ℝ) := by
  have h (z : ℕ × ℕ) (hz : z ∈ pairs N 0) :
      tax 0 (V04.size N z.1) * actual N z = ∑ p ∈ V20.survivors N,
        if z.1 ∣ N-p ∧ z.2 ∣ N-p then 0.178 + V04.size N z.1 else 0 := by
    rw [BM13.actual_of_pair hz,mul_sum]
    simp only [tax,ite_true,mul_ite,mul_one,mul_zero]
  rw [charged,sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [pairs,sum_filter,sum_product,start,sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r ∣ N-p
  · have he : ((J12a.band N 0).filter fun q ↦ q ∣ N-p).erase r =
        (J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p := by
      ext q
      simp only [mem_filter,mem_erase,ne_comm (a := q) (b := r)]
      tauto
    rw [ite_eq_left hr,he]
    simp only [hr,true_and,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  · simp [hr]

private def oneCredit (N p : ℕ) := if (start N p).card = 1 then credit N p else 0

private theorem isolate (N : ℕ) :
    gross N - charged N 0 ≤ ∑ p ∈ V20.survivors N, oneCredit N p := by
  rw [transpose_gross,transpose_tax,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  unfold oneCredit
  split
  · rename_i hk
    obtain ⟨r,hr⟩ := card_eq_one.mp hk
    simp [credit,BN19.anchorSum,hr]
  · rename_i hk
    rw [sub_nonpos]
    refine sum_le_sum fun r hr ↦ le_mul_of_one_le_right ?_ ?_
    · exact (tax_bounds (mem_filter.mp hr).1 0).1
    · have hc : 0 < (start N p).card := card_pos.mpr ⟨r,hr⟩
      rw [card_erase_of_mem hr]
      exact_mod_cast (show 1 ≤ (start N p).card - 1 by omega)

private theorem clean_credit (hn : threshold ≤ N) :
    gross N - charged N 0 ≤ (∑ p ∈ Base59.single N, credit N p) +
      0.566 * (H N / 10^150) := by
  have hs : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h : (∑ p ∈ V20.survivors N \ Base57.clean N, oneCredit N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (0.283:ℝ) := by
    refine sum_le_sum fun p _ ↦ ?_
    unfold oneCredit
    split
    · rename_i hk
      obtain ⟨r,hr⟩ := card_eq_one.mp hk
      have hm : r ∈ start N p := by simp [hr]
      rw [credit,BN19.anchorSum,hr,sum_singleton]
      linarith only [(BM19.start_size hm).2]
    · norm_num
  have hc : (∑ p ∈ Base57.clean N, oneCredit N p) =
      ∑ p ∈ Base59.single N, credit N p := by
    rw [Base59.single,sum_filter]
    rfl
  rw [sum_sdiff_eq_sub hs,hc,sum_const,nsmul_eq_mul] at h
  linarith only [isolate N,h,BN09.exceptional_card hn]

private theorem hit_sum (N : ℕ) (hk : k ≠ 0) :
    (∑ p ∈ Base59.single N, ((Direct60.bandHits N p k).card:ℝ)) ≤ block N k := by
  have hs : Base59.single N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  rw [BQ13.block_hits N hk]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
  refine sum_le_sum fun p hp ↦ ?_
  rw [Base60.a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  exact le_rfl

private theorem payments (N : ℕ) :
    (∑ p ∈ Base59.single N, paid N p) ≤ 0.175 * block N 1 + 0.16 * block N 2 := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (hit_sum N (by decide : 1 ≠ 0)) (by norm_num : (0:ℝ) ≤ 0.175))
    (mul_le_mul_of_nonneg_left (hit_sum N (by decide : 2 ≠ 0)) (by norm_num : (0:ℝ) ≤ 0.16)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [paid,BQ01.card (mem_inter.mp (mem_filter.mp hp).1).1,Article169.BQ13.off_split,
    Nat.cast_add]
  unfold Direct60.bandHits
  exact le_of_eq (by ring)

theorem single_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.4149760588139 * H N <
      ∑ p ∈ Base59.single N, (0.178 + BN19.anchorSum N p - paid N p) := by
  rw [sum_sub_distrib]
  change _ < (∑ p ∈ Base59.single N, credit N p) - _
  linarith only [clean_credit hn,front hn he hb,payments N]

/-- Signed contribution of ranks at most four after both prices have been subtracted. -/
def low (N : ℕ) := ∑ p ∈ BQ19.uptoFour N, (0.178 + BN19.anchorSum N p - paid N p)

/-- Every rank above five adds 0.2945 per further prime, plus the size deficit. -/
def surplus (N : ℕ) := ∑ p ∈ BP19.high N,
  (1 - V04.size N (N-p) + 0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ):ℝ))

theorem surplus_nonneg (N : ℕ) : 0 ≤ surplus N :=
  sum_nonneg fun p hp ↦ add_nonneg
    (sub_nonneg.mpr (BP19.size_lt_one (mem_filter.mp hp).1).le) (by positivity)

theorem recovery_high (N : ℕ) :
    recovery N = ∑ p ∈ BP19.high N, saving N p := by
  unfold recovery row BP19.high
  rw [sum_fiberwise_eq_sum_filter (g := fun p ↦ (N-p).primeFactorsList.length)]
  refine sum_congr (filter_congr fun p hp ↦ ?_) fun _ _ ↦ rfl
  rw [mem_Icc,and_iff_left (single_rank hp)]

theorem split_floor (N : ℕ) :
    (∑ p ∈ Base59.single N, (0.178 + BN19.anchorSum N p - paid N p)) + surplus N ≤
      low N + recovery N := by
  have hs : BQ19.uptoFour N = Base59.single N \ BP19.high N := by
    ext p
    simp only [BQ19.uptoFour,BP19.high,mem_sdiff,mem_filter]
    by_cases hm : p ∈ Base59.single N <;> simp [hm]
    omega
  have hu : BP19.high N ⊆ Base59.single N := filter_subset _ _
  rw [low,hs,sum_sdiff_eq_sub hu,recovery_high]
  suffices (∑ p ∈ BP19.high N, (0.178 + BN19.anchorSum N p - paid N p)) + surplus N ≤
      ∑ p ∈ BP19.high N, saving N p by linarith only [this]
  rw [surplus,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [Nat.cast_sub (mem_filter.mp hp).2,Nat.cast_ofNat,saving]
  refine le_trans ?_ (le_max_right _ _)
  exact le_of_eq (by ring)

/-- The analytic bound has an explicit low-rank correction and no rank hypotheses. -/
theorem recovery_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.4149760588139 * H N + surplus N - low N < recovery N := by
  linarith only [split_floor N,single_floor hn he hb]

/-- A count-only version of the correction, with no logarithmic or hit data. -/
theorem recovery_by_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.4149760588139 * H N - 0.283 * ((BQ19.uptoFour N).card:ℝ) < recovery N := by
  have h : low N ≤ 0.283 * ((BQ19.uptoFour N).card:ℝ) := by
    rw [low,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    have ht : 0 ≤ paid N p := by unfold paid; positivity
    linarith only [ht,(anchor_range (mem_filter.mp hp).1).2]
  linarith only [recovery_lower hn he hb,h,surplus_nonneg N]

theorem eventual_recovery : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    0.4149760588139 * H N + surplus N - low N < recovery N := by
  filter_upwards [Prefix54.eventual, Filter.eventually_ge_atTop threshold] with N hb hn he
  exact recovery_lower hn he hb

/-- Exact remaining comparison for this sufficient route. -/
theorem count_of_low (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : low N ≤ 0.028555126248086199231940 * H N + surplus N +
      (0.4725 + 100/1149) * ((Band59.short N).card:ℝ)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply R64A03.count hn he hb _ (by norm_num [Band59.index,b170])
  linarith only [hl,recovery_lower hn he hb,size_window hn he hb]


/-! Clipping the fifth rank decreases the price per collision. -/

private theorem paid_cap (hp : p ∈ Base59.single N) :
    paid N p ≤ 0.175 * (Base60.b N p:ℝ) := by
  have h : ((Direct60.bandHits N p 1).card:ℝ) ≤ (Base60.b N p:ℝ) := by
    rw [BQ01.card (mem_inter.mp (mem_filter.mp hp).1).1,Article169.BQ13.off_split]
    unfold Direct60.bandHits
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  unfold paid
  linarith only [h]

private theorem collision_line (k : ℕ) (hk : 2 ≤ k) :
    0.175 * (k:ℝ) ≤ 0.35 + 0.0900322 * ((k.choose 2:ℝ) - 1) := by
  have h : 2 * k.choose 2 + k = k * k := by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd,
      Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_self k)]
  have hu : 2*k ≤ 3 + k.choose 2 := by
    by_cases h2 : k = 2
    · rw [h2]; decide
    have h3 : 3 ≤ k := by omega
    nlinarith only [h,Nat.mul_le_mul_left k h3,Nat.mul_le_mul hk h3,h3,
      Nat.sub_add_cancel h3,Nat.sub_add_cancel hk,
      Nat.zero_le ((k-2)*(k-3))]
  have hu' : 2 * (k:ℝ) ≤ 3 + (k.choose 2:ℝ) := by exact_mod_cast hu
  have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hu',ht]

def deficit (N p : ℕ) : ℝ :=
  1 - V04.size N (N-p) + 0.2945 * (((N-p).primeFactorsList.length - 5 : ℕ):ℝ)

private theorem saving_raw (hp : p ∈ BP19.high N) :
    0.2650322 + deficit N p - 0.175 * (Base60.b N p:ℝ) < saving N p := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  rw [saving,deficit,Nat.cast_sub hk,Nat.cast_ofNat]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  linarith only [(anchor_range hs).1,paid_cap hs]

/-- The two-hit line is optimal for the linear part. The zero branch of saving
pays the full constant in the colliding fifth row. -/
theorem clipped_point (hp : p ∈ BP19.high N) :
    0.0900322 + (if Base60.b N p = 0 then 0.175 else 0) +
      max 0 (deficit N p - 0.0849678) ≤
      saving N p + 0.0900322 * ((Base60.b N p).choose 2:ℝ) := by
  have hd : 0 ≤ deficit N p := add_nonneg
    (sub_nonneg.mpr (BP19.size_lt_one (mem_filter.mp hp).1).le) (by positivity)
  have hm := saving_raw hp
  rw [← max_add_add_left]
  refine max_le ?_ ?_
  · by_cases h : Base60.b N p = 0
    · rw [h,Nat.cast_zero] at hm
      rw [h]
      norm_num
      linarith only [hm,hd]
    rw [ite_eq_right h]
    by_cases h1 : Base60.b N p = 1
    · rw [h1,Nat.cast_one] at hm
      rw [h1]
      norm_num
      linarith only [hm,hd]
    have ht : (1:ℝ) ≤ ((Base60.b N p).choose 2:ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ Base60.b N p by omega)
    have hs : 0 ≤ saving N p := le_max_left _ _
    linarith only [hs,ht]
  · by_cases h : Base60.b N p = 0
    · rw [h,Nat.cast_zero] at hm
      rw [h]
      norm_num
      linarith only [hm]
    rw [ite_eq_right h]
    by_cases h1 : Base60.b N p = 1
    · rw [h1,Nat.cast_one] at hm
      rw [h1]
      norm_num
      linarith only [hm]
    linarith only [hm,collision_line (Base60.b N p) (by omega)]

def noHit (N : ℕ) := (BP19.high N).filter fun p ↦ Base60.b N p = 0

/-- A second recovery lower bound. Only the fifth rank can lose the size correction. -/
theorem clipped_recovery (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.0900322 * ((BP19.high N).card:ℝ) + 0.175 * ((noHit N).card:ℝ) +
      (∑ p ∈ BP19.high N, max 0 (deficit N p - 0.0849678)) ≤
      recovery N + 0.0125780819932734874 * H N := by
  have hu := sum_le_sum (s := BP19.high N) fun p hp ↦ clipped_point hp
  have hz : (∑ p ∈ BP19.high N, if Base60.b N p = 0 then (0.175:ℝ) else 0) =
      (noHit N).card * (0.175:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,noHit]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← recovery_high,hz,
    sum_const,nsmul_eq_mul,← mul_sum] at hu
  have hc : (∑ p ∈ BP19.high N, ((Base60.b N p).choose 2:ℝ)) ≤
      0.139706482717 * H N := le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
    (Direct60.collisions hn he hb)
  linarith only [hu,hc]

theorem recovery_pos_of_many (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 0.139706482717 * H N < ((BP19.high N).card:ℝ)) : 0 < recovery N := by
  have hg : 0 ≤ ∑ p ∈ BP19.high N, max 0 (deficit N p - 0.0849678) :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  linarith only [clipped_recovery hn he hb,h,hg,Nat.cast_nonneg (α := ℝ) (noHit N).card]

open private Article169.R64A16.first_sub from R64A16

/-- Even a fully marked high complement recovers a strictly positive amount:
both paid bands have open upper endpoints. -/
theorem full_positive (hp : p ∈ BP19.high N)
    (hh : Base60.b N p + 1 = (N-p).primeFactorsList.length) : 0 < saving N p := by
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  obtain ⟨hc,hx,_⟩ := exponents hs
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have hb := BQ01.card hv
  have heq : off N p = rest N p :=
    eq_of_subset_of_card_le (BQ03.off_subset_rest hv) (by omega)
  have hsub : Direct60.bandHits N p 1 ⊆ rest N p :=
    (Article169.R64A16.first_sub N p).trans (BQ03.off_subset_rest hv)
  have h : (∑ q ∈ rest N p, (0.16 + if q ∈ Direct60.bandHits N p 1 then 0.015 else 0)) <
      ∑ q ∈ rest N p, (0.2945 - V04.size N q) := by
    refine sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun q hq ↦ ?_
    split
    · rename_i hm
      have hl := (mem_filter.mp (mem_filter.mp hm).1).2
      have hu : V04.size N q < Range52.edge 2 := lt_of_not_ge fun ht ↦
        (show Tables.level N q < 2 by omega).not_ge
          ((V18.le_level_iff (by decide : 1 ≤ 2) (by decide)).mpr ht)
      norm_num [Range52.edge,Tables.edges,List.getD] at hu
      linarith only [hu]
    · linarith only [BQ03.off_size (show q ∈ off N p by rwa [heq])]
  have hf : (rest N p).filter (· ∈ Direct60.bandHits N p 1) = Direct60.bandHits N p 1 := by
    ext q
    rw [mem_filter,and_iff_right_of_imp (fun hq ↦ hsub hq)]
  rw [sum_add_distrib,← sum_filter,hf,sum_sub_distrib] at h
  simp only [sum_const,nsmul_eq_mul] at h
  rw [saving,paid,hb,heq,← hc,Nat.cast_add,Nat.cast_one]
  exact lt_of_lt_of_le (by linarith only [hx,h]) (le_max_right _ _)

/-- This rank test has no size or sieve hypotheses. -/
theorem positive_witness (hp : p ∈ BP19.high N)
    (h : Base60.b N p ≤ 1 ∨ 8 ≤ (N-p).primeFactorsList.length ∨
      Base60.b N p + 1 = (N-p).primeFactorsList.length) : 0 < recovery N := by
  rw [recovery_high]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := saving N)
    (fun _ _ ↦ le_max_left _ _) hp)
  have hr := saving_raw hp
  obtain ⟨hs,hj⟩ := mem_filter.mp hp
  rw [deficit,Nat.cast_sub hj,Nat.cast_ofNat] at hr
  have hx := BP19.size_lt_one hs
  rcases h with h|h|h
  · have hb : (Base60.b N p:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hr,hx,hb,show (5:ℝ) ≤ (N-p).primeFactorsList.length by exact_mod_cast hj]
  · by_cases he : Base60.b N p + 1 = (N-p).primeFactorsList.length
    · exact full_positive hp he
    have hv := (mem_inter.mp (mem_filter.mp hs).1).1
    have hc := (exponents hs).1
    have hl := card_le_card (BQ03.off_subset_rest hv)
    have hu := BQ01.card hv
    have hb : (Base60.b N p:ℝ) + 2 ≤ (N-p).primeFactorsList.length := by
      exact_mod_cast (show Base60.b N p + 2 ≤ (N-p).primeFactorsList.length by omega)
    linarith only [hr,hx,hb,show (8:ℝ) ≤ (N-p).primeFactorsList.length by exact_mod_cast h]
  · exact full_positive hp h

/-- An alternative test involving only a high-rank count, the unmarked count,
and one truncated logarithmic deficit per point. -/
theorem count_of_clipped (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hr : 0.398999014559087288168060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) +
      0.0900322 * ((BP19.high N).card:ℝ) + 0.175 * ((noHit N).card:ℝ) +
      ∑ p ∈ BP19.high N, max 0 (deficit N p - 0.0849678)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply R64A03.count hn he hb _ (by norm_num [Band59.index,b170])
  linarith only [hr,clipped_recovery hn he hb,size_window hn he hb]

private theorem price_zero : price 0 ≤ 0.010341105140209 := by decide +kernel

/-- Preserve actual payments until combining both sides of the rank window. -/
theorem recovery_with_prices (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.5264462736255 * H N + surplus N - low N <
      recovery N + 0.16 * hitsOne N + 0.015 * Direct60.first N := by
  have hz : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hv := mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr price_zero) hz
  push_cast at hv
  have h : 0.5264462736255 * H N < ∑ p ∈ Base59.single N, credit N p := by
    linarith only [block_tax hn he (by decide : 0 < 3),hv,gross_bound hn he,clean_credit hn,
      AnchorPrice57.scale hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  have hs := split_floor N
  rw [sum_sub_distrib] at hs
  change (∑ p ∈ Base59.single N, credit N p) - (∑ p ∈ Base59.single N, paid N p) + _ ≤ _ at hs
  rw [hitsOne,Direct60.first,mul_sum,mul_sum,add_assoc,← sum_add_distrib]
  unfold paid at hs
  linarith only [hs,h]

/-- No mixed-pair error is needed in the final low-rank comparison. -/
theorem count_of_balance (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : low N ≤ 0.082611999048811199231940 * H N + surplus N +
      (0.4725 + 100/1149) * ((Band59.short N).card:ℝ)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply R64A03.count hn he hb _ (by norm_num [Band59.index,b170])
  linarith only [hl,recovery_with_prices hn he hb,recovery_le N,BQ09.upper_sharp hn,
    BQ10.lower hn he hb,Window59.upper hn he hb]

#print axioms recovery_with_prices
#print axioms count_of_balance
#print axioms full_positive
#print axioms positive_witness
#print axioms count_of_clipped
#print axioms clipped_recovery
#print axioms recovery_pos_of_many
#print axioms first_collisions
#print axioms recovery_floor
#print axioms rank_window
#print axioms count_of_ranks
#print axioms count_of_sizes
#print axioms single_floor
#print axioms recovery_lower
#print axioms recovery_by_count
#print axioms eventual_recovery
#print axioms count_of_low
end Article169.R66A15
