import Route59.P18
import Route59.P11
import Q09
import Route59.Window59

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.R62Q07

open Finset Base57 Base59 Base60 Base58 Single58 BQ12 V20 Anchor57
open Article169.BQ09

variable {N p : ℕ}

/-- The R59 singleton pool is contained in the clean singleton pool. -/
theorem once_subset_single (hp : p ∈ Single58.once N) :
    p ∈ Base59.single N := by
  have h0 : p ∈ Base58.removed N := (mem_filter.mp hp).1
  have h1 : p ∈ Base58.hot N := (mem_filter.mp h0).1
  have h2 : p ∈ Base57.clean N := (mem_filter.mp h1).1
  exact mem_filter.mpr ⟨h2, (mem_filter.mp hp).2⟩

/-- The two active ranks are a subset of the singleton pool. -/
theorem active34_subset_single
    (hp : p ∈ Base59.active N 3 ∪ Base59.active N 4) :
    p ∈ Base59.single N :=
  once_subset_single (Article169.BQ09.active34_subset_once hp)

/-- The existing cardinality producer gives a genuine, but coarse, upper bound. -/
theorem active34_card_le_single :
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) ≤
      (Base59.single N).card := by
  have hsub : Base59.active N 3 ∪ Base59.active N 4 ⊆ Base59.single N :=
    fun _ hp => active34_subset_single hp
  have hcard :
      (Base59.active N 3 ∪ Base59.active N 4).card ≤ (Base59.single N).card :=
    card_le_card hsub
  have hsplit :
      (Base59.active N 3 ∪ Base59.active N 4).card =
        (Base59.active N 3).card + (Base59.active N 4).card := by
    rw [card_union_of_disjoint (Article169.BQ09.active34_disjoint N)]
  calc
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) =
        (((Base59.active N 3).card + (Base59.active N 4).card : ℕ) : ℝ) := by
          norm_num
    _ = ((Base59.active N 3 ∪ Base59.active N 4).card : ℝ) := by
      rw [hsplit]
    _ ≤ ((Base59.single N).card : ℝ) := by exact_mod_cast hcard

/-- A kernel-checked upper bound obtained from the existing single-pool estimate. -/
theorem active34_upper_existing
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) <
      2.0692325365 * H N := by
  exact (active34_card_le_single.trans_lt (Article169.Window59.upper hn he hb))

/-- The exact BQ19 support decomposition, rewritten for the active ranks. -/
theorem active34_eq_positive_sub_short (hn : threshold ≤ N) :
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) =
      ((Article169.BQ19.positive N).card : ℝ) -
        ((Band59.short N).card : ℝ) := by
  have hs := Article169.BQ19.support_card (N := N) hn
  linarith

/-- The available coarse coefficient is numerically above the requested one. -/
theorem existing_upper_does_not_meet_target :
    ¬ ((2.0692325365 : ℝ) ≤ 0.58584621191) := by
  norm_num

end Article169.R62Q07
namespace Article169.R62Q07
open Finset Base57 Base59 Base60 Base58 Single58 BQ12 V20 Anchor57
open Article169.BQ09
variable {N p : ℕ}


/-- Every active rank-three point has a certified positive boost.
The rank-four row with two low factors is deliberately excluded here. -/
theorem active3_boosted_lower
    (hn : threshold ≤ N) (hp : p ∈ Base59.active N 3) :
    (0.0755 : ℝ) ≤ BM19.boosted N p := by
  have ho : p ∈ Single58.once N := (mem_filter.mp hp).1
  have hd : p ∈ Base58.removed N := (mem_filter.mp ho).1
  have ht : (N-p).primeFactorsList.length = 3 := (mem_filter.mp hp).2
  obtain ⟨r,s,q,hsplit,hstart,hshift,hregion,hboost⟩ :=
    Article169.BN11.one_anchor hn hd ht (mem_filter.mp ho).2
  have hr : r ∈ J12a.band N 0 :=
    (mem_product.mp (mem_filter.mp hregion).1).1
  have hsize := (BM19.band_size hr).1
  have hpay : Base57.pay N s ≤ (0.1895 : ℝ) := by
    norm_num [Base57.pay, Base57.y, Sift.shifted] at hshift ⊢
    linarith
  rw [hboost, Article169.BN11.price]
  unfold Sift.ordinary at hsize
  linarith

/-- The rank-three cardinality can be bounded by its weighted mass once an
upper estimate for that mass is supplied. This is a verified conversion,
not an estimate of the mass itself. -/
theorem active3_card_le_of_mass_upper
    (hn : threshold ≤ N) {u : ℝ}
    (hu : Single58.part N 3 ≤ u * H N) :
    ((Base59.active N 3).card : ℝ) ≤ (u / 0.0755) * H N := by
  have hsum :
      (0.0755 : ℝ) * ((Base59.active N 3).card : ℝ) ≤
        Single58.part N 3 := by
    calc
      (0.0755 : ℝ) * ((Base59.active N 3).card : ℝ) =
          ∑ _p ∈ Base59.active N 3, (0.0755 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ p ∈ Base59.active N 3, BM19.boosted N p :=
        sum_le_sum fun p hp => active3_boosted_lower hn hp
      _ = Single58.part N 3 := by
        rfl
  have hpos : (0 : ℝ) < 0.0755 := by norm_num
  apply (le_of_mul_le_mul_left ?_ hpos)
  calc
    (0.0755 : ℝ) * ((Base59.active N 3).card : ℝ) ≤ u * H N :=
      hsum.trans hu
    _ = (0.0755 : ℝ) * ((u / 0.0755) * H N) := by
      field_simp


open Finset Base57 Base59 Base60 Base58 Single58 BQ12 V20 Anchor57
open Article169.BQ09
variable {N p k : ℕ}

/-- Rank-four cells zero and one have a uniform positive boost.
The cell-two row has no such pointwise lower bound in the existing imports. -/
theorem active4_cell01_boost_lower (hk : k ≤ 1)
    (hp : p ∈ Article169.BP18.cell N k) :
    (0.0755 : ℝ) ≤ BM19.boosted N p := by
  have hm : p ∈ Article169.BP18.row N k :=
    (Article169.BP18.mem_cell.mp hp).1
  have hf : p ∈ Article169.BP18.four N :=
    (mem_filter.mp hm).1
  have ha := Article169.BP18.anchor_bounds hf
  have hlowcard : (Article169.BP18.low N p).card = k :=
    (mem_filter.mp hm).2
  interval_cases k
  · have hr : p ∈ Article169.BP18.row N 0 := hm
    rw [Article169.BP18.zero_eq hr]
    linarith
  · have hr : p ∈ Article169.BP18.row N 1 := hm
    have hsum :
        (0.105 : ℝ) * ((Article169.BP18.low N p).card : ℝ) ≤
          Article169.BP18.lowSum N p := by
      calc
        (0.105 : ℝ) * ((Article169.BP18.low N p).card : ℝ) =
            ∑ _q ∈ Article169.BP18.low N p, (0.105 : ℝ) := by
              simp [mul_comm]
        _ ≤ ∑ q ∈ Article169.BP18.low N p, V04.size N q :=
          sum_le_sum fun q hq =>
            Article169.BP18.side_lower hf (mem_filter.mp hq).1
        _ = Article169.BP18.lowSum N p := by rfl
    have hlow : (0.105 : ℝ) ≤ Article169.BP18.lowSum N p := by
      norm_num [hlowcard] at hsum ⊢
      exact hsum
    rw [Article169.BP18.one_eq hr]
    have hnum : (0.0755 : ℝ) ≤ 100/1149 + 0.105 - 0.1165 := by
      norm_num
    linarith

/-- Every active rank-four point belongs to one of cells zero, one, or two. -/
theorem active4_subset_cell012 (hn : threshold ≤ N) :
    Base59.active N 4 ⊆
      Article169.BP18.cell N 0 ∪
        Article169.BP18.cell N 1 ∪ Article169.BP18.cell N 2 := by
  intro p hp
  have hf : p ∈ Article169.BP18.four N :=
    (Article169.BP18.mem_active.mp hp).1
  have hle := Article169.BP18.at_most_two hn hf
  have hc :
      (Article169.BP18.low N p).card = 0 ∨
      (Article169.BP18.low N p).card = 1 ∨
      (Article169.BP18.low N p).card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · have hc0 : p ∈ Article169.BP18.cell N 0 :=
      mem_filter.mpr ⟨hp,h0⟩
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hc0)))
  · have hc1 : p ∈ Article169.BP18.cell N 1 :=
      mem_filter.mpr ⟨hp,h1⟩
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hc1)))
  · have hc2 : p ∈ Article169.BP18.cell N 2 :=
      mem_filter.mpr ⟨hp,h2⟩
    exact mem_union.mpr (Or.inr hc2)

end Article169.R62Q07
