import Pair95
import B95N14

/-! Charge prime and nonprime remainders in the same box. Count each
remainder once. No primality assumption on the left side is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Angle95
open Finset Real Annulus94
open A88N05 (region survivors PrimeBand)
open A93N11 (outer mid)
open A90N09.Joint (z payment weight)
open C86N05 (rem)
open B95N14 (top slice box selected gross priceAt high)
variable {N m : ℕ} {a : ℝ}
def upper (N : ℕ) (a : ℝ) := (Pair95.good N).filter fun m ↦ high N a (N-m)
def primes (N : ℕ) (a : ℝ) := survivors (slice N a) (outer N) N

theorem orientation (hn : threshold ≤ N) (hm : m ∈ Distinct94.outputs N) :
    ∃ x : ℕ × ℕ, x.1 ∈ support N ∧ A76N09.z N x.1 ≤ top ∧ x.2 ∈ outer N ∧
      x.1*x.2 ≤ N ∧ rem N x = m := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  rcases mem_union.mp hx with h|h
  · obtain ⟨hx,hu⟩ := mem_filter.mp (Distinct94.W_sub N h)
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact ⟨x,(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans (by norm_num [top]),
      Cover94.tall_sub hn hq,hu,rfl⟩
  obtain ⟨ho,hi⟩ := mem_sdiff.mp (Distinct94.T_sub N h)
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ho).1
  have hu := (mem_filter.mp ho).2
  by_cases hc : x.1 ∈ mid N
  · have hd : x.2 ∉ mid N := fun t ↦ hi (mem_filter.mpr ⟨mem_product.mpr ⟨hc,t⟩,hu⟩)
    exact ⟨x.swap,outer_sub hn hb,B95N14.angle hn hb hd,ha,(mul_comm _ _).trans_le hu,
      A94N10.rem_flip _ _⟩
  exact ⟨x,outer_sub hn ha,B95N14.angle hn ha hc,hb,hu,rfl⟩

theorem cover (hn : threshold ≤ N) :
    upper N a ⊆ (selected N a).image (rem N) ∪ (primes N a).image (rem N) := by
  intro m hm
  obtain ⟨hg,hh⟩ := mem_filter.mp hm
  obtain ⟨ha,hs⟩ := mem_filter.mp (mem_filter.mp hg).1
  by_cases hp : m.Prime
  · obtain ⟨x,hr,ht,hq,hle,rfl⟩ := orientation hn (mem_filter.mp ha).1
    unfold rem at hh
    rw [Nat.sub_sub_self hle] at hh
    have hN : (1:ℝ) < N := by exact_mod_cast above hn
    have hz := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
      (hh x.1 (mem_filter.mp hr).2.1 (dvd_mul_right _ _))
    rw [log_rpow (zero_lt_one.trans hN)] at hz
    have hsl : x.1 ∈ slice N a :=
      mem_filter.mpr ⟨hr,(lt_div_iff₀ (log_pos hN)).mpr hz,ht⟩
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hsl,hq⟩,hle⟩,hp⟩,rfl⟩)
  exact mem_union_left _ (B95N14.cover hn (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hs⟩,hh⟩))

theorem joined (hn : threshold ≤ N) :
    ((upper N a).card:ℝ) ≤ gross N a + 4 * (H N / 10^100) := by
  have h : (upper N a).card ≤ (selected N a).card + (primes N a).card :=
    ((card_le_card (cover hn)).trans (card_union_le _ _)).trans (Nat.add_le_add card_image_le card_image_le)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at hh
  let s := slice N a
  let t := outer N
  have hc : selected N a ⊆ box N a \ primes N a := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun ht ↦ (mem_filter.mp hx).2.2.1 (mem_filter.mp ht).2⟩
  have hn' (x : ℕ × ℕ) (hx : x ∈ box N a) : 0 ≤ pay N true x :=
    (B90N03.test_nn N x).trans (test_bounds hn hx).2
  have hu : ((selected N a).card:ℝ) ≤ ∑ x ∈ box N a \ primes N a, pay N true x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc fun x hx _ ↦ hn' x (mem_sdiff.mp hx).1)
    rw [← mul_one ((selected N a).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn (mem_filter.mp hx).1).2
    apply le_of_eq
    symm
    simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]
    exact (mem_filter.mp hx).2.2.2
  have hp : ((primes N a).card:ℝ) ≤
      ((primes N a).filter fun x ↦ rem N x ≤ A90N09.Joint.z N).card +
        ∑ x ∈ primes N a, pay N true x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((primes N a).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (hn' _ (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add]
      exact le_of_eq (A90N09.Joint.Flex.prime_eq s t hn hx (lt_of_not_ge hz)).symm
  have ht : PrimeBand t N := A88N05.band_above hn (by norm_num)
  have hs : s ⊆ support N := filter_subset _ _
  have small : (((primes N a).filter fun x ↦ rem N x ≤ A90N09.Joint.z N).card:ℝ) ≤
      4 * (H N / 10^100) := A90N09.Joint.Flex.small_pairs s t hn (range_sub hn hs) ht
  have hsum := sum_sdiff (f:=pay N true) (show primes N a ⊆ box N a from filter_subset _ _)
  unfold gross
  linarith only [hh,hu,hp,small,hsum]

theorem bound (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ a) (hb : a ≤ top) :
    ((upper N a).card:ℝ) < priceAt a * H N + 4 * (H N / 10^100) :=
  (joined hn).trans_lt (add_lt_add_left (B95N14.gross_bound hn he ha hb) _)

#print axioms bound
end Article169.Angle95
