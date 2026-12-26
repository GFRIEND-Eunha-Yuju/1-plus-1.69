import Route60.Base60

/-! Partition the unordered early pairs into mixed pairs, pairs outside the
first band, and pairs inside it. The last term is half the ordered block. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.BQ07
open Finset Base60
variable {N p : ℕ}

private theorem zeros (s : List ℕ) : s.count 0 ≤ Duo55.hits s := by
  have hl : (s.filter (· < 3)).count 0 ≤ (s.filter (· < 3)).length :=
    List.count_le_length
  simpa [Duo55.hits,List.count_filter] using hl

/-- Survival alone identifies the anchors with the zero labels. -/
theorem a_le_h (hp : p ∈ V20.survivors N) : a N p ≤ h N p := by
  unfold a Anchor57.start h
  rw [BN01.band_card hp (by decide : 0 < 16)]
  exact zeros _

theorem a_add_b (hp : p ∈ V20.survivors N) : a N p + b N p = h N p :=
  Nat.add_sub_of_le (a_le_h hp)

private theorem twice (n : ℕ) : 2 * n.choose 2 = n * n - n := by
  rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
    Nat.mul_sub,Nat.mul_one]

private theorem split (x z : ℕ) (hx : x ≤ z) :
    (x : ℝ) * (↑(z-x) : ℝ) + ((z-x).choose 2 : ℝ) + (x.choose 2 : ℝ) =
      (z.choose 2 : ℝ) := by
  have sq (n : ℕ) : 2 * n.choose 2 + n = n * n := by
    rw [twice,Nat.sub_add_cancel (Nat.le_mul_self n)]
  have add (y : ℕ) : x*y + y.choose 2 + x.choose 2 = (x+y).choose 2 := by
    nlinarith only [sq x,sq y,sq (x+y)]
  have hs := add (z-x)
  rw [Nat.add_sub_of_le hx] at hs
  exact_mod_cast hs

theorem identity (hn : threshold ≤ N) :
    mixed N + sidePairs N + (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) =
      Duo55.moments N := by
  rw [mixed,sidePairs,Duo55.moments,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  unfold b a h
  rw [BN01.card hn hp]
  exact split _ _ (zeros _)

/-- The ordered block counts each unordered first-band pair twice. -/
theorem block (N : ℕ) :
    Anchor57.block N 0 =
      2 * ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  rw [BN07.block_eq,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [offDiag_card]
  exact_mod_cast (twice (Anchor57.start N p).card).symm

/-- Combine the two main terms at the same density before bounding it. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.58275649046882195669520 * H N - 21 * Charge55.totalErr N ≤ mixed N + sidePairs N := by
  have hu := BN07.block_upper hn he
  rw [block,BE11.base] at hu
  linarith only [identity hn,hu,BG08.density_lower hn he,BG08.base_lower hn he]

theorem explicit_upper (hn : threshold ≤ N) (he : Even N) :
    mixed N + sidePairs N ≤ 1.230589701544206 * H N + 21 * Charge55.totalErr N := by
  linarith only [identity hn,BE07.density_bound hn he,Integrated56.product hn he,
    BP08.explicit_lower hn he]

theorem bounds (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.58275649046882 * H N < mixed N + sidePairs N ∧
      mixed N + sidePairs N < 1.23058970154421 * H N := by
  have herr := Band55.small_error hn hb
  have hpos := P13.hpos (above hn)
  constructor
  · linarith only [explicit_lower hn he,herr,hpos]
  · linarith only [explicit_upper hn he,herr,hpos]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {c : ℝ} (hc : sidePairs N ≤ c * H N) :
    (0.58275649046882 - c) * H N < mixed N := by
  rw [sub_mul]
  linarith only [(bounds hn he hb).1,hc]

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {c : ℝ} (hc : c * H N ≤ sidePairs N) :
    mixed N < (1.23058970154421 - c) * H N := by
  rw [sub_mul]
  linarith only [(bounds hn he hb).2,hc]

end Article169.BQ07
