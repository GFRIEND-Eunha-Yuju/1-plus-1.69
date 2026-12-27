import Close75
import Route57.Richert57

/-! A lower certificate for the negative part of the Richert score.
The integers use scale 30000. All triples are of distinct divisors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open scoped Classical
namespace Article169.Clip76
open Finset Sift Base57 BQ16 Anchor57 Charge55
open private Article169.BQ16.hits Article169.BQ16.side_eq from Route60.Q16
open private Article169.BN16.length_le from Route58.N16
variable {N p : ℕ}

def poly (k a b : ℕ) : ℤ :=
  345 * (k:ℤ) + 5340 * k.choose 2 + 5250 * (k:ℤ) * a + 4800 * (k:ℤ) * b +
  5160 * a.choose 2 + 3880 * (a:ℤ) * b + 3730 * b.choose 2 -
  2130 * (k+(a+b)).choose 3 - 1750 * (k:ℤ) * (a+b).choose 2 -
  3210 * k.choose 3 - 1280 * (k:ℤ) * a.choose 2 - 3120 * (a:ℤ) * k.choose 2 -
  2940 * a.choose 3 - 2670 * (b:ℤ) * k.choose 2 - 830 * (b:ℤ) * a.choose 2

theorem check : ∀ k a b : Fin 12, k.val + a.val + b.val ≤ 11 →
    poly k.val a.val b.val ≤ max (0:ℤ)
      (5685 * (k.val:ℤ) + 5250 * a.val + 4800 * b.val - 5340) := by
  decide +kernel

private theorem counts (s : List ℕ) :
    s.count 0 + s.count 1 + s.count 2 + s.count 3 +
    s.count 4 + s.count 5 + s.count 6 + s.count 7 ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons]
    split_ifs <;> omega

def tail (N p : ℕ) : ℝ :=
  0.15175 * countAt N p 3 + 0.14275 * countAt N p 4 + 0.12775 * countAt N p 5 +
    0.11075 * countAt N p 6 + 0.0991875 * countAt N p 7

theorem cap (hp : p ∈ V20.survivors N) :
    countAt N p 0 + countAt N p 1 + countAt N p 2 + countAt N p 3 +
      countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 11 := by
  simpa only [countAt, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),BN01.band_card hp (by decide : 2 < 16),
    BN01.band_card hp (by decide : 3 < 16),BN01.band_card hp (by decide : 4 < 16),
    BN01.band_card hp (by decide : 5 < 16),BN01.band_card hp (by decide : 6 < 16),
    BN01.band_card hp (by decide : 7 < 16)] using
    (counts _).trans (Article169.BN16.length_le hp)

#print axioms check
end Article169.Clip76
