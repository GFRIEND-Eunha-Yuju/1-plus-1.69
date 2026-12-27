import Paid76

/-! Sum the certified lower polynomial over the actual survivors.
A fourth and later band contributes half its endpoint weight in each
anchor row. Excess multiplicity is charged to anchor triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Clip76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open private Article169.BQ16.hits Article169.BQ16.side_eq from Route60.Q16

def refund (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, max 0 (-score N p)

theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (poly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
      (1/2:ℝ) * (countAt N p 0:ℝ) * tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) ≤ max 0 (-score N p) := by
  have hb := cap hp
  have hx := check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_max] at h
  push_cast at h
  have hu := payment hn hp
  have hg := charge hp
  have ht : 0 ≤ tail N p := by unfold tail; positivity
  have hm : 0 ≤ max 0 (-score N p) := le_max_left _ _
  have hs := le_max_right (0:ℝ) (-score N p)
  unfold score at hs hm ⊢
  rcases le_max_iff.mp h with h|h
  · split at hg
    · linarith only [h,hg,hm]
    · rename_i hne
      have hk : 1 ≤ (countAt N p 0:ℝ) := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
      linarith only [h,hg,hs,hu,hk,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
        Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
  · split at hg <;> linarith only [h,hg,hs,hu,ht]

theorem moments (hn : threshold ≤ N) :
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
    0.379375 * Base58.triples N ≤ refund N := by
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
    refund,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := point hn hp
  rw [Article169.BQ16.side_eq hp, Article169.BQ16.hits,
    ← BN01.band_card hp (by decide : 0 < 16), ← BN01.band_card hp (by decide : 1 < 16),
    ← BN01.band_card hp (by decide : 2 < 16)]
  unfold poly tail at h
  push_cast at h
  simp only [Base60.a,start,countAt,Nat.add_assoc] at h ⊢
  linarith only [h]

#print axioms moments
end Article169.Clip76
