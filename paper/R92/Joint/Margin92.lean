import Frontier92
import Integer91

/-! Combine the pooled row bound with the improved actual clean population.
The two tests below are sufficient conditions for the article, not hypotheses
of the unconditional integer count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Margin92
open A90N18 (Y)
open B90N05 (paid)
open B90N07 (cleanTwo)
open A92N11 (returned correction)
open A90N09.Coupled (pairWave)
open B90N16 (spare)
open Close86 (gap)
variable {N : ℕ}

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + Best92.reserve N + paid N Y / 2 <
      ((cleanTwo N).card:ℝ) := by
  have hs := Best92.lower hn he
  unfold Reverse92.score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.766485823662994572551 * H N + Best92.reserve N + paid N Y / 2 +
      ((spare N).card:ℝ) < (D b170 N:ℝ) + B b170 N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [P01.split b170,Nat.cast_add,Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  linarith only [h,clean hn he]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close92.limit N + 4 * paid N Y + correction N < pairWave N 4 + 8 * gap N := by
  have hw := B90N09.corrected hn
  rw [B90N09.spill_four hn] at hw
  unfold Close92.limit correction gap
  linarith only [balance hn he,hw]

theorem linked (hn : threshold ≤ N) (he : Even N) :
    A85N05.other N + 13.796744825933902305918 * H N + 18 * Best92.reserve N <
      Budget64.S N + 3.1698113 * paid N Y := by
  linarith only [clean hn he,A92N11.direct hn]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    29.276605226650269553518 * H N + returned N + 18 * Best92.reserve N <
      Budget64.S N + 21.1698113 * gap N := by
  have h := A92N11.row_margin hn he
  unfold gap at h ⊢
  linarith only [h,linked hn he,(A92N11.paid_le hn).1]

theorem fee (hn : threshold ≤ N) (he : Even N) :
    29.276605226650269553518 * H N + returned N + 18 * Best92.reserve N +
      18 * Budget64.rowFee N * H N < R * H N + 21.1698113 * gap N := by
  have hid : 18 * Budget64.rowFee N * H N = R * H N - Budget64.S N := by
    unfold Budget64.rowFee
    field_simp [(P13.hpos (above hn)).ne']
  rw [hid]
  linarith only [joint hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ Close92.limit N + 4 * paid N Y + correction N ∨
      Budget64.S N ≤ 29.276605226650269553518 * H N + returned N + 18 * Best92.reserve N ∨
      Close92.Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with hw|hj|hr
  · apply sub_pos.mp
    change 0 < gap N
    linarith only [wave hn he,hw]
  · apply sub_pos.mp
    change 0 < gap N
    linarith only [joint hn he,hj]
  exact Close92.point hn he hr

open Integer91 (count count_eq power)

theorem exact_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (count 9086363698108957 10000000000000000 N:ℝ) := by
  rw [← count_eq (by decide : 0 < 10000000000000000),
    show ((9086363698108957:ℕ):ℝ)/((10000000000000000:ℕ):ℝ) = 0.9086363698108957 by norm_num]
  exact Best92.explicit_count N he hn

theorem representation (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ p : ℕ, p < N ∧ Nat.Prime p ∧
      (Nat.Prime (N-p) ∨ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧
        N = p + r*q ∧ r^208 ≤ q^189) := by
  obtain ⟨p,hp,hl,h⟩ := Best92.one_plus_1p9086363698108957 N he hn
  refine ⟨p,hl,hp,?_⟩
  rcases h with h|⟨r,q,hr,hq,hle,hprod,hpow⟩
  · exact Or.inl h
  · refine Or.inr ⟨r,q,hr,hq,hle,?_,(power (m:=189) (n:=208) (by decide) r q).mp ?_⟩
    · omega
    · exact hpow.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hq.one_lt.le) (by norm_num))

#print axioms clean
#print axioms balance
#print axioms wave
#print axioms linked
#print axioms joint
#print axioms fee
#print axioms point
#print axioms exact_count
#print axioms representation
end Article169.Margin92
