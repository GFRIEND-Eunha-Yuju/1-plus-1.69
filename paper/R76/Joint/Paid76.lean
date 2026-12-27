import Clip76
import Next75A18

/-! Recover the negative contribution from the first eight bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Clip76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open private Article169.Next75A18.limits from Next75A18
open private Article169.BN16.floor_cost from Route58.N16
open private Article169.BQ16.hits from Route60.Q16
open private Article169.Clip76.counts from Clip76

theorem payment (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + 0.175 * countAt N p 1 +
      0.16 * countAt N p 2 + tail N p ≤ Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  have get (i : ℕ) (hi : i < 16) (c : ℝ) (hc : c ≤ 0.2945 - Range52.edge (i+1)) :
      c * (countAt N p i:ℝ) ≤ row i := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ le_trans ?_ (le_max_right _ _)
    have h := (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2
    unfold y
    linarith only [hc,h]
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  simp only [sum_range_succ,sum_range_zero,zero_add,tail]
  have h0 := get 0 (by decide) 0.1895 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h1 := get 1 (by decide) 0.175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h2 := get 2 (by decide) 0.16 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h3 := get 3 (by decide) 0.15175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h4 := get 4 (by decide) 0.14275 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h5 := get 5 (by decide) 0.12775 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h6 := get 6 (by decide) 0.11075 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h7 := get 7 (by decide) 0.0991875 (by norm_num [Range52.edge,Tables.edges,List.getD])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem budget (hp : p ∈ V20.survivors N) :
    100 * countAt N p 0 + 154 * (countAt N p 3 + countAt N p 4 +
      countAt N p 5 + countAt N p 6 + countAt N p 7) ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos) hr
  have hf := Article169.BN16.floor_cost (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [Article169.BQ16.hits] at hf
  have hs := Article169.Clip76.counts (V20.low N (N-p))
  simp only [countAt, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 3 < 16),
    BN01.band_card hp (by decide : 4 < 16),
    BN01.band_card hp (by decide : 5 < 16),
    BN01.band_card hp (by decide : 6 < 16),
    BN01.band_card hp (by decide : 7 < 16)]
  omega

theorem charge (hp : p ∈ V20.survivors N) :
    (1/2:ℝ) * (countAt N p 0:ℝ) * tail N p -
      0.379375 * ((countAt N p 0).choose 3:ℝ) ≤
        if countAt N p 0 = 0 then 0 else tail N p := by
  have h := budget hp
  have hi := cap hp
  have ht : 0 ≤ tail N p := by unfold tail; positivity
  have hd : tail N p ≤ 0.15175 * ((countAt N p 3 + countAt N p 4 +
      countAt N p 5 + countAt N p 6 + countAt N p 7 : ℕ):ℝ) := by
    unfold tail
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (countAt N p 4),
      Nat.cast_nonneg (α := ℝ) (countAt N p 5),Nat.cast_nonneg (α := ℝ) (countAt N p 6),
      Nat.cast_nonneg (α := ℝ) (countAt N p 7)]
  generalize countAt N p 0 = k at h hi ⊢
  generalize countAt N p 3 + countAt N p 4 + countAt N p 5 +
    countAt N p 6 + countAt N p 7 = d at h hd
  have hu : k ≤ 11 := by omega
  have hw : 3 ≤ k → (d:ℝ) ≤ 5 := fun hl ↦ by exact_mod_cast (show d ≤ 5 by omega)
  interval_cases k <;> norm_num [Nat.choose] <;>
    first | linarith only [ht] | linarith only [ht,hd,hw (by decide)]

#print axioms payment
#print axioms charge
end Article169.Clip76
