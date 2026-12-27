import A77N04
import A77N16
import First77

/-! One payment per complement. A row with a first-band prime has
nonpositive signed weight. On the other rows combine both side labels
with the Richert score before taking its positive part. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Unified77
open Finset Sift Base57 BQ16 Anchor57 Charge55
open private Article169.Clip76.paid from Union76
open private Article169.R66A14.ids Article169.R66A14.value from R66A14
open private Article169.B76N04.no_anchor from B76N04
open private Article169.A76N18.counts from A76N18
variable {N p : ℕ}

def side (N p : ℕ) : ℝ := 0.175 * countAt N p 1 + 0.16 * countAt N p 2

def term (N p : ℕ) : ℝ :=
  score N p + side N p + 0.0115 * countAt N p 0 +
    0.178 * ((countAt N p 0).choose 2:ℝ) -
    0.178 * ((countAt N p 0).choose 3:ℝ) +
    B76N04.extra N p + A77N04.bonus N p

def free (N : ℕ) := (Angle.live N).filter fun p ↦ countAt N p 0 = 0
def expense (N : ℕ) := ∑ p ∈ free N, max (score N p + side N p) 0
def total (N : ℕ) := ∑ p ∈ V20.survivors N, term N p

theorem identity (N : ℕ) :
    total N = Base57.total N + (0.175 * J12a.bandCount N 1 + 0.16 * J12a.bandCount N 2) +
      0.0115 * J12a.bandCount N 0 +
      0.178 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) -
      0.178 * Base58.triples N + B76N04.anchorExtra N + A77N04.gain N := by
  unfold total term side
  rw [Article169.A76N18.counts,Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [Base57.total,B76N04.anchorExtra,A77N04.gain,Base58.triples,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  rfl

theorem zero (hz : countAt N p 0 = 0) : term N p = score N p + side N p := by
  simp [term,A77N04.bonus,Article169.B76N04.no_anchor hz,hz]

private theorem alternating {k : ℕ} (hk : k ≤ 11) (hp : k ≠ 0) :
    (1:ℝ) + k.choose 2 ≤ (k:ℝ) + k.choose 3 := by
  interval_cases k <;> norm_num [Nat.choose] at *

theorem anchored (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hz : countAt N p 0 ≠ 0) : term N p ≤ 0 := by
  have hk := Clip76.cap hp
  have h := alternating (show countAt N p 0 ≤ 11 by omega) hz
  unfold term score side A77N04.bonus
  rw [ite_eq_right hz]
  linarith only [h,A77N04.payment hn hp]

theorem cap (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : term N p ≤ 0.178 := by
  by_cases hz : countAt N p 0 = 0
  · have h : 0 ≤ A77N04.outside N p :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
    have ht := A77N04.payment hn hp
    rw [Article169.B76N04.no_anchor hz,hz] at ht
    rw [zero hz]
    unfold score side
    push_cast at ht
    linarith only [ht,h]
  exact (anchored hn hp hz).trans (by norm_num)

private def high (N : ℕ) := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
private def good (N : ℕ) := (primes N).filter fun p ↦ Fits b170 (N-p)
private def rest (N : ℕ) := V20.survivors N \ Base57.clean N

private theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    term N p + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      0.178 * (if p ∈ good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ rest N then (1:ℝ) else 0) +
      (if p ∈ free N then max (score N p + side N p) 0 else 0) := by
  have h1 : 0 ≤ (if p ∈ good N then (1:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if p ∈ high N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rest N then (1:ℝ) else 0) := by split <;> norm_num
  have h4 : 0 ≤ (if p ∈ free N then max (score N p + side N p) 0 else 0) := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  by_cases hs : p ∈ Band59.short N
  · have hg : p ∈ good N := Article169.Clip76.paid hn hs
    have ha : countAt N p 0 = 1 := (mem_filter.mp (mem_filter.mp hs).1).2
    rw [ite_eq_left hs,ite_eq_left hg]
    linarith only [h2,h3,h4,anchored hn hp (by omega)]
  rw [ite_eq_right hs]
  by_cases hz : countAt N p 0 = 0
  · by_cases hc : p ∈ Base57.clean N
    · by_cases ht : Two (N-p)
      · by_cases hf : Fits b170 (N-p)
        · have hg : p ∈ good N := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,hf⟩
          rw [ite_eq_left hg]
          linarith only [h2,h3,h4,cap hn hp]
        have hh : p ∈ high N := mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩
        rw [ite_eq_left hh]
        linarith only [h1,h3,h4,cap hn hp]
      have hv : p ∈ free N := mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hc).2,
        (mem_filter.mp hp).2,ht⟩,hz⟩
      rw [ite_eq_left hv,zero hz]
      linarith only [h1,h2,h3,le_max_left (score N p + side N p) 0]
    have hr : p ∈ rest N := mem_sdiff.mpr ⟨hp,hc⟩
    rw [ite_eq_left hr]
    linarith only [h1,h2,h4,cap hn hp]
  linarith only [h1,h2,h3,h4,anchored hn hp hz]

private theorem upper (s : Finset ℕ) :
    (∑ p ∈ V20.survivors N, if p ∈ s then (1:ℝ) else 0) ≤ s.card := by
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hp ↦ (mem_filter.mp hp).2))

theorem book (hn : threshold ≤ N) :
    total N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + expense N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (upper (N:=N) (high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := upper _
  have hr := (upper (N:=N) (rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ free N then max (score N p + side N p) 0 else 0) ≤
      expense N := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2) (fun _ _ _ ↦ le_max_right _ _)
  unfold total
  linarith only [h,hh,hg,hr,hu]

#print axioms book
end Article169.Unified77
