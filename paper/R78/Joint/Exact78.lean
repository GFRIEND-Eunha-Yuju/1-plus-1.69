import Gap78

/-! The exact price for each of the first two side intervals.
Retain the signed sum on unanchored clean complements, including all
negative contributions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Exact78
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
open Unified77 (free)
open private Article169.Clip76.paid from Union76
open private Article169.B76N04.no_anchor from B76N04
open private Article169.R66A14.range_gap Article169.R66A14.edge
  Article169.R66A14.width from R66A14
variable {N p i : ℕ}

def side (N p : ℕ) := Unified77.side N p + Gap78.extra N p
def term (N p : ℕ) := Unified77.term N p + Gap78.extra N p
def total (N : ℕ) := ∑ p ∈ V20.survivors N, term N p
def raw (N p : ℕ) := score N p + side N p
def signed (N : ℕ) := ∑ p ∈ free N, raw N p

theorem identity (N : ℕ) : total N = Unified77.total N + Gap78.gross N := by
  simp only [total,term,Unified77.total,Gap78.gross,sum_add_distrib]

theorem zero (hz : countAt N p 0 = 0) : term N p = raw N p := by
  rw [term,Unified77.zero hz,raw,side,add_assoc]

theorem side_eq (N p : ℕ) : side N p =
    (∑ q ∈ J12a.band N 1 with q ∣ N-p, pay N q) +
    (∑ q ∈ J12a.band N 2 with q ∣ N-p, pay N q) := by
  have eq (j : ℕ) (hj : j < 8) {c : ℝ} (hc : 0 ≤ c)
      (hed : c = 0.2945 - Range52.edge (j+1)) :
      c * countAt N p j + Gap78.earn N p j =
        ∑ q ∈ J12a.band N j with q ∣ N-p, pay N q := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const,Gap78.earn,← sum_add_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    have hg : 0 ≤ Gap78.distance N j q := (Article169.R66A14.range_gap hj (mem_filter.mp hq).1).1
    unfold Gap78.distance at *
    unfold pay Base57.y
    rw [max_eq_right (by linarith only [hg,hc,hed])]
    linarith only [hed]
  rw [← eq 1 (by decide) (by norm_num : (0:ℝ) ≤ 0.175)
      (by norm_num [Range52.edge,Tables.edges,List.getD]),
      ← eq 2 (by decide) (by norm_num : (0:ℝ) ≤ 0.16)
      (by norm_num [Range52.edge,Tables.edges,List.getD])]
  unfold side Unified77.side Gap78.extra
  ring

theorem side_cap (N p : ℕ) :
    side N p ≤ 0.1895 * countAt N p 1 + 0.175 * countAt N p 2 := by
  have bound (j : ℕ) (hj : j < 8) {w : ℝ} (hw : (Article169.R66A14.width j:ℝ) = w) :
      Gap78.earn N p j ≤ w * countAt N p j := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hq ↦
      (Article169.R66A14.range_gap hj (mem_filter.mp hq).1).2.trans_eq hw
  unfold side Unified77.side Gap78.extra
  linarith only [bound 1 (by decide) (w:=0.0145)
    (by norm_num [Article169.R66A14.width,Article169.R66A14.edge,Tables.edges,List.getD]),
    bound 2 (by decide) (w:=0.015)
    (by norm_num [Article169.R66A14.width,Article169.R66A14.edge,Tables.edges,List.getD])]

theorem payment (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + side N p + A77N04.outside N p +
    B76N04.extra N p ≤ Base57.cost N p := by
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
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  change _ ≤ (∑ i ∈ range 8, row i)
  have hs : A77N04.outside N p = ∑ i ∈ Ico 3 8, row i := rfl
  rw [hs, ← sum_range_add_sum_Ico row (by decide : 3 ≤ 8)]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have h0 : 0.1895 * countAt N p 0 + B76N04.extra N p = row 0 := B76N04.row_exact N p
  have h1 : side N p = row 1 + row 2 := side_eq N p
  linarith only [h0,h1]

theorem tail_le (N p : ℕ) :
    Clip76.tail N p ≤ A77N04.outside N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have h (j : ℕ) (hj : j < 8) {c : ℝ} (hc : c ≤ 0.2945 - Range52.edge (j+1)) :
      c * (countAt N p j:ℝ) ≤ row j := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ le_trans ?_ (le_max_right _ _)
    have he : 0 ≤ Gap78.distance N j q := (Article169.R66A14.range_gap hj (mem_filter.mp hq).1).1
    unfold Gap78.distance at he
    unfold y
    linarith only [he,hc]
  have e : A77N04.outside N p + ∑ i ∈ range 3, row i = ∑ i ∈ range 8, row i := by
    rw [add_comm]; exact sum_range_add_sum_Ico row (by decide)
  simp only [sum_range_succ,sum_range_zero,zero_add] at e
  unfold Clip76.tail
  linarith only [e,h 3 (by decide) (c:=0.15175) (by norm_num [Range52.edge,Tables.edges,List.getD]),
    h 4 (by decide) (c:=0.14275) (by norm_num [Range52.edge,Tables.edges,List.getD]),
    h 5 (by decide) (c:=0.12775) (by norm_num [Range52.edge,Tables.edges,List.getD]),
    h 6 (by decide) (c:=0.11075) (by norm_num [Range52.edge,Tables.edges,List.getD]),
    h 7 (by decide) (c:=0.0991875) (by norm_num [Range52.edge,Tables.edges,List.getD])]

private theorem alternating {k : ℕ} (hk : k ≤ 11) (hp : k ≠ 0) :
    (1:ℝ) + k.choose 2 ≤ (k:ℝ) + k.choose 3 := by
  interval_cases k <;> norm_num [Nat.choose] at *

theorem anchored (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hz : countAt N p 0 ≠ 0) : term N p ≤ 0 := by
  have hk := Clip76.cap hp
  have h := alternating (show countAt N p 0 ≤ 11 by omega) hz
  unfold term Unified77.term score A77N04.bonus
  rw [ite_eq_right hz]
  have ht := payment hn hp
  unfold side at ht
  linarith only [h,ht]

theorem cap (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : term N p ≤ 0.178 := by
  by_cases hz : countAt N p 0 = 0
  · have h : 0 ≤ A77N04.outside N p :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
    have ht := payment hn hp
    rw [Article169.B76N04.no_anchor hz,hz] at ht
    rw [zero hz]
    unfold raw score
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
      (if p ∈ free N then raw N p else 0) := by
  have h1 : 0 ≤ (if p ∈ good N then (1:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if p ∈ high N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rest N then (1:ℝ) else 0) := by split <;> norm_num
  by_cases hv : p ∈ free N
  · obtain ⟨hl,hz⟩ := mem_filter.mp hv
    have hx : p ∉ Band59.short N := fun ha ↦
      (by have : countAt N p 0 = 1 := (mem_filter.mp (mem_filter.mp ha).1).2; omega)
    rw [ite_eq_left hv,ite_eq_right hx,zero hz]
    linarith only [h1,h2,h3]
  have h4 : 0 ≤ (if p ∈ free N then raw N p else 0) := by rw [ite_eq_right hv]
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
      exact (hv (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hc).2,
        (mem_filter.mp hp).2,ht⟩,hz⟩)).elim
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
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + signed N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (upper (N:=N) (high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := upper _
  have hr := (upper (N:=N) (rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ free N then raw N p else 0) = signed N := by
    have ht : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rfl
  unfold total
  linarith only [h,hh,hg,hr,hu]

#print axioms book
end Article169.Exact78
