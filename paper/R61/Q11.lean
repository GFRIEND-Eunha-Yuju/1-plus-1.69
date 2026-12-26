import R61.Base61

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical

namespace Article169.BQ11
open Finset Base61 Base60 Anchor57 Base59 Base57 Charge55

private theorem band_disjoint {N i j : ℕ} (hij : i ≠ j) :
    Disjoint (J12a.band N i) (J12a.band N j) := by
  refine disjoint_left.mpr ?_
  intro q hq hq'
  rw [J12a.band] at hq hq'
  exact hij ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hq').2)

private theorem middle_split (N p : ℕ) :
    middle N p = (Ico 3 7).biUnion (fun i =>
      (J12a.band N i).filter fun q => q ∣ N-p) := by
  ext q
  simp only [middle, BQ12.strip, J12a.band, mem_filter, mem_biUnion, mem_Ico]
  constructor
  · rintro ⟨⟨hq, hlo, hhi⟩, hd⟩
    refine ⟨Tables.level N q, ⟨hlo, hhi⟩, ⟨hq, rfl⟩, hd⟩
  · rintro ⟨i, hi, ⟨hq, hqlevel⟩, hd⟩
    exact ⟨⟨hq, hqlevel ▸ hi.1, hqlevel ▸ hi.2⟩, hd⟩

theorem incidence_sum (N p : ℕ) :
    c N p = ∑ i ∈ Ico 3 7, incidence N i p := by
  rw [c, middle_split]
  rw [card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact (band_disjoint (N := N) hij).mono (filter_subset _ _) (filter_subset _ _)

theorem firstBlock_eq_cross (N : ℕ) : firstBlock N = cross N := by
  unfold firstBlock cross
  calc
    (∑ i ∈ Ico 3 7, block N i) =
        ∑ i ∈ Ico 3 7, ∑ p ∈ V20.survivors N,
          (a N p : ℝ) * incidence N i p := by
      refine sum_congr rfl ?_
      intro i hi
      exact BQ13.block_hits N (by have := mem_Ico.mp hi; omega)
    _ = ∑ p ∈ V20.survivors N, ∑ i ∈ Ico 3 7,
          (a N p : ℝ) * incidence N i p := by
      rw [sum_comm]
    _ = ∑ p ∈ V20.survivors N, (a N p : ℝ) * c N p := by
      refine sum_congr rfl ?_
      intro p hp
      rw [← Finset.mul_sum]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (incidence_sum N p)
      simp only [Nat.cast_sum] at h
      rw [h, Finset.mul_sum]

theorem lateTriple_eq (N : ℕ) :
    ∑ i ∈ Ico 3 7, lateTriple N i =
      ∑ p ∈ V20.survivors N, ((a N p).choose 2 : ℝ) * c N p := by
  unfold lateTriple
  calc
    (∑ i ∈ Ico 3 7, ∑ p ∈ V20.survivors N,
        ((a N p).choose 2 : ℝ) * incidence N i p) =
        ∑ p ∈ V20.survivors N, ∑ i ∈ Ico 3 7,
          ((a N p).choose 2 : ℝ) * incidence N i p := by
      rw [sum_comm]
    _ = ∑ p ∈ V20.survivors N, ((a N p).choose 2 : ℝ) * c N p := by
      refine sum_congr rfl ?_
      intro p hp
      rw [← Finset.mul_sum]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (incidence_sum N p)
      simp only [Nat.cast_sum] at h
      rw [h, Finset.mul_sum]

theorem solo_eq (N : ℕ) :
    ∑ i ∈ Ico 3 7, solo N i =
      ∑ p ∈ Base59.single N, (c N p : ℝ) := by
  unfold solo
  calc
    (∑ i ∈ Ico 3 7, ∑ p ∈ Base59.single N, (incidence N i p : ℝ)) =
        ∑ p ∈ Base59.single N, ∑ i ∈ Ico 3 7, (incidence N i p : ℝ) := by
      rw [sum_comm]
    _ = ∑ p ∈ Base59.single N, (c N p : ℝ) := by
      refine sum_congr rfl ?_
      intro p hp
      have h := congrArg (fun x : ℕ => (x : ℝ)) (incidence_sum N p)
      simp only [Nat.cast_sum] at h
      exact h.symm

theorem middle_pair_bound {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    BQ12.second N ≤ 1.48 * H N + 3 * totalErr N :=
  BQ12.pair_bound hn he

theorem joint_fee_credit {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ U15.rows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) - BQ12.second N / 100 ≤ 5.254490106 * H N := by
  have ho := BQ06.count hn he hb
  have hs : 0 ≤ BQ12.second N := by
    unfold BQ12.second
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end Article169.BQ11
