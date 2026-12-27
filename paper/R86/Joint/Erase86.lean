import Cost86
/-! Erase at most one prime from the Rosser weights after the uniform
ordinary-character bound. The surviving terms have no Page projection. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Product86
open Real Finset Product85 A86N09
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
open A86N20 (retained coefficient)
variable {N : ℕ}

theorem nonnegative (hn : threshold ≤ N) (n : ℕ) :
    0 ≤ A86N16.divisorSum N (weight N) n := by
  unfold A86N16.divisorSum
  rw [A86N09.transfer hn _ (fun q h => by simp [h]), ← sum_filter]
  change 0 ≤ wSum (cutPrimes N) (weight N) n
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  refine le_trans (b:=siftInd (cutPrimes N) n) (by unfold siftInd;split <;> norm_num) ?_
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem exc_eq (N : ℕ) (b : ℕ → ℝ) :
    retained N (exceptionSet N) b = A86N16.exc N b := by
  have h : A80N05.low N N ∩ exceptionSet N = A81N05.bad N := by
    ext p
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨_,hp⟩ := mem_inter.mp h
      obtain ⟨_,z,hz⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hz.1,z,hz.2⟩
    exact mem_inter.mpr ⟨A86N16.low_of_bad h,
      mem_filter.mpr ⟨A86N16.low_of_bad h,A86N16.candidate_of_bad h⟩⟩
  rw [retained,h,A86N16.exc]
  exact sum_congr rfl fun p _ => by rw [mul_comm,A86N16.mass,sum_filter,coefficient]

theorem smallU (hn : threshold ≤ N) : U N ≤ H N / 10^100 := by
  have hl : 10^240 ≤ log N := K15.huge hn
  have hl0 : 0 < log N := by linarith only [hl]
  refine (A86N16.cutoff_cost hn).trans (le_trans ?_
    ((A86N20.error_H hn).trans (div_le_div_of_nonneg_left (P13.hpos (above hn)).le
      (by norm_num) (by norm_num : (10:ℝ)^100 ≤ 10^241))))
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  field_simp
  linarith only [hl]

theorem cleaned (hn : threshold ≤ N) (he : Even N) :
    ∃ b : ℕ → ℝ, Upper N (max (z N) ⌊U N⌋₊) b ∧
      retained N (exceptionSet N) b = 0 ∧
      249 * coefficient N b 1 ≤ 250 * (8.001617521 * CN N / log N) := by
  obtain ⟨b,hb,_,hx,hm,_⟩ := A86N16.cleaned hn he (upper hn) (nonnegative hn)
    (fun _ _ hq => (support hn hq).2.1)
  refine ⟨b,hb,(exc_eq N b).trans hx,?_⟩
  have h (a : ℕ → ℝ) : coefficient N a 1 = A86N16.mass N 1 a := by
    rw [coefficient,A86N16.mass,sum_filter]
  have hm' : A86N16.mass N 1 (weight N) = mass N := by
    rw [← h]
    simp [coefficient,mass]
  rw [hm'] at hm
  rw [h]
  linarith only [hm,mass_bound hn he]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.865925999816196 * H N := by
  obtain ⟨b,hb,hx,hm⟩ := cleaned hn he
  have h := sieve hn he hb
  rw [hx, add_zero] at h
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 : 250 * (8.001617521 * CN N / log N) * (region N).card ≤
      250 * 8.001617521 * 0.713471317099444319910899332010271343575 * H N := by
    refine (mul_le_mul_of_nonneg_left (A86N05.region_card hn) (by positivity)).trans_eq ?_
    unfold H
    ring
  have hu : (⌊U N⌋₊:ℝ) ≤ H N / 10^100 := (Nat.floor_le
    (zero_le_one.trans (sizeU hn))).trans (smallU hn)
  have hz : (↑(max (z N) ⌊U N⌋₊):ℝ) + 1 ≤ 3 * (H N / 10^100) := by
    rw [Nat.cast_max,← max_add_add_right]
    exact max_le (by linarith only [cutoff_small hn,P13.hpos (above hn)])
      (by linarith only [hu,cutoff_small hn,Nat.cast_nonneg (α:=ℝ) (z N)])
  linarith only [h,h1,hz,mul_le_mul_of_nonneg_right hm
    (Nat.cast_nonneg (α:=ℝ) (region N).card),A86N20.error_H hn,P13.hpos (above hn)]

#print axioms cleaned
#print axioms sharp
end Article169.Product86
