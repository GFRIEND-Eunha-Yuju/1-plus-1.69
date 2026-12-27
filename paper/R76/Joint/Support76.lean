import Short76

/-! Two disjoint families of primes with squarefree complements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Support76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter
def three (N : ℕ) := (primes N).filter fun p ↦
  1 < N-p ∧ Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 3 ∧
    (N:ℝ) ^ (0.1165:ℝ) < ((N-p).minFac:ℝ)
def four (N : ℕ) := (primes N).filter fun p ↦
  1 < N-p ∧ Squarefree (N-p) ∧ (N-p).primeFactorsList.length ≤ 4 ∧
    (∃ r ∈ (N-p).primeFactors, 100/1149 ≤ V04.size N r ∧ V04.size N r < 0.105)

theorem three_subset (N : ℕ) : candidates N ⊆ three N := by
  intro p hp
  obtain ⟨hc,hl,_⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.2.2,
    hl,BG19.minFac_gt hp⟩

theorem four_subset (N : ℕ) : BQ19.positive N ⊆ four N := by
  intro p hp
  obtain ⟨hu,hl⟩ := mem_filter.mp (BQ19.positive_subset N hp)
  obtain ⟨hc,hk⟩ := mem_filter.mp hu
  obtain ⟨hs,hc⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hs).2
  have hx := Exceptions.conditions hc hr
  obtain ⟨r,hr'⟩ := card_pos.mp (show 0 < (start N p).card by omega)
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,hx.2.2.2.2,hl,
    r,BM19.start_subset hx.2.1 hr',BM19.start_size hr'⟩

theorem disjoint (N : ℕ) : Disjoint (three N) (four N) := by
  refine disjoint_left.mpr fun p h g ↦ ?_
  obtain ⟨_,hm,_,_,hgt⟩ := mem_filter.mp h
  obtain ⟨_,_,_,_,r,hr,_,hu⟩ := mem_filter.mp g
  have hl : (N-p).minFac ≤ r := Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactors hr).one_lt (Nat.dvd_of_mem_primeFactors hr)
  have hlo : (N:ℝ) ^ (0.1165:ℝ) < r := hgt.trans_le (Nat.cast_le.mpr hl)
  have hN : (1:ℝ) < N := by exact_mod_cast hm.trans_le (Nat.sub_le N p)
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _) hlo
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hlog
  have hv : 0.1165 < V04.size N r := (lt_div_iff₀ (Real.log_pos hN)).mpr hlog
  linarith only [hv,hu]

theorem small (hn : threshold ≤ N) (he : Even N) :
    0.62591185109355 * H N - 34.74 * totalErr N < ((four N).card:ℝ) := by
  have hh : Finish67.spill N ≤ ∑ p ∈ Base57.clean N, Recovery67.extra N p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ hp _ ↦ Recovery67.nonnegative hn hp)
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (card_le_card (four_subset N)))
  linarith only [hh,ht,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    A76N04.positive hn he,Side75A16.spill hn he,R71A13.triples_with_log_finer hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.5728060999851523 * H N < ((three N).card:ℝ) ∧
    0.62591185109354 * H N < ((four N).card:ℝ) ∧
    3.19871795107869 * H N < ((three N ∪ four N).card:ℝ) := by
  filter_upwards [Clip76.eventual,Prefix54.eventual,eventually_ge_atTop threshold] with N hc hb hn he
  have ht := (hc he).2.trans_le (Nat.cast_le.mpr (card_le_card (three_subset N)))
  have hp := P13.hpos (above hn)
  have hf : 0.62591185109354 * H N < ((four N).card:ℝ) := by
    linarith only [small hn he,Band55.small_error hn hb,hp]
  rw [card_union_of_disjoint (disjoint N),Nat.cast_add]
  exact ⟨ht,hf,by linarith only [hp,ht,hf]⟩

#print axioms eventual
end Article169.Support76
