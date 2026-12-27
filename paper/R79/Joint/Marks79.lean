import Bias79

/-! Uniform cost of the secondary term on any disjoint collection
of sets of large primes. This includes the empty set. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Marks79
open Finset Sift Core53 Scheme53 Real Density52
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
variable {N p : ℕ} {s : Finset (Finset ℕ)}

def large (N : ℕ) := (primes N).filter fun p : ℕ ↦ z N ordinary ≤ (p:ℝ)

theorem prime (h : p ∈ large N) : p.Prime := (mem_filter.mp (mem_filter.mp h).1).2

theorem density (hn : threshold ≤ N) : 0.08 ≤ Q11.density (large N) := by
  have hw : 4 ≤ z N ordinary := le_trans
    (by exact_mod_cast Tower52.four : (4:ℝ) ≤ Mertens52.start)
    (S17.start_lt_z hn (c:=ordinary) (by norm_num [ordinary])).le
  have hN : 1 < (N:ℝ) := by exact_mod_cast (above hn)
  have hz : z N ordinary ≤ N :=
    (Real.rpow_le_self_of_one_le hN.le (by norm_num [ordinary]))
  have h := comparison (P:=large N) (fun _ hp ↦ prime hp) hw hz
  have h₁ : (large N).filter (fun p : ℕ ↦ (p:ℝ) < z N ordinary) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hp ↦ (mem_filter.mp hp).2.not_ge
      (mem_filter.mp (mem_filter.mp hp).1).2
  have h₂ : (large N).filter (fun p : ℕ ↦ (p:ℝ) < N) = large N := by
    refine filter_true_of_mem fun p hp ↦ ?_
    exact_mod_cast mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  rw [sectionV,sectionV,h₁,h₂,show Q11.density ∅ = 1 by simp [Q11.density],
    S17.log_z (above hn)] at h
  apply le_of_mul_le_mul_right _ (log_pos hN)
  unfold ordinary at h
  linarith only [h,Sector.at_tower hn]

theorem product (hn : threshold ≤ N) : (∏ p ∈ large N, (gShift p + 1)) ≤ 13 := by
  have hd := density hn
  have hv : 0 < Q11.density (large N) := by linarith
  apply le_of_mul_le_mul_right _ hv
  refine le_trans (b:=1) ?_ (by linarith)
  change (∏ p ∈ large N, (gShift p + 1)) * (∏ p ∈ large N, (1-gShift p)) ≤ 1
  rw [← prod_mul_distrib]
  refine prod_le_one₀ (fun p h ↦ ?_) (fun p h ↦ ?_)
  · have hp : (2:ℝ) ≤ p := by exact_mod_cast (prime h).two_le
    have hx : 1 ≤ (p:ℝ)-1 := by linarith
    exact mul_nonneg (add_nonneg (div_nonneg zero_le_one (zero_le_one.trans hx)) zero_le_one)
      (sub_nonneg.mpr (div_le_self zero_le_one hx))
  · nlinarith only [sq_nonneg (gShift p)]

theorem sum (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ k, t ∈ eligible N k) :
    ∑ t ∈ s, (1:ℝ) / (modulus t).totient ≤ 13 := by
  have sub : s ⊆ (large N).powerset := by
    intro t ht
    obtain ⟨k,h⟩ := hs t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp h).1
    refine mem_powerset.mpr fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp (S06.subset_low ha hp)).1,?_⟩
    have hu : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    have hv : 0 < (p:ℝ) := by exact_mod_cast (S06.prime ha hp).pos
    rw [← log_le_log_iff (show 0 < z N ordinary from rpow_pos_of_pos hu _) hv,S17.log_z (above hn)]
    exact (le_div_iff₀ (log_pos (by exact_mod_cast (above hn) : (1:ℝ)<N))).mp (hb p hp)
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun t ↦ (1:ℝ) / (modulus t).totient)
    sub (fun _ _ _ ↦ by positivity)).trans ?_
  have h := product hn
  rw [prod_add] at h
  refine le_trans (le_of_eq (sum_congr rfl fun t ht ↦ ?_)) h
  have hp : ∀ p ∈ t, p.Prime := fun _ h ↦ prime (mem_powerset.mp ht h)
  have eq : (modulus t).primeFactors = t := Nat.primeFactors_prod hp
  have hsq := Nat.squarefree_prod_primeFactors (modulus t)
  rw [eq] at hsq
  rw [← S09.gMul_gShift (show Squarefree (modulus t) from hsq),gMul,eq]
  simp

#print axioms sum
end Article169.Marks79
