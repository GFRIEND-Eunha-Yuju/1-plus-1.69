import Article169.F05
import Article169.F06

/-! The low-product exception cannot occur on the clean, high-free pool.
Each clean complement with at most two prime factors meets the exact
ratio, without using an exceptional-set estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.CoreFits
open Finset Thin Tables
variable {N p : ℕ}

theorem two_iff (hn : threshold ≤ N) (hp : p ∈ core N) :
    Two (N-p) ↔ Fits b170 (N-p) := by
  obtain ⟨hc,hr,hout⟩ := mem_filter.mp hp
  constructor
  · rintro (h | ⟨r,q,hr',hq,hord,he⟩)
    · exact Or.inl h
    refine Or.inr ⟨r,q,hr',hq,hord,he,?_⟩
    by_contra! hbad
    have hs : Real.log r ≤ 0.41175 * Real.log N :=
      le_of_not_gt fun h => hout ⟨r,q,hr',hq,hord,he,hbad,h⟩
    have ht := (Exceptions.conditions hc hr).2.2.2.1
    rw [he,Nat.cast_mul] at ht
    exact (Sector.low hr' hq hn hbad hs).not_ge ht.le
  · rintro (h | ⟨r,q,h₁,h₂,h₃,h₄,_⟩)
    · exact Or.inl h
    exact Or.inr ⟨r,q,h₁,h₂,h₃,h₄⟩

def hits (N : ℕ) := (few N).filter fun p => Two (N-p)

theorem subset (hn : threshold ≤ N) :
    hits N ⊆ (primes N).filter fun p => Fits b170 (N-p) := by
  intro p hp
  obtain ⟨hf,ht⟩ := mem_filter.mp hp
  have hc := (mem_filter.mp hf).1
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hc).1).1, (two_iff hn hc).mp ht⟩

theorem count (hn : threshold ≤ N) : (hits N).card ≤ D b170 N :=
  card_le_card (subset hn)

theorem hits_eq (hn : threshold ≤ N) :
    hits N = (Exceptions.clean N).filter fun p => rough N (N-p) ∧ Fits b170 (N-p) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hf,ht⟩ := mem_filter.mp hp
    have hc := (mem_filter.mp hf).1
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.1,(two_iff hn hc).mp ht⟩
  intro hp
  obtain ⟨hc,hr,hf⟩ := mem_filter.mp hp
  have hcore : p ∈ core N := by
    refine mem_filter.mpr ⟨hc,hr,?_⟩
    rintro ⟨r,q,h₁,h₂,h₃,h₄,h₅,_⟩
    exact P01.disjoint _ _ ⟨hf,r,q,h₁,h₂,h₃,h₄,h₅⟩
  have ht := (two_iff hn hcore).mpr hf
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hcore,?_⟩,ht⟩
  by_contra! h
  have hm : p ∈ many N := mem_filter.mpr ⟨hcore,h⟩
  exact (mem_filter.mp (F05.many_live hn hm)).2.2 ht

theorem interval (hn : threshold ≤ N) :
    3.1698113 * ((hits N).card:ℝ) ≤ Thin.main N - cost N ∧
    Thin.main N - cost N ≤ 18 * (D b170 N:ℝ) := by
  constructor
  · rw [F06.main_sub_cost_eq, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hp => (F06.W_few (mem_filter.mp hp).1).1
  · exact (F06.main_sub_cost_le N).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count hn)) (by norm_num))

theorem positive_iff (hn : threshold ≤ N) :
    cost N < Thin.main N ↔ ∃ p ∈ Exceptions.clean N, rough N (N-p) ∧ Fits b170 (N-p) := by
  rw [← sub_pos, ← filter_nonempty_iff, ← hits_eq hn]
  constructor
  · intro h
    have k := h.trans_le (F06.main_sub_cost_le N)
    have hc : 0 < ((hits N).card:ℝ) := pos_of_mul_pos_right k (by norm_num)
    exact card_pos.mp (by exact_mod_cast hc)
  intro h
  have hc : 0 < ((hits N).card:ℝ) := by exact_mod_cast card_pos.mpr h
  exact lt_of_lt_of_le (by positivity) (interval hn).1

end Article169.CoreFits
