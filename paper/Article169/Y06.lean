import Article169.X05

/-! Selberg inversion on a finite family closed under taking subsets. -/

noncomputable section
set_option autoImplicit false
namespace Article169.Y06
open Finset

def c (T : Finset (Finset ℕ)) (g : Finset ℕ → ℝ) (s : Finset ℕ) :=
  (-1 : ℝ) ^ s.card * (∑ t ∈ T, if s ⊆ t then g t else 0) / (∑ t ∈ T, g t)

variable {T : Finset (Finset ℕ)} {u : Finset ℕ}

/-- Pair subsets differing by one element of t outside u. -/
private theorem interval_sum (u t : Finset ℕ) :
    (∑ s ∈ t.powerset, if u ⊆ s then (-1 : ℝ) ^ s.card else 0) =
      if t = u then (-1 : ℝ) ^ u.card else 0 := by
  by_cases he : t = u
  · subst t
    rw [sum_eq_single_of_mem u (mem_powerset.mpr (Subset.refl _))]
    · simp
    intro s hs hne
    exact ite_eq_right fun h => hne (Subset.antisymm (mem_powerset.mp hs) h)
  rw [ite_eq_right he]
  by_cases ht : t ⊆ u
  · refine sum_eq_zero fun s hs => ite_eq_right fun h => ?_
    exact he (Subset.antisymm ht (h.trans (mem_powerset.mp hs)))
  obtain ⟨a, hat, hau⟩ := Finset.not_subset.mp ht
  rw [← insert_erase hat, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun s hs => ?_
  have has : a ∉ s := notMem_mono (mem_powerset.mp hs) (notMem_erase _ _)
  simp only [card_insert_of_notMem has, pow_succ, subset_insert_iff_of_notMem hau]
  split <;> simp

/-- Inversion is linear in the numerator and needs no sign assumption on g. -/
theorem invert (g : Finset ℕ → ℝ) (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) (hu : u ∈ T) :
    (∑ s ∈ T, if u ⊆ s then c T g s else 0) =
      (-1 : ℝ) ^ u.card * g u / (∑ t ∈ T, g t) := by
  have interval (t : Finset ℕ) (ht : t ∈ T) :
      ((T.filter fun s => u ⊆ s).filter fun s => s ⊆ t) =
        t.powerset.filter fun s => u ⊆ s := by
    ext s
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hT t ht s h.1, h.2⟩, h.1⟩⟩
  rw [← sum_filter]
  simp only [c, mul_sum, mul_ite, mul_zero]
  rw [← sum_div, sum_comm]
  refine congrArg (fun x : ℝ => x / (∑ t ∈ T, g t)) ?_
  calc
    _ = ∑ t ∈ T, if t = u then (-1 : ℝ) ^ u.card * g t else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter, interval t ht, ← sum_mul, sum_filter, interval_sum, ite_mul, zero_mul]
    _ = _ := by simp [hu]

/-- Positivity ensures that the normalizing denominator is nonzero. -/
theorem c_empty {g : Finset ℕ → ℝ} (h0 : ∅ ∈ T) (hg : ∀ t ∈ T, 0 < g t) :
    c T g ∅ = 1 := by
  have hpos : 0 < ∑ t ∈ T, g t := sum_pos hg ⟨∅, h0⟩
  simp [c, div_self hpos.ne']

end Article169.Y06
