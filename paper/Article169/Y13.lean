import Article169.X05

/-! A weighted upper bound for supersets in a downward closed Selberg family. -/

noncomputable section
set_option autoImplicit false
namespace Article169.Y13
open Finset

def g (a : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, a p / (1 - a p)

def ρ (a : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, a p

variable {𝒯 : Finset (Finset ℕ)} {a : ℕ → ℝ} {s t : Finset ℕ}

theorem g_pos (ha : ∀ p ∈ s, 0 < a p ∧ a p < 1) : 0 < g a s :=
  prod_pos fun p hp => div_pos (ha p hp).1 (sub_pos.mpr (ha p hp).2)

/-- Summing over all replacements of s multiplies the original weight by 1 / ρ(s). -/
theorem replacement_sum (ha : ∀ p ∈ s, 0 < a p ∧ a p < 1) (hst : s ⊆ t) :
    (∑ u ∈ s.powerset, g a ((t \ s) ∪ u)) =
      g a t * ∏ p ∈ s, (1 + (1 - a p) / a p) := by
  have h (u : Finset ℕ) (hu : u ∈ s.powerset) :
      g a ((t \ s) ∪ u) = g a (t \ s) * g a u := by
    exact prod_union (disjoint_left.mpr fun _ hp hpu =>
      (mem_sdiff.mp hp).2 (mem_powerset.mp hu hpu))
  have ht : g a t = g a (t \ s) * g a s := (prod_sdiff hst).symm
  rw [sum_congr rfl h, ← mul_sum, ht, mul_assoc]
  congr 1
  unfold g
  rw [← prod_one_add, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h₁ := (ha p hp).1
  have h₂ := sub_pos.mpr (ha p hp).2
  field_simp
  ring

theorem density_cancel (ha : ∀ p ∈ s, 0 < a p ∧ a p < 1) :
    ρ a s * (∏ p ∈ s, (1 + (1 - a p) / a p)) = 1 := by
  rw [ρ, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h := (ha p hp).1
  field_simp
  ring

/-- Union and intersection with s recover the two input sets. -/
private theorem recover {u : Finset ℕ} (ht : s ⊆ t) (hu : u ⊆ s) :
    (((t \ s) ∪ u) ∪ s, ((t \ s) ∪ u) ∩ s) = (t, u) := by
  rw [union_assoc, union_eq_right.mpr hu, sdiff_union_of_subset ht,
    union_inter_distrib_right, inter_eq_left.mpr hu]
  have hd : (t \ s) ∩ s = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  rw [hd, empty_union]

theorem superset_sum_le (hdown : ∀ t ∈ 𝒯, ∀ u ⊆ t, u ∈ 𝒯)
    (ha : ∀ t ∈ 𝒯, ∀ p ∈ t, 0 < a p ∧ a p < 1) (hs : s ∈ 𝒯) :
    (∑ t ∈ 𝒯, if s ⊆ t then g a t else 0) ≤ ρ a s * ∑ t ∈ 𝒯, g a t := by
  let B := 𝒯.filter (s ⊆ ·)
  let D := B ×ˢ s.powerset
  let f := fun x : Finset ℕ × Finset ℕ => (x.1 \ s) ∪ x.2
  have inv (x : Finset ℕ × Finset ℕ) (hx : x ∈ D) : (f x ∪ s, f x ∩ s) = x := by
    obtain ⟨ht, hu⟩ := mem_product.mp hx
    exact recover (mem_filter.mp ht).2 (mem_powerset.mp hu)
  have inj : Set.InjOn f ↑D := by
    intro x hx y hy he
    exact (inv x hx).symm.trans ((congrArg (fun v => (v ∪ s, v ∩ s)) he).trans (inv y hy))
  have sub : D.image f ⊆ 𝒯 := by
    intro v hv
    obtain ⟨⟨t, u⟩, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨ht, hu⟩ := mem_product.mp hx
    obtain ⟨hm, hst⟩ := mem_filter.mp ht
    exact hdown t hm _ (union_subset sdiff_subset ((mem_powerset.mp hu).trans hst))
  have hle : (∑ v ∈ D.image f, g a v) ≤ ∑ v ∈ 𝒯, g a v :=
    sum_le_sum_of_subset_of_nonneg sub fun v hv _ => (g_pos (ha v hv)).le
  have hr : 0 < ρ a s := prod_pos fun p hp => (ha s hs p hp).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle hr.le)
  rw [← sum_filter, sum_image inj, sum_product, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  change g a t = ρ a s * ∑ u ∈ s.powerset, g a ((t \ s) ∪ u)
  rw [replacement_sum (ha s hs) (mem_filter.mp ht).2, mul_left_comm,
    density_cancel (ha s hs), mul_one]

/-- Normalized Selberg coefficient with the alternating sign on the support. -/
def selbergWeight (𝒯 : Finset (Finset ℕ)) (a : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ s.card * (∑ t ∈ 𝒯, if s ⊆ t then g a t else 0) /
    (ρ a s * ∑ t ∈ 𝒯, g a t)

theorem abs_selbergWeight_le_one (hdown : ∀ t ∈ 𝒯, ∀ u ⊆ t, u ∈ 𝒯)
    (ha : ∀ t ∈ 𝒯, ∀ p ∈ t, 0 < a p ∧ a p < 1) (hs : s ∈ 𝒯) :
    |selbergWeight 𝒯 a s| ≤ 1 := by
  have hnum : 0 ≤ ∑ t ∈ 𝒯, if s ⊆ t then g a t else 0 := by
    rw [← sum_filter]
    exact sum_nonneg fun t ht => (g_pos (ha t (mem_filter.mp ht).1)).le
  have hden : 0 < ρ a s * ∑ t ∈ 𝒯, g a t :=
    mul_pos (prod_pos fun p hp => (ha s hs p hp).1)
      (sum_pos (fun t ht => g_pos (ha t ht)) ⟨s, hs⟩)
  rw [selbergWeight, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hnum,
    abs_of_pos hden, div_le_one hden]
  exact superset_sum_le hdown ha hs

end Article169.Y13
