import Weight85
/-! The same symmetric prime product set controls both orders of every
off-diagonal pair and has a small primitive high-conductor contribution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Product85
open Finset Real
variable {N : ℕ}

def region (N : ℕ) := (OffDiagonal.outer N ×ˢ OffDiagonal.outer N).filter
  fun p => p.1 * p.2 ≤ N

def survivors (N : ℕ) := (region N).filter fun p => (N - p.1*p.2).Prime

theorem twice (N : ℕ) : 2 * OffDiagonal.count N ≤ (survivors N).card := by
  let S := (Q02.pairs N).filter fun x => x.1 < x.2
  have hc : S.card = OffDiagonal.count N := Q16.offDiag_card N
  have hsub : S ⊆ survivors N := by
    rintro ⟨r,q⟩ ht
    obtain ⟨h,hlt⟩ := mem_filter.mp ht
    obtain ⟨hp,_,hn,ha,_,hl⟩ := mem_filter.mp h
    obtain ⟨hr,hq⟩ := mem_product.mp hp
    have hr0 : (0:ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.pos
    have ht' : log r ≤ log q := log_le_log hr0 (Nat.cast_le.mpr hlt.le)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hr,hl⟩,mem_filter.mpr ⟨hq,lt_of_lt_of_le hl ht'⟩⟩,hn.le⟩,ha⟩
  have hs : S.image Prod.swap ⊆ survivors N := by
    intro p hp
    obtain ⟨⟨r,q⟩,ht,rfl⟩ := mem_image.mp hp
    have h := hsub ht
    simp only [survivors,region,mem_filter,mem_product,Prod.swap_prod_mk] at h ⊢
    rw [Nat.mul_comm q r]
    exact ⟨⟨h.1.1.symm,h.1.2⟩,h.2⟩
  have hd : Disjoint S (S.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hi
    obtain ⟨⟨r,q⟩,ht,rfl⟩ := mem_image.mp hi
    exact (not_lt.mpr (mem_filter.mp ht).2.le) (mem_filter.mp hp).2
  have h := card_le_card (union_subset hsub hs)
  rw [card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective, hc] at h
  rwa [two_mul]

def mask (N r : ℕ) : ℂ := if r ∈ OffDiagonal.outer N then 1 else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ p ∈ region N, χ ((p.1*p.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    cut (mask N) (mask N) N (w N) χ = twist N χ := by
  have sub : OffDiagonal.outer N ⊆ Ioc (w N) N := by
    intro r hr
    exact mem_Ioc.mpr ⟨large_factor hn hr,
      (mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1).le⟩
  have sub' : OffDiagonal.outer N ⊆ Ioc (w N) (w N+N) :=
    sub.trans (Ioc_subset_Ioc le_rfl (Nat.le_add_left _ _))
  unfold cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := term (mask N) (mask N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), term (mask N) (mask N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ OffDiagonal.outer N
    · have ht : t ∉ OffDiagonal.outer N := fun ht => h ⟨hr,ht⟩
      simp [F,term,mask,ht]
    · simp [F,term,mask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,term,mask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem prime_tail (hn : threshold ≤ N) (he : Even N) :
    largeMod N (fun p => ‖twist N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hm : ∀ r, ‖mask N r‖ ≤ 1 := by intro r; unfold mask; split <;> simp
  have h := weight hn he _ _ hm hm
  simp_rw [exact_twist hn] at h
  exact h

#print axioms twice
#print axioms prime_tail
end Article169.Product85
