import Gap97

/-! Distinct occupied products on adjoining the swapped tuples and the
complements of prime witnesses. No ordering between the products is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical
namespace Article169.A98N01
open Finset B95N17
open A96N07 (single four reflect)
variable {N : ℕ} {x : Quad}

def sides (N : ℕ) := (actual N).image left ∪ (actual N).image (fun x => left x.swap)
def witnesses (N : ℕ) := (A93N10.rows N).image (fun p => N-p)

lemma sumN (hx : x ∈ actual N) : left x + left x.swap = N :=
  (four hx).2.2.2.2.2.2.2.1

lemma uniqueLeft {x y : Quad} (hx : x ∈ actual N) (hy : y ∈ actual N)
    (h : left x = left y) : x = y :=
  B95N17.unique N (mem_filter.mp hx).1 (mem_filter.mp hy).1 h

theorem sides_card (N : ℕ) :
    (sides N).card = (actual N).card + (single (actual N)).card := by
  let f := fun x : Quad => left x.swap
  have hsep : Disjoint ((actual N).image left) ((single (actual N)).image f) := by
    refine disjoint_left.mpr ?_
    intro n h k
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,e⟩ := mem_image.mp k
    obtain ⟨hx,hnot⟩ := mem_filter.mp hx
    obtain ⟨pa,pb,pr,pq,hab,hrq,_⟩ := four hx
    obtain ⟨pc,pd,ps,pt,hcd,hst,_⟩ := four hy
    change left x.swap = left y at e
    have hh : left x = left y.swap := by have := sumN hx; have := sumN hy; omega
    change x.2.1*x.2.2 = y.1.1*y.1.2 at e
    change x.1.1*x.1.2 = y.2.1*y.2.2 at hh
    have h1 := (A92N01.same_product pr pq pc pd e).resolve_right (by rintro ⟨u,v⟩; omega)
    have h2 := (A92N01.same_product pa pb ps pt hh).resolve_right (by rintro ⟨u,v⟩; omega)
    have he : x.swap = y := Prod.ext (Prod.ext h1.1 h1.2) (Prod.ext h2.1 h2.2)
    exact hnot (he.symm ▸ hy)
  have hs : sides N = (actual N).image left ∪ (single (actual N)).image f := by
    refine Subset.antisymm (union_subset subset_union_left ?_)
      (union_subset_union (Subset.refl _) (image_subset_image (filter_subset _ _)))
    intro n h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    by_cases hy : x.swap ∈ actual N
    · exact mem_union_left _ (mem_image_of_mem _ hy)
    exact mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨hx,hy⟩))
  have hinj : Set.InjOn f (single (actual N) : Set Quad) := by
    intro x h y k e
    have hx := (mem_filter.mp h).1
    have hy := (mem_filter.mp k).1
    change left x.swap = left y.swap at e
    exact uniqueLeft hx hy (by have := sumN hx; have := sumN hy; omega)
  rw [hs,card_union_of_disjoint hsep,A96N07.card_left (Subset.refl _),card_image_of_injOn hinj]

theorem exclusive (N : ℕ) : Disjoint (sides N) (witnesses N) := by
  refine disjoint_left.mpr ?_
  intro n h k
  obtain ⟨p,hp,rfl⟩ := mem_image.mp k
  obtain ⟨r,q,hr,_,he⟩ := A93N10.sorted hp
  have pp : p.Prime := he ▸ (A93N10.facts hr).2.2.2
  have hl : p ≤ N := he ▸ Nat.sub_le _ _
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨_,_,ha,hb,_⟩ := four hx
    have eq : p = left x.swap := by have := sumN hx; omega
    exact Nat.not_prime_mul ha.ne_one hb.ne_one (by rw [eq] at pp; exact pp)
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  obtain ⟨ha,hb,_⟩ := four hx
  change left x.swap = N-p at e
  have eq : p = left x := by have := sumN hx; omega
  exact Nat.not_prime_mul ha.ne_one hb.ne_one (by rw [eq] at pp; exact pp)

theorem occupied (N : ℕ) :
    (sides N ∪ witnesses N).card =
      (actual N).card + (single (actual N)).card + (A93N10.rows N).card := by
  have h (p : ℕ) (hp : p ∈ A93N10.rows N) : p ≤ N := by
    obtain ⟨r,q,_,_,rfl⟩ := A93N10.sorted hp
    exact Nat.sub_le _ _
  rw [card_union_of_disjoint (exclusive N),sides_card,witnesses]
  congr 1
  apply card_image_of_injOn
  intro p hp q hq e
  change N-p = N-q at e
  have := h p hp
  have := h q hq
  omega

theorem occupied_far (hn : threshold ≤ N) :
    (sides N ∪ witnesses N).card + (A96N07.collisions N).card =
      (actual N).card + (A95N02.far N).card + (A96N07.rim N).card +
        (A93N10.rows N).card := by
  rw [occupied]
  have := A96N07.partition hn
  have := A96N07.orbits (Subset.refl (actual N))
  omega

#print axioms occupied
#print axioms occupied_far
end Article169.A98N01
