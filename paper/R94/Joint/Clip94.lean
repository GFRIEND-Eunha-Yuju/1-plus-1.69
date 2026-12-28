import Annulus94

/-! Choose the better of the two signed prices separately for every first
prime, and discard rows with no positive lower bound. Transfer is applied
twice per rectangle, even when the maximizing subset depends on N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Clip94
open Finset Real Annulus94
open A88N05 (region survivors PrimeBand)
open A93N11 (outer strip mid shell nested)
open C86N05 (rem)
variable {N : ℕ} {S T : Finset ℕ}

def score (N : ℕ) (T : Finset ℕ) (u : Bool) (r : ℕ) :=
  price N u * (region {r} T N).card - cost N u (region {r} T N)
def choose (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  max 0 (max (score N T false r) (score N T true r))
def kept (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, choose N T r

theorem fibers (N : ℕ) (S T : Finset ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p]
    (f : ℕ × ℕ → ℝ) :
    ∑ r ∈ S, ∑ x ∈ (region {r} T N).filter p, f x =
      ∑ x ∈ (region S T N).filter p, f x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun x hx ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1) f)
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [region,mem_filter,mem_product,mem_singleton]
  constructor
  · rintro ⟨⟨⟨hx,ht⟩,h⟩,hp⟩
    exact ⟨⟨⟨⟨hx.symm ▸ hr,ht⟩,h⟩,hp⟩,hx⟩
  · rintro ⟨⟨⟨⟨_,ht⟩,h⟩,hp⟩,hx⟩
    exact ⟨⟨⟨hx,ht⟩,h⟩,hp⟩

theorem sum_score (N : ℕ) (S T : Finset ℕ) (u : Bool) :
    ∑ r ∈ S, score N T u r = price N u * (region S T N).card - cost N u (region S T N) := by
  have ha : ∑ r ∈ S, ((region {r} T N).card:ℝ) = ((region S T N).card:ℝ) := by
    simpa using fibers N S T (fun _ ↦ True) (fun _ ↦ 1)
  simp only [score,cost,reject,sum_sub_distrib,← mul_sum,ha]
  rw [fibers]

theorem clipped (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    (∑ r ∈ S, max 0 (score N T u r)) ≤
      (∑ r ∈ S, ((survivors {r} T N).card:ℝ)) + 5 * (H N / 10^100) := by
  let A := S.filter fun r ↦ 0 ≤ score N T u r
  have ha : A ⊆ S := filter_subset _ _
  have hc : ∑ r ∈ A, ((survivors {r} T N).card:ℝ) = ((survivors A T N).card:ℝ) := by
    simpa [survivors] using fibers N A T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  have h : ∑ r ∈ S, max 0 (score N T u r) = ∑ r ∈ A, score N T u r := by
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_score]
  refine (local_bound hn he (ha.trans hs) ht hb u).trans (add_le_add ?_ le_rfl)
  rw [← hc]
  exact sum_le_sum_of_subset_of_nonneg ha fun _ _ _ ↦ Nat.cast_nonneg _

theorem rectangle (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (survivors S T N).card + (H N / 10^99) := by
  let p := fun r ↦ score N T false r ≤ score N T true r
  have hu := clipped hn he ((filter_subset p S).trans hs) ht hb true
  have hl := clipped hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb false
  have h : kept N S T =
      (∑ r ∈ S.filter p, max 0 (score N T true r)) +
      ∑ r ∈ S.filter (fun r ↦ ¬ p r), max 0 (score N T false r) := by
    unfold kept
    rw [← sum_filter_add_sum_filter_not S p]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun r hr ↦ by rw [choose,max_eq_right (show
        score N T false r ≤ score N T true r from (mem_filter.mp hr).2)]
    · exact sum_congr rfl fun r hr ↦ by rw [choose,max_eq_left (le_of_not_ge (show
        ¬ score N T false r ≤ score N T true r from (mem_filter.mp hr).2))]
  have hc : ∑ r ∈ S, ((survivors {r} T N).card:ℝ) = ((survivors S T N).card:ℝ) := by
    simpa [survivors] using fibers N S T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  rw [← sum_filter_add_sum_filter_not S p] at hc
  rw [h]
  linarith only [hu,hl,hc]

def total (N : ℕ) := kept N (strip N) (outer N) + kept N (mid N) (strip N)
theorem prime_split (hn : threshold ≤ N) :
    (((survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N).card):ℝ) =
      ((survivors (strip N) (outer N) N).card:ℝ) + (survivors (mid N) (strip N) N).card := by
  have eq : survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N =
      (shell N).filter fun x ↦ (rem N x).Prime := by
    ext x
    simp only [survivors,shell,mem_sdiff,mem_filter]
    tauto
  obtain ⟨h,d⟩ := A93N11.split_shell hn
  rw [eq,h,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) d),Nat.cast_add]
  rfl

theorem shell_cap (hn : threshold ≤ N) (he : Even N) :
    total N + 2 * ((A93N10.hits N).card:ℝ) ≤
      2 * (D b170 N:ℝ) + 2 * A93N10.defect N + 2 * (H N / 10^99) := by
  have h₁ := rectangle hn he (S:=strip N) (T:=outer N) (sdiff_subset.trans (outer_sub hn)) (outer_sub hn)
    (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he ((nested hn).trans (outer_sub hn)) (T:=strip N) (sdiff_subset.trans (outer_sub hn)) (A93N11.band_strip hn)
  unfold total
  linarith only [h₁,h₂,prime_split hn,Shell93.prime_cap hn]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : (0.000006878516 + 3e-99) * H N ≤ total N + 2 * (A93N10.hits N).card) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [shell_cap hn he,h,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

#print axioms rectangle
#print axioms point
end Article169.Clip94
