import Centered100

/-! The exceptional projection is additive in the small coordinate.
The bound uniform over subsets therefore controls the total error of
the individual rows, with no multiplier for the number of rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Variation100
open Real Finset
open Centered100 (base kept debit credit pool score clean obstructed)
open A88N05 (region PrimeBand)
open Annulus94 (small tall support)
open C86N05 (rem)
open A94N19 (back)
variable {N : ℕ} {S T : Finset ℕ}

theorem fibers (N : ℕ) (S T : Finset ℕ) {A : Type} [AddCommMonoid A] (f : ℕ × ℕ → A) :
    ∑ r ∈ S, ∑ x ∈ region {r} T N, f x = ∑ x ∈ region S T N, f x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun x hx ↦ (mem_product.mp (mem_filter.mp hx).1).1) f)
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [region,mem_filter,mem_product,mem_singleton]
  exact ⟨fun h ↦ ⟨⟨⟨h.1.1.symm ▸ hr,h.1.2⟩,h.2⟩,h.1.1⟩,
    fun h ↦ ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩

theorem linear (N : ℕ) (S T : Finset ℕ) :
    ∑ r ∈ S, B90N03.Lower.retained {r} T N = B90N03.Lower.retained S T N := by
  unfold B90N03.Lower.retained
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum]
  unfold A88N05.proj A88N05.raw A88N05.twist
  rw [← Complex.re_sum,← mul_sum,fibers]

theorem row_add (N : ℕ) (S T : Finset ℕ) :
    ∑ r ∈ S, score N {r} T = score N S T := by
  have ha : ∑ r ∈ S, ((region {r} T N).card:ℝ) = ((region S T N).card:ℝ) := by
    simpa using fibers N S T (fun _ ↦ (1:ℝ))
  have hd : ∑ r ∈ S, ((debit N {r} T).card:ℝ) = ((debit N S T).card:ℝ) := by
    simpa [debit,pool,filter_filter] using
      Clip94.fibers N S T (fun x ↦ clean N (rem N x) ∧ obstructed (rem N x)) (fun _ ↦ 1)
  unfold score credit base
  rw [sum_sub_distrib,hd,sum_add_distrib,sum_add_distrib,← mul_sum,ha,linear,fibers]

theorem kept_add (N : ℕ) (S T : Finset ℕ) :
    ∑ r ∈ S, ((kept N {r} T).card:ℝ) = ((kept N S T).card:ℝ) := by
  simpa [kept,pool,filter_filter] using
    Clip94.fibers N S T (fun x ↦ clean N (rem N x) ∧ (rem N x).Prime) (fun _ ↦ 1)

def drift (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  ((kept N {r} T).card:ℝ) - score N {r} T

theorem subset_estimate (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |∑ r ∈ S, drift N T r| ≤ H N / 10^241 := by
  unfold drift
  rw [sum_sub_distrib,kept_add,row_add]
  exact Centered100.close hn he hs ht hb

theorem total (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ r ∈ S, |drift N T r|) ≤ 2 * (H N / 10^241) := by
  let p := fun r ↦ 0 ≤ drift N T r
  have hp := (abs_le.mp (subset_estimate hn he ((filter_subset p S).trans hs) ht hb)).2
  have hm := (abs_le.mp (subset_estimate hn he ((filter_subset (fun r ↦ ¬p r) S).trans hs) ht hb)).1
  have h : ∑ r ∈ S, |drift N T r| =
      (∑ r ∈ S.filter p, drift N T r) - ∑ r ∈ S.filter (fun r ↦ ¬p r), drift N T r := by
    rw [← sum_filter_add_sum_filter_not S p,sub_eq_add_neg,← sum_neg_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ hr ↦ abs_of_nonneg (mem_filter.mp hr).2)
      (sum_congr rfl fun _ hr ↦ abs_of_neg (lt_of_not_ge (mem_filter.mp hr).2))
  linarith only [hp,hm,h]

def positive (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, max 0 (score N {r} T)

theorem clipped (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |((kept N S T).card:ℝ) - positive N S T| ≤ H N / 10^241 := by
  let p := fun r ↦ 0 ≤ score N {r} T
  have h : positive N S T = score N (S.filter p) T := by
    rw [positive,← row_add,sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  have hm : kept N (S.filter p) T ⊆ kept N S T :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (filter_subset _ _) (Subset.refl _))))
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hm)
  have hu : score N S T ≤ positive N S T := by
    rw [← row_add,positive]
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  rw [abs_le]
  constructor
  · linarith only [hl,h,(abs_le.mp (Centered100.close hn he ((filter_subset p S).trans hs) ht hb)).1]
  linarith only [hu,(abs_le.mp (Centered100.close hn he hs ht hb)).2]

#print axioms row_add
#print axioms total
#print axioms clipped
end Article169.Variation100
