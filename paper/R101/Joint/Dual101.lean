import Density101

/-! Envelope of a cost on the products of three primes.  The envelope
can be constructed before any primality test on N minus the product.
Extra mass from other cells is retained as a nonnegative saving. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.Dual101
open Finset Real Density101
open A95N10 (term prod cells info logpos)
open B95N20 (triples)
open A88N05 (region)
open V04 (size)
variable {N m : ℕ} {g f : ℕ → ℝ} {C : ℝ} {T : Finset ℕ}

def triangle (N : ℕ) := region (A95N10.S N) (A95N10.P N) N
def options (N : ℕ) (g : ℕ → ℝ) (s : ℕ) :=
  insert (0:ℝ) ((region {s} (A95N10.P N) N).image (fun x => g (prod x)))
def ceiling (N : ℕ) (g : ℕ → ℝ) (s : ℕ) :=
  (options N g s).max' (insert_nonempty _ _)

theorem members {x : ℕ × ℕ} (hx : x ∈ triangle N) :
    x ∈ region {x.1} (A95N10.P N) N := by
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,(mem_product.mp hx).2⟩,hl⟩

theorem covers {x : ℕ × ℕ} (hx : x ∈ triangle N) :
    g (prod x) ≤ ceiling N g x.1 :=
  le_max' (options N g x.1) (g (prod x)) (mem_insert_of_mem (mem_image_of_mem (fun y => g (prod y)) (members hx)))

theorem least {s : ℕ} {v : ℝ} :
    ceiling N g s ≤ v ↔ 0 ≤ v ∧
      ∀ x ∈ region {s} (A95N10.P N) N, g (prod x) ≤ v := by
  constructor
  · intro h
    refine ⟨(le_max' (options N g s) 0 (mem_insert_self _ _)).trans h, ?_⟩
    intro x hx
    exact (le_max' (options N g s) (g (prod x)) (mem_insert_of_mem
      (mem_image_of_mem (fun y => g (prod y)) hx))).trans h
  rintro ⟨hv,h⟩
  have hz : ceiling N g s ∈ options N g s := max'_mem _ _
  rcases mem_insert.mp hz with hz|hz
  · exact hz.le.trans hv
  obtain ⟨x,hx,eq⟩ := mem_image.mp hz
  exact eq.ge.trans (h x hx)

theorem bounds (hc : 0 ≤ C) (hg : ∀ m, g m ≤ C) (s : ℕ) :
    ceiling N g s ∈ Set.Icc 0 C :=
  ⟨le_max' (options N g s) 0 (mem_insert_self _ _),
    least.mpr ⟨hc,fun x _ => hg (prod x)⟩⟩

def unspent (N : ℕ) (T : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ triangle N \ T.biUnion (cells N), f x.1 * term N x

theorem unspent_nn (hn : threshold ≤ N) (hf : ∀ s ∈ A95N10.S N, 0 ≤ f s) :
    0 ≤ unspent N T f := by
  refine sum_nonneg fun x hx => ?_
  have ht := (mem_sdiff.mp hx).1
  exact mul_nonneg (hf _ (mem_product.mp (mem_filter.mp ht).1).1) (A95N10.nn hn ht)

def stretch (N : ℕ) (m : ℕ) := 1 + 2 * (1 - size N m)

theorem stretch_ge (hn : threshold ≤ N) (hm : m ∈ triples N) : 1 ≤ stretch N m := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hm).1
  have h : size N m ≤ 1 := by
    rw [size,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hu.le)
  unfold stretch
  linarith

theorem sum_bound (hn : threshold ≤ N) (ht : T ⊆ triples N)
    (hg : ∀ m ∈ T, 0 ≤ g m) :
    (∑ m ∈ T, g m * stretch N m) + unspent N T (ceiling N g) ≤
      applied N (ceiling N g) := by
  have hd : (↑T : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : T.biUnion (cells N) ⊆ triangle N := by
    intro x hx
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hm).1
  change _ ≤ ∑ x ∈ triangle N, ceiling N g x.1 * term N x
  unfold unspent
  rw [add_comm,← sum_sdiff hs, sum_biUnion hd]
  refine add_le_add le_rfl (sum_le_sum fun m hm => ?_)
  refine (mul_le_mul_of_nonneg_left (B95N20.charge hn (ht hm)) (hg _ hm)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (A95N10.nn hn (mem_filter.mp hx).1)
  rw [← (mem_filter.mp hx).2]
  exact covers (mem_filter.mp hx).1

def refund (N : ℕ) (T : Finset ℕ) (g : ℕ → ℝ) :=
  unspent N T (ceiling N g) + rebate N (ceiling N g) +
    ∑ m ∈ T, g m * (stretch N m - 1)

theorem refund_nn (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ triples N)
    (hc : 0 ≤ C) (hg : ∀ m, g m ∈ Set.Icc 0 C) :
    0 ≤ refund N T g := by
  have hf : ∀ s ∈ A95N10.S N, 0 ≤ ceiling N g s :=
    fun s _ => (bounds (N:=N) (g:=g) hc (fun m => (hg m).2) s).1
  exact add_nonneg (add_nonneg (unspent_nn hn hf) (rebate_nn hn he hf))
    (sum_nonneg fun m hm => mul_nonneg (hg m).1 (sub_nonneg.mpr (stretch_ge hn (ht hm))))

theorem switched (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ triples N)
    (hc : 0 ≤ C) (hg : ∀ m, g m ∈ Set.Icc 0 C) :
    (∑ m ∈ T, g m) + refund N T g ≤
      priceFactor * H N * volume N (ceiling N g) + C * (H N / 10^241) := by
  have hw := weighted hn he hc (f:=ceiling N g)
    (fun s _ => bounds hc (fun m => (hg m).2) s)
  have hs := sum_bound hn ht (g:=g) (fun m _ => (hg m).1)
  unfold refund
  simp only [mul_sub,mul_one,sum_sub_distrib]
  linarith only [hw,hs]

#print axioms least
#print axioms sum_bound
#print axioms switched
end Article169.Dual101
