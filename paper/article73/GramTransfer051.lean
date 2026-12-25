import CalibrationGram051

/-! Finite band energies from rectangular Gram data. The two row sets need not have
    the same cardinality; zero rows and empty blocks are allowed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Calibration
open Module Finset
open scoped ComplexConjugate

variable {X Y ι : Type*}

private theorem band_expand (s : Finset X) (I : Finset ι) (x : X → ι → ℂ) (a : ι → ℂ) :
    ((∑ r ∈ s, ‖∑ i ∈ I, a i * x r i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, (conj (a i) * a j) * ∑ r ∈ s, conj (x r i) * x r j := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, map_mul,
    sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun r _ => mul_mul_mul_comm _ _ _ _

/-- Only pairings on the band are needed. The common real block weight can have either sign. -/
theorem band_of_pairings (s : Finset X) (t : Finset Y) (I : Finset ι)
    (x : X → ι → ℂ) (y : Y → ι → ℂ)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∑ r ∈ s, conj (x r i) * x r j = ∑ r ∈ t, conj (y r i) * y r j)
    (a : ι → ℂ) (w : ℝ) :
    ∑ r ∈ s, w * ‖∑ i ∈ I, a i * x r i‖ ^ 2 = ∑ r ∈ t, w * ‖∑ i ∈ I, a i * y r i‖ ^ 2 := by
  rw [← mul_sum, ← mul_sum]
  apply congrArg (w * ·)
  apply Complex.ofReal_injective
  rw [band_expand, band_expand]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h i hi j hj]

section DualRows
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Read a Gram equality on two subtypes as ordinary finite sums. The realizations
    in `W` and the dual maps may be chosen separately on each spectral block. -/
theorem pairings_of_gram (s : Finset X) (t : Finset Y) (I : Finset ι)
    (x : X → ι → ℂ) (y : Y → ι → ℂ) {u : ↥s → W} {v : ↥t → W}
    (e : gram u = gram v) (L : ι → Dual ℂ W)
    (hx : ∀ r : ↥s, ∀ i ∈ I, x r i = L i (u r))
    (hy : ∀ r : ↥t, ∀ i ∈ I, y r i = L i (v r)) :
    ∀ i ∈ I, ∀ j ∈ I, ∑ r ∈ s, conj (x r i) * x r j = ∑ r ∈ t, conj (y r i) * y r j := by
  intro i hi j hj
  rw [← sum_coe_sort s, ← sum_coe_sort t]
  simp only [fun r => hx r i hi, fun r => hx r j hj, fun r => hy r i hi, fun r => hy r j hj]
  change gram u (L i) (L j) = gram v (L i) (L j)
  rw [e]

variable [Fintype X] [Fintype Y]

/-- Direct consumer of the full equality returned by `parity_transfer` or `cross_only`. -/
theorem gram_band {u : X → W} {v : Y → W} (e : gram u = gram v)
    (I : Finset ι) (L : ι → Dual ℂ W) (a : ι → ℂ) (w : ℝ) :
    ∑ r, w * ‖∑ i ∈ I, a i * L i (u r)‖ ^ 2 = ∑ r, w * ‖∑ i ∈ I, a i * L i (v r)‖ ^ 2 := by
  refine band_of_pairings univ univ I (fun r i => L i (u r)) (fun r i => L i (v r)) ?_ a w
  intro i _ j _
  change gram u (L i) (L j) = gram v (L i) (L j)
  rw [e]

/-- The mixed input of `gram_transfer` suffices, even for a new family of observations. -/
theorem gram_transfer_band {α β : Type*} [FiniteDimensional ℂ W] (u : X → W) (v : Y → W)
    (P : α → Dual ℂ W) (M : β → Dual ℂ W)
    (hp : ∀ z : W, (∀ i, P i z = 0) → z = 0) (hm : ∀ z : W, (∀ j, M j z = 0) → z = 0)
    (h : ∀ i j, ∑ r, conj (P i (u r)) * M j (u r) = ∑ r, conj (P i (v r)) * M j (v r))
    (I : Finset ι) (L : ι → Dual ℂ W) (a : ι → ℂ) (w : ℝ) :
    ∑ r, w * ‖∑ i ∈ I, a i * L i (u r)‖ ^ 2 = ∑ r, w * ‖∑ i ∈ I, a i * L i (v r)‖ ^ 2 :=
  band_of_pairings univ univ I (fun r i => L i (u r)) (fun r i => L i (v r))
    (fun i _ j _ => gram_transfer u v P M hp hm h (L i) (L j)) a w
end DualRows

section Labels
variable {B : Type*} [DecidableEq B]
variable (s : Finset X) (t : Finset Y) (f : X → B) (g : Y → B) (I : Finset ι)
  (x : X → ι → ℂ) (y : Y → ι → ℂ)
  (h : ∀ b ∈ s.image f ∪ t.image g, ∀ i ∈ I, ∀ j ∈ I,
    ∑ r ∈ s with f r = b, conj (x r i) * x r j = ∑ r ∈ t with g r = b, conj (y r i) * y r j)
include h

/-- Sum over the union, not just the intersection, of the labels seen on the two sides. -/
theorem band_by_label (a : ι → ℂ) (w : B → ℝ) :
    ∑ r ∈ s, w (f r) * ‖∑ i ∈ I, a i * x r i‖ ^ 2 =
      ∑ r ∈ t, w (g r) * ‖∑ i ∈ I, a i * y r i‖ ^ 2 := by
  let U := s.image f ∪ t.image g
  have hs : ∀ r ∈ s, f r ∈ U := fun _ hr => mem_union_left _ (mem_image_of_mem _ hr)
  have ht : ∀ r ∈ t, g r ∈ U := fun _ hr => mem_union_right _ (mem_image_of_mem _ hr)
  rw [← sum_fiberwise_of_maps_to hs, ← sum_fiberwise_of_maps_to ht
    (fun r => w (g r) * ‖∑ i ∈ I, a i * y r i‖ ^ 2)]
  refine sum_congr rfl fun b hb => ?_
  refine Eq.trans ?_ ((band_of_pairings _ _ I x y (h b hb) a (w b)).trans ?_)
  · refine sum_congr rfl fun r hr => ?_
    rw [(mem_filter.mp hr).2]
  · refine sum_congr rfl fun r hr => ?_
    rw [(mem_filter.mp hr).2]

/-- The `Band26` order of factors, with arbitrary column multiplier `d`. No identity
    `sqrt(w)^2 = w` is used: the scalar actually inside the norm is retained. -/
theorem band26_by_label (a d : ι → ℂ) (w : B → ℝ) :
    ∑ r ∈ s, ‖(Real.sqrt (w (f r)) : ℂ) * (∑ i ∈ I, a i * x r i * d i)‖ ^ 2 =
      ∑ r ∈ t, ‖(Real.sqrt (w (g r)) : ℂ) * (∑ i ∈ I, a i * y r i * d i)‖ ^ 2 := by
  simpa only [norm_mul, mul_pow, mul_right_comm (a _) (d _)] using
    band_by_label s t f g I x y h (fun i => a i * d i) (fun b => ‖(Real.sqrt (w b) : ℂ)‖ ^ 2)
end Labels

end GoldbachBelowTwo.Hydra051.Calibration
