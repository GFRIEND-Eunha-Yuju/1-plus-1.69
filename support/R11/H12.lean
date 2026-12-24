import Iff10
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H12
attribute [local instance] Incident.fin
open scoped Matrix
variable {q : ℕ} [NeZero q] (J : Incident q) (b : Bool)

/-- The two incident columns carry their own square-root frequency factors. -/
def X (t : ℝ) (h : ℕ) : J.ι → ℂ :=
  fun j => (Real.sqrt h : ℂ) * J.X t j (h : ℤ)

def Y (t : ℝ) (n : ℕ) : J.ι → ℂ :=
  fun j => (Real.sqrt n : ℂ) * J.Y t j (Kuz.signed b n)

/-- Keep the weight outside the pairing, with the same kernel on all four terms. -/
def weighted (h n : ℕ) (K : ℂ → ℂ) (t : ℝ) : ℂ :=
  (star (X J t h) ⬝ᵥ Y J b t n) * (K t / (Real.cosh (Real.pi * t) : ℂ))

/-- One summand of the integrand in Kuz.continuous. -/
def term (h n : ℕ) (K : ℂ → ℂ) (j : J.ι) (t : ℝ) : ℂ :=
  conj (J.X t j (h : ℤ)) * J.Y t j (Kuz.signed b n) *
    ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) * K t

theorem weighted_eq (h n : ℕ) (K : ℂ → ℂ) (t : ℝ) :
    weighted J b h n K t = ∑ j, term J b h n K j t := by
  rw [weighted, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, Pi.star_apply, X, Y, Complex.star_def, map_mul,
    Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  ring

/-- Adjoint transfer uses a single matrix at this t, with no assumption on its spectrum. -/
theorem weighted_four (h n a c d e : ℕ) (K : ℂ → ℂ) (t : ℝ)
    (M : Matrix J.ι J.ι ℂ)
    (hx : M.mulVec (X J t h) = X J t a + X J t c)
    (hy : M.conjTranspose.mulVec (Y J b t n) = Y J b t d + Y J b t e) :
    weighted J b a n K t + weighted J b c n K t =
    weighted J b h d K t + weighted J b h e K t := by
  unfold weighted
  rw [← add_mul, ← add_mul, ← add_dotProduct, ← star_add, ← hx,
    ← dotProduct_add, ← hy, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- At a missing lower neighbour the square-root factor kills the zero frequency.
Positive frequencies use precisely R9.F06.waves. -/
theorem term_integrable (u : Topa24) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (h n : ℕ) (j : J.ι) :
    Integrable (term J b h n (kernel151 b f) j) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · unfold term
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold term
    simp
  cases b
  · exact F06.waves u J false hh hn hf j
  · exact F06.waves u J true hh hn hf j

theorem weighted_integrable (h n : ℕ) (K : ℂ → ℂ)
    (hi : ∀ j, Integrable (term J b h n K j)) :
    Integrable (weighted J b h n K) := by
  rw [funext (weighted_eq J b h n K)]
  exact integrable_finsetSum _ (fun j _ => hi j)

theorem continuous_eq (h n : ℕ) (K : ℂ → ℂ)
    (hi : ∀ j, Integrable (term J b h n K j)) :
    Kuz.continuous J b h n K =
    (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, weighted J b h n K t := by
  rw [funext (weighted_eq J b h n K), integral_finsetSum _ (fun j _ => hi j)]
  rfl

/-- Four arbitrary neighbours. A matrix may be chosen separately at almost every t. -/
theorem continuous_four_ae (h n a c d e : ℕ) (K : ℂ → ℂ)
    (ia : ∀ j, Integrable (term J b a n K j))
    (ic : ∀ j, Integrable (term J b c n K j))
    (id' : ∀ j, Integrable (term J b h d K j))
    (ie : ∀ j, Integrable (term J b h e K j))
    (hm : ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      M.mulVec (X J t h) = X J t a + X J t c ∧
      M.conjTranspose.mulVec (Y J b t n) = Y J b t d + Y J b t e) :
    Kuz.continuous J b a n K + Kuz.continuous J b c n K =
    Kuz.continuous J b h d K + Kuz.continuous J b h e K := by
  rw [continuous_eq J b _ _ _ ia, continuous_eq J b _ _ _ ic,
      continuous_eq J b _ _ _ id', continuous_eq J b _ _ _ ie,
      ← mul_add, ← mul_add,
      ← integral_add (weighted_integrable J b _ _ _ ia) (weighted_integrable J b _ _ _ ic),
      ← integral_add (weighted_integrable J b _ _ _ id') (weighted_integrable J b _ _ _ ie)]
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [hm] with t ht
  obtain ⟨M, hx, hy⟩ := ht
  exact weighted_four J b h n a c d e K t M hx hy

/-- For the actual kernel there is no separate integrability premise. -/
theorem continuous_four (u : Topa24) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (h n a c d e : ℕ)
    (hm : ∀ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      M.mulVec (X J t h) = X J t a + X J t c ∧
      M.conjTranspose.mulVec (Y J b t n) = Y J b t d + Y J b t e) :
    Kuz.continuous J b a n (kernel151 b f) + Kuz.continuous J b c n (kernel151 b f) =
    Kuz.continuous J b h d (kernel151 b f) + Kuz.continuous J b h e (kernel151 b f) :=
  continuous_four_ae J b h n a c d e (kernel151 b f)
    (term_integrable J b u hf a n) (term_integrable J b u hf c n)
    (term_integrable J b u hf h d) (term_integrable J b u hf h e)
    (Filter.Eventually.of_forall hm)

/-- Zero encodes a missing neighbour only after square-root normalization. -/
def lower (p m : ℕ) : ℕ := if p ∣ m then m / p else 0

theorem X_lower (p h : ℕ) (t : ℝ) : X J t (lower p h) =
    if p ∣ h then X J t (h / p) else 0 := by
  by_cases hp : p ∣ h
  · rw [lower, ite_eq_left hp, ite_eq_left hp]
  · rw [lower, ite_eq_right hp, ite_eq_right hp]
    funext j
    simp [X]

theorem Y_lower (p n : ℕ) (t : ℝ) : Y J b t (lower p n) =
    if p ∣ n then Y J b t (n / p) else 0 := by
  by_cases hp : p ∣ n
  · rw [lower, ite_eq_left hp, ite_eq_left hp]
  · rw [lower, ite_eq_right hp, ite_eq_right hp]
    funext j
    simp [Y]

theorem continuous_lower_left (p h n : ℕ) (K : ℂ → ℂ) :
    Kuz.continuous J b (lower p h) n K =
    if p ∣ h then Kuz.continuous J b (h / p) n K else 0 := by
  by_cases hp : p ∣ h
  · rw [lower, ite_eq_left hp, ite_eq_left hp]
  · rw [lower, ite_eq_right hp, ite_eq_right hp]
    simp [Kuz.continuous]

theorem continuous_lower_right (p h n : ℕ) (K : ℂ → ℂ) :
    Kuz.continuous J b h (lower p n) K =
    if p ∣ n then Kuz.continuous J b h (n / p) K else 0 := by
  by_cases hp : p ∣ n
  · rw [lower, ite_eq_left hp, ite_eq_left hp]
  · rw [lower, ite_eq_right hp, ite_eq_right hp]
    simp [Kuz.continuous]

/-- At a fixed t the raw finite cusp sum obeys both divisibility corrections.
The common scalar weight may come from any kernel. -/
theorem sum_hecke (p h n : ℕ) (K : ℂ → ℂ) (t : ℝ) (M : Matrix J.ι J.ι ℂ)
    (hx : M.mulVec (X J t h) = X J t (p * h) + (if p ∣ h then X J t (h / p) else 0))
    (hy : M.conjTranspose.mulVec (Y J b t n) =
        Y J b t (p * n) + (if p ∣ n then Y J b t (n / p) else 0)) :
    (∑ j, term J b (p * h) n K j t) + (if p ∣ h then ∑ j, term J b (h / p) n K j t else 0) =
    (∑ j, term J b h (p * n) K j t) + (if p ∣ n then ∑ j, term J b h (n / p) K j t else 0) := by
  rw [← X_lower] at hx
  rw [← Y_lower] at hy
  have w := weighted_four J b h n (p * h) (lower p h) (p * n) (lower p n) K t M hx hy
  have l : weighted J b (lower p h) n K t =
      if p ∣ h then weighted J b (h / p) n K t else 0 := by
    unfold weighted
    rw [X_lower]
    split <;> simp
  have r : weighted J b h (lower p n) K t =
      if p ∣ n then weighted J b h (n / p) K t else 0 := by
    unfold weighted
    rw [Y_lower]
    split <;> simp
  rw [l, r] at w
  simpa only [weighted_eq] using w

/-- The continuous Hecke recurrence, including both possible divisibility corrections. -/
theorem continuous_hecke_ae (u : Topa24) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (p h n : ℕ)
    (hm : ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      M.mulVec (X J t h) = X J t (p * h) + (if p ∣ h then X J t (h / p) else 0) ∧
      M.conjTranspose.mulVec (Y J b t n) =
        Y J b t (p * n) + (if p ∣ n then Y J b t (n / p) else 0)) :
    Kuz.continuous J b (p * h) n (kernel151 b f) +
      (if p ∣ h then Kuz.continuous J b (h / p) n (kernel151 b f) else 0) =
    Kuz.continuous J b h (p * n) (kernel151 b f) +
      (if p ∣ n then Kuz.continuous J b h (n / p) (kernel151 b f) else 0) := by
  rw [← continuous_lower_left, ← continuous_lower_right]
  refine continuous_four_ae J b h n (p * h) (lower p h) (p * n) (lower p n) _
    (term_integrable J b u hf _ _) (term_integrable J b u hf _ _)
    (term_integrable J b u hf _ _) (term_integrable J b u hf _ _) ?_
  filter_upwards [hm] with t ht
  rw [X_lower, Y_lower]
  exact ht

/-- Pointwise version. No measurable choice of the matrix is needed. -/
theorem continuous_hecke (u : Topa24) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (p h n : ℕ)
    (hm : ∀ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      M.mulVec (X J t h) = X J t (p * h) + (if p ∣ h then X J t (h / p) else 0) ∧
      M.conjTranspose.mulVec (Y J b t n) =
        Y J b t (p * n) + (if p ∣ n then Y J b t (n / p) else 0)) :
    Kuz.continuous J b (p * h) n (kernel151 b f) +
      (if p ∣ h then Kuz.continuous J b (h / p) n (kernel151 b f) else 0) =
    Kuz.continuous J b h (p * n) (kernel151 b f) +
      (if p ∣ n then Kuz.continuous J b h (n / p) (kernel151 b f) else 0) :=
  continuous_hecke_ae J b u hf p h n (Filter.Eventually.of_forall hm)

/-- A common matrix family acting on all positive frequencies. Each column
equation may have its own null exceptional set, as in Incident.coeff. -/
theorem continuous_hecke_family (u : Topa24) {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (p : ℕ) (M : ℝ → Matrix J.ι J.ι ℂ)
    (hx : ∀ h : ℕ, 0 < h → ∀ᵐ t : ℝ,
      (M t).mulVec (X J t h) = X J t (p * h) + (if p ∣ h then X J t (h / p) else 0))
    (hy : ∀ n : ℕ, 0 < n → ∀ᵐ t : ℝ,
      (M t).conjTranspose.mulVec (Y J b t n) =
        Y J b t (p * n) + (if p ∣ n then Y J b t (n / p) else 0))
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    Kuz.continuous J b (p * h) n (kernel151 b f) +
      (if p ∣ h then Kuz.continuous J b (h / p) n (kernel151 b f) else 0) =
    Kuz.continuous J b h (p * n) (kernel151 b f) +
      (if p ∣ n then Kuz.continuous J b h (n / p) (kernel151 b f) else 0) := by
  apply continuous_hecke_ae J b u hf p h n
  filter_upwards [hx h hh, hy n hn] with t ht ht'
  exact ⟨M t, ht, ht'⟩

end H12
end R11
end GoldbachBelowTwo.Hydra051.Independent
