import EKChart051
import EKWeighted051
import EKSpanReg051
import EKSpanPower051
import EKHorizontal051
import EKOneSide051
import EKWhole051
import EKBound051

/-! The two actual Maaß tables. One-sided uniqueness needs only automorphy and
regularity of single rows, their genuine expansions, and rowwise polynomial
bounds. No assertion about the inner product used to normalize the first table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups
open Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open RaySum
variable {T F : Maa} {s t : Finset ℕ} {x : ℝ} {z h n : ℕ} {r : ℤ → ℂ} {g : ℍ → ℂ}

/-- Remove the phase after converting a positive W mode, including `2 √n`. -/
theorem weighted_chart (hx : 0 < x) (hs : Sym150 x r g) (v : ℍ) :
    Summable (fun i : ℕ => ‖((i+1 : ℕ) : ℂ) *
      ((2 * (Real.sqrt ((i+1 : ℕ) : ℝ) : ℂ) * r ((i+1 : ℕ) : ℤ)) *
      chartKernel 1 (besselK (Complex.I * spec x)) v (i+1))‖) := by
  have h := (hs.weighted hx v.im_pos).comp_injective Nat.succ_injective
  refine h.congr fun i => ?_
  rw [← positive_mode_eq_chart x r v (Nat.succ_pos i), norm_mul, Complex.norm_natCast,
    norm_mul, e_unit, mul_one]
  rfl

/-- Pointwise uniqueness also covers exceptional eigenvalues and the centre. -/
theorem sym_zero_of_rows (hz : 0 < z) (hx : 0 < x) (hs : Sym150 x r g)
    (neg : ∀ j : ℕ, r (Review101.idx true (j+1)) = 0) (grow : PosPower r)
    (inv : ∀ y : ℍ, g (rayGamma z • y) = g y)
    (diff : ∀ y : ℍ, DifferentiableAt ℝ (↑ₕ g) (y : ℂ)) : g = 0 := by
  have ch := chart_of_sym_neg_zero hx hs neg (rayAlpha x) (rayBeta x)
  obtain ⟨M, bound⟩ := grow
  have hab := bound.twists z (show M+1 < M+2 by linarith)
  have hor := fun ε : ℝ => ch.horizontal_of_ray hz ε (fun _ _ => diff _)
    (fun _ _ => weighted_chart hx hs _)
  exact zero_of_bessel_chart hx ch (hor 1) (hor (-1)) hab.1 inv diff

theorem separation_of_rows (hz : 0 < z) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i ∈ s, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (cf : ∀ i ∈ t, ∃ κ : ℂ, IsMaassCuspForm z κ (F.form i))
    (bt : ∀ i ∈ s, PosPower (T.rhoW i 1)) (bf : ∀ i ∈ t, PosPower (F.rhoW i 1)) :
    Separation T F x s t := by
  intro w a hw hn
  obtain ⟨hi,hd⟩ := span_regular_of_rows ct cf w
  exact Subtype.ext (sym_zero_of_rows hz hx hw hn
    (span_power_of_rows hx hs ht et ef bt bf w a hw) hi hd)

/-- The *same* two real cap cutoffs, with no independent approximation or
separation input. F alone is specified to be a basis for the area measure. -/
theorem mBook_rows {A B : ℕ → ℝ → ℂ} (hz : 0 < z) (c : Windows T F h A B) (hh : 0 < h)
    (K J : HolData) (dt : (table T K).Discrete) (df : (table F J).Discrete) (R : ℝ)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F J).BasisAt z)
    (bt : ∀ i, PosPower (T.rhoW i 1)) (bf : ∀ i, PosPower (F.rhoW i 1))
    (b : Bool) (hn : 0 < n) (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ mc17 dt R, mBook (table T K) z b h n f v i =
      ∑ i ∈ mc17 df R, mBook (table F J) z b h n f v i := by
  refine mBook_mc17 EKLimit.compact_approx c hh K J dt df R et ef ?_ z b hn ut uf f v
  intro y hy _
  refine separation_of_rows hz hy ?_ ?_ et ef (fun i _ => ct i) (fun i _ => ⟨_, base.cusp i⟩)
    (fun i _ => bt i) (fun i _ => bf i)
  all_goals intro i; rw [Set.Finite.mem_toFinset]; rfl

#print axioms weighted_chart
#print axioms sym_zero_of_rows
#print axioms separation_of_rows
#print axioms mBook_rows
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
