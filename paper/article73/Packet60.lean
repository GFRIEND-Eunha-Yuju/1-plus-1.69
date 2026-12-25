import Denominator60
/-! Finite assembly, using the original modulus (not the conductor) of the
   character. Neither the denominator nor the choice of numerator depends
   on a Fourier frequency or the horizontal slice under consideration. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open Review208 Review189 Review200.PrintedRaw DirichletCharacter
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
namespace GoldbachBelowTwo.Hydra051.Packet60
open Projective59 OrbitRead59 Axis53
variable {q : ℕ} [NeZero q] {R : Type} [Fintype R]

def pref (H s : ℂ) := H^(-s) / 2

theorem entire_pref {H : ℂ} (hH : H ≠ 0) : Differentiable ℂ (pref H) :=
  ((show Differentiable ℂ (fun s : ℂ => -s) by fun_prop).const_cpow (.inl hH)).div_const 2

def num (H : ℂ) (b : R → CharQ q → ℂ) (U : R → Series) : Series := fun z s =>
  pref H s * ∑ r, ∑ χ : CharQ q, b r χ * U r z s * adj χ s

def rhs (H : ℂ) (b : R → CharQ q → ℂ) (Z : R → ℍ → HalfPlane → ℂ) (z : ℍ) (s : HalfPlane) :=
  pref H s.1 * ∑ r, ∑ χ : CharQ q, b r χ * Z r z s / LFunction χ (2*s.1)

variable {H : ℂ} (b : R → CharQ q → ℂ) {U : R → Series} {Z : R → ℍ → HalfPlane → ℂ}

theorem entire_num (hH : H ≠ 0) (hu : ∀ r z, Differentiable ℂ (U r z)) (z : ℍ) :
    Differentiable ℂ (num H b U z) := by
  unfold num
  refine (entire_pref hH).mul (Differentiable.fun_sum (fun r _ => Differentiable.fun_sum (fun χ _ => ?_)))
  exact ((hu r z).const_mul (b r χ)).mul (entire_adj χ)

theorem cont_num (hH : H ≠ 0) (k : ℕ)
    (hc : ∀ r, Continuous (fun p : ℝ × ℂ => U r ((1:SL2R) • horizontal k p.1) p.2)) :
    Continuous (fun p : ℝ × ℂ => num H b U ((1:SL2R) • horizontal k p.1) p.2) := by
  unfold num
  refine ((entire_pref hH).continuous.comp continuous_snd).mul ?_
  refine continuous_finsetSum _ (fun r _ => continuous_finsetSum _ (fun χ _ => ?_))
  exact (continuous_const.mul (hc r)).mul ((entire_adj χ).continuous.comp continuous_snd)

theorem eval (hu : ∀ r z (s : HalfPlane), U r z s.1 = s.1*(s.1-1)*Z r z s)
    (z : ℍ) (s : HalfPlane) : num H b U z s.1 / D q s.1 = rhs H b Z z s := by
  unfold num rhs
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_div, hu r z s]
  exact Finset.sum_congr rfl fun χ _ => cancel χ s.2 _ _

/-- The only inputs concerning the original height sum here are on Re s > 1. -/
theorem extension (i : IndexB q) (hH : H ≠ 0) (hu : ∀ r z, Differentiable ℂ (U r z))
    (hc : ∀ r (k : ℕ), Continuous (fun p : ℝ × ℂ => U r ((1:SL2R) • horizontal k p.1) p.2))
    (he : ∀ r z (s : HalfPlane), U r z s.1 = s.1*(s.1-1)*Z r z s)
    (har : ∀ (z : ℍ) (s : HalfPlane), rhs H b Z z s = Review205.heightSeries (seed i).val z s) :
    ∃ (N : Series) (d : ℂ → ℂ), Differentiable ℂ d ∧ (∀ z, Differentiable ℂ (N z)) ∧
      (∀ k : ℕ, Continuous (fun p : ℝ × ℂ => N ((1:SL2R) • horizontal k p.1) p.2)) ∧
      ∀ (z : ℍ) (s : HalfPlane), N z s.1 / d s.1 = Review205.heightSeries (seed i).val z s := by
  refine ⟨num H b U, D q, entire_D q, entire_num b hH hu, fun k => cont_num b hH k (fun r => hc r k), ?_⟩
  exact fun z s => (eval b he z s).trans (har z s)

#print axioms entire_num
#print axioms cont_num
#print axioms eval
#print axioms extension
end GoldbachBelowTwo.Hydra051.Packet60
