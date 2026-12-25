import SeedRoot59
import Moments60
/-! Horizontal meromorphy is a consequence of a single meromorphic family
with a common denominator. No choice of the family by Fourier coefficient,
no value of a normalized continuation at a pole, and no division by K. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Moments60
open Axis53 Projective59 OrbitRead59

def quotient (N : Series) (D : ℂ → ℂ) : Series := fun z s => N z s / D s

theorem moment_div (N : Series) (D : ℂ → ℂ) (m k : ℕ) :
    A (quotient N D) m k = A N m k / D := by
  funext s
  simp only [A, quotient, Pi.div_apply, div_mul_eq_mul_div, intervalIntegral.integral_div]

theorem mer_moment {N : Series} {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hN : ∀ z, Differentiable ℂ (N z)) (m k : ℕ)
    (hc : Continuous (fun p : ℝ × ℂ => N ((1:SL2R) • horizontal k p.1) p.2)) :
    MeromorphicOn (A (quotient N D) m k) Set.univ := by
  let F : ℝ → ℂ → ℂ := fun x s => N ((1:SL2R) • horizontal k x) s * eAdd (-((m:ℤ):ℝ)*x)
  have ct : Continuous F.uncurry := by
    apply hc.mul
    unfold eAdd
    fun_prop
  have hd : Differentiable ℂ (A N m k) := integral_entire ct
    (fun x => (hN _).mul_const (eAdd (-((m:ℤ):ℝ)*x)))
  rw [moment_div]
  exact MeromorphicOn.div (fun z _ => (hd.analyticAt z).meromorphicAt)
    (fun z _ => (hD.analyticAt z).meromorphicAt)

/-- The first input is entirely about the height sum, and the second is
entirely in the domain of absolute convergence. -/
theorem chart_of_entire {q : ℕ} [NeZero q] (i : IndexB q)
    (extension : ∃ (N : Series) (D : ℂ → ℂ), Differentiable ℂ D ∧
      (∀ z, Differentiable ℂ (N z)) ∧
      (∀ k : ℕ, Continuous (fun p : ℝ × ℂ => N ((1:SL2R) • horizontal k p.1) p.2)) ∧
      ∀ (z : ℍ) (s : HalfPlane), N z s.1 / D s.1 = Review205.heightSeries (seed i).val z s)
    (unfolding : ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → ∀ s : HalfPlane,
      (∫ x in (0:ℝ)..1, Review205.heightSeries (seed i).val ((1:SL2R) • horizontal k x) s *
          eAdd (-((m:ℤ):ℝ)*x)) = coefficient i m s.1 * W m k s.1) :
    ∃ E : Series, ContinuesCosets (seed i) E ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E ((1:SL2R) • horizontal k x) (spectral t)) ∧
      ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → MeromorphicOn (A E m k) Set.univ ∧
        ∀ s : ℂ, 1 < s.re → A E m k s = coefficient i m s * W m k s := by
  obtain ⟨N,D,hD,hN,hc,he⟩ := extension
  refine ⟨quotient N D,⟨chart i,(chart_ok i).1,rfl,?_⟩,?_,?_⟩
  · intro z
    refine ⟨MeromorphicOn.div (s:=N z) (t:=D) (fun a _ => ((hN z).analyticAt a).meromorphicAt)
      (fun a _ => (hD.analyticAt a).meromorphicAt),?_⟩
    intro s
    exact (he z s).trans (coset_hasSum (chart_ok i).1 z s).tsum_eq.symm
  · intro k t
    exact ((hc k).comp (Continuous.prodMk_left (spectral t))).div_const (D (spectral t))
  · intro m hm k hk
    refine ⟨mer_moment hD hN m k (hc k),?_⟩
    intro s hs
    refine Eq.trans ?_ (unfolding m hm k hk ⟨s,hs⟩)
    unfold A quotient
    simp_rw [fun z => he z ⟨s,hs⟩]

#print axioms moment_div
#print axioms mer_moment
#print axioms chart_of_entire
end GoldbachBelowTwo.Hydra051.Moments60
