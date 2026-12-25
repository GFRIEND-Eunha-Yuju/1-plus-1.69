import SeedAnalytic60
import Signed208
/-! Regularity of the actual cusp series on the entire critical axis, including t=0.
The common denominator is fixed BEFORE specifying a cusp, frequency or chart. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw DirichletCharacter Review161
namespace GoldbachBelowTwo.Hydra051.Regular60
open Packet60 Moments60 Projective59 OrbitRead59 SeedMeasure60 PairGcd60 ScalePair60 Axis53
variable {q : ℕ} [NeZero q]

theorem denominator (q : ℕ) [NeZero q] (t : ℝ) : Packet60.D q (spectral t) ≠ 0 := by
  have hn : spectral t ≠ 0 := by
    intro he
    have e := congrArg Complex.re he
    norm_num [spectral] at e
  have ho : spectral t ≠ 1 := by
    intro he
    have e := congrArg Complex.re he
    norm_num [spectral] at e
  refine mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr ho)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro χ _
  unfold Packet60.B
  split
  · exact pole_removed_ne q t
  · next h => exact LFunction_ne_zero_of_re_eq_one χ (line_re t) (.inl h)

theorem numerator (i : IndexB q) : ∃ N : Series, (∀ z, Differentiable ℂ (N z)) ∧
    (∀ k : ℕ, Continuous (fun p : ℝ × ℂ => N ((1:SL2R) • horizontal k p.1) p.2)) ∧
    ∀ (z : ℍ) (s : HalfPlane), N z s.1 / Packet60.D q s.1 = Review205.heightSeries (seed i).val z s := by
  choose U hu hc he using (fun r : Res q => ThetaBase60.epstein r)
  have hp : 0 < height i.1 := by exact_mod_cast (width_formula i).1
  have hp' : (height i.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨num (height i.1) (coeff i) U,entire_num (coeff i) hp' hu,?_,?_⟩
  · exact fun k => cont_num (coeff i) hp' k (fun r => hc r k)
  · exact fun z s => (Packet60.eval (H:=(height i.1 : ℂ)) (coeff i) he z s).trans (height_eq_packet i z s)

def N (i : IndexB q) : Series := (numerator i).choose
def E (i : IndexB q) := quotient (N i) (Packet60.D q)

theorem extends_seed (i : IndexB q) : ContinuesCosets (seed i) (E i) := by
  refine ⟨chart i,(chart_ok i).1,rfl,fun z => ⟨?_,?_⟩⟩
  · exact MeromorphicOn.div (s:=N i z) (t:=Packet60.D q)
      (fun a _ => (((numerator i).choose_spec.1 z).analyticAt a).meromorphicAt)
      (fun a _ => ((entire_D q).analyticAt a).meromorphicAt)
  · intro s
    exact ((numerator i).choose_spec.2.2 z s).trans (coset_hasSum (chart_ok i).1 z s).tsum_eq.symm

theorem analytic (i : IndexB q) (z : ℍ) (t : ℝ) : AnalyticAt ℂ (E i z) (spectral t) :=
  (((numerator i).choose_spec.1 z).analyticAt _).div ((entire_D q).analyticAt _) (denominator q t)

theorem wave (i : IndexB q) (t : ℝ) (z : ℍ) :
    Review205.wave critical (seed i) t z = E i z (spectral t) :=
  (extends_seed i).at_regular z (analytic i z t)

theorem read (i : IndexB q) (σ : SL2R) {t : ℝ} (ht : t ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    observe critical (seed i) σ n t = fromW n t (measuredW (E i) σ n t) :=
  signed_read_regular (extends_seed i) ht hn (fun _ => analytic i _ t)

#print axioms denominator
#print axioms wave
#print axioms read
end GoldbachBelowTwo.Hydra051.Regular60
