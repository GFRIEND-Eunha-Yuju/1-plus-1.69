import CuspOrbit59
import CuspNorm59
import PointRoot59
/-! Parametrize the actual projective cusps by the arithmetic labels, and use
    these fixed charts in the analytic part of the pointwise endpoint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw DirichletCharacter Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.Projective59
open OrbitRead59 Bridge38 Axis53 EulerCut59
variable {q : ℕ}

def chart (i : IndexB q) : SL2R := (frame i).mat * diag (height i.1) (width_formula i).1

lemma chart_ok (i : IndexB q) : IsScalingMatrix q (chart i) ∧
    ent ((chart i)⁻¹*(frame i).mat) 1 0 = 0 :=
  scale_diag (frame i) _ (width_formula i).1 (width_formula i).2 (conj_iff q (frame i))

def seed (i : IndexB q) : Review205.Seeds q :=
  ⟨Review205.orbit q (chart i),chart i,(chart_ok i).1,rfl⟩

lemma unique [NeZero q] (u : Lift) : ∃! i : IndexB q, Hit u.c u.d i :=
  unique_label (A:=u.a) (E:=u.b) (by rw [mul_comm u.c u.b]; exact u.det)

theorem seed_bijective (q : ℕ) [NeZero q] : Function.Bijective (seed (q:=q)) := by
  constructor
  · intro i j h
    apply (unique (q:=q) (frame i)).unique (own i)
    exact (hit_orbit (frame i) j (chart_ok i).1 (chart_ok j).1 (chart_ok i).2
      (chart_ok j).2).mpr (congrArg Subtype.val h)
  · intro s
    obtain ⟨u,σ,hσ,he,hu⟩ := seed_lift s
    obtain ⟨i,hi,_⟩ := unique (q:=q) u
    exact ⟨i,Subtype.ext (he.trans ((hit_orbit u i hσ (chart_ok i).1 hu (chart_ok i).2).mp hi)).symm⟩

def seedEquiv (q : ℕ) [NeZero q] : IndexB q ≃ Review205.Seeds q :=
  Equiv.ofBijective seed (seed_bijective q)

theorem seedEquiv_val [NeZero q] (i : IndexB q) :
    (seedEquiv q i).val = Review205.orbit q (chart i) := rfl

/-- No free labelling, no common choice of an enumerator, and no dependence of the
    continuing series on the positive Fourier frequency. -/
theorem orbit_of_chart
    (h : ∀ (q : ℕ) [NeZero q] (i : IndexB q), ∃ E : Review208.Series,
      ContinuesCosets (seed i) E ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E ((1:SL2R) • horizontal k x) (spectral t)) ∧
      ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → MeromorphicOn (A E m k) Set.univ ∧
        ∀ s : ℂ, 1 < s.re → A E m k s = coefficient i m s * W m k s) : OrbitData := by
  intro q hq m hm
  choose E he using h q
  exact ⟨seedEquiv q,E,fun i => ⟨(he i).1,(he i).2.1,fun k hk => ((he i).2.2 m hm k hk).1,
    fun k hk => ((he i).2.2 m hm k hk).2⟩⟩

#print axioms seed_bijective
#print axioms seedEquiv_val
#print axioms orbit_of_chart
end GoldbachBelowTwo.Hydra051.Projective59
