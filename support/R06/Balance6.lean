import Radial6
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
namespace R6

open Function
variable {q : ℕ} {u v : ℍ → ℂ} {p : ℝ → ℂ}

def Invar (q : ℕ) (u : ℍ → ℂ) : Prop :=
  ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, u (γ • z) = u z

def ProdBound (q : ℕ) : Prop :=
  ∀ {p : ℝ → ℂ} {u v : ℍ → ℂ}, Profile p → Nice u → Nice v →
    Integrable (uncurry (fun z w => u z * (K p z w * v w))) ((areaAt q).prod volume)

def Exchange (q : ℕ) : Prop :=
  ∀ F : ℍ → ℍ → ℂ,
    (∀ g : ↥(CongruenceSubgroup.Gamma0 q), ∀ z w : ℍ,
      F (g.val • z) (g.val • w) = F z w) →
    Integrable (uncurry F) ((areaAt q).prod volume) →
    Integrable (uncurry (swap F)) ((areaAt q).prod volume) →
    (∫ z, (∫ w, F z w) ∂areaAt q) = ∫ z, (∫ w, F w z) ∂areaAt q

def Transfers (u : ℍ → ℂ) (a : ℂ) : Prop :=
  ∀ {p : ℝ → ℂ}, Profile p → ∀ z : ℍ, act (radial p) u z = a * act p u z

/-- Move the centre of an invariant radial integral to its other argument. -/
theorem dual (ex : Exchange q) (pr : ProdBound q) (hp : Profile p)
    (hu : Nice u) (hv : Nice v) (iu : Invar q u) (iv : Invar q v) :
    (∫ z, u z * act p v z ∂areaAt q) = ∫ z, v z * act p u z ∂areaAt q := by
  let F := fun z w : ℍ => u z * (K p z w * v w)
  have e : ∀ z w, F w z = v z * (K p z w * u w) := by
    intro z w
    unfold F K
    rw [dist_comm w z]
    ring
  have flip : swap F = fun z w => v z * (K p z w * u w) := funext fun z => funext (e z)
  have inv : ∀ g : ↥(CongruenceSubgroup.Gamma0 q), ∀ z w : ℍ,
        F (g.val • z) (g.val • w) = F z w := by
    intro g z w
    have ed : dist (g.val • z) (g.val • w) = dist z w :=
      dist_smul (g.val : SL(2,ℝ)) z w
    unfold F K
    rw [iu g.val g.property,iv g.val g.property,ed]
  have h := ex F inv (pr hp hu hv) (by rw [flip];exact pr hp hv hu)
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [F,act,integral_const_mul]
  · simp only [e,act,integral_const_mul]

/-- Until now the central integral needs only boundedness and continuity.
Substituting the local weak eigenfunction identity identifies the two factors. -/
theorem dual_zero {a b : ℂ} (hab : b ≠ a)
    (ex : Exchange q) (pr : ProdBound q) (hp : Profile p)
    (hu : Nice u) (hv : Nice v) (iu : Invar q u) (iv : Invar q v)
    (eu : Transfers u a) (ev : Transfers v b) :
    (∫ z, u z * act p v z ∂areaAt q) = 0 := by
  have d := dual ex pr (radial_profile hp) hu hv iu iv
  simp_rw [eu hp,ev hp,mul_left_comm (u _) b,mul_left_comm (v _) a,
    integral_const_mul] at d
  rw [← dual ex pr hp hu hv iu iv] at d
  exact (mul_eq_zero.mp ((sub_mul b a _).trans (sub_eq_zero.mpr d))).resolve_left
    (sub_ne_zero.mpr hab)
#print axioms dual_zero
end R6
end GoldbachBelowTwo.Hydra051.Independent
