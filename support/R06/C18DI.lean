import C18Grid
import Family6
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

namespace C18
open WitnessMove Paper39 Finset P39 B2
variable {q : ℕ} {σ : SL2R} {x : ℝ} {t : ℂ} {P : Book}
#check wh_term
#check B12.discrete_iff_escape
#print Review200.PrintedRaw.Symmetric
#print Review200.PrintedRaw.window

/-- DI (1.15) as ordinary symmetric partial sums, with the zero term
defined to be zero. The square root choice is free, even on the imaginary axis. -/
def DIseries (t : ℂ) (r : ℤ → ℂ) (g : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, Tendsto (fun L : ℕ ↦ ∑ n ∈ Review200.PrintedRaw.window L,
    r n * maassWhittaker t n z) atTop (𝓝 (g z))

theorem term_DI (ht : 1/4 + t^2 = (x:ℂ)) (r : ℤ → ℂ) (z : ℍ) (n : ℤ) :
    r n * maassWhittaker t n z =
      mode150 x (Book.wh r) z.im n * eAdd ((n:ℝ)*z.re) := by
  rw [← B9.term_eq ht]
  by_cases hn : n = 0
  · simp [B9.term,hn,maassWhittaker]
  rw [B9.term,ite_eq_right hn,wh_term]

theorem series_upgrade (hx : 0 < x) (ht : 1/4 + t^2 = (x:ℂ)) {r : ℤ → ℂ}
    {g : ℍ → ℂ} (e : DIseries t r g) (z : ℍ) :
    HasSum (fun n ↦ r n * maassWhittaker (spec x) n z) (g z) := by
  have h : Sym150 x (Book.wh r) g := by
    intro y hy v
    let w := Review200.PrintedRaw.line y hy v
    have hi : w.im = y := by simp [w, Review200.PrintedRaw.line]
    have hr : w.re = v := by simp [w, Review200.PrintedRaw.line]
    have hw := e w
    simp only [term_DI ht,hi,hr] at hw
    simp only [Review200.PrintedRaw.poly,zero_add]
    exact hw
  exact (h.sum hx z).congr_fun (term_DI (spec_sq x) r z)

theorem weight_DI (ht : 1/4 + t^2 = (x:ℂ)) :
    ((Complex.cosh (Real.pi * t))⁻¹).re = mWeight x := by
  have a : Complex.cosh (Real.pi * t) = Complex.cosh (Real.pi * spec x) := by
    rcases B9.branches ht with h|h <;> simp [h]
  rw [a,← spectral_weight,Complex.ofReal_re]

/-- The data actually used from DI (1.29). No project-specific choice of
branch, pointwise eigenspace span, or unconditional series convergence. -/
def MaassDI (q : ℕ) (σ : SL2R) (m : ℕ) (N : ℝ) (u : ℕ → ℂ) (A : ℝ) : Prop :=
  ∃ (P : Book) (κ : ℕ → ℂ) (ρ : ℕ → ℤ → ℂ) (S : Finset ℕ),
    Rows q P ∧ Tendsto P.ev atTop atTop ∧
    (∀ i, 1/4 + κ i ^ 2 = (P.ev i : ℂ)) ∧
    (∀ i, DIseries (κ i) (ρ i) (fun z ↦ P.form i (σ • z))) ∧
    (∀ i, i ∈ S ↔ ‖κ i‖ ≤ (m:ℝ)) ∧
    ∑ i ∈ S, ((Complex.cosh (Real.pi * κ i))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ A

variable {m : ℕ} {N A : ℝ} {u : ℕ → ℂ}
theorem maass_DI (hq : 0 < q) (hm : 1 ≤ m) (h : MaassDI q σ m N u A) :
    ∃ (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ),
      AreaM q P ∧ MaassExpansion P σ ρ ∧ rows P d ρ m N u ≤ A := by
  obtain ⟨P,κ,ρ,S,b,f,eq,e,mem,s⟩ := h
  have d : P.Discrete := B12.discrete_iff_escape.mpr f
  have cut : S = mc17 d m := by
    ext i
    rw [mem,mc17_iff d (b.positive i) (by exact_mod_cast hm)]
    rcases B9.branches (eq i) with h|h <;> simp [h]
  refine ⟨P,d,ρ,area_of_hilbert hq d (b.hilbert hq),?_,?_⟩
  · intro i z
    exact series_upgrade (b.positive i) (eq i) (e i) z
  · simpa only [rows, cut, fun i ↦ weight_DI (eq i)] using s

/-- A direct sufficient restriction of DI Theorem 2, using Pascadi's canonical charts.
Only one orbit at level one and only integral upper endpoints are requested. -/
def DI230 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ σ, Canonical q hq σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let D := C * price ε q m ((L:ℝ)/2)
    (∃ H : HolData, AreaHol q H ∧ ∃ ψ, B7.Ordered H σ ψ ∧
      holSum H ψ m ((L:ℝ)/2) u ≤ D) ∧ MaassDI q σ m ((L:ℝ)/2) u D

theorem printed_of_DI230 (h : DI230) : B2.Printed39 := by
  apply printed_of_grid
  intro ε he
  obtain ⟨C,hC,F⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro q hq σ hs m L hm hL u hu
  obtain ⟨⟨H,a,ψ,e,s⟩,b⟩ := F q hq σ hs m L hm hL u hu
  exact ⟨⟨H,a,ψ,B7.ordered_iff.mp e,s⟩,maass_DI hq hm b⟩

#print axioms series_upgrade
#print axioms printed_of_DI230
end C18
end R6
end GoldbachBelowTwo.Hydra051.Independent
