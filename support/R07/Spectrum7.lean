import Complete7
import Chart7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open WitnessMove Paper39 P39 B2 C18

/-- The classical discrete cusp spectrum in integral notation. Completeness
is an implication about orthogonality, not a project-specific Lp closure.
There are no coordinates at the two special observation matrices. -/
structure ListData (q : ℕ) where
  ev : ℕ → ℝ
  form : ℕ → ℍ → ℂ
  positive : ∀ i, 0 < ev i
  finite : ∀ L : ℝ, {i | ev i ≤ L}.Finite
  row : ∀ i, FourierRow q (ev i) (form i)
  gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0
  total : Total q form

variable {q : ℕ}

def ListData.book (D : ListData q) : Book :=
  ⟨D.ev,D.form,fun _ _ _ => 0,fun _ => 0,fun _ _ _ _ => 0⟩

theorem ListData.esc (D : ListData q) : Tendsto D.ev atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  obtain ⟨b,hb⟩ := (D.finite L).bddAbove
  filter_upwards [eventually_gt_atTop b] with i hi
  by_contra! hx
  exact hi.not_ge (hb (show i ∈ {i | D.ev i ≤ L} from hx.le))

theorem ListData.series (D : ListData q) : SeriesRows q D.book :=
  series_of_total D.positive D.row D.esc D.gram D.total

theorem ListData.realize [NeZero q] (D : ListData q) :
    ∃ S : Bare q, S.F.ev = D.ev ∧ S.F.form = D.form ∧ S.t = spec ∘ D.ev ∧
      ∀ σ, IsScalingMatrix q σ → ∀ i,
        B9.Fourier (S.t i) (S.F.rhoW i σ) (fun w => S.F.form i (σ • w)) :=
  simultaneous D.series D.esc

/-- The Maass line of the large sieve in the DI radial convention. -/
def sum230 (q : ℕ) (σ : SL2R) (m : ℕ) (N : ℝ) (u : ℕ → ℂ) (A : ℝ) : Prop :=
  ∃ (D : ListData q) (κ : ℕ → ℂ) (ρ : ℕ → ℤ → ℂ) (S : Finset ℕ),
    (∀ i, 1/4 + κ i ^ 2 = (D.ev i : ℂ)) ∧
    (∀ i, DIseries (κ i) (ρ i) (fun z ↦ D.form i (σ • z))) ∧
    (∀ i, i ∈ S ↔ ‖κ i‖ ≤ (m:ℝ)) ∧
    ∑ i ∈ S, ((Complex.cosh (Real.pi * κ i))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ A

/-- DI 1.28-29 on the restricted range. Only a separate classical witness
per test is required, with no specified ordering or seed correspondence. -/
def Large : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ σ, C18.Canonical q hq σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let A := C * C18.price ε q m ((L:ℝ)/2)
    (∃ H : HolData, B2.AreaHol q H ∧ ∃ ψ, B7.Ordered H σ ψ ∧
      holSum H ψ m ((L:ℝ)/2) u ≤ A) ∧ sum230 q σ m ((L:ℝ)/2) u A

theorem large_di (s : Large) : Sources.DI := by
  intro ε he
  obtain ⟨C,hC,F⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq σ hs m L hm hL u hu
  obtain ⟨a,D,κ,ρ,S,w⟩ := F q hq σ hs m L hm hL u hu
  exact ⟨a,D.book,κ,ρ,S,D.series,D.esc,w⟩

theorem list_at (s : Large) (q : ℕ) (hq : 0 < q) : Nonempty (ListData q) := by
  obtain ⟨_,_,test⟩ := s 1 one_pos
  obtain ⟨u,hu⟩ := B2.unit_exists (show (1:ℝ)/2 ≤ (1:ℕ)/2 by norm_num)
  obtain ⟨_,D,_⟩ := test q hq 1 (.inl rfl) 1 1 le_rfl le_rfl u hu
  exact ⟨D⟩

#print axioms ListData.realize
#print axioms large_di
#print axioms list_at
end R7
end GoldbachBelowTwo.Hydra051.Independent
