import Fiber10
import Count10
import Resolvent10
import Asymp10
import G01
import G02
import G03
import G04
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Resolution
open Module Module.End Asymptotics
open scoped InnerProductSpace
abbrev L (q : ℕ) := Lp ℂ 2 (areaAt q)
variable {q : ℕ}
def Regular (T : L q →L[ℂ] L q) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ x ∈ mode T a, x ≠ 0 →
    ∃ (f : ℍ → ℂ) (hf : MemLp f 2 (areaAt q)), hf.toLp f = x ∧ Spatial.Eigen q a f
def Cuspidal (T : L q →L[ℂ] L q) : Prop :=
  ∀ f : ℍ → ℂ, ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
    Invar q f → (∃ B : ℝ, ∀ z, ‖f z‖ ≤ B) → ∀ hf : MemLp f 2 (areaAt q),
    (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0:ℝ)..1, f (σ • hpt x y hy)) = 0) →
    hf.toLp f ∈ (LinearMap.ker T.toLinearMap)ᗮ

def Counting (T : L q →L[ℂ] L q) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun x : ℝ => (Nat.card {i : Idx (mode T) // i.1 ≤ x} : ℝ)) ~[atTop] (fun x => c*x)

structure Operator (q : ℕ) where
  T : L q →L[ℂ] L q
  compact : IsCompactOperator T
  symm : T.IsSymmetric
  pos : PositiveSpectrum T
  reg : Regular T
  cusps : Cuspidal T
  weyl : Counting T

theorem has_basis (C : Operator q) : Nonempty (Spatial.CuspBasis q) := by
  let T := C.T
  let E := mode T
  let α := Idx E
  let lam : α → ℝ := Sigma.fst
  let : ∀ a, FiniteDimensional ℂ (E a) := multiplicity T C.compact
  have law : Law lam := by
    obtain ⟨c,hc,eq⟩ := C.weyl
    exact ⟨c,hc,asymptotic hc eq⟩
  let : Infinite α := infinite law
  obtain ⟨p,sorted⟩ := G03.sort lam (finite law)
  let e := lam ∘ p
  let v := (elem E) ∘ p
  have ort : Orthonormal ℂ v := (orth E (ortho_modes T C.symm)).comp p p.injective
  have hv (i : ℕ) : v i ∈ E (e i) := (stdOrthonormalBasis ℂ (E (e i)) (p i).2).property
  have pos (i : ℕ) : 0 < e i := pos_of_mem T (hv i) (ort.ne_zero i)
  have ex := fun i => C.reg (e i) (pos i) (v i) (hv i) (ort.ne_zero i)
  choose f hF hf using ex
  have eq : (fun i => (hF i).toLp (f i)) = v := funext fun i => (hf i).1
  have og : Orthonormal ℂ (fun i => (hF i).toLp (f i)) := eq.symm ▸ ort
  refine ⟨⟨e,f,pos,sorted,reindexed law p,fun i => (hf i).2,G04.gram ℕ f hF og,?_⟩⟩
  apply G02.integral hF
  intro u sm inv bound hu zero
  apply G01.parseval og
  rw [eq,show Set.range v = Set.range (elem E) from p.surjective.range_comp _,spans]
  exact complete_on_cusp T C.compact C.symm C.pos (C.cusps u sm inv bound hu zero)

def ExistsOperators : Prop := ∀ q : ℕ, 0 < q → Nonempty (Operator q)

theorem bases (w : ExistsOperators) : Nonempty Original.Bases :=
  Original.bases_iff.mpr fun q _ => has_basis (w q (NeZero.pos q)).some

#print axioms has_basis
#print axioms bases
end Resolution
end R10
end GoldbachBelowTwo.Hydra051.Independent
