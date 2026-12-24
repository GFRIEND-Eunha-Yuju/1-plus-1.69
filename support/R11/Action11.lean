import Norm11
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

namespace Pull
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open H17

variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q)
def wave (σ : SL2R) (i : ℕ) (z : ℍ) := C.rows.level.S.F.form i (σ • z)

theorem convert_coeff (σ : SL2R) (hs : IsScalingMatrix q σ) (i : ℕ) (m : ℤ) :
    weighted (C.rows.level.S.F.rhoW i σ) m = H17.coeff C σ i m := by
  by_cases hm : m = 0
  · simp [weighted,H17.coeff,hm]
  · rw [weighted,H17.coeff,Kuz.Fiber.read C σ hs i hm]

theorem from_wave (σ : SL2R) (hs : IsScalingMatrix q σ) {p : ℕ} (hp : 0 < p)
    {a : ℝ} (i : Block C a) (w : Block C a → ℂ)
    (e : ∀ z, branch q p hp (wave C σ i) z = ∑' j, w j * wave C σ j z)
    (b : Bool) (n : ℕ) :
    H17.coeff C σ i (Kuz.signed b (p*n)) + H17.coeff C σ i (Kuz.signed b (Moves.down q p n)) =
      ∑' j, w j * H17.coeff C σ j (Kuz.signed b n) := by
  letI : Fintype (Block C a) := (H17.finite_block C a).fintype
  let L := C.rows.level
  have E : L.S.F.ev = C.ev := (at_level C.rows.catalogue.data).choose_spec.1
  have ev (j : Block C a) : L.S.F.ev j = a := (congrFun E j).trans j.property
  have ts (j : Block C a) : L.S.t j = spec a :=
    (congrFun L.branch j).trans (congrArg spec (ev j))
  have ha : 0 < L.S.F.ev i := L.S.rows.positive i
  rw [ev i] at ha
  have ht : 1/4 + (L.S.t i)^2 = (L.S.F.ev i : ℂ) := L.S.eig i
  rw [ev i,ts i] at ht
  have hf (j : Block C a) : B9.Fourier (spec a) (L.S.F.rhoW j σ) (wave C σ j) := by
    rw [← ts j]
    exact L.spatial σ hs j
  have he := coefficients q hp ha ht (fun j : Block C a => wave C σ j)
    (fun j => L.S.F.rhoW j σ) hf i w e b n
  simpa only [L,convert_coeff C σ hs] using he

def Operator : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (a : ℝ), ∃ A : Block C a → Block C a → ℂ,
    (∀ (i : Block C a) z, branch q p hp.pos (wave C 1 i) z =
      ∑' j, A i j * wave C 1 j z) ∧
    (∀ (i : Block C a) z, branch q p hp.pos (wave C (fricke q (NeZero.pos q)) i) z =
      ∑' j, conj (A j i) * wave C (fricke q (NeZero.pos q)) j z)

theorem matrix (op : Operator C) (b : Bool) : Moves.MaaAction C b := by
  intro p hp a
  obtain ⟨A,e,d⟩ := op p hp a
  refine ⟨A,?_,?_⟩
  · intro i n
    exact from_wave C 1 (charts (NeZero.pos q)).1 hp.pos i (A i) (e i) false n
  · intro i n
    exact from_wave C _ (B7.scalingW (NeZero.pos q)) hp.pos i (fun j => conj (A j i)) (d i) b n

#print axioms matrix
end Pull
end R11
end GoldbachBelowTwo.Hydra051.Independent
