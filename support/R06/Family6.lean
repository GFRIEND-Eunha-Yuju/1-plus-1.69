import Row6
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

open Article4 Article5
variable {q : ℕ} {P : Book}

/-- A spectral sequence of actual cusp forms and totality in the L² topology.
Density is tested against single L² cuspidal eigenfunctions, not all of L². -/
structure Rows (q : ℕ) (P : Book) : Prop where
  positive : ∀ i, 0 < P.ev i
  classical : ∀ i, ClassicalRow q (P.ev i) (P.form i)
  gram : ∀ i j, (∫ z, P.form i z * conj (P.form j z) ∂areaAt q) = if i = j then 1 else 0
  dense : ∀ (hq : 0 < q) (a : ℝ), 0 < a → ∀ u, ∀ hu : IsMaassCuspForm q (spec a) u,
    (B12.square_integrable hq hu).toLp u ∈
      (Submodule.span ℂ (Set.range (fun i =>
        (B12.square_integrable hq (classical_to_maass hq (classical i))).toLp
          (P.form i)))).topologicalClosure

theorem Rows.hilbert (s : Rows q P) (hq : 0 < q) : HilbertM q P :=
  ⟨s.positive,fun i => classical_to_maass hq (s.classical i),s.gram,s.dense⟩

variable [NeZero q]

structure Family23 (q : ℕ) [NeZero q] where
  F : Maa
  K : HolData
  spectrum : Tendsto F.ev atTop atTop
  rows : Rows q (table F K)
  hol : B2.AreaHol q K
  t : ℕ → ℂ
  eig : ∀ i, 1/4 + t i ^ 2 = (F.ev i : ℂ)
  left : ∀ i, B9.Fourier (t i) (F.rhoW i 1) (fun w => F.form i ((1:SL2R) • w))
  right : ∀ i, B9.Fourier (t i) (F.rhoW i (fricke q (NeZero.pos q)))
    (fun w => F.form i (fricke q (NeZero.pos q) • w))
  A : B7.Columns K
  B : B7.Columns K
  holI : B7.Ordered K 1 A
  holW : B7.Ordered K (fricke q (NeZero.pos q)) B

theorem Family23.basis (S : Family23 q) : (table S.F S.K).BasisAt q :=
  basis_of_hilbert (NeZero.pos q) (B12.discrete_iff_escape.mpr S.spectrum)
    (S.rows.hilbert (NeZero.pos q))

def Family23.toSpectra (S : Family23 q) : Spectra q :=
  ⟨S.F,S.K,S.spectrum,S.rows.positive,S.basis.cusp,S.rows.gram,
    ((B12.basis_iff_area (NeZero.pos q)).mp S.basis).2.2.2.2,
    B2.hol_of_area S.hol, S.t,S.eig,S.left,S.right,S.A,S.B,S.holI,S.holW⟩

#print axioms Family23.basis
#print axioms Family23.toSpectra
end R6
end GoldbachBelowTwo.Hydra051.Independent
