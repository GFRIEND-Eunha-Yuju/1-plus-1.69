import Unitary15
import L07
import L10
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Rotate
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open WitnessMove Paper39 P39
variable {q : ℕ} [NeZero q] {N : ℝ}

theorem hol_moment {H : HolData} (a : B2.AreaHol q H) (K : ℝ) (hK : 1 ≤ K)
    (hN : 1/2 ≤ N) (u : ℕ → ℂ) :
    holSum H (P39.slashCoeff H (sigmaCusp q 1)) K N u =
      holSum H (P39.slashCoeff H 1) K N (twist q u) := by
  rw [G17.hol_eq hK,G17.hol_eq hK]
  refine Finset.sum_congr rfl fun k hk => ?_
  apply congrArg (fun y : ℝ => ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) * y)
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hk
  let w : Weights false := ⟨k,he,(Finset.mem_Icc.mp hm).1,rfl⟩
  obtain ⟨A,row,rot⟩ := hol_rows a w
  exact L10.moment_real A row (P39.slashCoeff H 1 w) (P39.slashCoeff H (sigmaCusp q 1) w)
    (L05.phase q) rot (dyadic N) (fun _ d => freq hN d) u
    (fun n => (n : ℝ)^(-(((k:ℝ)-1)/2)))

theorem maa_moment (C : Spatial.CuspBasis q) (m : ℕ) (hN : 1/2 ≤ N) (u : ℕ → ℂ) :
    (∑ i ∈ C.rows.cut m, ((Complex.cosh (Real.pi * spec (C.rows.ev i)))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * C.rows.coeff (sigmaCusp q 1) i n‖^2) =
    ∑ i ∈ C.rows.cut m, ((Complex.cosh (Real.pi * spec (C.rows.ev i)))⁻¹).re *
      ‖∑ n ∈ dyadic N, twist q u n * C.rows.coeff 1 i n‖^2 := by
  refine L07.cut_weighted C
    (fun i => ‖∑ n ∈ dyadic N, u n * C.rows.coeff (sigmaCusp q 1) i n‖^2)
    (fun i => ‖∑ n ∈ dyadic N, twist q u n * C.rows.coeff 1 i n‖^2) m
    (fun a => ((Complex.cosh (Real.pi * spec a))⁻¹).re) ?_
  intro a
  let _ : Fintype (H17.Block C a) := (H17.finite_block C a).fintype
  obtain ⟨A,row,rot⟩ := maa_rows C a
  rw [tsum_fintype,tsum_fintype]
  exact L10.moment A row (fun i n => C.rows.coeff 1 i n)
    (fun i n => C.rows.coeff (sigmaCusp q 1) i n) (L05.phase q) rot
    (dyadic N) (fun _ d => freq hN d) u

theorem isometry (C : Spatial.CuspBasis q) (m : ℕ) (hm : 1 ≤ m) (hN : 1/2 ≤ N)
    (u : ℕ → ℂ) (B : ℝ) :
    C.rows.numeric (sigmaCusp q 1) m N u B ↔ C.rows.numeric 1 m N (twist q u) B := by
  unfold Spatial.Roster.numeric
  rw [hol_moment C.rows.level.area m (by exact_mod_cast hm) hN,maa_moment C m hN]

theorem single (D : Original.Bases) :
    Original.diBound D ↔ Infinity D :=
  ⟨restrict D,fun s => extend D s fun q _ m hm _ hN u B =>
    (isometry (D q) m hm hN u B).mpr⟩

theorem theorem2 (D : Original.Bases) :
    (G17.Hol128 D ∧ G17.Maass129 D) ↔ Infinity D :=
  (G17.diBound_iff D).symm.trans (single D)

theorem sieve (D : Original.Bases) (s : Infinity D) : R7.Published.Sieve :=
  Spatial.restore (Original.sieve D ((single D).mpr s))

#print axioms hol_moment
#print axioms maa_moment
#print axioms isometry
#print axioms single
#print axioms theorem2
#print axioms sieve
end Rotate
end R15
end GoldbachBelowTwo.Hydra051.Independent
