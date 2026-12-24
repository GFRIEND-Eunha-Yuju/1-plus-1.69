import Disjoint15
import Article15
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M19
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R11.Sampling R11.Moves R11.H10 R10.Kuz
open R8 R10.Journal

/-- A white unit sample gives the first-row weight in every admissible basis. -/
theorem single_w (v : R13.Special.First) (s : R7.Published.Sieve)
    (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (a : B2.AreaHol q H) (b : Bool) (n : ℕ) (hn : 0 < n)
    (c : AdmC q) (f : ℝ → ℂ) (hf : FoldPairs.test f) (w : White f)
    (e : UnitAt q 1 n c f) :
    geoWeight q b 1 n c = Moves.side C H J b f 1 n :=
  (Sampling.unit_geo b e).symm.trans
    (Sampling.point R14.Proven.topa s one_pos hn (R13.Special.initial.mp v q b n hn)
      hf w C H J a)

/-- A single fixed family of bases supplies all witnesses for the first row. -/
theorem first_w (D : Original.Bases)
    (v : ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
      ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q 1 n c f →
        geoWeight q b 1 n c = Moves.side (D q) (D.atQ q).H (D.atQ q).J b f 1 n) :
    R13.Special.First := by
  apply R13.Special.initial.mpr
  intro q _ b n hn c f hf w e
  exact ⟨D q, (D.atQ q).H, (D.atQ q).J, (D.atQ q).area, v q b n hn c f hf w e⟩

#print axioms single_w
#print axioms first_w
end M19
end R16
end GoldbachBelowTwo.Hydra051.Independent
