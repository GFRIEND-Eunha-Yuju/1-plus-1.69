import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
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
namespace R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Q09

variable {q h n : ℕ} [NeZero q] {H : HolData} {f g : ℝ → ℂ}

private theorem zeroTest : FoldPairs.test (0 : ℝ → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

/-- Additivity at the infinity cusp with the same spectral data on both tests. -/
theorem rhs_add (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    (fun f => R14.Rows14.rhs C H J b f h n) (f + g) =
      R14.Rows14.rhs C H J b f h n + R14.Rows14.rhs C H J b g h n := by
  simp only [R14.Rows14.rhs, R16.M07.disc_add s C b hh hn hf hg,
    R16.M08.cont_add J b hf hg, R16.M09.reg_add s a b hh hn hf hg]
  ac_rfl

/-- Complex homogeneity for the fixed spectral data. -/
theorem rhs_smul (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (z : ℂ) (hf : FoldPairs.test f) :
    (fun f => R14.Rows14.rhs C H J b f h n) (z • f) =
      z * R14.Rows14.rhs C H J b f h n := by
  simp only [R14.Rows14.rhs, R16.M07.disc_smul s C b hh hn z hf,
    R16.M08.cont_smul J b z hf, R16.M09.reg_smul s a b hh hn z hf, mul_add]

theorem rhs_zero (s : R7.Published.Sieve) (C : Spatial.CuspBasis q)
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hh : 0 < h) (hn : 0 < n) :
    (fun f => R14.Rows14.rhs C H J b f h n) 0 = 0 := by
  simpa only [zero_smul, zero_mul] using rhs_smul s C a J b hh hn 0 zeroTest

theorem geo_add (q : ℕ) [NeZero q] (b : Bool)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    TwoCusps.geometric q false b h n (f + g) =
      TwoCusps.geometric q false b h n f + TwoCusps.geometric q false b h n g :=
  R16.M10.geo_add q b hf hg

theorem geo_smul (q : ℕ) [NeZero q] (b : Bool) (z : ℂ) (hf : FoldPairs.test f) :
    TwoCusps.geometric q false b h n (z • f) = z * TwoCusps.geometric q false b h n f :=
  R16.M10.geo_smul q b z hf

theorem geo_zero (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) :
    TwoCusps.geometric q false b h n 0 = 0 := by
  simpa only [zero_smul, zero_mul] using geo_smul (h := h) (n := n) q b 0 zeroTest

#print axioms zeroTest
#print axioms rhs_add
#print axioms rhs_smul
#print axioms rhs_zero
#print axioms geo_add
#print axioms geo_smul
#print axioms geo_zero

end Q09
end R19
end GoldbachBelowTwo.Hydra051.Independent
