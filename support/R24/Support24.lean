import AnglePlus24
import V11
import V15
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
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
namespace R24
open R23
open R22
open R21
open R20
open R19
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
namespace Support24
open AnglePlus24 R17.Orbital
variable {q n : ℕ} [NeZero q] {g : ℝ → ℂ}
theorem vanish (n : ℕ) (y c : ℝ) (h : g (Profile22.line n c) = 0) (t : ℝ) :
    AnglePlus24.profile n g y c t = 0 := by simp only [AnglePlus24.profile,AnglePlus24.kernel,h,mul_zero]

theorem good (q : ℕ) [NeZero q] (hn : 0 < n) (hg : FoldPairs.test g) {y : ℝ} (hy : 0 < y) :
    Good q true (AnglePlus24.profile n g y) := by
  refine ⟨fun c => ?_,(Unit15.support q n hg).subset ?_⟩
  · have a := Unit11.compact g (Vertical22.line_pos hn (N05.val_pos q true c))
      (show 0 < 2*Real.pi*(n:ℝ)*y by positivity) hy
    exact ⟨continuous_const.mul a.1,a.2.mul_left⟩
  · rintro c ⟨t,ht⟩
    exact fun z => ht (vanish n y c.val z t)
#print axioms good
end Support24
end R24
end GoldbachBelowTwo.Hydra051.Independent
