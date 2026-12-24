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
namespace R23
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
namespace Part06
variable {q : ℕ} [NeZero q]

/-- Both spatial properties hold on the full-measure set from the incident row. -/
theorem eis_reg (A : R18.ClassicalTrace.Frame q true) (j : A.J.ι) :
    ∀ᵐ t : ℝ, Continuous (fun z : ℍ => A.J.E j z (spectral t)) ∧
      ∀ γ : SL2R, InGamma0 q γ → ∀ z : ℍ,
        A.J.E j (γ • z) (spectral t) = A.J.E j z (spectral t) := by
  let S : Review205.Seeds q :=
    ⟨Review205.orbit q (A.J.σ j), A.J.σ j, A.J.hs j, rfl⟩
  have hc : ContinuesCosets S (A.J.E j) := by
    refine ⟨A.J.σ j, A.J.hs j, rfl, fun z => ?_⟩
    exact ⟨(A.J.cont j z).1, fun s => ((A.J.cont j z).2 s).tsum_eq.symm⟩
  filter_upwards [A.J.coeff j] with t ht
  constructor
  · have h := (R8.E13.contDiffOn_of_fourier ht.2.1).continuousOn.comp_continuous
      UpperHalfPlane.continuous_coe (fun z => z.im_pos)
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using h
  · intro γ hγ z
    rw [← hc.at_regular (γ • z) (ht.1 _), ← hc.at_regular z (ht.1 _)]
    exact Review205.wave_invariant hγ critical S t z

#print axioms eis_reg
end Part06
end R23
end GoldbachBelowTwo.Hydra051.Independent
