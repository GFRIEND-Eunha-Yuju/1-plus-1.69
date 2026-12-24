import FrontR26
import FrontR25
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
namespace R26
open R25
open R24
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
namespace ResonanceR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26
theorem off (hs : Band S) (eigval : ℝ) :
    ∀ᵐ t ∂volume.restrict S, (1/4 : ℝ) + t^2 - eigval ≠ 0 := by
  have hnull : ∀ᵐ t : ℝ, t ≠ Real.sqrt (eigval-1/4) := by
    simp [ae_iff]
  filter_upwards [ae_restrict_mem hs.seg.1,ae_restrict_of_ae hnull] with t ht he
  intro e
  apply he
  have hp : 0 < t := ScatterR26.positive hs ht
  rw [show eigval-1/4 = t^2 from by linarith, Real.sqrt_sq hp.le]

theorem nonresonant (hs : Band S) (eigval : ℝ) (f : ℝ → ℂ)
    (h : ∀ᵐ t ∂volume.restrict S, Complex.ofReal ((1/4 : ℝ) + t^2 - eigval) * f t = 0) :
    ∀ᵐ t ∂volume.restrict S, f t = 0 := by
  filter_upwards [off hs eigval,h] with t ht he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr ht)
#print axioms off
#print axioms nonresonant
end ResonanceR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
