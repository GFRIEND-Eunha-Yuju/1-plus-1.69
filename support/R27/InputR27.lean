import FrontR27
import JetsR27
import DecayEdgeR27
import GreenFrontR26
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
namespace R27
open R26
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
namespace InputR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 LimitPairR27 RealizationR27 LocalBoundR26
structure Inputs (A : Frame q true) where
  b : RawR27.Exterior A
  eisD : ∀ j, ∀ᵐ t : ℝ, 0 < t → ∀ l, Near (der A.J (RealizationR27.E A.J j t) l)
      (fun N => FluxR26.normal b.P j l N t)
  cuspD : ∀ i l, Near (der A.J (A.C.form i) l) (fun _ => 0)
  pair : ∀ S, Band S → ∀ j k, ∀ᵐ p ∂sqμ S, EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j p.1) (RealizationR27.E A.J k p.2) ((p.1:ℂ)^2 - (p.2:ℂ)^2)
  cusp : ∀ i j, ∀ᵐ t : ℝ, 0 < t → EdgeR27.Green A.J b.a
    (RealizationR27.E A.J j t) (A.C.form i) (Complex.ofReal ((1/4:ℝ)+t^2 - A.C.ev i))
theorem cusp_trace (e : Inputs A) (i : ℕ) :
    JetsR27.Trace A.J (A.C.form i) (fun _ _ => 0) (fun _ _ => 0) := by
  intro l
  have h : LimitPairR27.Bdd (fun _ => 0) := ⟨0, le_rfl, fun _ => by simp⟩
  exact ⟨h,h,DecayEdgeR27.cusp_bdy A i l,e.cuspD i l⟩
#print axioms cusp_trace
end InputR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
