
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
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
namespace R31
open R30
open R29
open R28
open R27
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
namespace HeightR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 ColumnR26 LocalBoundR26
/-- U is a column of the height-truncated family.  log(height) = 2πN.
    The Gram law is imposed only on the open half-axis away from zero. -/
structure Cut (A : Frame q true) where
  P : Scattering A.J.ι
  U : ℕ → A.J.ι → ℝ → ℍ → ℂ
  D : ℕ → Set ℍ
  cover : AECover (areaAt q) atTop D
  match_on : ∀ S, Band S → ∀ N j, ∀ᵐ p ∂(volume.restrict S).prod (areaAt q),
    p.2 ∈ D N → U N j p.1 p.2 = A.J.E j p.2 (spectral p.1)
  columns : ∀ S, Band S → ∀ N j, Column S (areaAt q) (U N j)
  identity : ∀ S, Band S → ∀ᶠ M in atTop, ∀ N ≥ M, ∀ j k, ∀ᵐ p ∂sqμ S,
    (∫ z, U N j p.1 z * conj (U M k p.2 z) ∂areaAt q) = ms P j k M p
  cusp : ∀ S, Band S → ∀ᶠ N in atTop, ∀ i j, ∀ᵐ t ∂volume.restrict S,
    (∫ z, U N j t z * conj (A.C.form i z) ∂areaAt q) = 0

variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
def C (S : Set ℝ) (N : ℕ) (j : A.J.ι) := col S (c.U N j) (fun t => b t j)
def Y (S : Set ℝ) (N : ℕ) (z : ℍ) := ∑ j, C c b S N j z
def cutWave (S : Set ℝ) (N : ℕ) (z : ℍ) := (SpectrumR25.factor : ℂ) * Y c b S N z

theorem c_mem (hs : Band S) (hb : SpectrumR25.Sq S b) (N : ℕ) (j : A.J.ι) :
    MemLp (C c b S N j) 2 (areaAt q) :=
  col_mem hs.seg (c.columns S hs N j) (hb j)

theorem y_mem (hs : Band S) (hb : SpectrumR25.Sq S b) (N : ℕ) :
    MemLp (Y c b S N) 2 (areaAt q) :=
  R26.Lemma18.sum_mem _ _ (c_mem c b hs hb N)

theorem w_mem (hs : Band S) (hb : SpectrumR25.Sq S b) (N : ℕ) :
    MemLp (cutWave c b S N) 2 (areaAt q) :=
  (y_mem c b hs hb N).const_mul _

#print axioms c_mem
#print axioms y_mem
#print axioms w_mem
end HeightR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
