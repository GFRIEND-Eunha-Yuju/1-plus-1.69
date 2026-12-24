import RawR27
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
namespace EdgeR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open VolumeR27
def point (J : Incident q) (l : J.ι) (x u : ℝ) : ℍ :=
  J.σ l • hpt x (Real.exp u) (Real.exp_pos _)
def scaled (J : Incident q) (F : ℍ → ℂ) (l : J.ι) (x u : ℝ) :=
  (Real.exp (-u/2) : ℂ) * F (point J l x u)
def level (N : ℕ) := 2 * Real.pi * (N:ℝ)
def bdy (J : Incident q) (F : ℍ → ℂ) (l : J.ι) (N : ℕ) (x : ℝ) :=
  scaled J F l x (level N)
def der (J : Incident q) (F : ℍ → ℂ) (l : J.ι) (N : ℕ) (x : ℝ) :=
  deriv (scaled J F l x) (level N)

def wr (J : Incident q) (F G : ℍ → ℂ) (N : ℕ) :=
  ∑ l, ((∫ x, bdy J F l N x * conj (der J G l N x) ∂CollarR26.dx) -
        (∫ x, der J F l N x * conj (bdy J G l N x) ∂CollarR26.dx))

/-- The difference of eigenvalues times the integral on the finite core equals
the integral of the boundary form at its upper horocycles. -/
def Green (J : Incident q) (a : AtlasR27.Atlas q J.ι) (F G : ℍ → ℂ) (d : ℂ) :=
  ∀ᶠ N in atTop, d * DecomposeR27.gram a N F G = wr J F G N

theorem zero_limit {u : ℕ → ℂ} {d : ℂ} (hd : d ≠ 0)
    (h : Tendsto (fun n => d * u n) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  simpa only [← mul_assoc,inv_mul_cancel₀ hd,one_mul,mul_zero] using h.const_mul d⁻¹

#print axioms zero_limit
end EdgeR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
