import GlobalR33
import SourcesR32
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
namespace R33
open R32 R31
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
namespace FixedR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R17.Printed R27.UnitSignR27 R11.Sampling R28.Lemma42

def incident (q : ℕ) [NeZero q] := (Lemma16.canonical_spatial q).choose
def hol (q : ℕ) [NeZero q] := (R6.holomorphic (q:=q)).choose

theorem area (q : ℕ) [NeZero q] : B2.AreaHol q (hol q) :=
  (R6.holomorphic (q:=q)).choose_spec.1

theorem properties (q : ℕ) [NeZero q] :
    (∀ j z t, AnalyticAt ℂ ((incident q).E j z) (spectral t)) ∧
    ∀ j, Continuous (fun p : ℍ × ℝ ↦ (incident q).E j p.1 (spectral p.2)) := by
  obtain ⟨e,h,a,_⟩ := (Lemma16.canonical_spatial q).choose_spec
  refine ⟨a,fun j => ?_⟩
  have he : (incident q).E j = Regular60.E (e j) := h j
  simp only [he]
  exact GlobalR33.joint_E (e j)

def Eqn (D : Original.Bases) (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  TwoCusps.identity (D q) (hol q) (incident q) w b h n f

def Plus (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ (c : AdmC q) (f : ℝ → ℂ),
    FoldPairs.test f → White f → UnitAt q 1 n c f → Eqn D q true false 1 n f

def Infinity (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h →
    ∀ (c : E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f → White f →
      (∀ d, f (Samples.pt q h n d) = if d = c then 1 else 0) →
        Eqn D q false b h n f

theorem realize (D : Original.Bases) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (z : Eqn D q w b h n f) : InstanceAt q w b h n f :=
  ⟨D q,hol q,incident q,area q,(equation_iff _ _ _ _ _ _ _ _).mpr z⟩

theorem plus {D : Original.Bases} (p : Plus D) : OneSign false :=
  fun q _ n hn c f hf hw e => realize D true false 1 n f (p q n hn c f hf hw e)

theorem same {D : Original.Bases} (a : Infinity D) : R17.Printed.Same :=
  fun q _ hq b h n hh hn hs c f hf hw e =>
    realize D false b h n f (a q hq b h n hh hn hs c f hf hw e)

#print axioms area
#print axioms properties
#print axioms realize
#print axioms plus
#print axioms same
end FixedR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
