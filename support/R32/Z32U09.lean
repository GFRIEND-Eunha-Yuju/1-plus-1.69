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
namespace R32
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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The a.e. weighted row identity yields unitarity at every positive frequency. -/
theorem unitary {ι : Type} [Fintype ι] (p : ι → ι → ℝ → ℂ)
    (reg : ∀ j k, ContinuousOn (p j k) (Set.Ioi 0))
    (h : ∀ j k, ∀ᵐ t : ℝ, 0 < t →
      (2 * (t : ℂ) * Complex.I) * ((∑ l, p j l t * conj (p k l t)) - delta j k) = 0)
    (j k : ι) (t : ℝ) (ht : 0 < t) :
    (∑ l, p j l t * conj (p k l t)) = delta j k := by
  let F : ℝ → ℂ := fun x ↦ ∑ l, p j l x * conj (p k l x)
  have hF : ContinuousOn F (Ioi 0) :=
    continuousOn_finsetSum (f := fun l x ↦ p j l x * conj (p k l x)) Finset.univ
      fun l _ ↦ (reg j l).mul (reg k l).star
  have hae : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ delta j k := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [h j k] with x hx
    intro hxpos
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hxpos))
    have hfac : 2 * (x : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hx0) Complex.I_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hx hxpos)).resolve_left hfac)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hF continuousOn_const (mem_Ioi.mpr ht)

#print axioms unitary

end Lemma09
end R32
end GoldbachBelowTwo.Hydra051.Independent
