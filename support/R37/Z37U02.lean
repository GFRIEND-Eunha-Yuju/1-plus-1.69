import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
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
namespace R37
open R36
open R35
open R34
open R33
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
namespace Lemma02
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Each basis form is smooth and cuspidal by conjugating its conjugate. -/
theorem basis {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ) :
    R25.CuspR25.Smooth q (C.form i) := by
  simpa only [starRingEnd_self_apply] using
    R25.CuspR25.conjugate (R25.CuspR25.basis_conj C i)

/-- Squared error of the finite cusp projection for an arbitrary square-integrable input. -/
theorem residual {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (X : ℍ → ℂ)
    (hx : MemLp X 2 (areaAt q)) (M : ℕ) :
    (∫ z, ‖R25.SpectrumR25.disc C (R25.BisectR25.left C X) M z - X z‖^2 ∂areaAt q) =
      R23.Parse23.mass q X - ∑ i ∈ Finset.range M, ‖R23.Columns23.d C X i‖^2 := by
  obtain ⟨hm, hg⟩ := R25.Lemma07.cusp_gram C M (R25.BisectR25.left C X)
  have e0 := (R24.Unit02.discrete (areaAt q) X C.form (R23.Columns23.d C X)
    (fun i ↦ (R25.Lemma07.cusp_L2 C i).integrable_mul hx.star) (fun i ↦ rfl) M).2
  unfold R25.SpectrumR25.disc
  rw [R25.Lemma01.diff_energy hx hm, hg]
  unfold R25.BisectR25.left R23.Parse23.mass
  rw [e0, Complex.ofReal_re]
  simp only [Complex.norm_conj]
  ring

#print axioms basis
#print axioms residual

end Lemma02
end R37
end GoldbachBelowTwo.Hydra051.Independent
