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
namespace Lemma10
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
/-- Joint continuity in the horizontal coordinate and the height parameter. -/
theorem joint {q : ℕ} [NeZero q] (J : Incident q) (l : J.ι) :
    Continuous (fun p : ℝ × ℝ ↦ OrbitR27.point J ((Fintype.equivFin J.ι) l, p.2) p.1) := by
  let c := (Fintype.equivFin J.ι).symm ((Fintype.equivFin J.ι) l)
  have hh : Continuous (fun p : ℝ × ℝ ↦ VolumeR27.height p.2) :=
    ((continuous_const (y := 2 * Real.pi)).mul continuous_snd).rexp
  have hz : Continuous (fun p : ℝ × ℝ ↦
      hpt p.1 (VolumeR27.height p.2) (VolumeR27.pos p.2)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (VolumeR27.height p.2 : ℂ) * Complex.I)
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp hh).mul (continuous_const (y := Complex.I)))
  exact hz.const_smul (J.σ c)

/-- Continuity on a horizontal line at any real height parameter. -/
theorem lineAt {q : ℕ} [NeZero q] (J : Incident q) (l : J.ι) (y : ℝ) :
    Continuous (fun x : ℝ ↦ OrbitR27.point J ((Fintype.equivFin J.ι) l, y) x) := by
  have hxy : Continuous (fun x : ℝ ↦ (x, y)) := continuous_id.prodMk continuous_const
  have h := (joint J l).comp hxy
  exact h

/-- Continuity on the line with height parameter zero. -/
theorem line {q : ℕ} [NeZero q] (J : Incident q) (l : J.ι) :
    Continuous (fun x : ℝ => OrbitR27.point J ((Fintype.equivFin J.ι) l, 0) x) :=
  lineAt J l 0

#print axioms joint
#print axioms lineAt
#print axioms line

end Lemma10
end R33
end GoldbachBelowTwo.Hydra051.Independent
