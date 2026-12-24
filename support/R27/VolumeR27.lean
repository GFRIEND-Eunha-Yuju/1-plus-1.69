import AnnulusR27
import ConstantR27
import Z27U24
import Z27U18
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
namespace VolumeR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 AnnulusR27 ConstantR27
def cyl (ι : Type) [Fintype ι] : Measure (Base ι) :=
  ((Measure.count.prod (volume.restrict (Ioi (0:ℝ)))).withDensity
    (fun p => ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.pi * p.2))))
def height (x : ℝ) : ℝ := Real.exp (2 * Real.pi * x)
theorem pos (x : ℝ) : 0 < height x := by unfold height; positivity
theorem finite (ι : Type) [Fintype ι] : IsFiniteMeasure (cyl ι) :=
  Lemma18.finite_tail (ι := Fin (Fintype.card ι))
#print axioms finite
variable (P : Scattering ι) (j k : ι) (t s : ℝ)
def avg0 (P : Scattering ι) (j : ι) (t : ℝ) (r : Base ι) :=
  ConstantR27.wave0 P j ((Fintype.equivFin ι).symm r.1) t r.2

theorem cancel (r : Base ι) :
    ((2 * (Real.pi:ℂ)) * (Real.exp (-2 * Real.pi * r.2) : ℂ)) *
       (avg0 P j t r * conj (avg0 P k s r)) =
    (2 * (Real.pi:ℂ)) * (value P j ((Fintype.equivFin ι).symm r.1) t r.2 *
      conj (value P k ((Fintype.equivFin ι).symm r.1) s r.2)) :=
  Lemma24.weight_cancel (u := r.2)
    (ConstantR27.value P j ((Fintype.equivFin ι).symm r.1) t r.2)
    (ConstantR27.value P k ((Fintype.equivFin ι).symm r.1) s r.2)

#print axioms pos
#print axioms cancel
end VolumeR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
