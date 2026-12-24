import RawR31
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
namespace InsertR31
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 CutoffR27 IncomingR27 OrbitR27 DecomposeR27 RawR31
variable (b : Exterior A)
theorem cusp_pair (h : CuspGreen b) (hs : Band S) (N i : ℕ) (j : A.J.ι) :
    ∀ᵐ t ∂volume.restrict S,
      (∫ z, RealizationR27.U A.J b.a N j t z * conj (A.C.form i z) ∂areaAt q) = 0 := by
  obtain ⟨hr,ha⟩ := OrbitR27.cusp_row A.J b.a b.orbits A.C i
  have hc : Continuous (A.C.form i) := C14.continuous_of_smooth (A.C.eig i).eig.sm
  have hu := OrbitR27.uncut A.J b.a hc ha N
  have hcut : MemLp (cut b.a N (A.C.form i)) 2 (areaAt q) :=
    (R25.Lemma07.cusp_L2 A.C i).ae_eq hu.symm
  filter_upwards [RawR31.freq b j hs,ae_restrict_of_ae (h i j),ae_restrict_mem hs.seg.1]
    with t ht h' hp
  let F := RealizationR27.E A.J j t
  have hw (L : ℕ) (_ : N ≤ L) : (1:ℂ) * DecomposeR27.main b.a N L F (A.C.form i) =
      (0:ℂ) - 0 := by
    rw [one_mul,sub_zero]
    unfold DecomposeR27.main AnnulusR27.slice
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae ha] with r he
    simp only [he,map_zero,mul_zero,Pi.zero_apply]
  have hlim : Tendsto (fun L => (1:ℂ) * gram b.a L F (A.C.form i) - 0) atTop (𝓝 0) := by
    simp only [one_mul,sub_zero]
    exact h' (ScatterR26.positive hs hp)
  have hz := LiftR27.identify b.a N ht.1 hc ht.2.1.1 hr (SectionR27.mem b.a F ht.1 ht.2.1 N)
    hcut 1 (fun _ => 0) hw hlim
  rw [one_mul] at hz
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [hu] with z he
  rw [he]
  rfl

def build (b : Exterior A) (h : MainGreen b) (hh : CuspGreen b) : GreenR31.Geometry A where
  P := b.P
  U := RealizationR27.U A.J b.a
  D := AtlasR27.D b.a
  cover := ChartR27.cover b.a
  match_on := fun S _ => RealizationR27.match_inside A.J b.a S
  columns := fun _ hs => GramBoundR27.column A.J b.a b.P
    (IncomingR27.decay A b.a b.P b.orbits b.measure b.modes) (RawR31.green b h) hs
  collars := fun _ hs => Eventually.of_forall fun M =>
    ⟨ChartR27.collar b.a M, ModelsR27.collars A.J b.a
      (IncomingR27.decay A b.a b.P b.orbits b.measure b.modes) hs M⟩
  green := fun S hs => Eventually.of_forall (RawR31.green b h S hs)
  eigval := A.C.ev
  green_cusp := by
    intro S hs
    refine Eventually.of_forall fun N i j => ?_
    filter_upwards [cusp_pair b hh hs N i j] with t ht
    rw [ht,mul_zero]

#print axioms cusp_pair
#print axioms build
end InsertR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
