import PublishedR37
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
namespace R38
open R37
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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem packet_bound {q : ℕ} [NeZero q] (A : Frame q true) {X : ℍ → ℂ}
    (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) (N : ℕ) :
    Parse23.mass q (Packet24.packet A.C A.J X N) ≤
      Cut23.cut (Columns23.d A.C X) (Columns23.e A.J X) N := by
  let B := Icc (-(N : ℝ)) N
  let a := BisectR25.left A.C X
  let b := BisectR25.reflected A.J X
  let F (o : Bool) := SpectrumR25.series A a N b (B ∩ SpectrumR25.side o)
  have hb : SpectrumR25.Sq B b :=
    fun j => ((UpperR25.upper A hx ho).2.1 j).star.restrict B
  have hs (o : Bool) : SpectrumR25.segment (B ∩ SpectrumR25.side o) :=
    ⟨measurableSet_Icc.inter (SpectrumR25.side_meas o), N, inter_subset_left⟩
  have p (o : Bool) := GramR25.gram (ho o) a N b (hs o) inter_subset_right
    (SpectrumR25.sq_sub hb inter_subset_left)
  have h0 : SpectrumR25.side false = (SpectrumR25.side true)ᶜ := rfl
  have phase : ∀ᵐ z ∂areaAt q, Packet24.packet A.C A.J X N z =
      (F true z + F false z) / 2 := by
    have ht (o : Bool) := ((ho o).packet b _ (hs o) inter_subset_right
      (SpectrumR25.sq_sub hb inter_subset_left)).1
    filter_upwards [ht true, ht false] with z u v
    have hi : IntegrableOn (fun t => SpectrumR25.mode A.J b t z) B := by
      simpa [SpectrumR25.side, ← inter_union_distrib_left] using
        (integrableOn_union.mpr ⟨u, v⟩)
    have eq := BisectR25.split_integral _ hi (SpectrumR25.side_meas true)
    have div : (1 / (4 * Real.pi) : ℂ) = (SpectrumR25.factor : ℂ) / 2 := by
      exact_mod_cast SpectrumR25.scale.symm
    dsimp only [F, SpectrumR25.series, SpectrumR25.wave]
    rw [h0]
    change SpectrumR25.disc A.C a N z +
      (1 / (4 * Real.pi) : ℂ) * (∫ t in B, SpectrumR25.mode A.J b t z) = _
    rw [div, ← eq]
    ring
  unfold Parse23.mass
  rw [show (∫ z, ‖Packet24.packet A.C A.J X N z‖^2 ∂areaAt q) =
      (∫ z, ‖(F true z + F false z) / 2‖^2 ∂areaAt q) from
    integral_congr_ae (phase.mono fun z hz => congrArg (fun u : ℂ => ‖u‖^2) hz)]
  refine (R25.Lemma09.average_le (p true).1 (p false).1).trans_eq ?_
  refine (congrArg₂ (fun x y : ℝ => (x + y) / 2) (p true).2 (p false).2).trans ?_
  have sp := R25.Lemma11.split_energy b B _ (SpectrumR25.side_meas true) hb
  rw [h0]
  unfold SpectrumR25.cost SpectrumR25.energy
  rw [show ∀ r s t u : ℝ, (r + u*s + (r + u*t))/2 = r+u/2*(s+t) by intros; ring,
    sp, SpectrumR25.scale]
  simp only [a, b, B, BisectR25.left, BisectR25.reflected, Cut23.cut,
    starRingEnd_apply, norm_star]

#print axioms packet_bound

end Lemma11
end R38
end GoldbachBelowTwo.Hydra051.Independent
