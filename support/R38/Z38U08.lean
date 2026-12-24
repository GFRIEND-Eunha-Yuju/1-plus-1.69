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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem packet_phase {q : ℕ} [NeZero q] (A : Frame q true) {X : ℍ → ℂ}
    (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) (N : ℕ) :
    ∀ᵐ z ∂areaAt q, Packet24.packet A.C A.J X N z =
      SpectrumR25.disc A.C (BisectR25.left A.C X) N z +
        (SpectrumR25.wave A.J (BisectR25.reflected A.J X)
            (Icc (-(N : ℝ)) N ∩ SpectrumR25.side true) z +
          SpectrumR25.wave A.J (BisectR25.reflected A.J X)
            (Icc (-(N : ℝ)) N ∩ SpectrumR25.side false) z) / 2 := by
  let B := Icc (-(N : ℝ)) N
  let b := BisectR25.reflected A.J X
  have hb : SpectrumR25.Sq B b :=
    fun j ↦ ((UpperR25.upper A hx ho).2.1 j).star.restrict B
  have ht (o : Bool) := ((ho o).packet b (B ∩ SpectrumR25.side o)
    ⟨measurableSet_Icc.inter (SpectrumR25.side_meas o), N, inter_subset_left⟩
    inter_subset_right (SpectrumR25.sq_sub hb inter_subset_left)).1
  filter_upwards [ht true, ht false] with z u v
  have hi : IntegrableOn (fun t ↦ SpectrumR25.mode A.J b t z) B := by
    simpa [SpectrumR25.side, ← inter_union_distrib_left] using (integrableOn_union.mpr ⟨u, v⟩)
  have eq := BisectR25.split_integral _ hi (SpectrumR25.side_meas true)
  have h0 : SpectrumR25.side false = (SpectrumR25.side true)ᶜ := rfl
  have div : (1 / (4 * Real.pi) : ℂ) = (SpectrumR25.factor : ℂ) / 2 := by
    exact_mod_cast SpectrumR25.scale.symm
  unfold SpectrumR25.wave
  rw [h0]
  change SpectrumR25.disc A.C (BisectR25.left A.C X) N z +
    (1 / (4 * Real.pi) : ℂ) * (∫ t in B, SpectrumR25.mode A.J b t z) = _
  rw [div, ← eq, div_mul_eq_mul_div, mul_add]

#print axioms packet_phase

end Lemma08
end R38
end GoldbachBelowTwo.Hydra051.Independent
