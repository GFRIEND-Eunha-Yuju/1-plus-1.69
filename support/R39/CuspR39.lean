import Z39U13
import Z39U14
import Z39U15
import RepR39
import PublishedR38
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
namespace R39
open R38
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
namespace CuspR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 RepR39
theorem projected (A : Frame q true) (hx : Space23.Good q X)
    (ho : ∀ o, SpectrumR25.Orthogonal A o) {i N : ℕ} (hi : i < N) :
    (∫ z, A.C.form i z * conj (Packet24.packet A.C A.J X N z) ∂areaAt q) =
      Columns23.d A.C X i := by
  let W := fun z =>
      (SpectrumR25.wave A.J (BisectR25.reflected A.J X)
          (Icc (-(N:ℝ)) N ∩ SpectrumR25.side true) z +
        SpectrumR25.wave A.J (BisectR25.reflected A.J X)
          (Icc (-(N:ℝ)) N ∩ SpectrumR25.side false) z) / 2
  let D := SpectrumR25.disc A.C (BisectR25.left A.C X) N
  have hw : MemLp W 2 (areaAt q) := (Lemma14.wave_ortho A hx ho N).1
  have hd : MemLp D 2 (areaAt q) := (R25.Lemma07.cusp_gram A.C N _).1
  have hf := R25.Lemma07.cusp_L2 A.C i
  have hwi : (∫ z, A.C.form i z * conj (W z) ∂areaAt q) = 0 :=
    (Lemma14.wave_ortho A hx ho N).2 i
  calc
    _ = ∫ z, A.C.form i z * conj (D z) + A.C.form i z * conj (W z) ∂areaAt q := by
      apply integral_congr_ae
      filter_upwards [R38.Lemma08.packet_phase A hx ho N] with z e
      rw [e,map_add,mul_add]
    _ = _ := by
      rw [integral_add (f := fun z => A.C.form i z * conj (D z))
        (g := fun z => A.C.form i z * conj (W z)) (hf.integrable_mul hd.star) (hf.integrable_mul hw.star),hwi,add_zero]
      exact (Lemma13.disc_pair A.C (BisectR25.left A.C X) i N hi).trans (by simp [BisectR25.left])

theorem basis (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (i : ℕ) :
    (∫ z, C.form i z * conj (LimitR38.output C hx z) ∂areaAt q) = Columns23.d C X i := by
  apply Lemma15.eventual_pair _ _ (LimitR38.converges C hx) _ (R25.Lemma07.cusp_L2 C i)
  obtain ⟨A,hc,hj,ho⟩ := FrameR36.obtain_frame C
  filter_upwards [eventually_gt_atTop i] with N hN
  rw [← hc,← hj]
  exact projected A hx ho hN

theorem orthogonal (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (Y : ℍ → ℂ) (hy : Y =ᵐ[areaAt q] fun z => X z - LimitR38.output C hx z) (i : ℕ) :
    (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0 := by
  refine Eq.trans (integral_congr_ae ?_)
    (Lemma15.resid _ X (R25.Lemma07.cusp_L2 C i) hx.two _ (basis C hx i))
  filter_upwards [hy] with z e
  rw [e]

theorem smooth_test (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hy : CuspR25.Smooth q Y) :
    (∫ z, Y z * conj (X z - LimitR38.output C hx z) ∂areaAt q) = 0 :=
  CuspOrtR25.smooth_pair C hy (hx.two.sub (Lp.memLp _))
    (orthogonal C hx _ Filter.EventuallyEq.rfl)

#print axioms projected
#print axioms basis
#print axioms orthogonal
#print axioms smooth_test
end CuspR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
