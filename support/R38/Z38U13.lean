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
namespace Lemma13
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem fubini {q : ℕ} [NeZero q] {A : Frame q true}
    (h : A.J = FixedR33.incident q) {X Y : ℍ → ℂ}
    (hx : Space23.Good q X) (hy : Space23.Good q Y) (hk : Small24.CompactMod q Y)
    (N : ℕ) :
    Integrable (fun p : ℝ × ℍ => Packet24.U A.J X p.1 p.2 * conj (Y p.2))
      ((Packet24.band N).prod (areaAt q)) := by
  have : IsFiniteMeasure (Packet24.band N) := by unfold Packet24.band; infer_instance
  have hr : Spectral24.Regular A.J := by
    rw [h]
    intro j
    exact ⟨fun t z => (FixedR33.incident q).E j z (spectral t),
      ((FixedR33.properties q).2 j).comp (continuous_snd.prodMk continuous_fst),
      Eventually.of_forall fun _ _ => rfl⟩
  have hb := Spectral24.bounded_of_reg A hk hr
  have ho := R36.Lemma05.orthogonal A (h.symm ▸ R35.LowerR35.radiation q)
  have he := (UpperR25.upper A hx ho).2.1
  refine R24.Unit23.local_int (areaAt q) (Packet24.band N)
    (fun j t z => A.J.E j z (spectral t)) (Columns23.e A.J X) Y (fun j => ?_)
  obtain ⟨C, _, hC⟩ := hb j N
  have hj : MemLp (fun t => Columns23.e A.J X t j) 2 (Packet24.band N) :=
    (he j).restrict _
  have hi := hj.integrable (by norm_num)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℍ => A.J.E j p.2 (spectral p.1) * conj (Y p.2))
      ((Packet24.band N).prod (areaAt q)) :=
    (Spectral24.joint A hy j).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hd := hi.norm.mul_prod ((Space23.one hy).norm.const_mul C)
  refine hd.mono' ((Complex.continuous_conj.comp_aestronglyMeasurable hi.1).comp_fst.mul hm) ?_
  have hp : ∀ᵐ p ∂(Packet24.band N).prod (areaAt q), ∀ z, Y z ≠ 0 →
      ‖A.J.E j z (spectral p.1)‖ ≤ C :=
    Measure.quasiMeasurePreserving_fst.ae hC
  filter_upwards [hp] with p ht
  by_cases hz : Y p.2 = 0
  · simp [hz]
  rw [norm_mul, Complex.norm_conj, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ht _ hz) (norm_nonneg _)) (norm_nonneg _)

#print axioms fubini

end Lemma13
end R38
end GoldbachBelowTwo.Hydra051.Independent
