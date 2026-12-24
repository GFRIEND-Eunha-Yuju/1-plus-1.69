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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem cross {q : ℕ} [NeZero q] (A : Frame q true) {X Y : ℍ → ℂ}
    (hy : Space23.Good q Y) (N : ℕ)
    (hi : Integrable (fun p : ℝ × ℍ => Packet24.U A.J X p.1 p.2 * conj (Y p.2))
      ((Packet24.band N).prod (areaAt q))) :
    (∫ z, Packet24.packet A.C A.J X N z * conj (Y z) ∂areaAt q) =
      (∑ i ∈ Finset.range N, conj (Columns23.d A.C X i) * Columns23.d A.C Y i) +
      (1 / (4 * Real.pi) : ℂ) * (∫ t in Icc (-(N:ℝ)) N,
        ∑ j, conj (Columns23.e A.J X t j) * Columns23.e A.J Y t j) := by
  obtain ⟨idisc, hdisc⟩ := R25.Lemma08.positive_pair (areaAt q) Y A.C.form
    (Columns23.d A.C Y) (fun i => conj (Columns23.d A.C X i)) N
    (fun i => hy.test _ (R23.Part07.disc_reg A i).1 (R23.Part07.disc_reg A i).2)
    (fun i => rfl)
  obtain ⟨iu, hu⟩ := R25.Lemma06.conj_atom (areaAt q) Y
    (fun t j z => A.J.E j z (spectral t)) (Columns23.e A.J Y)
    (fun t j => conj (Columns23.e A.J X t j)) (volume.restrict (Icc (-(N:ℝ)) N))
    (ae_restrict_of_ae (R25.BisectR25.pair_regular A hy)) (fun _ _ => rfl) hi
  simp only [Packet24.packet, Packet24.D, Packet24.U, Packet24.band, add_mul,
    mul_assoc (1 / (4 * Real.pi) : ℂ)]
  rw [integral_add idisc (iu.const_mul _), integral_const_mul, hdisc, hu]

#print axioms cross

end Lemma14
end R38
end GoldbachBelowTwo.Hydra051.Independent
