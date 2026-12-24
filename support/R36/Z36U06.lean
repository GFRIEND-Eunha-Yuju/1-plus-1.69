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
namespace R36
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open Space23 Columns23 Cell24
open Parse23 (mass)

theorem mix_le {q : ℕ} [NeZero q] (A : Frame q true)
    (ho : ∀ o, SpectrumR25.Orthogonal A o) {X Y : ℍ → ℂ}
    (hx : Space23.Good q X) (hy : Space23.Good q Y) (c : ℂ) :
    mass q (Space23.mix X Y c) ≥
      (∑' i, ‖d A.C X i + c * d A.C Y i‖^2) +
        1/(4*Real.pi) * (∫ t : ℝ, ∑ j, ‖e A.J X t j + c * e A.J Y t j‖^2) := by
  refine le_trans (le_of_eq ?_) (R25.UpperR25.upper A (Space23.add c hx hy) ho).2.2
  symm
  have a (i) : d A.C (Space23.mix X Y c) i = d A.C X i + c * d A.C Y i := by
    obtain ⟨u,v⟩ := Part07.disc_reg A i
    exact Space23.linear c (hx.test _ u v) (hy.test _ u v)
  have b : ∀ᵐ t : ℝ, ∀ j : A.J.ι, e A.J (Space23.mix X Y c) t j =
      e A.J X t j + c * e A.J Y t j := by
    rw [ae_all_iff]
    intro j
    filter_upwards [Part06.eis_reg A j] with t ht
    exact Space23.linear c (hx.test _ ht.1 ht.2) (hy.test _ ht.1 ht.2)
  simp_rw [a]
  refine congrArg (fun z : ℝ => _ + 1/(4*Real.pi) * z) ?_
  exact integral_congr_ae (b.mono fun t ht =>
    Finset.sum_congr rfl fun j _ => by rw [ht j])

#print axioms mix_le

end Lemma06
end R36
end GoldbachBelowTwo.Hydra051.Independent
