import PublishedR39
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
namespace R40
open R39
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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem orth_series {q : ℕ} [NeZero q] {A : Frame q true} {o : Bool}
    (ho : SpectrumR25.Orthogonal A o) (G : ℍ → ℂ) (hg : MemLp G 2 (areaAt q))
    (hd : ∀ i, (∫ z, A.C.form i z * conj (G z) ∂areaAt q) = 0)
    (a : ℕ → ℂ) (N : ℕ) (b : ℝ → A.J.ι → ℂ) {S : Set ℝ}
    (hs : SpectrumR25.segment S) (ht : S ⊆ SpectrumR25.side o) (hb : SpectrumR25.Sq S b)
    (hw : (∫ z, SpectrumR25.wave A.J b S z * conj (G z) ∂areaAt q) = 0) :
    (∫ z, SpectrumR25.series A a N b S z * conj (G z) ∂areaAt q) = 0 := by
  obtain ⟨idisc, hdisc⟩ := R25.Lemma08.positive_pair (areaAt q) G A.C.form
    (fun _ => 0) a N (fun i => (R25.Lemma07.cusp_L2 A.C i).integrable_mul hg.star) hd
  have iw : Integrable (fun z => SpectrumR25.wave A.J b S z * conj (G z)) (areaAt q) :=
    (ho.packet b S hs ht hb).2.1.integrable_mul hg.star
  simp only [SpectrumR25.series, SpectrumR25.disc, add_mul]
  rw [integral_add idisc iw, hdisc, hw]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]

#print axioms orth_series

theorem orth_limit {q : ℕ} [NeZero q] (P : ℕ → ℍ → ℂ) (p : Lp ℂ 2 (areaAt q))
    (hp : LimitR38.Converges q P p) (G : ℍ → ℂ) (hg : MemLp G 2 (areaAt q))
    (h : ∀ n, (∫ z, P n z * conj (G z) ∂areaAt q) = 0) :
    (∫ z, p z * conj (G z) ∂areaAt q) = 0 := by
  obtain ⟨hP, ht⟩ := hp
  exact tendsto_nhds_unique (R38.Lemma12.paired P hP p ht G hg)
    ((tendsto_const_nhds (x := (0 : ℂ))).congr' (Eventually.of_forall fun n => (h n).symm))

#print axioms orth_limit

end Lemma11
end R40
end GoldbachBelowTwo.Hydra051.Independent
