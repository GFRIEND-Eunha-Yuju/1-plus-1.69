import WindowR31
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
namespace ExtendR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR31 WindowR31
variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
include c
theorem diff_cost (hs : SpectrumR25.segment S) (hb : SpectrumR25.Sq S b) (m n : ℕ) (hmn : m ≤ n) :
    (∫ z, ‖SpectrumR25.wave A.J b (R26.Lemma10.J S n) z - SpectrumR25.wave A.J b (R26.Lemma10.J S m) z‖^2 ∂areaAt q)
    ≤ SpectrumR25.factor * ∫ t in S \ R26.Lemma10.J S m, SpectrumR25.energy b t := by
  have hd := WindowR31.diff hs n m
  have hd' : R26.Lemma10.J S n \ R26.Lemma10.J S m ⊆ S :=
    sdiff_subset.trans (R26.Lemma10.J_subset S n)
  have E := (PassR31.pass c b hd (SpectrumR25.sq_sub hb hd')).2.1
  refine le_trans (le_of_eq (Eq.trans ?_ E)) ?_
  · apply integral_congr_ae
    filter_upwards [diff_eq c b hs hb m n hmn] with z hz
    rw [hz]
  · apply mul_le_mul_of_nonneg_left _ SpectrumR25.pos.le
    refine setIntegral_mono_set ((BisectR25.integrable_energy hb).mono_set sdiff_subset) ?_ ?_
    · exact Eventually.of_forall fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
    · exact Eventually.of_forall fun t ht => ⟨hd' ht, ht.2⟩

theorem orthogonal : SpectrumR25.Orthogonal A true := by
  constructor
  intro b S hs hp hb
  have hx := SpectralR31.summable c b hs hp hb
  let F (N : ℕ) := SpectrumR25.wave A.J b (R26.Lemma10.J S N)
  have hN (N : ℕ) := PassR31.pass c b (band hs N) (SpectrumR25.sq_sub hb (R26.Lemma10.J_subset S N))
  have hF (N : ℕ) : MemLp (F N) 2 (areaAt q) := (hN N).1
  have hi := BisectR25.integrable_energy hb
  have htail := (R26.Lemma10.tail S hs.1 hp _ hi).const_mul SpectrumR25.factor
  rw [mul_zero] at htail
  have hc := R26.Lemma06.cauchy_of_tail F hF _ htail (diff_cost c b hs hb)
  obtain ⟨hw,hl⟩ := R26.Lemma05.section_limit F _ hF hc (ae_lim c b hs hp hb)
  refine ⟨hx, hw, tendsto_nhds_unique (NormLimitR26.norm_limit hw hF hl) ?_, fun i => ?_⟩
  · refine ((lim hs hp _ hi).const_mul SpectrumR25.factor).congr' ?_
    exact Eventually.of_forall fun N => (hN N).2.1.symm
  · exact R26.Lemma09.orth_limit hw (R25.Lemma07.cusp_L2 A.C i) hF hl
      (Eventually.of_forall fun N => (hN N).2.2 i)

#print axioms diff_cost
#print axioms orthogonal
end ExtendR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
