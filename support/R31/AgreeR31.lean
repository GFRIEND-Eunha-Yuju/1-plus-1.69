import HeightR31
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
namespace AgreeR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR31
variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
def raw (S : Set ℝ) (z : ℍ) := ∫ t in S, SpectrumR25.mode A.J b t z

include c
theorem integrals (hs : Band S) (hb : SpectrumR25.Sq S b) :
    ∀ᵐ z ∂areaAt q, ∀ j, IntegrableOn (fun t => b t j * A.J.E j z (spectral t)) S := by
  exact R30.Lemma24.integrals_of_columns A b hs hb c.cover
    (c.match_on S hs) (c.columns S hs)

theorem summable (hs : Band S) (hb : SpectrumR25.Sq S b) :
    ∀ᵐ z ∂areaAt q, IntegrableOn (fun t => SpectrumR25.mode A.J b t z) S := by
  filter_upwards [integrals c b hs hb] with z hz
  exact integrable_finsetSum Finset.univ (f := fun j t => b t j * A.J.E j z (spectral t))
    (fun j _ => hz j)

theorem agree (hs : Band S) (hb : SpectrumR25.Sq S b) :
    ∀ᵐ z ∂areaAt q, ∀ᶠ N in atTop, Y c b S N z = raw b S z := by
  let := PrincipalR26.finite hs.seg
  have eq (j : A.J.ι) := WideR26.Lemma23.area_agree (areaAt q) (volume.restrict S)
    (fun t z => A.J.E j z (spectral t)) (fun N => c.U N j) c.D c.cover
    (fun N => c.match_on S hs N j) (fun t => b t j)
  filter_upwards [ae_all_iff.mpr eq, integrals c b hs hb] with z hz hi
  filter_upwards [eventually_all.mpr hz] with N hn
  unfold raw SpectrumR25.mode
  rw [integral_finsetSum Finset.univ (f := fun j t => b t j * A.J.E j z (spectral t))
      (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => hn j

#print axioms integrals
#print axioms summable
#print axioms agree
end AgreeR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
