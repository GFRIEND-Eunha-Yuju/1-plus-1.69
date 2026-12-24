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
namespace BandGramR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR31
variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)

theorem splitY (hs : Band S) (hb : SpectrumR25.Sq S b) (N M : ℕ) :
    (∫ z, Y c b S N z * conj (Y c b S M z) ∂areaAt q) =
      ∑ j, ∑ k, ∫ z, C c b S N j z * conj (C c b S M k z) ∂areaAt q := by
  let F := fun j k z => C c b S N j z * conj (C c b S M k z)
  have hi (j k : A.J.ι) : Integrable (F j k) (areaAt q) :=
    (c_mem c b hs hb N j).integrable_mul (c_mem c b hs hb M k).star
  simp only [Y, map_sum]
  rw [show (fun z => (∑ j, C c b S N j z) * ∑ k, conj (C c b S M k z)) =
    (fun z => ∑ j, ∑ k, F j k z) from by
      funext z
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, F]]
  rw [integral_finsetSum Finset.univ (f := fun j z => ∑ k, F j k z)
    (fun j _ => integrable_finsetSum Finset.univ (f := F j) (fun k _ => hi j k))]
  exact Finset.sum_congr rfl fun j _ =>
    integral_finsetSum Finset.univ (f := F j) (fun k _ => hi j k)

theorem nestedY (hs : Band S) (hb : SpectrumR25.Sq S b) :
    ∀ᶠ M in atTop, ∀ N ≥ M, (∫ z, (Y c b S N z - Y c b S M z) *
      conj (Y c b S M z) ∂areaAt q) = 0 := by
  filter_upwards [c.identity S hs] with M hM
  intro N hn
  have hi (n : ℕ) : Integrable (fun z => Y c b S n z * conj (Y c b S M z)) (areaAt q) :=
    (y_mem c b hs hb n).integrable_mul (y_mem c b hs hb M).star
  simp_rw [sub_mul]
  rw [integral_sub (hi N) (hi M), sub_eq_zero, splitY c b hs hb, splitY c b hs hb]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have eq (n : ℕ) (h : n ≥ M) := ColumnR26.pair hs.seg (c.columns S hs n j)
    (c.columns S hs M k) (hb j) (hb k) (hM n h j k)
  exact (eq N hn).trans (eq M le_rfl).symm

theorem cuspY (hs : Band S) (hb : SpectrumR25.Sq S b) (i : ℕ) :
    ∀ᶠ N in atTop, (∫ z, A.C.form i z * conj (Y c b S N z) ∂areaAt q) = 0 := by
  filter_upwards [c.cusp S hs] with N hn
  have hC := R25.Lemma07.cusp_L2 A.C i
  let G := fun j z => A.C.form i z * conj (C c b S N j z)
  have hi (j : A.J.ι) : Integrable (G j) (areaAt q) :=
    hC.integrable_mul (c_mem c b hs hb N j).star
  simp only [Y, map_sum, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (f := G) (fun j _ => hi j)]
  exact Finset.sum_eq_zero fun j _ =>
    ColumnR26.orth hs.seg (c.columns S hs N j) (hb j) _ hC (hn i j)

#print axioms splitY
#print axioms nestedY
#print axioms cuspY
end BandGramR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
