import Z37U02
import Z37U03
import Z37U04
import Z37U05
import Z37U06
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
namespace R37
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
namespace ProjectR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.CuspR25
/-- Best approximation by any finite linear combination in the given basis. -/
theorem finite (C : Spatial.CuspBasis q) (hx : MemLp X 2 (areaAt q))
    (M : ℕ) (a : ℕ → ℂ) :
    Parse23.mass q X - (∑ i ∈ Finset.range M, ‖d C X i‖^2) ≤
    ∫ z, ‖SpectrumR25.disc C a M z - X z‖^2 ∂areaAt q := by
  obtain ⟨hm,hg⟩ := R25.Lemma07.cusp_gram C M a
  unfold SpectrumR25.disc
  rw [R25.Lemma01.diff_energy hx hm,hg,Lemma05.pair _ _ _ (Lemma02.basis C) X hx]
  have h := Lemma03.floor_sum (Finset.range M) a (d C X)
  unfold d Reading23.pairing at *
  unfold Parse23.mass
  linarith only [h]

/-- Comparison with every smooth cuspidal function, not just an eigenvector. -/
theorem compare (C : Spatial.CuspBasis q) (hx : MemLp X 2 (areaAt q))
    (hs : Summable (fun i => ‖d C X i‖ ^ 2)) (hy : Smooth q Y) :
    Parse23.mass q X - (∑' i, ‖d C X i‖^2) ≤ ∫ z, ‖Y z-X z‖^2 ∂areaAt q := by
  exact le_of_tendsto_of_tendsto' (hs.hasSum.tendsto_sum_nat.const_sub (Parse23.mass q X))
    (Lemma06.approx C hy X hx) (fun M => finite C hx M (BisectR25.left C Y))

variable {α : Type}
structure Ortho (q : ℕ) [NeZero q] (φ : α → ℍ → ℂ) : Prop where
  smooth : ∀ i, Smooth q (φ i)
  gram : ∀ i j, (∫ z, φ i z * conj (φ j z) ∂areaAt q) = if i = j then 1 else 0

def pairing (q : ℕ) (X Y : ℍ → ℂ) := ∫ z, Y z * conj (X z) ∂areaAt q

theorem external {φ : α → ℍ → ℂ} (h : Ortho q φ) (hx : MemLp X 2 (areaAt q))
    (s : Finset α) :
    (∫ z, ‖(∑ i ∈ s, conj (pairing q X (φ i)) * φ i z) - X z‖^2 ∂areaAt q) =
      Parse23.mass q X - ∑ i ∈ s, ‖pairing q X (φ i)‖^2 := by
  let b := fun i => pairing q X (φ i)
  obtain ⟨hm,hg⟩ := Lemma04.gram s φ (fun i => conj (b i)) h.smooth h.gram
  change (∫ z, ‖(∑ i ∈ s, conj (b i) * φ i z) - X z‖^2 ∂areaAt q) =
      Parse23.mass q X - ∑ i ∈ s, ‖b i‖^2
  rw [R25.Lemma01.diff_energy hx hm,hg,Lemma05.pair _ _ _ h.smooth X hx]
  change (∑ i ∈ s, ‖conj (b i)‖^2) + Parse23.mass q X -
    2 * (∑ i ∈ s, conj (b i) * b i).re = _
  linarith only [Lemma03.floor_eq s b]

#print axioms finite
#print axioms compare
#print axioms external
end ProjectR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
