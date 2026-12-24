import GermR42
import ModesR42
import Z42U06
import Z42U07
import PairedR41
import PublishedR40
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
namespace R42
open R41
open R40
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
namespace SpaceR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open GermR42 ModesR42
def value (D : SeriesData q) (j : D.ι) (t : ℝ) (z : ℍ) :=
  regular (D.E j z) t

theorem align (D : SeriesData q) :
    ∃ e : D.ι ≃ (incident q).ι,
       ∀ j t z, value D j t z = (incident q).E (e j) z (spectral t) := by
  obtain ⟨e,he⟩ := axis D
  obtain ⟨a,ha⟩ := Lemma07.canonical_e (q:=q)
  exact ⟨e.trans a,fun j t z => (he j z t).trans (by
    rw [Equiv.trans_apply,(ha (e j)).1])⟩

def line (D : SeriesData q) (t : ℝ) (j : D.ι) (w b : Bool) (n : ℕ) :=
  coeff (value D j t) (TwoCusps.chart q w) t b n

theorem spatial (D : SeriesData q) : ∃ e : D.ι ≃ (incident q).ι,
    ∀ᵐ t : ℝ, ∀ j,
      Independent.Fourier t (value D j t) ((incident q).X t (e j)) ∧
      Independent.Fourier t (fun z => value D j t (fricke q (NeZero.pos q) • z))
        ((incident q).Y t (e j)) ∧
      ∀ w b n, 0 < n →
        line D t j w b n = (if w then (incident q).Y else (incident q).X)
           t (e j) (Kuz.signed b n) := by
  obtain ⟨e,he⟩ := align D
  refine ⟨e, ?_⟩
  have hall := ae_all_iff.mpr (incident q).coeff
  filter_upwards [hall, ModesR42.common (incident q)] with t ht hc
  intro j
  have hx : value D j t = fun z => (incident q).E (e j) z (spectral t) := funext (he j t)
  refine ⟨hx.symm ▸ (ht (e j)).2.1,?_,?_⟩
  · rw [hx]
    exact (ht (e j)).2.2
  · intro w b n hn
    unfold line
    rw [hx]
    exact hc (e j) w b n hn

theorem universal (D : SeriesData q) : ∃ e : D.ι ≃ IndexB q,
    ∀ᵐ t : ℝ, ∀ j w b n, 0 < n →
      line D t j w b n = (if w then frickeRows (infinityW q) else infinityW q)
        t (e j) (Kuz.signed b n) := by
  obtain ⟨e,he⟩ := spatial D
  obtain ⟨a,ha⟩ := Lemma06.canonical (incident q)
  refine ⟨e.trans a,?_⟩
  filter_upwards [he,ha] with t ht h
  intro j w b n hn
  rw [(ht j).2.2 w b n hn]
  have h0 : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed,hn.ne']
  cases w
  · exact (h (e j) _ h0).1
  · exact (h (e j) _ h0).2

#print axioms align
#print axioms spatial
#print axioms universal

end SpaceR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
