import ModesR42
import HoloR42
import Z42U09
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
namespace DuoR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R28.Lemma42 R28.Lemma44
variable {n : ℕ}

def mode (D : Original.Bases) (q : ℕ) [NeZero q] (i n : ℕ) : ℂ :=
  ModesR42.coeff ((D q).form i) 1 (spec ((D q).ev i)) false n

theorem mode_eq (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) (hn : 0 < n) :
    mode D q i n = (D.atQ q).S.F.rhoW i 1 n := by
  rw [Lemma09.match_rho D q i n (by exact_mod_cast hn.ne')]
  exact ModesR42.disc (D q) i false false hn

def holSum (D : Original.Bases) : MomentDI := fun q _ K N a ↦
  let H := (D.atQ q).H
  ∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
    ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
    ∑ j : Fin (H.dim k),
      ‖∑ n ∈ dyadic N, a n * (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
        HoloR42.raw q false H k j n‖^2

def maaSum (D : Original.Bases) : MomentDI := fun q _ K N a ↦
  ∑ i ∈ windowDI D q K, ‖∑ n ∈ dyadic N, a n *
    (mode D q i n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((D q).ev i))).re

theorem hol_eq (D : Original.Bases) : holSum D = hol128 D := by
  funext q inst K N a
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hk
  have h2 := (Finset.mem_Icc.mp hm).1
  simp only [HoloR42.raw_eq false he h2 (D.atQ q).area]
  rfl

theorem maa_eq (D : Original.Bases) : maaSum D = maass129 D := by
  funext q inst K N a
  apply Finset.sum_congr rfl
  intro i _
  have he (n : ℕ) : mode D q i n * (2 * (Real.sqrt (n:ℝ) : ℂ)) =
      (D.atQ q).S.F.rhoW i 1 n * (2 * (Real.sqrt (n:ℝ) : ℂ)) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · rw [mode_eq D q i hn]
  simp_rw [he]

def Hol : Prop := ∃ D : Original.Bases, EstimateDI (holSum D)
def Maa : Prop := ∃ D : Original.Bases, EstimateDI (maaSum D)

theorem hol_iff : Hol ↔ SixR37.Hol := by simp only [Hol,SixR37.Hol,hol_eq]
theorem maa_iff : Maa ↔ SixR37.Maa := by simp only [Maa,SixR37.Maa,maa_eq]

#print axioms mode_eq
#print axioms hol_iff
#print axioms maa_iff
end DuoR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
