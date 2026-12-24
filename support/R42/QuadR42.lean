import DuoR42
import Z42U08
import Z42U11
import Z42U12
import Z42U14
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
namespace QuadR42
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

open DuoR42

def mc (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ) :=
  ∑ j ∈ windowDI D q T,
    ‖(2 * (Real.sqrt n : ℂ)) * mode D q j n‖^2 /
      (Complex.cosh (Real.pi * spec ((D q).ev j))).re

def hc (q : ℕ) [NeZero q] (H : HolData) (T : ℝ) (n : ℕ) :=
  ∑ k ∈ (Finset.Icc 2 ⌊T⌋₊).filter Even, ∑ j : Fin (H.dim k),
    ((k - 1).factorial : ℝ) * ‖HoloR42.psi q false H k j n‖^2 * n

theorem mc_eq (D : Original.Bases) (q : ℕ) [NeZero q] {T : ℝ} (ht : 1 ≤ T) (hn : 0 < n) :
    mc D q T n =
      ∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
        ‖(2 * (Real.sqrt n : ℂ)) * (D.atQ q).S.F.rhoW j 1 n‖^2 /
          (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re := by
  simp only [mc, Lemma09.match_window D q T ht, Lemma09.match_t, mode_eq D q _ hn]

theorem hc_eq {H : HolData} (a : B2.AreaHol q H) (T : ℝ) (hn : 0 < n) :
    hc q H T n = R18.Exchange.topa H T n := by
  rw [← Lemma12.at_inf H T n hn]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hk
  have h2 := (Finset.mem_Icc.mp hm).1
  simp only [HoloR42.psi_eq false he h2 a _ hn]
  rfl

def First : Prop := ∃ D : Original.Bases,
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      mc D q T n ≤ M * reduced q n T ε

def Third : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      hc q (hol q) T n ≤ M * reduced q n T ε

theorem first_iff : First ↔ SixR37.First := by
  unfold First SixR37.First
  apply exists_congr
  intro D
  rw [Lemma11.uniform_maass D]
  constructor <;> intro h ε he <;> obtain ⟨M,hM,hm⟩ := h ε he <;>
    refine ⟨M,hM,?_⟩ <;> intro q inst T hT n hn
  · rw [← mc_eq D q hT hn]
    exact hm q T hT n hn
  · rw [mc_eq D q hT hn]
    exact hm q T hT n hn

theorem third_iff : Third ↔ SixR37.Third := by
  let A : R18.Exchange.Forms := ⟨hol,area⟩
  rw [← Lemma14.fixed A]
  constructor <;> intro h ε he <;> obtain ⟨M,hM,hm⟩ := h ε he <;>
    refine ⟨M,hM,?_⟩ <;> intro q inst T hT n hn
  · change R18.Exchange.topa (hol q) T n ≤ _
    rw [← hc_eq (area q) T hn]
    exact hm q T hT n hn
  · rw [hc_eq (area q) T hn]
    exact hm q T hT n hn

def Moment : Prop := ∃ D : Original.Bases,
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      4 * Real.pi * hc q (D.atQ q).H T n ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2 ∧
      mc D q T n / 4 ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2 * (n : ℝ) ^ (2 * (7/64) : ℝ)

theorem moment_iff : Moment ↔ SixR37.Moment := by
  unfold Moment SixR37.Moment R28.Lemma24.Shared215
  apply exists_congr
  intro D
  constructor <;> intro h ε he <;> obtain ⟨M,hM,hm⟩ := h ε he <;>
    refine ⟨M,hM,?_⟩ <;> intro q inst T hT n hn
  · have p := hm q T hT n hn
    rw [hc_eq (D.atQ q).area T hn, ← R18.Exchange.normalize (D.atQ q).H T hn,
      mc_eq D q hT hn,Lemma11.maass_sum,mul_div_cancel_left₀ _ (show (4:ℝ) ≠ 0 by norm_num)] at p
    exact p
  · rw [hc_eq (D.atQ q).area T hn, ← R18.Exchange.normalize (D.atQ q).H T hn,
      mc_eq D q hT hn,Lemma11.maass_sum,mul_div_cancel_left₀ _ (show (4:ℝ) ≠ 0 by norm_num)]
    exact hm q T hT n hn

def Gap : Prop := ∃ D : Original.Bases,
  ∀ (q : ℕ) [NeZero q] (i : ℕ), |(spec ((D q).ev i)).im| ≤ 7 / 64

theorem gap_iff : Gap ↔ SixR37.Gap :=
  exists_congr fun D => (Lemma08.gap_iff_abs_im D).symm

theorem combine (a : DuoR42.Hol) (b : DuoR42.Maa) (r : First) (u : Third) (m : Moment)
    (g : R7.GRH) (k : Gap) : ArticlesR28.Six :=
  SixR37.combine (hol_iff.mp a) (maa_iff.mp b) (first_iff.mp r) (third_iff.mp u)
    (moment_iff.mp m) g (gap_iff.mp k)

#print axioms first_iff
#print axioms third_iff
#print axioms moment_iff
#print axioms gap_iff
#print axioms combine
end QuadR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
