import Z43U14
import Z43U15
import Z43U16
import SelectedR42
import PhaseR42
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
namespace R43
open R42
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
namespace MomentR43
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Sampling R11.Moves
variable {h n : ℕ} {b : Bool} {f g : ℝ → ℂ}

open R28.Lemma42 R28.Lemma44 R42.QuadR42 R42.DuoR42

def Far (q n : ℕ) (T z : ℝ) : Prop :=
  q * T^2 * z < Real.sqrt (q.gcd n) * Real.sqrt n

def power (n : ℕ) := (n : ℝ)^(2*(7/64) : ℝ)

def Tail : Prop := ∃ D : Original.Bases,
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      (Far q n T 1 →
        4 * Real.pi * hc q (D.atQ q).H T n ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2) ∧
      (Far q n T (power n) →
        mc D q T n / 4 ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2 * power n)

theorem restrict (a : QuadR42.Moment) : Tail := by
  obtain ⟨D,h⟩ := a
  refine ⟨D,?_⟩
  intro ε he
  obtain ⟨C,c,v⟩ := h ε he
  exact ⟨C,c,fun q _ T ht n hn => ⟨fun _ => (v q T ht n hn).1,fun _ => (v q T ht n hn).2⟩⟩

theorem recover (r : QuadR42.First) (u : QuadR42.Third) (a : Tail) : QuadR42.Moment := by
  obtain ⟨D,h⟩ := a
  refine ⟨D,?_⟩
  intro ε he
  obtain ⟨C,c,v⟩ := h ε he
  obtain ⟨A,x,w⟩ := Lemma15.mc_on r D ε he
  obtain ⟨B,y,z⟩ := Lemma16.hol_on u D ε he
  let L := C + A + 8 * Real.pi * B
  have p := Real.pi_pos
  have cL : C ≤ L := by unfold L; nlinarith
  have aL : A / 2 ≤ L := by unfold L; nlinarith
  have bL : 8 * Real.pi * B ≤ L := by unfold L; linarith
  refine ⟨L,c.trans_le cL,?_⟩
  intro q inst T ht n hn
  have t0 : 0 ≤ T := by linarith
  have pe : 0 ≤ ((q : ℝ) * T * n) ^ ε := by positivity
  have pw : 1 ≤ power n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have mono {U : ℝ} (le : U ≤ L) : U * ((q:ℝ) * T * n)^ε * T^2 ≤
      L * ((q:ℝ) * T * n)^ε * T^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le pe) (sq_nonneg T)
  obtain ⟨ih,im⟩ := v q T ht n hn
  constructor
  · by_cases e : Far q n T 1
    · exact (ih e).trans (mono cL)
    · have sm := Lemma14.bhm_low hn ht he 1 le_rfl (le_of_not_gt e)
      calc
        _ ≤ 4 * Real.pi * (B * (2 * (((q:ℝ)*T*n)^ε*T^2*1))) :=
          mul_le_mul_of_nonneg_left ((z q T ht n hn).trans
            (mul_le_mul_of_nonneg_left sm y.le)) (by positivity)
        _ = 8 * Real.pi * B * ((q:ℝ)*T*n)^ε*T^2 := by ring
        _ ≤ _ := mono bL
  · change mc D q T n / 4 ≤ L * ((q:ℝ)*T*n)^ε*T^2 * power n
    by_cases e : Far q n T (power n)
    · exact (im e).trans (mul_le_mul_of_nonneg_right (mono cL) (zero_le_one.trans pw))
    · have sm := Lemma14.bhm_low hn ht he (power n) pw (le_of_not_gt e)
      calc
        _ ≤ (A * (2 * (((q:ℝ)*T*n)^ε*T^2 * power n))) / 4 :=
          div_le_div_of_nonneg_right ((w q T ht n hn).trans
            (mul_le_mul_of_nonneg_left sm x.le)) (by norm_num)
        _ = A / 2 * ((q:ℝ)*T*n)^ε*T^2 * power n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mono aL) (zero_le_one.trans pw)

theorem iff_full (r : QuadR42.First) (u : QuadR42.Third) : Tail ↔ QuadR42.Moment :=
  ⟨recover r u,restrict⟩

#print axioms iff_full
end MomentR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
