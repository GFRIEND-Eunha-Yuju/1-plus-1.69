import OrderedR44
import Z44U09
import Z44U20
import CommonR43
import Operator10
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
namespace R44
open R43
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
namespace PointR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open RawR44 OrderedR44
variable (A : RawR44.Atlas) (W : RawR44.Count A) (k : RawR44.Gap A)

def maa (A : RawR44.Atlas) (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ) : ℝ :=
  ∑' i : (A q).ι, if ‖spec ((A q).lam i)‖ ≤ T then
    (n:ℝ) * ‖RawR44.rho (A q) i false false n‖^2 /
      (Complex.cosh (Real.pi * spec ((A q).lam i))).re else 0

def regular (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 2 ⌊T⌋₊).filter Even, ∑ i : Fin ((FixedR33.hol q).dim j),
    ((j - 1).factorial : ℝ) * ‖HoloR42.psi q false (FixedR33.hol q) j i n‖^2 * n

def L27 (F : ∀ q : ℕ, [NeZero q] → ℝ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      F q T n ≤ M * (T^2 + ((q:ℝ)*n*T)^ε * Real.sqrt (q.gcd n) * (Real.sqrt n / q))

def BHM (A : RawR44.Atlas) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      R18.Exchange.bhm (FixedR33.hol q) ⌊T⌋₊ n ≤ C * ((q : ℝ) * T * n)^ε * T^2 ∧
      maa A q T n ≤ C * ((q : ℝ) * T * n)^ε * T^2 * (n:ℝ)^(2*(7/64) : ℝ)

theorem mc_eq (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ) :
    QuadR42.mc (OrderedR44.bases A W k) q T n = 4 * maa A q T n := by
  rw [Lemma20.mc_eq]
  apply congrArg (fun x:ℝ => 4*x)
  exact OrderedR44.finite_window A W k q T (fun i =>
    (n:ℝ) * ‖RawR44.rho (A q) i false false n‖^2 /
      (Complex.cosh (Real.pi * spec ((A q).lam i))).re)

theorem hc_eq (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) (hn : 0 < n) :
    QuadR42.hc q (D.atQ q).H T n = regular q T n :=
  Lemma09.hc_eq _ _ (D.atQ q).area (area q) T hn

theorem pointM (r : L27 (maa A)) : FamilyR43.PointM (OrderedR44.bases A W k) := by
  intro ε he
  obtain ⟨C,hC,v⟩ := r ε he
  refine ⟨4*C,by positivity,?_⟩
  intro q inst T ht n hn
  rw [mc_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (v q T ht n hn) (by norm_num : (0:ℝ) ≤ 4)

theorem pointH (D : Original.Bases) (u : L27 regular) : FamilyR43.PointH D := by
  intro ε he
  obtain ⟨C,hC,v⟩ := u ε he
  refine ⟨C,hC,?_⟩
  intro q inst T ht n hn
  rw [hc_eq D q T hn]
  exact v q T ht n hn

theorem moments (m : BHM A) : FamilyR43.Moments (OrderedR44.bases A W k) := by
  intro ε he
  obtain ⟨C,hC,v⟩ := m ε he
  refine ⟨C,hC,?_⟩
  intro q inst T ht n hn
  have h := v q T ht n hn
  rw [R18.Exchange.normalize (FixedR33.hol q) T hn,← QuadR42.hc_eq (area q) T hn] at h
  rw [mc_eq, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0), hc_eq _ q T hn]
  exact h

#print axioms mc_eq
#print axioms hc_eq
#print axioms pointM
#print axioms pointH
#print axioms moments
end PointR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
