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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open Paper39 WitnessMove P39

/-- Expand a squared norm sum in the Gram matrix of the normalized columns. -/
private theorem column_energy {ι : Type} [Fintype ι] (X : ℕ → ι → ℂ)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    ((∑ j, ‖∑ n ∈ s, a n * X n j‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ s, ∑ n ∈ s, conj (a h) * a n * H11.pairing (X h) (X n) := by
  have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  simp only [Complex.ofReal_sum, sq, map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [H11.pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

theorem independent_hol (D D' : Original.Bases) :
    R28.Lemma42.hol128 D = R28.Lemma42.hol128 D' := by
  funext q inst K N a
  unfold R28.Lemma42.hol128
  refine Finset.sum_congr rfl fun k hk => ?_
  apply congrArg (fun y : ℝ => ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) * y)
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hk
  let w : Weights false := ⟨k, he, (Finset.mem_Icc.mp hr).1, rfl⟩
  have e : (∑ j, ‖∑ n ∈ dyadic N, a n * H11.col (D.atQ q).H 1 w n j‖ ^ 2) =
      ∑ j, ‖∑ n ∈ dyadic N, a n * H11.col (D'.atQ q).H 1 w n j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [column_energy, column_energy]
    simp only [M05.kernel (D.atQ q).area (D'.atQ q).area]
  simpa only [H11.col, H11.scale, P39.slashCoeff, w, mul_assoc] using e

theorem independent_third (D D' : Original.Bases) :
    R28.Lemma44.ThirdInfinity (R18.Exchange.canonical D) ↔
      R28.Lemma44.ThirdInfinity (R18.Exchange.canonical D') := by
  have transfer (A B : R18.Exchange.Forms) (h : R28.Lemma44.ThirdInfinity A) :
      R28.Lemma44.ThirdInfinity B := by
    intro ε hε
    obtain ⟨C, hC, bound⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    intro q _ T hT n hn
    exact (R18.Exchange.topa_eq B A q T hn).trans_le (bound q T hT n hn)
  exact ⟨transfer _ _, transfer _ _⟩

theorem independent_bhm (D D' : Original.Bases) (q : ℕ) [NeZero q] :
    R18.Exchange.bhm (D.atQ q).H = R18.Exchange.bhm (D'.atQ q).H := by
  funext T m
  cases m with
  | zero => simp [R18.Exchange.bhm]
  | succ m =>
    exact R18.Exchange.bhm_eq (R18.Exchange.canonical D) (R18.Exchange.canonical D')
      q T (Nat.succ_pos m)

#print axioms independent_hol
#print axioms independent_third
#print axioms independent_bhm

end Lemma20
end R37
end GoldbachBelowTwo.Hydra051.Independent
