import Z28U26
import Z28U27
import Z28U28
import Z28U29
import Z28U30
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
namespace R28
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
namespace NormalR28
open SeriesR28 Lemma26
variable {c : Coef} (h : Rapid c) (t : ℝ) (j : ℕ)
include h
theorem abs_sum (z : ℂ) (hz : 0 < z.im) : Summable (fun m => atom c t j m z) := by
  obtain ⟨v, hv, he⟩ := Lemma27.major h t j (mul_pos Real.pi_pos (half_pos hz))
  exact hv.of_norm_bounded fun m => he m z (mul_lt_mul_of_pos_left (half_lt_self hz) Real.pi_pos)

theorem der (z : ℂ) (hz : 0 < z.im) :
    HasFDerivAt (total c t j)
      (form (total (cx c) t j z) (total (cy c) t (j+1) z)) z := by
  let a := z.im / 2
  have ha : 0 < a := half_pos hz
  have hb := mul_pos Real.pi_pos ha
  let S := {w : ℂ | a < w.im}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected S := (convex_halfSpace_gt Complex.imCLM.isLinear a).isPreconnected
  have hs : z ∈ S := half_lt_self hz
  obtain ⟨v, hv, av⟩ := Lemma27.major (rapid_cx h) t j hb
  obtain ⟨u, hu, au⟩ := Lemma27.major (rapid_cy h) t (j+1) hb
  let D (m : ℤ) (w : ℂ) := form (atom (cx c) t j m w) (atom (cy c) t (j+1) m w)
  have e : (∑' m, D m z) = form (total (cx c) t j z) (total (cy c) t (j+1) z) :=
    Lemma29.sum_form (abs_sum (rapid_cx h) t j z hz) (abs_sum (rapid_cy h) t (j+1) z hz)
  rw [← e]
  refine hasFDerivAt_tsum_of_isPreconnected (f := atom c t j) (f' := D)
    (hv.add hu) ho hc (fun m w hw => Lemma28.atom_der h t j m w (ha.trans hw))
    ?_ hs (abs_sum h t j z hz) hs
  intro m w hw
  have hh := mul_lt_mul_of_pos_left (show a < w.im from hw) Real.pi_pos
  exact (Lemma29.norm_form _ _).trans (add_le_add (av m w hh) (au m w hh))

theorem smooth : good (total c t j) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing c j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (der h t j z hz).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen D18.openU]
    refine ⟨fun z hz => (der h t j z hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (Lemma29.smooth_form (ih (rapid_cx h) j) (ih (rapid_cy h) (j+1))).congr
      (fun z hz => (der h t j z hz).fderiv)

theorem smooth_profile : good (profile c t) :=
  ContDiffOn.mul Lemma30.root_smooth (smooth h t 0)
#print axioms der
#print axioms smooth_profile
end NormalR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
