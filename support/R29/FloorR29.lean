import GeoR29
import Z29U01
import Z29U04
import Z29U05
import Z29U06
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
namespace R29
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
namespace FloorR29
open GeoR29 PlaneR28

theorem ordered : GeoR29.left ≤ GeoR29.right := by norm_num [GeoR29.left,GeoR29.right]
theorem bpos (x : ℝ) (hx : x ∈ GeoR29.arc) : 0 < GeoR29.base x := Lemma01.bot_pos x hx
theorem zpos {Y : ℝ} (hY : 1 ≤ Y) (x : ℝ) (hx : x ∈ GeoR29.arc) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (GeoR29.z Y x t).im := by
  have h : GeoR29.base x ≤ Y := (Lemma01.bot_le_one x).trans hY
  have hp := add_pos_of_pos_of_nonneg (bpos x hx) (mul_nonneg (sub_nonneg.mpr h) ht.1)
  simpa only [GeoR29.z,D18.xy, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add, GeoR29.y] using hp

theorem spread (X W : ℂ → ℂ) (Y : ℝ) :
    piece (fun v => dir 1 X v + dir Complex.I W v) Y =
      ∫ x in GeoR29.left..GeoR29.right, ∫ t in (0:ℝ)..1, sideX X Y x t + capT X W Y x t := by
  apply intervalIntegral.integral_congr
  intro x _
  simp_rw [GeoR29.add]
  exact (Lemma04.stretch (fun u => dir 1 X (D18.xy x u) + dir Complex.I W (D18.xy x u))
    (GeoR29.base x) Y).symm
theorem refl (F G : ℂ → ℂ) (hF : ContDiffOn ℝ ∞ F D18.U) (hG : ContDiffOn ℝ ∞ G D18.U)
    (h : ∀ v : ℂ, 0 < v.im → F v = G (-v⁻¹)) (x : ℝ) (hx : x ∈ GeoR29.arc) :
    F (D18.xy x (GeoR29.base x)) = G (D18.xy (-x) (GeoR29.base x)) ∧
    fderiv ℝ F (D18.xy x (GeoR29.base x)) (D18.xy x (GeoR29.base x)) =
      - fderiv ℝ G (D18.xy (-x) (GeoR29.base x)) (D18.xy (-x) (GeoR29.base x)) := by
  have hp := bpos x hx
  have hc : x^2 + (GeoR29.base x)^2 = 1 := by
    have : GeoR29.base x ^ 2 = 1-x^2 := Lemma01.bot_sq x hx
    linarith
  have s := Lemma05.reflect x _ hp hc
  refine ⟨?_,Lemma06.radial_sym F G hF hG h x _ hp hc s (Lemma05.reflect_der x _ hp hc)⟩
  rw [h _ (by simpa [D18.xy] using hp)]
  exact congrArg G s
#print axioms zpos
#print axioms refl
#print axioms spread
end FloorR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
