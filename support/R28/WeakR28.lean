import Z28U45
import Z28U46
import Z28U47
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
namespace WeakR28
open PlaneR28
def Nice (χ : ℂ → ℂ) := ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D18.U
def up (f : ℍ → ℂ) := f ∘ UpperHalfPlane.ofComplex
def one (F G : ℂ → ℂ) (v z : ℂ) := F z * conj (dir v G z) - dir v F z * conj (G z)
def flux (χ : ℂ → ℂ) (f g : ℍ → ℂ) :=
  -(∫ z : ℂ, one (up f) (up g) 1 z * dir 1 χ z +
               one (up f) (up g) Complex.I z * dir Complex.I χ z)
theorem compact (χ : ℂ → ℂ) (ht : Nice χ) (f g : ℍ → ℂ) {a b : ℝ}
    (hf : SmoothEigen a (up f)) (hg : SmoothEigen b (up g)) :
    flux χ f g = ((a:ℂ)-(b:ℂ)) * ∫ w : ℍ, (f w * conj (g w)) * χ w := by
  have e := Lemma46.weak_planar (one (up f) (up g) 1) (one (up f) (up g) Complex.I)
    χ (Lemma45.current_sm _ _ hf.sm hg.sm _) (Lemma45.current_sm _ _ hf.sm hg.sm _)
    ht.1 ht.2.1 ht.2.2
  unfold flux
  rw [e,neg_neg,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro w
  have hw : (w : ℂ) ∈ D18.U := w.im_pos
  dsimp only
  unfold one
  rw [Lemma45.current_der _ _ hf.sm hg.sm 1 _ hw, Lemma45.current_der _ _ hf.sm hg.sm Complex.I _ hw,
    ← mul_assoc,Lemma47.div_eq _ _ a b hf hg w,mul_assoc]
  simp only [up, Function.comp_apply,UpperHalfPlane.ofComplex_apply]
#print axioms compact
end WeakR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
