import Period21
import J14
import S29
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
namespace R21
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
namespace Series21
open Review208
variable {q : ℕ} [NeZero q]

theorem countable_gamma (q : ℕ) : Countable (GammaAt q) := by
  let f : GammaAt q → (Fin 2 → Fin 2 → ℤ) :=
    fun γ i j => (γ.property.choose) i j
  refine Function.Injective.countable (f := f) ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have e : ent x.val i j = ent y.val i j := by
    rw [x.property.choose_spec.1 i j,y.property.choose_spec.1 i j]
    exact congrArg (fun t : ℤ => (t:ℝ)) (congrFun (congrFun h i) j)
  exact e

theorem countable_cosets {σ : SL2R} (hσ : IsScalingMatrix q σ) :
    Countable (Cosets hσ) := by
  let := countable_gamma q
  exact Function.Injective.countable (f := fun x : Cosets hσ => x.out) (by
    intro x y he
    change x.out = y.out at he
    rw [← Quotient.out_eq x, ← Quotient.out_eq y,he])

theorem term_continuous {F : ℝ → ℂ} (hf : FoldPairs.test F) (n : ℕ) (b : Bool)
    (i : Cosets (Period21.valid (q := q) b)) :
    Continuous (Period21.term q n b F i) := by
  have hc := hf.1.continuous
  have hz : Continuous (Cosets21.point i) := continuous_const_smul _
  have hi := UpperHalfPlane.continuous_im.comp hz
  have hr := UpperHalfPlane.continuous_re.comp hz
  unfold Period21.term Period21.shape eAdd
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem measurable {F : ℝ → ℂ} (hf : FoldPairs.test F) (n : ℕ) (b : Bool) :
    Measurable (Period21.series q n b F) := by
  let : Countable (Cosets (Period21.valid (q := q) b)) := countable_cosets _
  exact Measurable.tsum (fun i => (term_continuous hf n b i).measurable)

theorem equivariant {γ : SL2R} (hγ : InGamma0 q γ) (n : ℕ) (b : Bool)
    (F : ℝ → ℂ) (z : ℍ) (i : Cosets (Period21.valid (q := q) b)) :
    Period21.term q n b F i (γ • z) =
      Period21.term q n b F (J14.rightCoset _ hγ i) z := by
  let v : GammaAt q := ⟨i.out.val * γ, inGamma0_mul i.out.property hγ⟩
  have e : Quotient.mk (parabolicRel (Period21.valid (q := q) b)) v =
      J14.rightCoset _ hγ i := by
    exact congrArg (J14.rightCoset _ hγ) (Quotient.out_eq i)
  have t := Cell29.G_eq_out (Period21.valid (q := q) b) (Period21.shape F n b)
    (Kuz.signed b n) z v _ e
  dsimp only [v] at t
  simp only [Period21.term,Cosets21.point,← mul_smul,mul_assoc]
  exact t

theorem invariant {γ : SL2R} (hγ : InGamma0 q γ) (n : ℕ) (b : Bool)
    (F : ℝ → ℂ) (z : ℍ) :
    Period21.series q n b F (γ • z) = Period21.series q n b F z := by
  unfold Period21.series
  exact (tsum_congr (equivariant hγ n b F z)).trans ((J14.rightCoset (Period21.valid (q := q) b) hγ).tsum_eq (fun i => Period21.term q n b F i z))
#print axioms countable_cosets
#print axioms measurable
#print axioms invariant
end Series21
end R21
end GoldbachBelowTwo.Hydra051.Independent
