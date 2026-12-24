import CuspPatch24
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
namespace R25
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

namespace Lemma18

theorem good_conj {q : ℕ} [NeZero q] {X : ℍ → ℂ}
    (hx : Space23.Good q X) (hk : Small24.Small q X) :
    Space23.Good q (fun z => conj (X z)) ∧ Small24.Small q (fun z => conj (X z)) := by
  have hm : Measurable (fun z => conj (X z)) :=
    Complex.continuous_conj.measurable.comp hx.meas
  refine ⟨⟨hm, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro γ hγ z
    exact congrArg (fun w : ℂ => conj w) (hx.inv γ hγ z)
  · exact hx.two.of_le hm.aestronglyMeasurable
      (ae_of_all _ fun z => (Complex.norm_conj (X z)).le)
  · rw [integral_conj, hx.mean, map_zero]
  · intro f hf hi
    have ht := hx.test (fun z => conj (f z)) (Complex.continuous_conj.comp hf)
      (fun γ hγ z => congrArg (fun w : ℂ => conj w) (hi γ hγ z))
    unfold Space23.dual at ht ⊢
    refine ht.mono (hf.measurable.mul
      (Complex.continuous_conj.measurable.comp hm)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simp only [norm_mul, Complex.norm_conj, le_refl]
  · obtain ⟨M, hM⟩ := hk.1
    exact ⟨M, fun z => by rw [Complex.norm_conj]; exact hM z⟩
  · obtain ⟨K, hK, h⟩ := hk.2
    exact ⟨K, hK, fun z hz => h z (fun e => hz (by simp only [e, map_zero]))⟩

theorem same_mass (q : ℕ) (X : ℍ → ℂ) :
    Parse23.mass q (fun z => conj (X z)) = Parse23.mass q X := by
  simp only [Parse23.mass, Complex.norm_conj]

#print axioms good_conj
#print axioms same_mass

end Lemma18
end R25
end GoldbachBelowTwo.Hydra051.Independent
