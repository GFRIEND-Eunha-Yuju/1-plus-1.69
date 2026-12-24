import Q12
import Functional19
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
namespace R19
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
namespace Assembly19

open Functional19 Grid19
variable {S G : Tests → ℂ} {A : ℝ} {R : Tests → ℕ → ℂ} {weight : ℕ → ℂ}
variable {f : Tests}

/-- A finite cardinal expansion plus a smooth multiple of the reciprocal
phase difference. Only finitely many summands meet the support of f. -/
theorem decompose (hA : 0 < A) (hf : FoldPairs.test f) :
    ∃ (I : Finset ℕ) (g : Tests), FoldPairs.test g ∧ (∀ i ∈ I, 0 < i) ∧
      f = twist A g + ∑ j ∈ I, f (A/(j:ℝ)) • pulse hA j := by
  obtain ⟨I,e⟩ := restricted hA hf
  obtain ⟨t,z⟩ := Q12.interpolate (fun j => A / (j:ℝ)) (pulse hA)
    (fun _ hj => test_pulse hA hj) (fun _ hi _ hj => delta hA hj hi) hf I e
  obtain ⟨g,c,_,eq⟩ := (ideal hA t).mp z
  exact ⟨I,g,c,fun i hi => ((e i).mp hi).1,sub_eq_iff_eq_add.mp eq⟩

theorem uniqueness (hA : 0 < A) (s : Lin S) (g : Lin G)
    (a : Period A S) (b : Period A G)
    (e : ∀ j, 0 < j → S (pulse hA j) = G (pulse hA j))
    (hf : FoldPairs.test f) : S f = G f := by
  obtain ⟨I,v,c,p,r⟩ := decompose hA hf
  let F (j : ℕ) := f (A/(j:ℝ)) • pulse hA j
  have t : ∀ j ∈ I, FoldPairs.test (F j) :=
    fun j hj => Q05.test_smul _ (test_pulse hA (p j hj))
  have u := Q05.test_sum I F t
  have eq : S (∑ j ∈ I, F j) = G (∑ j ∈ I, F j) := by
    rw [s.sum I F t,g.sum I F t]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := test_pulse hA (p j hj)
    unfold F
    rw [s.mul _ h,g.mul _ h,e j (p j hj)]
  change f = twist A v + ∑ j ∈ I, F j at r
  exact calc
    _ = S (twist A v + ∑ j ∈ I, F j) := congrArg S r
    _ = G (twist A v + ∑ j ∈ I, F j) := by
      rw [s.add (twist_test A c) u, g.add (twist_test A c) u,
        s.annihilate a c, g.annihilate b c, eq]
    _ = _ := congrArg G r.symm

theorem criterion (hA : 0 < A) (s : Lin S) (g : Lin G)
    (t : ∀ f, FoldPairs.test f → Tendsto (R f) atTop (𝓝 (S f)))
    (b : Period A G) (w : ∀ j, 0 < j → G (pulse hA j) = weight j) :
    Probes hA R weight ↔ ∀ f, FoldPairs.test f → G f = S f := by
  constructor
  · rintro ⟨y,e⟩ f hf
    have a : Period A S := fun v c d =>
      tendsto_nhds_unique (t _ (twist_test _ c)) (y _ c d)
    refine (uniqueness hA s g a b ?_ hf).symm
    intro j hj
    rw [w j hj]
    exact tendsto_nhds_unique (t _ (test_pulse hA hj)) (e j hj)
  intro v
  constructor
  · intro f hf hw
    rw [← b f hf hw, v _ (twist_test _ hf)]
    exact t _ (twist_test _ hf)
  intro j hj
  rw [← w j hj,v _ (test_pulse hA hj)]
  exact t _ (test_pulse hA hj)

#print axioms decompose
#print axioms uniqueness
#print axioms criterion

end Assembly19
end R19
end GoldbachBelowTwo.Hydra051.Independent
