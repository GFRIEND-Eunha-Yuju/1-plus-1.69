import Q01
import Q02
import Q03
import Q04
import Division19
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
namespace Grid19

variable {A : ℝ} {f : ℝ → ℂ}
open Q02 Q04

/-- The kernel of evaluation on all reciprocal nodes is exactly a principal
ideal on compactly supported smooth tests away from zero. -/
theorem ideal (hA : 0 < A) (hf : FoldPairs.test f) :
    (∀ j : ℕ, 0 < j → f (A / (j:ℝ)) = 0) ↔
    ∃ g : ℝ → ℂ, FoldPairs.test g ∧ tsupport g ⊆ tsupport f ∧ f = u A * g := by
  constructor
  · intro h
    apply Division19.divide hf (fun _ e => contDiffAt_u _ e)
    intro x hx e
    have d := deriv_u_ne_zero hA hx
    have z : f x = 0 := by
      obtain ⟨j,hj,rfl⟩ := (u_eq_zero_iff hA hx).mp e
      exact h j hj
    obtain ⟨g,c,m,_⟩ := Q01.smooth_division_at (contDiffAt_u A hx) hf.1.contDiffAt e z d
    exact ⟨d,g,c,m⟩
  · rintro ⟨g,_,_,rfl⟩ j hj
    have hx : 0 < A / (j:ℝ) := by positivity
    rw [Pi.mul_apply,(u_eq_zero_iff hA hx).mpr ⟨j,hj,rfl⟩,zero_mul]

def pulse (hA : 0 < A) (j : ℕ) : ℝ → ℂ :=
  if hj : 0 < j then bumpC hA hj else 0

theorem test_pulse (hA : 0 < A) {j : ℕ} (hj : 0 < j) :
    FoldPairs.test (pulse hA j) := by
  rw [pulse,dite_eq_left hj]
  exact bumpC_test hA hj

theorem delta (hA : 0 < A) {i j : ℕ} (hj : 0 < j) (hi : 0 < i) :
    pulse hA j (A/(i:ℝ)) = if i = j then 1 else 0 := by
  rw [pulse,dite_eq_left hj]
  by_cases e : i = j
  · subst i
    simpa using bumpC_center hA hj
  rw [ite_eq_right e]
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have z := Metric.mem_closedBall.mp (bumpC_tsupport hA hj h)
  have m := Q03.dist_div_ge hA hj hi (Ne.symm e)
  rw [dist_comm] at m
  unfold rout at z
  have pos : 0 < A / ((j:ℝ) * ((j:ℝ)+1)) := by positivity
  linarith

theorem restricted (hA : 0 < A) (hf : FoldPairs.test f) :
    ∃ I : Finset ℕ, ∀ j, j ∈ I ↔ 0 < j ∧ A / (j:ℝ) ∈ tsupport f := by
  let h := Q03.finite_div_mem_compact hA hf.2.1 hf.2.2
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

#print axioms ideal
#print axioms delta
#print axioms restricted

end Grid19
end R19
end GoldbachBelowTwo.Hydra051.Independent
