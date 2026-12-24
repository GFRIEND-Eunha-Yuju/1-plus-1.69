import Grid19
import Q07
import Q05
import Q09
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
namespace Functional19

open Grid19 Q02
abbrev Tests := ℝ → ℂ
def twist (A : ℝ) (f : Tests) : Tests := u A * f

theorem twist_test {f : Tests} (A : ℝ) (hf : FoldPairs.test f) :
    FoldPairs.test (twist A f) :=
  (Q07.test_mul_of_pos (fun _ h => contDiffAt_u A h) hf).1

theorem twist_zero {A : ℝ} (hA : 0 < A) (f : Tests) (i : ℕ) (hi : 0 < i) :
    twist A f (A / (i:ℝ)) = 0 := by
  have p : 0 < A / (i:ℝ) := by positivity
  rw [twist,Pi.mul_apply,(u_eq_zero_iff hA p).mpr ⟨i,hi,rfl⟩,zero_mul]

structure Lin (S : Tests → ℂ) : Prop where
  add : ∀ {f g}, FoldPairs.test f → FoldPairs.test g → S (f+g) = S f + S g
  mul : ∀ a : ℂ, ∀ {f}, FoldPairs.test f → S (a • f) = a * S f

variable {S G : Tests → ℂ} {A : ℝ}

theorem Lin.zero (s : Lin S) : S 0 = 0 := by
  simpa using s.mul 0 Q05.test_zero

theorem Lin.sum (s : Lin S) (I : Finset ℕ) (F : ℕ → Tests)
    (t : ∀ j ∈ I, FoldPairs.test (F j)) :
    S (∑ j ∈ I, F j) = ∑ j ∈ I, S (F j) := by
  induction I using Finset.induction_on with
  | empty => simpa using s.zero
  | @insert j I hj ih =>
    have tI : ∀ i ∈ I, FoldPairs.test (F i) := fun i hi => t i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,s.add (t j (Finset.mem_insert_self _ _))
      (Q05.test_sum I F tI),ih tI]

/-- Multiplication by exp(2πiA/x)-1 is invisible to the functional.
Only nonnegative, real-valued test functions need to be checked here. -/
def Period (A : ℝ) (S : Tests → ℂ) : Prop :=
  ∀ f : Tests, FoldPairs.test f → White f → S (twist A f) = 0

theorem Lin.annihilate (s : Lin S) (p : Period A S) {f : Tests} (hf : FoldPairs.test f) :
    S (twist A f) = 0 := by
  refine M13.complex_of_white (fun v => S (twist A v) = 0) ?_ ?_ (fun {v} => p v) hf
  · intro f g a b x y
    have e : twist A (f+g) = twist A f + twist A g := mul_add _ _ _
    rw [e,s.add (twist_test _ a) (twist_test _ b),x,y,add_zero]
  · intro z g b y
    have e : twist A (z • g) = z • twist A g := by
      ext1 t
      simp only [twist,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,s.mul z (twist_test _ b),y,mul_zero]

/-- A periodic functional cannot see any dependence on the derivatives at a node. -/
theorem Lin.kernel (s : Lin S) (hA : 0 < A) (p : Period A S)
    {f : Tests} (hf : FoldPairs.test f) (z : ∀ i : ℕ, 0 < i → f (A / (i:ℝ)) = 0) :
    S f = 0 := by
  obtain ⟨g,c,_,rfl⟩ := (ideal hA hf).mp z
  exact s.annihilate p c

def Probes (hA : 0 < A) (R : Tests → ℕ → ℂ) (weight : ℕ → ℂ) : Prop :=
  (∀ f : Tests, FoldPairs.test f → White f →
    Tendsto (R (twist A f)) atTop (𝓝 0)) ∧
  ∀ j : ℕ, 0 < j → Tendsto (R (pulse hA j)) atTop (𝓝 (weight j))

#print axioms Lin.kernel

end Functional19
end R19
end GoldbachBelowTwo.Hydra051.Independent
