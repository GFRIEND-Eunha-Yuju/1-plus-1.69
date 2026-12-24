import Moment23
import U05
import U06
import U07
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
namespace R23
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
namespace Columns23
open Review208 Reading23 Moment23 R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin
variable {q n : ℕ} [NeZero q] {F H : ℝ → ℂ}

def d (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (i : ℕ) :=
  Reading23.pairing q (C.form i) X

def e (J : Incident q) (X : ℍ → ℂ) (t : ℝ) (j : J.ι) :=
  Reading23.pairing q (fun z => J.E j z (spectral t)) X

theorem first (A : Frame q true) (hf : FoldPairs.test F) (i : ℕ) :
    d A.C (Period21.series q 1 false F) i = conj (discLeft A 1 F i) := by
  obtain ⟨a,b⟩ := Part07.disc_reg A i
  have hm : Moment23.mode q false 1 (A.C.form i) (A.t i) (A.left i (1:ℕ)) := by
    intro y hy
    exact Part05.disc_mode A i 1 one_pos false y hy
  have m := positive one_pos hf a b (A.eig i) hm
  exact (Complex.conj_conj _).symm.trans (congrArg (starRingEnd ℂ) m)

theorem second (A : Frame q true) (hn : 0 < n) (hh : FoldPairs.test H) (i : ℕ) :
    d A.C (Period21.series q n true H) i = discRight A n H i := by
  obtain ⟨a,b⟩ := Part07.disc_reg A i
  exact negative hn hh a b (t:=A.t i) (c:=A.right i (Kuz.signed true n))
    (fun y hy => Part05.disc_mode A i n hn true y hy)

theorem incoming (A : Frame q true) (hf : FoldPairs.test F) :
    ∀ᵐ t : ℝ, ∀ j : A.J.ι, e A.J (Period21.series q 1 false F) t j =
      conj (contLeft A 1 F t j) := by
  rw [ae_all_iff]
  intro j
  filter_upwards [Part06.eis_reg A j, A.J.coeff j] with t hr ht
  let f := fun z => A.J.E j z (spectral t)
  have h : Independent.Fourier t (fun z => f (Period21.chart q false • z)) (A.J.X t j) := by
    simpa only [Period21.chart,TwoCusps.chart,Bool.false_eq_true,↓reduceIte,one_smul] using ht.2.1
  have hm := Moment23.eis q false one_pos h
  have eq : 1/4 + (t:ℂ)^2 = ((1/4 + t^2:ℝ):ℂ) := by push_cast; rfl
  have m := positive one_pos hf hr.1 hr.2 eq hm
  exact (Complex.conj_conj _).symm.trans (congrArg (starRingEnd ℂ) m)

theorem outgoing (A : Frame q true) (hn : 0 < n) (hh : FoldPairs.test H) :
    ∀ᵐ t : ℝ, ∀ j : A.J.ι, e A.J (Period21.series q n true H) t j =
      contRight A n H t j := by
  rw [ae_all_iff]
  intro j
  filter_upwards [Part06.eis_reg A j, A.J.coeff j] with t hr ht
  let f := fun z => A.J.E j z (spectral t)
  have h : Independent.Fourier t (fun z => f (Period21.chart q true • z)) (A.J.Y t j) := ht.2.2
  exact negative hn hh hr.1 hr.2 (Moment23.eis q true hn h)

#print axioms first
#print axioms second
#print axioms incoming
#print axioms outgoing
end Columns23
end R23
end GoldbachBelowTwo.Hydra051.Independent
