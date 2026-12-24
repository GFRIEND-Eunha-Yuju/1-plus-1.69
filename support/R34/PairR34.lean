import Z34U01
import Z34U02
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
namespace R34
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
namespace PairR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R28.FieldR28 R28.PartialR28 R28.PartsR28
set_option maxHeartbeats 480000

theorem two (f g : ℝ → ℂ) (t : ℝ) (ht : 0<t)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (-((t^2:ℝ):ℂ) * f x) x) :
    ∃ a b, ∀ x, f x = Lemma02.val t a b x := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  let a := (f 0 + g 0 / ((t:ℂ)*Complex.I))/2
  let b := (f 0 - g 0 / ((t:ℂ)*Complex.I))/2
  refine ⟨a,b,Lemma01.uniq f g _ (Lemma02.slope t a b) (t^2) (by positivity)
    hf hg (Lemma02.osc t a b) (Lemma02.slope_deriv t a b) ?_ ?_⟩
  · simp [Lemma02.val,a,b]
    ring
  · simp only [Lemma02.slope, Complex.ofReal_zero,zero_mul, neg_zero,Complex.exp_zero,mul_one,a,b]
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht',Complex.I_ne_zero]; ring

theorem two_mean {F : FieldFn} (h : FieldR28.Smooth F) (hp : FieldR28.Periodic F)
    {t : ℝ} (ht : 0 < t) (hw : FieldR28.PDE F (t^2)) :
    ∃ a b, ∀ u, (∫ x, F u x ∂CollarR26.dx) = Lemma02.val t a b u := by
  let f (x : ℝ) := ∫ y, F x y ∂CollarR26.dx
  let g (x : ℝ) := ∫ y, FieldR28.U F x y ∂CollarR26.dx
  refine two f g t ht (R32.Lemma01.mean_deriv h) ?_
  intro x
  have h₂ := R32.Lemma01.mean_deriv (su h) x
  rw [R32.Lemma02.int_uu h hp hw x] at h₂
  exact h₂

#print axioms two
#print axioms two_mean
end PairR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
