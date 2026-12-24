import Z32U01
import Z32U02
import Z32U03
import Z32U04
import Z32U05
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
namespace R32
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
namespace MeanR32
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}

/-- Vanishing zeroth Fourier coefficient of a periodic eigenfield with bounded
unscaled remainder. The vertically differentiated coefficient vanishes as well. -/
theorem zero {F : FieldFn} (h : FieldR28.Smooth F) (hp : FieldR28.Periodic F)
    {k : ℝ} (hk : 0 < k) (hw : FieldR28.PDE F k) (hb : SlabR28.Bound F) (u : ℝ) :
    (∫ x, F u x ∂CollarR26.dx) = 0 ∧ (∫ x, FieldR28.U F u x ∂CollarR26.dx) = 0 := by
  let f (x : ℝ) := ∫ y, F x y ∂CollarR26.dx
  let g (x : ℝ) := ∫ y, FieldR28.U F x y ∂CollarR26.dx
  have hg (x : ℝ) : HasDerivAt g (-(k:ℂ) * f x) x := by
    have h₂ := Lemma01.mean_deriv (su h) x
    rw [Lemma02.int_uu h hp hw x] at h₂
    exact h₂
  have he := Lemma03.energy_const f g k (Lemma01.mean_deriv h) hg
  obtain ⟨h₁,h₂⟩ := SlabR28.decay h hp hw hb
  exact Lemma05.forced f g k hk he EdgeR27.level (Lemma04.vanish_mean h₁)
    (Lemma04.vanish_mean h₂) u
#print axioms zero
end MeanR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
