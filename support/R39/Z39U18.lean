import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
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
namespace R39
open R38
open R37
open R36
open R35
open R34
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
namespace Lemma18
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

private theorem norm_eAdd_one (t : ℝ) : ‖eAdd t‖ = 1 := by
  simp [eAdd, Complex.norm_exp]

/-- Multiplication by a real-frequency character preserves integrability on the unit interval. -/
theorem mul_eAdd_l1 {g : ℝ → ℂ} (hg : IntegrableOn g (Ico (0 : ℝ) 1)) (r : ℝ) :
    IntegrableOn (fun x ↦ g x * eAdd (r * x)) (Ico (0 : ℝ) 1) := by
  have he : Continuous (fun x : ℝ ↦ eAdd (r * x)) := by
    unfold eAdd
    fun_prop
  unfold IntegrableOn at hg ⊢
  refine hg.congr' (hg.aestronglyMeasurable.mul he.aestronglyMeasurable) (ae_of_all _ ?_)
  intro x
  rw [norm_mul, norm_eAdd_one, mul_one]

/-- Undo the unit phase and the nonzero constant on a horizontal slice of the twist. -/
theorem hor_l1 (q : ℕ) [NeZero q] (n : ℕ) (f : ℍ → ℂ) (F : ℝ → ℂ) {y : ℝ}
    (hy : 0 < y) (hF : F (2 * Real.pi * n * y) ≠ 0)
    (hi : IntegrableOn (fun x ↦ Unfold23.twisted q true n f F (Strip22.point x y))
      (Ico (0 : ℝ) 1)) :
    IntegrableOn (fun x ↦ f (Period21.chart q true • Strip22.point x y)) (Ico (0 : ℝ) 1) := by
  have hc : conj (Period21.shape F n true y) ≠ 0 := by
    simp [Period21.shape, (Real.sqrt_pos.2 hy).ne', hF]
  have h := mul_eAdd_l1 hi (Kuz.signed true n : ℝ)
  unfold IntegrableOn at h ⊢
  apply (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hc) _).mp
  refine h.congr (ae_of_all _ ?_)
  intro x
  simp [Unfold23.twisted, Cell29.G, (Atom22.coords hy x).1, (Atom22.coords hy x).2,
    map_mul, mul_assoc, Complex.conj_mul', norm_eAdd_one]

/-- The same slice is integrable against every signed Fourier mode. -/
theorem hor_l1_eAdd (q : ℕ) [NeZero q] (n : ℕ) (f : ℍ → ℂ) (F : ℝ → ℂ) {y : ℝ}
    (hy : 0 < y) (hF : F (2 * Real.pi * n * y) ≠ 0)
    (hi : IntegrableOn (fun x ↦ Unfold23.twisted q true n f F (Strip22.point x y))
      (Ico (0 : ℝ) 1)) (m : ℤ) :
    IntegrableOn (fun x ↦ f (Period21.chart q true • Strip22.point x y) *
      eAdd (-(m : ℝ) * x)) (Ico (0 : ℝ) 1) :=
  mul_eAdd_l1 (hor_l1 q n f F hy hF hi) (-(m : ℝ))

#print axioms mul_eAdd_l1
#print axioms hor_l1
#print axioms hor_l1_eAdd

end Lemma18
end R39
end GoldbachBelowTwo.Hydra051.Independent
