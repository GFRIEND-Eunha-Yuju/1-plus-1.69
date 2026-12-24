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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Scaling the orbit remainder by the inverse exponential gives the slab bound with the same B. -/
theorem bounded_slab {q : ℕ} [NeZero q] (J : Incident q) (F : ℍ → ℂ) (l : J.ι)
    (a : ℝ → ℂ) (B : ℝ)
    (hb : ∀ y, 0 < y → ∀ᵐ x ∂CollarR26.dx,
      ‖F (OrbitR27.point J ((Fintype.equivFin J.ι) l, y) x) -
        (Real.exp (Real.pi * y) : ℂ) * a y‖ ≤ B) :
    SlabR28.Bound (WaveR28.lift J F l - fun u _ ↦ a (u / (2 * Real.pi))) := by
  refine ⟨B, ?_⟩
  intro u hu
  filter_upwards [hb (u / (2 * Real.pi)) (by positivity)] with x hx
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hx (Real.exp_pos (-u / 2)).le)
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, u = 2 * Real.pi * y :=
    ⟨u / (2 * Real.pi), by field_simp [Real.pi_ne_zero]⟩
  simp only [Pi.sub_apply, WaveR28.lift, mul_div_cancel_left₀ y (by positivity : 2 * Real.pi ≠ 0),
    OrbitR27.point, Equiv.symm_apply_apply]
  have hn : ‖(Real.exp (-(2 * Real.pi * y) / 2) : ℂ)‖ = Real.exp (-(2 * Real.pi * y) / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hc : (Real.exp (-(2 * Real.pi * y) / 2) : ℂ) * (Real.exp (Real.pi * y) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(2 * Real.pi * y) / 2 + Real.pi * y = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  rw [← hn, ← norm_mul, mul_sub, ← mul_assoc _ (Real.exp (Real.pi * y) : ℂ), hc, one_mul]
  rfl

#print axioms bounded_slab

end Lemma17
end R32
end GoldbachBelowTwo.Hydra051.Independent
