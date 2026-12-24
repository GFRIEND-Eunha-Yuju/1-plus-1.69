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
namespace R28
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
namespace Lemma15
open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- Scaling the field at log-height `u` removes the exponential factor of the constant wave. -/
theorem bdy_scaled (J : Incident q) (j l : J.ι) (P : R26.ScatterR26.Scattering J.ι)
    (t u x : ℝ) :
    let r := ((Fintype.equivFin J.ι) l, u / (2 * Real.pi))
    ‖R27.EdgeR27.scaled J (R27.RealizationR27.E J j t) l x u -
        R27.ConstantR27.value P j l t (u / (2 * Real.pi))‖ =
      Real.exp (-u / 2) * R27.OscR27.err J P (R27.RealizationR27.E J j t) j t r x := by
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, u = 2 * Real.pi * y :=
    ⟨u / (2 * Real.pi), by field_simp [Real.pi_ne_zero]⟩
  simp only [mul_div_cancel_left₀ y (by positivity : 2 * Real.pi ≠ 0), OscR27.err,
    OrbitR27.point, VolumeR27.avg0, Equiv.symm_apply_apply, ConstantR27.wave0]
  have hn : ‖(Real.exp (-(2 * Real.pi * y) / 2) : ℂ)‖ = Real.exp (-(2 * Real.pi * y) / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hc : (Real.exp (-(2 * Real.pi * y) / 2) : ℂ) * (Real.exp (Real.pi * y) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(2 * Real.pi * y) / 2 + Real.pi * y = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  rw [← hn, ← norm_mul, mul_sub, ← mul_assoc _ (Real.exp (Real.pi * y) : ℂ), hc, one_mul]
  rfl

#print axioms bdy_scaled

end Lemma15
end R28
end GoldbachBelowTwo.Hydra051.Independent
