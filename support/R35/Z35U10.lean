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
namespace R35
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
namespace Lemma10
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open R28.FieldR28 R28.PartialR28 R28.PartsR28
open R26.CollarR26 (dx)
attribute [local fun_prop] WaveR28.embed

/-- Removing the horizontal mean preserves the equation and gives zero mean at every height. -/
theorem centered {F : FieldFn} {t : ℝ} (h : FieldR28.Smooth F) (pf : FieldR28.Periodic F)
    (ht : 0 < t) (p : FieldR28.PDE F (t^2)) :
    let H : FieldFn := fun u x ↦ F u x - ∫ y, F u y ∂dx
    FieldR28.Smooth H ∧ FieldR28.Periodic H ∧ FieldR28.PDE H (t^2) ∧
      (∀ u, (∫ x, H u x ∂dx) = 0) := by
  obtain ⟨a, b, hm⟩ := PairR34.two_mean h pf ht p
  let M : FieldFn := fun u _ ↦ ∫ y, F u y ∂dx
  let G : FieldFn := fun u _ ↦ R34.Lemma02.val t a b u
  have e : M = G := funext fun u ↦ funext fun _ ↦ hm u
  have hs : FieldR28.Smooth G := by
    unfold FieldR28.Smooth Function.uncurry G R34.Lemma02.val
    fun_prop
  have hor : FieldR28.X G = (fun _ _ ↦ 0) := by
    funext u x
    exact (dhor hs u x).unique (hasDerivAt_const x _)
  have vert : FieldR28.U G = (fun u _ ↦ R34.Lemma02.slope t a b u) := by
    funext u x
    exact (du hs u x).unique (R34.Lemma02.osc t a b u)
  have hp : FieldR28.PDE G (t^2) := by
    intro u x
    have h₁ := du (su hs) u x
    rw [vert] at h₁
    have h₂ := dhor (sx hs) u x
    rw [hor] at h₂
    have hz : FieldR28.X (fun _ _ ↦ 0) u x = 0 := h₂.unique (hasDerivAt_const x (0 : ℂ))
    rw [vert, hor, hz, mul_zero, zero_sub, ← neg_mul]
    exact h₁.unique (R34.Lemma02.slope_deriv t a b u)
  rw [← e] at hs hp
  have pm : FieldR28.Periodic M := fun _ _ ↦ rfl
  refine ⟨SubR28.smooth h hs, SubR28.periodic pf pm, SubR28.equation h hs p hp, ?_⟩
  intro u
  have hf : Integrable (F u) dx := (row h u).integrableOn_Ioc
  have mass : dx.real univ = 1 := by
    simp [R26.CollarR26.dx, Measure.real, Real.volume_Ioc]
  change (∫ x, F u x - (∫ y, F u y ∂dx) ∂dx) = 0
  rw [integral_sub hf (integrable_const _), integral_const, mass, one_smul, sub_self]

#print axioms centered

end Lemma10
end R35
end GoldbachBelowTwo.Hydra051.Independent
