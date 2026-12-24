import ExtendR26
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
namespace R26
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
namespace SmoothSpaceR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open R25.CuspR25
variable {X Y : ℍ → ℂ}
theorem zero (q : ℕ) [NeZero q] : Smooth q 0 := by
  refine ⟨contDiffOn_const, fun _ _ _ => rfl, ⟨0, fun z => by simp⟩, MemLp.zero, ?_⟩
  intros
  simp
theorem scale (h : Smooth q X) (a : ℂ) : Smooth q (a • X) := by
  refine ⟨contDiffOn_const.mul h.smooth, ?_, ?_, h.mem.const_smul a, ?_⟩
  · intro γ hγ z
    simp only [Pi.smul_apply, h.inv γ hγ z]
  · obtain ⟨B,hB⟩ := h.bdd
    refine ⟨‖a‖ * B,fun z => ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using
      mul_le_mul_of_nonneg_left (hB z) (norm_nonneg a)
  · intro σ hσ y hy
    simp only [Pi.smul_apply, smul_eq_mul,intervalIntegral.integral_const_mul,h.mean σ hσ y hy,mul_zero]
theorem line (h : Smooth q X) (σ : SL2R) (y : ℝ) (hy : 0 < y) :
    IntervalIntegrable (fun x => X (σ • hpt x y hy)) volume (0:ℝ) 1 := by
  have hc : Continuous (fun x => hpt x y hy) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + y * Complex.I)
    fun_prop
  have hX : Continuous X := C14.continuous_of_smooth h.smooth
  apply Continuous.intervalIntegrable
  exact hX.comp (hc.const_smul σ)
theorem add (hx : Smooth q X) (hy : Smooth q Y) : Smooth q (X + Y) := by
  refine ⟨hx.smooth.add hy.smooth, ?_, ?_, hx.mem.add hy.mem, ?_⟩
  · intro γ hγ z
    simp only [Pi.add_apply, hx.inv γ hγ z, hy.inv γ hγ z]
  · obtain ⟨a,ha⟩ := hx.bdd
    obtain ⟨b,hb⟩ := hy.bdd
    exact ⟨a+b,fun z => (norm_add_le _ _).trans (add_le_add (ha z) (hb z))⟩
  · intro σ hσ y h
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (line hx σ y h) (line hy σ y h),
      hx.mean σ hσ y h, hy.mean σ hσ y h, add_zero]
def space (q : ℕ) [NeZero q] : Submodule ℂ (Lp ℂ 2 (areaAt q)) where
  carrier := {v | ∃ X, ∃ h : Smooth q X, h.mem.toLp X = v}
  zero_mem' := ⟨0,zero q,MemLp.toLp_zero _⟩
  add_mem' := by
    rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩
    exact ⟨X+Y,add hx hy,MemLp.toLp_add hx.mem hy.mem⟩
  smul_mem' := by
    rintro a _ ⟨X,hx,rfl⟩
    exact ⟨a • X,scale hx a, MemLp.toLp_const_smul a hx.mem⟩
#print axioms zero
#print axioms scale
#print axioms line
#print axioms add
#print axioms space
end SmoothSpaceR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
