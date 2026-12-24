import Domain22
import T02
import T03
import T06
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
namespace R22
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
namespace Core22
open Domain22 Cast22 Review208
open ModularGroup
variable {q : ℕ} [NeZero q] {σ : SL2R}

/-- A congruence element identifying an interior point of the tile with a
point of the closed tile acts trivially on the entire upper half-plane. -/
theorem trivial_action {g : SL2R} (hg : InGamma0 q g)
    {z : ℍ} (hz : z ∈ region q fdo) (hgz : g • z ∈ region q fd) (w : ℍ) :
    g • w = w := by
  obtain ⟨d,hd,rfl⟩ := of_real hg
  rw [lift_action] at hgz ⊢
  rcases Domain22.compare q hd hz hgz with e|e <;> simp [e]

theorem boundary (q : ℕ) :
    volume (region q fd \ region q fdo) = 0 := by
  let V (a : ↥(repsAt q)) : Set ℍ := (fun w : ℍ => a.val • w) '' (fd \ fdo)
  have h (a : ↥(repsAt q)) : volume (V a) = 0 := by
    let e : ℍ ≃ᵐ ℍ := MeasurableEquiv.smul (Matrix.SpecialLinearGroup.mapGL ℝ a.val)
    have hp : MeasurePreserving e.symm volume volume :=
      measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a.val)⁻¹ volume
    refine measure_mono_null ?_ (hp.quasiMeasurePreserving.preimage_null Piece02.volume_fd_sdiff_fdo)
    rintro z ⟨u,hu,rfl⟩
    change e.symm (e u) ∈ fd \ fdo
    rw [e.symm_apply_apply]
    exact hu
  refine measure_mono_null ?_ (measure_iUnion_null h)
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,w,hw,rfl⟩ := Domain22.mem.mp hz
  exact mem_iUnion.mpr ⟨a,w,⟨hw,fun hh => hz' (Domain22.mem.mpr ⟨a,w,hh,rfl⟩)⟩,rfl⟩

def chart (hσ : IsScalingMatrix q σ) (i : Cosets hσ) : ℍ ≃ᵐ ℍ :=
  MeasurableEquiv.smul (Matrix.SpecialLinearGroup.toGL (σ⁻¹ * i.out.val))

theorem at_point (hσ : IsScalingMatrix q σ) (i : Cosets hσ) (z : ℍ) :
    chart hσ i z = Cosets21.point i z := rfl

def piece (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) : ℍ ≃ᵐ ℍ :=
  (chart hσ i.1).trans (Piece06.T_zpow_equiv i.2)

theorem eval (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) (z : ℍ) :
    piece hσ i z = T ^ i.2 • Cosets21.point i.1 z := rfl

theorem preserves (hσ : IsScalingMatrix q σ) (i : Cosets hσ × ℤ) :
    MeasurePreserving (piece hσ i) volume volume :=
  (Piece06.T_zpow_equiv_measurePreserving i.2).comp
    (measurePreserving_smul (Matrix.SpecialLinearGroup.toGL (σ⁻¹ * i.1.out.val)) volume)
#print axioms trivial_action
#print axioms boundary
#print axioms preserves
end Core22
end R22
end GoldbachBelowTwo.Hydra051.Independent
