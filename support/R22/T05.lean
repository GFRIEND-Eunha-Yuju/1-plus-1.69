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

namespace Piece05

variable {q : ℕ} {σ : SL2R}

/-- Every representative of a parabolic coset gives a single integral translate
of the chosen chart, uniformly in the argument. -/
theorem parabolic_reindex (hσ : IsScalingMatrix q σ) (v : Review208.GammaAt q)
    (i : Review208.Cosets hσ) (hv : Quotient.mk (Review208.parabolicRel hσ) v = i) :
    ∃ k : ℤ, ∀ z : ℍ, (σ⁻¹ * v.val) • z = (ModularGroup.T ^ k) • (Cosets21.point i z) := by
  obtain ⟨k, hk⟩ := Cell29.parabolic_translate hσ v i.out
    (Quotient.exact (hv.trans (Quotient.out_eq i).symm))
  refine ⟨k, fun z ↦ ?_⟩
  rw [UpperHalfPlane.modular_T_zpow_smul]
  exact hk z

/-- The translation index in the scaled chart is unique. -/
theorem parabolic_reindex_unique (hσ : IsScalingMatrix q σ) (v : Review208.GammaAt q)
    (i : Review208.Cosets hσ) (hv : Quotient.mk (Review208.parabolicRel hσ) v = i) :
    ∃! k : ℤ, ∀ z : ℍ, (σ⁻¹ * v.val) • z = (ModularGroup.T ^ k) • (Cosets21.point i z) := by
  obtain ⟨k, hk⟩ := parabolic_reindex hσ v i hv
  refine ⟨k, hk, fun l hl ↦ ?_⟩
  have he := congrArg UpperHalfPlane.re ((hl UpperHalfPlane.I).symm.trans (hk UpperHalfPlane.I))
  simp only [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re] at he
  exact_mod_cast add_right_cancel he

/-- Integral translation of the whole chart also detects equality of cosets. -/
theorem parabolic_reindex_iff (hσ : IsScalingMatrix q σ) (v : Review208.GammaAt q)
    (i : Review208.Cosets hσ) :
    Quotient.mk (Review208.parabolicRel hσ) v = i ↔
      ∃ k : ℤ, ∀ z : ℍ, (σ⁻¹ * v.val) • z = (ModularGroup.T ^ k) • (Cosets21.point i z) := by
  refine ⟨parabolic_reindex hσ v i, ?_⟩
  rintro ⟨k, hk⟩
  refine Eq.trans ?_ (Quotient.out_eq i)
  apply Quotient.sound
  apply (Review208.parabolic_iff hσ v i.out).mpr
  funext z
  unfold Review208.heightOf
  rw [hk z, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]
  rfl

/-- Either sign of the relative translation matrix suffices for coset membership. -/
theorem coset_of_signed_T_zpow (hσ : IsScalingMatrix q σ) (v : Review208.GammaAt q)
    (i : Review208.Cosets hσ) (k : ℤ)
    (h : σ⁻¹ * v.val * i.out.val⁻¹ * σ = ((ModularGroup.T ^ k : SL(2, ℤ)) : SL2R) ∨
         σ⁻¹ * v.val * i.out.val⁻¹ * σ = -((ModularGroup.T ^ k : SL(2, ℤ)) : SL2R)) :
    Quotient.mk (Review208.parabolicRel hσ) v = i := by
  refine Eq.trans ?_ (Quotient.out_eq i)
  apply (J08.coset_mk_eq_iff hσ v i.out).mpr
  rcases h with h | h <;> rw [h] <;>
    simp [-map_zpow, ent, ModularGroup.coe_T_zpow]

#print axioms parabolic_reindex
#print axioms parabolic_reindex_unique
#print axioms parabolic_reindex_iff
#print axioms coset_of_signed_T_zpow

end Piece05
end R22
end GoldbachBelowTwo.Hydra051.Independent
