import GeoR29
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
namespace R29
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
namespace Lemma13

variable {q : ℕ} {R : Finset SL(2,ℤ)}

/-- Right multiplication by g permutes the representatives of Γ₀(q) cosets. -/
theorem exists_action (h : Reps q R) (g : SL(2,ℤ)) :
    ∃ e : Equiv.Perm (↥R), ∀ i : ↥R, (i.val * g) * (e i).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by
  let f : ↥R → ↥R := fun i ↦ (h (i.val * g)).exists.choose
  have hf (i : ↥R) : (i.val * g) * (f i).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q :=
    (h (i.val * g)).exists.choose_spec
  have hinj : Function.Injective f := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    have hij : i.val * j.val⁻¹ ∈ CongruenceSubgroup.Gamma0 q := by
      rw [show i.val * j.val⁻¹ =
        ((i.val * g) * (f j).val⁻¹) * ((j.val * g) * (f j).val⁻¹)⁻¹ by group]
      exact (CongruenceSubgroup.Gamma0 q).mul_mem hi
        ((CongruenceSubgroup.Gamma0 q).inv_mem (hf j))
    exact (h i.val).unique (by rw [mul_inv_cancel]; exact Subgroup.one_mem _) hij
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- A Γ₀(q)-invariant function takes the same value after changing representatives. -/
theorem action_value {g : SL(2,ℤ)} {F : ℍ → ℂ} (hf : Space23.invariant q F)
    (i k : SL(2,ℤ)) (h : (i * g) * k⁻¹ ∈ CongruenceSubgroup.Gamma0 q) (w : ℍ) :
    F (i • (g • w)) = F (k • w) := by
  simpa only [R22.Cast22.lift_action, mul_smul, inv_smul_smul] using
    hf _ (R22.Cast22.to_real h) (k • w)

#print axioms exists_action
#print axioms action_value

end Lemma13
end R29
end GoldbachBelowTwo.Hydra051.Independent
