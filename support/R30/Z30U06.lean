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
namespace R30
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
namespace Lemma06

open R18.ClassicalTrace

/-- Integer translations in the cusp coordinate preserve the Γ₀(q)-orbit. -/
theorem orbit_translate {q : ℕ} [NeZero q] (J : Incident q) (l : J.ι) (x u : ℝ) (m : ℤ) :
    ∃ γ : SL2R, InGamma0 q γ ∧
      EdgeR27.point J l (x + m) u = γ • EdgeR27.point J l x u := by
  obtain ⟨t, ht, hd, hs, hγ⟩ := R29.Lemma48.gen (J.hs l) m
  refine ⟨J.σ l * t * (J.σ l)⁻¹, hγ, ?_⟩
  unfold EdgeR27.point
  rw [mul_smul, inv_smul_smul, mul_smul]
  apply congrArg (fun z : ℍ => J.σ l • z)
  apply UpperHalfPlane.coe_injective
  rw [R13.J01.coe_smul ht, hd, hs, Complex.ofReal_one, one_mul]
  apply Complex.ext <;> simp [hpt]

#print axioms orbit_translate

/-- A further left action by γ' is absorbed into the same orbit witness. -/
theorem orbit_translate_left {q : ℕ} [NeZero q] (J : Incident q) (l : J.ι) (x u : ℝ)
    (m : ℤ) (γ' : SL2R) (hγ' : InGamma0 q γ') :
    ∃ γ : SL2R, InGamma0 q γ ∧
      γ' • EdgeR27.point J l (x + m) u = γ • EdgeR27.point J l x u := by
  obtain ⟨γ, hγ, heq⟩ := orbit_translate J l x u m
  refine ⟨γ' * γ, inGamma0_mul hγ' hγ, ?_⟩
  rw [heq, mul_smul]

#print axioms orbit_translate_left

end Lemma06
end R30
end GoldbachBelowTwo.Hydra051.Independent
