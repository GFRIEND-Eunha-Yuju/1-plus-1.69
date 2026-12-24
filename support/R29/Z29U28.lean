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
namespace Lemma28

variable {q : ℕ} [NeZero q]

/-- The primitive first column of an integral matrix selects an incident cusp. -/
theorem exists_cusp (J : Incident q) (i : SL(2,ℤ)) :
    ∃ (l : J.ι) (γ : SL2R), InGamma0 q γ ∧
      ent ((γ * J.σ l)⁻¹ * R22.Cast22.liftZ i) 1 0 = 0 := by
  obtain ⟨l, γ, hγ, h⟩ := J.hc (i 0 0) (i 1 0) (i.isCoprime_col 0).ne_zero_or_ne_zero
  refine ⟨l, γ, hγ, ?_⟩
  rw [lsEnt_mul, (lsEnt_inv (γ * J.σ l)).2.2.1, (lsEnt_inv (γ * J.σ l)).2.2.2,
    R22.Cast22.entry, R22.Cast22.entry, neg_mul, h, neg_add_cancel]

/-- Two upper triangular factorizations of the same real matrix have the same cusp index. -/
theorem cusp_index_eq (J : Incident q) {g γ δ : SL2R} {l k : J.ι}
    (hγ : InGamma0 q γ) (hl : ent ((γ * J.σ l)⁻¹ * g) 1 0 = 0)
    (hδ : InGamma0 q δ) (hk : ent ((δ * J.σ k)⁻¹ * g) 1 0 = 0) : l = k := by
  refine J.hi l k ⟨γ⁻¹ * δ, inGamma0_mul (inGamma0_inv hγ) hδ, ?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
    R13.J01.upper_mul hl (R13.J01.upper_inv hk)

/-- Only the cusp index is asserted to be unique. -/
theorem existsUnique_cusp (J : Incident q) (i : SL(2,ℤ)) :
    ∃! l : J.ι, ∃ γ : SL2R, InGamma0 q γ ∧
      ent ((γ * J.σ l)⁻¹ * R22.Cast22.liftZ i) 1 0 = 0 := by
  obtain ⟨l, γ, hγ, hl⟩ := exists_cusp J i
  refine ⟨l, ⟨γ, hγ, hl⟩, ?_⟩
  rintro k ⟨δ, hδ, hk⟩
  exact cusp_index_eq J hδ hk hγ hl

#print axioms exists_cusp
#print axioms cusp_index_eq
#print axioms existsUnique_cusp

end Lemma28
end R29
end GoldbachBelowTwo.Hydra051.Independent
