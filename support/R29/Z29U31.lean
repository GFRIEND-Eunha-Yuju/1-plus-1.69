import SeparationR29
import Z29U24
import Z29U22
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
namespace Lemma31

variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (a : AtlasR27.Atlas q ι)

omit [NeZero q] in
private theorem core_mono : Monotone (AtlasR27.D a) := by
  intro M N hMN z hz
  change (a.r z).2 ≤ (M : ℝ) at hz
  change (a.r z).2 ≤ (N : ℝ)
  exact hz.trans (Nat.cast_le.mpr hMN)

theorem core_limit {H : ℍ → ℂ} (hH : Integrable H (areaAt q)) :
    Tendsto (fun N : ℕ => ∫ z in AtlasR27.D a N, H z ∂areaAt q) atTop
      (𝓝 (∫ z, H z ∂areaAt q)) := by
  have hcover : (⋃ N : ℕ, AtlasR27.D a N) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨N, hN⟩ := exists_nat_gt (a.r z).2
    exact Set.mem_iUnion.mpr ⟨N, hN.le⟩
  have h := tendsto_setIntegral_of_monotone (AtlasR27.core_ms a) (core_mono a)
    hH.integrableOn
  rw [hcover, setIntegral_univ] at h
  exact h

theorem core_diff {H : ℍ → ℂ} (hH : Integrable H (areaAt q)) {M N : ℕ} (hMN : M ≤ N) :
    (∫ z in AtlasR27.D a N, H z ∂areaAt q) - (∫ z in AtlasR27.D a M, H z ∂areaAt q) =
      ∫ z in AtlasR27.D a N \ AtlasR27.D a M, H z ∂areaAt q :=
  (setIntegral_sdiff (AtlasR27.core_ms a M) hH.integrableOn (core_mono a hMN)).symm

#print axioms core_limit
#print axioms core_diff

end Lemma31
end R29
end GoldbachBelowTwo.Hydra051.Independent
