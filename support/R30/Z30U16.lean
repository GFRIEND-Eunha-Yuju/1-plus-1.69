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
namespace Lemma16

open R18.ClassicalTrace

lemma horizontal_rows {q : ℕ} [NeZero q] {J : Incident q} (P : FanR29.Fans J) (l : J.ι)
    (k : ℝ → Fin (P.n l)) (t : ℝ → ℝ)
    (h : ∀ j : Fin (P.n l), ∀ x ∈ Set.Ioo GeoR29.left GeoR29.right,
      k (FanR29.coord (P.n l) (P.c l) j x) = j ∧ t (FanR29.coord (P.n l) (P.c l) j x) = x)
    (H : ℍ → ℂ) (u : ℝ) (j : Fin (P.n l)) :
    let z := fun x : ℝ ↦
      (P.e ⟨l, k x⟩).val • FanR29.high (P.n l) (P.pos l) (t x) (2 * Real.pi * u)
    (∫ x in GeoR29.left..GeoR29.right,
      H (z (FanR29.coord (P.n l) (P.c l) j x)) / (P.n l : ℂ)) =
        StripR29.rowAvg P H (P.e ⟨l, j⟩) u := by
  intro z
  simp only [z, StripR29.rowAvg, FanR29.wid, Equiv.symm_apply_apply]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne GeoR29.right] with x hx hmem
  have hab : GeoR29.left ≤ GeoR29.right := by norm_num [GeoR29.left, GeoR29.right]
  rw [Set.uIoc_of_le hab] at hmem
  obtain ⟨hk, ht⟩ := h j x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  rw [hk, ht]
  change _ = H ((P.e ⟨l, j⟩).val • UpperHalfPlane.ofComplex
    ((FanR29.high (P.n l) (P.pos l) x (2 * Real.pi * u) : ℍ) : ℂ)) / (P.n l : ℂ)
  rw [UpperHalfPlane.ofComplex_apply]

#print axioms horizontal_rows

end Lemma16
end R30
end GoldbachBelowTwo.Hydra051.Independent
