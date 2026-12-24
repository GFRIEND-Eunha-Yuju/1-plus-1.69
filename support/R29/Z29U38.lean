import FloorR29
import Z29U23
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
namespace Lemma38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin

theorem shell_average {q : ℕ} [NeZero q] (J : Incident q)
    (a : AtlasR27.Atlas q J.ι) (ha : a.ν = VolumeR27.cyl J.ι)
    (H : J.ι → ℝ → ℂ) (hH : ∀ l, Continuous (H l))
    (M N : ℕ) (hm : M ≤ N) :
    (∫ r, H ((Fintype.equivFin J.ι).symm r.1) r.2 ∂AnnulusR27.slice a M N) =
      ∑ l, ∫ u in (M : ℝ)..N,
        ((2 * (Real.pi : ℂ)) * (Real.exp (-2 * Real.pi * u) : ℂ)) * H l u := by
  let e := (Fintype.equivFin J.ι).symm
  let g := fun (l : J.ι) (u : ℝ) =>
    ((2 * (Real.pi : ℂ)) * (Real.exp (-2 * Real.pi * u) : ℂ)) * H l u
  have hi (l : J.ι) : IntervalIntegrable (g l) volume (M : ℝ) N := by
    apply Continuous.intervalIntegrable
    unfold g
    exact Continuous.mul (by fun_prop) (hH l)
  have hs := R27.Lemma23.shell (fun i => g (e i)) (a := (M : ℝ)) (b := (N : ℝ))
    (Nat.cast_nonneg M) (by exact_mod_cast hm) (fun i => hi (e i))
  unfold AnnulusR27.slice
  rw [ha, VolumeR27.cyl, R27.Lemma24.weighted _ Prod.snd measurable_snd]
  exact hs.trans (Equiv.sum_comp e (fun l => ∫ u in (M : ℝ)..N, g l u))

#print axioms shell_average

end Lemma38
end R29
end GoldbachBelowTwo.Hydra051.Independent
