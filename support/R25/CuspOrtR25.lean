import CuspR25
import CuspPatch24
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
namespace R25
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
namespace CuspOrtR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open CuspR25
theorem pair_L2 {Y : ℍ → ℂ} (hx : MemLp X 2 (areaAt q)) (hy : MemLp Y 2 (areaAt q)) :
    inner ℂ (hy.toLp Y) (hx.toLp X) = (∫ z, X z * conj (Y z) ∂areaAt q) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with z hz hz'
  rw [hz,hz']
  exact RCLike.inner_apply _ _

theorem smooth_pair {Y : ℍ → ℂ} (C : Spatial.CuspBasis q) (h : Smooth q X)
    (hy : MemLp Y 2 (areaAt q))
    (ho : ∀ i, (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0) :
    (∫ z, X z * conj (Y z) ∂areaAt q) = 0 := by
  let D := SpectrumR25.disc C (left C X)
  have hd (N) : MemLp (D N) 2 (areaAt q) := (Lemma07.cusp_gram C N (left C X)).1
  have hl : Tendsto (fun N => eLpNorm (D N - X) 2 (areaAt q)) atTop (𝓝 0) :=
    Lemma02.l2_limit (fun N => (hd N).sub h.mem) (cusp_l2 C h)
  have hLp : Tendsto (fun N => (hd N).toLp (D N)) atTop (𝓝 (h.mem.toLp X)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using hl
  have hi := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hy.toLp Y)) hLp
  rw [← pair_L2 h.mem hy]
  refine tendsto_nhds_unique hi (tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_))
  dsimp only
  rw [pair_L2 (hd N) hy]
  exact (Lemma08.orthogonal _ _ (Lemma07.cusp_L2 C) _ hy ho (left C X) N).symm

theorem reverse_pair {Y : ℍ → ℂ} (C : Spatial.CuspBasis q)
    (hy : MemLp (fun z => conj (Y z)) 2 (areaAt q))
    (ho : ∀ i, (∫ z, C.form i z * conj (conj (Y z)) ∂areaAt q) = 0) (i : ℕ) :
    (∫ z, C.form i z * conj (Y z) ∂areaAt q) = 0 := by
  have h := smooth_pair C (basis_conj C i) hy ho
  apply (starRingEnd ℂ).injective
  rw [map_zero, ← integral_conj]
  simpa only [map_mul] using h

#print axioms pair_L2
#print axioms smooth_pair
#print axioms reverse_pair
end CuspOrtR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
