import SeriesR28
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
namespace R28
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
open SeriesR28 EKLimit

theorem cpow_pos_deriv (α : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ α) (α * (y : ℂ) ^ (α - 1)) y := by
  exact (Complex.hasStrictDerivAt_cpow_const (c := α)
    (Complex.ofReal_mem_slitPlane.mpr hy)).hasDerivAt.comp_ofReal

#print axioms cpow_pos_deriv

theorem dc_deriv (α β p s : ℂ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (FoldPairs.dc α β p s)
      (FoldPairs.dc (α - 1) (β - 1) (p * α) (s * β) y) y := by
  simp only [FoldPairs.dc, mul_assoc]
  exact ((cpow_pos_deriv α y hy).const_mul p).add ((cpow_pos_deriv β y hy).const_mul s)

#print axioms dc_deriv

theorem dc_second (α β p s : ℂ) (y : ℝ) (hy : 0 < y) :
    deriv (deriv (FoldPairs.dc α β p s)) y =
      FoldPairs.dc (α - 1 - 1) (β - 1 - 1) (p * α * (α - 1)) (s * β * (β - 1)) y := by
  have h : deriv (FoldPairs.dc α β p s) =ᶠ[𝓝 y]
      FoldPairs.dc (α - 1) (β - 1) (p * α) (s * β) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (dc_deriv α β p s t ht).deriv
  exact h.deriv_eq.trans (dc_deriv (α - 1) (β - 1) (p * α) (s * β) y hy).deriv

#print axioms dc_second

theorem cpow_shift (α : ℂ) (y : ℝ) (hy : 0 < y) :
    (y : ℂ) ^ 2 * (y : ℂ) ^ (α - 1 - 1) = (y : ℂ) ^ α := by
  have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [← Complex.cpow_two, ← Complex.cpow_add _ _ hn, show (2 : ℂ) + (α - 1 - 1) = α by ring]

#print axioms cpow_shift

theorem coord_im (f : ℝ → ℂ) (x y : ℝ) :
    D18.coord (fun z : ℂ => f z.im) x y = -(y : ℂ) ^ 2 * deriv (deriv f) y := by
  have hi (u v : ℝ) : (D18.xy u v).im = v := by simp [D18.xy]
  simp only [D18.coord, hi, deriv_const', zero_add]

#print axioms coord_im

theorem dc_eq (α β p s : ℂ) (a : ℝ)
    (ha : α * (α - 1) = -(a : ℂ)) (hb : β * (β - 1) = -(a : ℂ))
    (x y : ℝ) (hy : 0 < y) :
    D18.coord (fun z : ℂ => FoldPairs.dc α β p s z.im) x y =
      (a : ℂ) * FoldPairs.dc α β p s y := by
  rw [coord_im, dc_second α β p s y hy]
  unfold FoldPairs.dc
  rw [mul_assoc p α (α - 1), mul_assoc s β (β - 1), ha, hb]
  calc
    _ = (a : ℂ) * (p * ((y : ℂ) ^ 2 * (y : ℂ) ^ (α - 1 - 1)) +
                    s * ((y : ℂ) ^ 2 * (y : ℂ) ^ (β - 1 - 1))) := by ring
    _ = _ := by rw [cpow_shift α y hy, cpow_shift β y hy]

#print axioms dc_eq

end Lemma31
end R28
end GoldbachBelowTwo.Hydra051.Independent
