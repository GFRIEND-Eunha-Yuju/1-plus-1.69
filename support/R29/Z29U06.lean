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
namespace Lemma06

theorem fderiv_xy (F : ℂ → ℂ) (z : ℂ) (x y : ℝ) :
    fderiv ℝ F z (D18.xy x y) =
      (x : ℂ) * PlaneR28.dir 1 F z + (y : ℂ) * PlaneR28.dir Complex.I F z := by
  have hxy : D18.xy x y = x • (1 : ℂ) + y • Complex.I := by
    simp [D18.xy, Complex.real_smul]
  rw [hxy, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rfl

theorem radial_sym (F G : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ F D18.U)
    (hg : ContDiffOn ℝ ∞ G D18.U) (hs : ∀ z : ℂ, 0 < z.im → F z = G (-z⁻¹))
    (x y : ℝ) (hy : 0 < y) (hc : x^2 + y^2 = 1)
    (he : (-(D18.xy x y)⁻¹) = D18.xy (-x) y)
    (hd : HasDerivAt (fun t : ℝ => -(((1+t : ℝ) : ℂ) * D18.xy x y)⁻¹)
      (-(D18.xy (-x) y)) 0) :
    fderiv ℝ F (D18.xy x y) (D18.xy x y) =
      -fderiv ℝ G (D18.xy (-x) y) (D18.xy (-x) y) := by
  -- The circle condition has already been used in the supplied identities he and hd.
  clear hc
  let p : ℝ → ℂ := fun t => ((1+t : ℝ) : ℂ) * D18.xy x y
  let q : ℝ → ℂ := fun t => -(p t)⁻¹
  have hp0 : p 0 = D18.xy x y := by simp [p]
  have hq0 : q 0 = D18.xy (-x) y := by change -(p 0)⁻¹ = _; rw [hp0, he]
  have hp : HasDerivAt p (D18.xy x y) 0 := by
    simpa only [Complex.ofReal_one, one_mul] using!
      ((hasDerivAt_id' (0 : ℝ)).const_add 1).ofReal_comp.mul_const (D18.xy x y)
  have hq : HasDerivAt q (-(D18.xy (-x) y)) 0 := hd
  have mem (a : ℝ) : D18.xy a y ∈ D18.U := by
    change 0 < (D18.xy a y).im
    simpa [D18.xy] using hy
  have hF := ((hf.contDiffAt (D18.openU.mem_nhds (mem x))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hG := ((hg.contDiffAt (D18.openU.mem_nhds (mem (-x)))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq0.symm
  have hnear : (F ∘ p) =ᶠ[𝓝 (0 : ℝ)] (G ∘ q) := by
    have h0 : p 0 ∈ D18.U := hp0.symm ▸ mem x
    filter_upwards [hp.continuousAt.eventually (D18.openU.eventually_mem h0)] with t ht
    exact hs (p t) ht
  simpa only [map_neg] using hF.unique (hG.congr_of_eventuallyEq hnear)

#print axioms fderiv_xy
#print axioms radial_sym

end Lemma06
end R29
end GoldbachBelowTwo.Hydra051.Independent
