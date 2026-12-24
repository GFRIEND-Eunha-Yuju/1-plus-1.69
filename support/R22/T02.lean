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

namespace Piece02

/-- A vertical line is a proper real affine subspace of the complex plane. -/
private lemma volume_vertical_line (a : ℝ) :
    volume {w : ℂ | w.re = a} = 0 := by
  let A : AffineSubspace ℝ ℂ :=
    { carrier := {w : ℂ | w.re = a}
      smul_vsub_vadd_mem' := by
        intro c p q r hp hq hr
        change p.re = a at hp
        change q.re = a at hq
        change r.re = a at hr
        change (c • (p - q) + r).re = a
        rw [Complex.add_re, Complex.smul_re, Complex.sub_re, hp, hq, hr,
          sub_self, smul_zero, zero_add] }
  refine Measure.addHaar_affineSubspace volume A ?_
  intro h
  have hm : ((a + 1 : ℝ) : ℂ) ∈ A := by
    rw [h]
    exact Set.mem_univ _
  change ((a + 1 : ℝ) : ℂ).re = a at hm
  rw [Complex.ofReal_re] at hm
  exact (lt_add_one a).ne hm.symm

/-- The boundary of the standard modular fundamental domain has zero hyperbolic volume. -/
theorem volume_fd_sdiff_fdo :
    volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine setLIntegral_measure_zero _ _ ?_
  refine measure_mono_null ?_ (measure_union_null
    (Measure.addHaar_sphere volume (0 : ℂ) 1)
    (measure_union_null (volume_vertical_line (1 / 2)) (volume_vertical_line (-(1 / 2)))))
  rintro _ ⟨z, ⟨⟨hn, hr⟩, hout⟩, rfl⟩
  rcases lt_or_eq_of_le hn with hlt | heq
  · right
    have ha : |z.re| = 1 / 2 :=
      hr.antisymm (le_of_not_gt fun h ↦ hout ⟨hlt, h⟩)
    exact eq_or_eq_neg_of_abs_eq ha
  · left
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_def, ← heq, Real.sqrt_one]

#print axioms volume_fd_sdiff_fdo

end Piece02
end R22
end GoldbachBelowTwo.Hydra051.Independent
