import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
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
namespace R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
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
namespace Lemma03
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem W_ne {v : ℝ} (hv : 0 < v) {t : ℂ} (he : 1 / 4 + t ^ 2 = (v : ℂ))
    (n : ℕ) (hn : 0 < n) :
    ∃ y : ℝ, 0 < y ∧ W0 (Complex.I * t) (4 * Real.pi * n * y) ≠ 0 := by
  obtain ⟨y, hy, h⟩ := R9.F11.nonzero hv (Int.natCast_ne_zero.mpr hn.ne')
  refine ⟨y, hy, ?_⟩
  rw [B9.radial_eq he]
  simpa only [R9.radial, Int.natAbs_natCast] using h

#print axioms W_ne

/-- On a tail with positive potential, the real inner product of the radial solution
and its derivative is strictly increasing. Hence there is at most one zero there. -/
theorem radial_eventually_ne {v : ℝ} (hv : 0 < v) {m : ℤ} (hm : m ≠ 0) :
    ∀ᶠ y : ℝ in atTop, R9.radial v m y ≠ 0 := by
  let w := R9.radial v m
  have hw : R9.ODE (R9.pot v m) w := R9.Radial.equation_row hv hm
  have hz : R9.ODE (R9.pot v m) (fun _ ↦ 0) := by
    intro y _
    simp only [deriv_const', mul_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  have slope (y : ℝ) (hy : 0 < y) (h : w y = 0) : deriv w y ≠ 0 := by
    intro hd
    have heq := R9.F10.uniq (R9.Radial.pot_cont v m) hw hz hy h (by simpa using hd)
    obtain ⟨z, hz', hn⟩ := R9.F11.nonzero hv hm
    exact hn (heq hz')
  let q := fun y : ℝ ↦ R9.frequency m ^ 2 - v / y ^ 2
  have hf : 0 < R9.frequency m := by
    have := Int.natAbs_pos.mpr hm
    unfold R9.frequency
    positivity
  have hlim : Tendsto (fun y : ℝ ↦ v / y ^ 2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_div_atTop v
  have htail : ∀ᶠ y : ℝ in atTop, 0 < y ∧ 0 < q y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (pow_pos hf 2))] with y hy h
    exact ⟨hy, sub_pos.mpr h⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp htail
  let E := fun y : ℝ ↦ inner ℝ (w y) (deriv w y)
  have dE (y : ℝ) (hy : a ≤ y) :
      HasDerivAt E (q y * ‖w y‖ ^ 2 + ‖deriv w y‖ ^ 2) y := by
    obtain ⟨h, h'⟩ := hw y (ha y hy).1
    have eq : R9.pot v m y * w y = q y • w y := by
      simp only [R9.pot, q, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_pow]
    rw [eq] at h'
    simpa only [E, real_inner_smul_right, real_inner_self_eq_norm_sq] using
      HasDerivAt.inner ℝ h h'
  have inc : StrictMonoOn E (Ici a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun y hy ↦ (dE y hy).continuousAt.continuousWithinAt) ?_
    intro y hy
    have hay : a ≤ y := interior_subset hy
    obtain ⟨hy', hq⟩ := ha y hay
    rw [(dE y hay).deriv]
    by_cases h : w y = 0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq.le (sq_nonneg _))
        (pow_pos (norm_pos_iff.mpr (slope y hy' h)) 2)
    · exact add_pos_of_pos_of_nonneg (mul_pos hq (pow_pos (norm_pos_iff.mpr h) 2))
        (sq_nonneg _)
  by_cases h : ∃ x : ℝ, a ≤ x ∧ w x = 0
  · obtain ⟨x, hx, hx0⟩ := h
    filter_upwards [eventually_gt_atTop x] with y hy
    change w y ≠ 0
    intro hy0
    have hlt := inc (show x ∈ Ici a from hx) (show y ∈ Ici a from hx.trans hy.le) hy
    simp [E, hx0, hy0] at hlt
  · filter_upwards [eventually_ge_atTop a] with y hy
    exact fun hy0 ↦ h ⟨y, hy, hy0⟩

#print axioms radial_eventually_ne

theorem eventually_ne {v : ℝ} (hv : 0 < v) {t : ℂ} (he : 1 / 4 + t ^ 2 = (v : ℂ))
    (n : ℕ) (hn : 0 < n) :
    ∀ᶠ y : ℝ in atTop, W0 (Complex.I * t) (4 * Real.pi * n * y) ≠ 0 := by
  filter_upwards [radial_eventually_ne hv (Int.natCast_ne_zero.mpr hn.ne')] with y h
  rw [B9.radial_eq he]
  simpa only [R9.radial, Int.natAbs_natCast] using h

#print axioms eventually_ne

end Lemma03
end R42
end GoldbachBelowTwo.Hydra051.Independent
