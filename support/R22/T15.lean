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
namespace Piece15

/-- The support of a nonzero tensor forces 4 u w (1 + s²) = x²
with u w bounded below by a positive constant. -/
private theorem angle_mem {x a s w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (h : a ≤ Jacobian19.lower (x / Real.sqrt (1 + s^2)) w * w) :
    s ∈ Icc (-Real.sqrt (x^2 / (4*a))) (Real.sqrt (x^2 / (4*a))) := by
  have he : Jacobian19.lower (x / Real.sqrt (1+s^2)) w * w =
      (x / Real.sqrt (1+s^2))^2 / 4 := by
    unfold Jacobian19.lower
    field_simp
  rw [he, div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by norm_num),
    le_div_iff₀ (by positivity)] at h
  apply (Real.sq_le (by positivity)).mp
  rw [le_div_iff₀ (by positivity)]
  linarith only [h, ha]

/-- Absolute integrability in the angular and height variables. -/
theorem integrableOn_geometric (F H : ℝ → ℂ) (hF : FoldPairs.test F)
    (hH : FoldPairs.test H) (x : ℝ) (_hx : 0 < x) :
    IntegrableOn (fun p : ℝ × ℝ =>
      F (Jacobian19.lower (x / Real.sqrt (1+p.1^2)) p.2) * H p.2 *
        Heights19.phase (Jacobian19.lower (x / Real.sqrt (1+p.1^2)) p.2) p.2 p.1 /
        (p.2 : ℂ) / (Real.sqrt (1+p.1^2) : ℂ)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have hmin : ∃ a : ℝ, 0 < a ∧ ∀ q ∈ tsupport F ×ˢ tsupport H, a ≤ q.1 * q.2 := by
    refine (hF.2.1.isCompact.prod hH.2.1.isCompact).exists_forall_le'
      (continuous_fst.mul continuous_snd).continuousOn ?_
    intro q hq
    exact mul_pos (hF.2.2 hq.1) (hH.2.2 hq.2)
  obtain ⟨a, ha, hlow⟩ := hmin
  let R := Real.sqrt (x^2 / (4*a))
  let K := Icc (-R) R ×ˢ tsupport H
  let u := fun p : ℝ × ℝ => Jacobian19.lower (x / Real.sqrt (1+p.1^2)) p.2
  let f := fun p : ℝ × ℝ => F (u p) * H p.2 * Heights19.phase (u p) p.2 p.1 /
      (p.2 : ℂ) / (Real.sqrt (1+p.1^2) : ℂ)
  have hc : ContinuousOn f K := by
    intro p hp
    have hw : 0 < p.2 := hH.2.2 hp.2
    have hr : ContinuousAt (fun q : ℝ × ℝ => Real.sqrt (1+q.1^2)) p :=
      (continuous_const.add (continuous_fst.pow 2)).sqrt.continuousAt
    have hu : ContinuousAt u p := by
      unfold u Jacobian19.lower
      exact ((continuousAt_const.div hr (by positivity)).pow 2).div
        (continuousAt_const.mul continuousAt_snd) (by positivity)
    have he : ContinuousAt (fun q => Heights19.phase (u q) q.2 q.1) p := by
      unfold Heights19.phase
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_snd.sub hu).mul continuousAt_fst)).mul continuousAt_const).cexp
    apply ContinuousAt.continuousWithinAt
    exact ((((hF.1.continuous.continuousAt.comp hu).mul
      (hH.1.continuous.continuousAt.comp continuousAt_snd)).mul he).div
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)
      (Complex.ofReal_ne_zero.mpr hw.ne')).div
      (Complex.continuous_ofReal.continuousAt.comp hr)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hi : IntegrableOn f K := hc.integrableOn_compact
    (isCompact_Icc.prod hH.2.1.isCompact)
  refine (hi.integrable_of_forall_notMem_eq_zero ?_).integrableOn
  intro p hp
  by_cases h₁ : F (u p) = 0
  · simp [f, h₁]
  by_cases h₂ : H p.2 = 0
  · simp [f, h₂]
  have hm := subset_tsupport H h₂
  exact (hp ⟨angle_mem ha (hH.2.2 hm)
    (hlow (u p, p.2) ⟨subset_tsupport F h₁, hm⟩), hm⟩).elim

/-- Fubini with height as the outer variable. -/
theorem geometric_reverse (F H : ℝ → ℂ) (hF : FoldPairs.test F)
    (hH : FoldPairs.test H) (x : ℝ) (hx : 0 < x) :
    Heights19.geometric (fun u w => F u * H w) x =
      ∫ w in Ioi (0 : ℝ), ∫ s : ℝ,
        F (Jacobian19.lower (x / Real.sqrt (1+s^2)) w) * H w *
          Heights19.phase (Jacobian19.lower (x / Real.sqrt (1+s^2)) w) w s /
          (w : ℂ) / (Real.sqrt (1+s^2) : ℂ) := by
  have hi := integrableOn_geometric F H hF hH x hx
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  unfold Heights19.geometric Heights19.slice
  simp only [← integral_div]
  exact integral_integral_swap hi

#print axioms integrableOn_geometric
#print axioms geometric_reverse
end Piece15
end R22
end GoldbachBelowTwo.Hydra051.Independent
