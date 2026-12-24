import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace D06

theorem row_gap (ks : B6.LaplacianKS) : R6.Sources.Gap := by
  intro q inst S i hlt
  have hp : 0 < S.F.ev i := S.rows.positive i
  have hf : IsMaassCuspForm q (spec (S.F.ev i)) (S.F.form i) :=
    (S.rows.fourier i).maass (NeZero.pos q) hp
  have hn : S.F.form i ≠ 0 := by
    intro h
    have hg : (∫ z, S.F.form i z * conj (S.F.form i z) ∂areaAt q) = 1 := by
      simpa using S.rows.gram i i
    simp [h] at hg
  exact (B6.ks_sqrt_iff _).mpr
    (B6.laplacian_iff_gap.mp ks q (NeZero.pos q) _ _ hf hn _ hp hlt (spec_sq _).symm)

theorem row_iff (m : R6.Sources.Maass) : R6.Sources.Gap ↔ B6.LaplacianKS :=
  ⟨R6.Sources.gap_from_rows m, row_gap⟩

theorem branches {a : ℝ} {t : ℂ} (he : 1 / 4 + t^2 = (a : ℂ)) :
    t = spec a ∨ t = -spec a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  exact add_left_cancel (he.trans (spec_sq a).symm)

theorem imaginary {a : ℝ} {t : ℂ} (ha : a < 1/4)
    (he : 1 / 4 + t^2 = (a : ℂ)) :
    |t.im| = Real.sqrt (1/4 - a) := by
  rcases branches he with rfl | rfl <;>
    rw [spec, ite_eq_left ha, Review207.Scalar216.theta] <;>
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]

theorem row_iff_im : R6.Sources.Gap ↔
    ∀ q : ℕ, ∀ [NeZero q], ∀ S : R6.Bare q, ∀ i,
      S.F.ev i < 1/4 → |(S.t i).im| ≤ 7/64 := by
  constructor <;> intro k q inst S i ha
  · rw [imaginary ha (S.eig i)]
    exact k q S i ha
  · rw [← imaginary ha (S.eig i)]
    exact k q S i ha

/-- Pointwise consequence of Pascadi, Thm. 3.3. A single row family
supplies attainment at this q. No uniform existence input is needed. -/
theorem from_first (h : ∀ q : ℕ, 1 ≤ q →
    Real.sqrt (max 0 (1/4 - firstValue q)) ≤ 7/64) : R6.Sources.Gap := by
  intro q inst S i _
  obtain ⟨H, _⟩ := C20.exists_petersson (NeZero.pos q)
  have b := S.base H
  have le : firstValue q ≤ S.F.ev i :=
    (firstValue_least b).2 ⟨S.rows.positive i, _, _, b.cusp i, b.nz i, (spec_sq _).symm⟩
  exact (Real.sqrt_le_sqrt ((sub_le_sub_left le (1/4 : ℝ)).trans
    (le_max_right _ _))).trans (h q (NeZero.pos q))

theorem from_p26 (p : Review207.Scalar216.P26 firstValue) :
    R6.Sources.Gap := by
  have nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ firstValue q := by
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun a ha => ha.1.le)
  apply from_first
  intro q hq
  have lo : 975 / 4096 ≤ firstValue q :=
    (Review207.Paper.p26_nn (first := firstValue) nn).mp p q hq
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 7/64)]
  exact max_le (sq_nonneg _) (by linarith only [lo])

#print Review207.Scalar216.theta
#print Review207.Scalar216.P26
#print firstValue
#print Review207.Scalar216.CuspValues
#print axioms from_first
#print axioms from_p26
#print axioms row_gap
#print axioms row_iff
#print axioms row_iff_im
#print laplacian
#print spec
end D06
end R7
end GoldbachBelowTwo.Hydra051.Independent
