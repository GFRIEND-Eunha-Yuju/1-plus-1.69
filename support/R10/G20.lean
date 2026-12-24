import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G20

/-! BHM (2007), (1.1) and (2.5), specialized to weight zero and trivial character. -/

section Parameter
variable {a : ℝ} {t : ℂ}

/-- Above and at the transition the two square roots have zero imaginary part. -/
theorem im_zero (e : 1 / 4 + t ^ 2 = (a : ℂ)) (h : 1 / 4 ≤ a) : t.im = 0 := by
  rcases R7.D06.branches e with rfl | rfl <;> rw [spec, ite_eq_right (not_lt.mpr h)] <;> simp

theorem at_quarter (e : 1 / 4 + t ^ 2 = ((1 / 4 : ℝ) : ℂ)) : t = 0 := by
  rcases R7.D06.branches e with rfl | rfl <;> simp [spec]

/-- Both signs are allowed. The real square root vanishes on nonpositive inputs. -/
theorem abs_im_eq_sqrt (e : 1 / 4 + t ^ 2 = (a : ℂ)) :
    |t.im| = Real.sqrt (1 / 4 - a) := by
  rcases lt_or_ge a (1 / 4) with h | h
  · exact R7.D06.imaginary h e
  · rw [im_zero e h, abs_zero, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]

theorem at_cutoff (e : 1 / 4 + t ^ 2 = ((975 / 4096 : ℝ) : ℂ)) :
    |t.im| = 7 / 64 := by
  rw [abs_im_eq_sqrt e, show (1 : ℝ) / 4 - 975 / 4096 = (7 / 64) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 64)]

theorem parameter_iff (e : 1 / 4 + t ^ 2 = (a : ℂ)) :
    975 / 4096 ≤ a ↔ |t.im| ≤ 7 / 64 := by
  rw [abs_im_eq_sqrt e]
  exact (B6.ks_sqrt_iff a).symm

end Parameter

variable (D : R9.Original.Bases)

/-- The choice of level preserves both sequences with their original row indices. -/
theorem same_rows (q : ℕ) [NeZero q] :
    (D.atQ q).S.F.ev = (D q).ev ∧ (D.atQ q).S.F.form = (D q).form :=
  (R7.at_level (D q).rows.catalogue.data).choose_spec

theorem row_eig (q : ℕ) [NeZero q] (i : ℕ) :
    1 / 4 + (D.atQ q).S.t i ^ 2 = ((D q).ev i : ℂ) := by
  rw [← (same_rows D q).1]
  exact (D.atQ q).S.eig i

/-- The chosen level has a canonical sign, even on repeated eigenvalues. -/
theorem row_branch (q : ℕ) [NeZero q] (i : ℕ) :
    (D.atQ q).S.t i = spec ((D q).ev i) := by
  rw [(D.atQ q).branch, Function.comp_apply, (same_rows D q).1]

theorem repeated (q : ℕ) [NeZero q] (i j : ℕ) (h : (D q).ev i = (D q).ev j) :
    (D.atQ q).S.t i = (D.atQ q).S.t j := by
  rw [row_branch D q i, row_branch D q j, h]

theorem row_iff (q : ℕ) [NeZero q] (i : ℕ) :
    (975 : ℝ) / 4096 ≤ (D q).ev i ↔ |((D.atQ q).S.t i).im| ≤ 7 / 64 :=
  parameter_iff (row_eig D q i)

/-- No truncation, restriction to exceptional rows, or simplicity hypothesis. -/
theorem gap_iff_abs_im :
    R9.Original.Gap D ↔
      ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64 :=
  ⟨fun k q _ i ↦ (row_iff D q i).mp (k q i),
   fun k q _ i ↦ (row_iff D q i).mpr (k q i)⟩

/-- Each row occurs in any other complete basis at the same level.
This is a statement about eigenvalues, with no claim of unique matching. -/
theorem match_row (E : R9.Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) :
    ∃ j : ℕ, (E q).ev j = (D q).ev i := by
  rw [← (same_rows D q).1, ← (same_rows E q).1]
  have b := (D.atQ q).S.base (D.atQ q).H
  have hx : (D.atQ q).S.F.ev i ∈ Review207.Scalar216.CuspValues q :=
    ⟨b.pos i, _, _, b.cusp i, b.nz i, (spec_sq _).symm⟩
  exact realized_at ((E.atQ q).S.base (E.atQ q).H) hx

theorem transfer (E : R9.Original.Bases) (k : R9.Original.Gap D) : R9.Original.Gap E := by
  intro q inst i
  obtain ⟨j, h⟩ := match_row E D q i
  exact (k q j).trans_eq h

/-- In particular the parameter bound may be tested on a different complete eigenbasis. -/
theorem gap_iff_abs_im_on (E : R9.Original.Bases) :
    R9.Original.Gap D ↔
      ∀ (q : ℕ) [NeZero q] (i : ℕ), |((E.atQ q).S.t i).im| ≤ (7 : ℝ) / 64 :=
  Iff.trans ⟨transfer D E, transfer E D⟩ (gap_iff_abs_im E)

#check @gap_iff_abs_im_on
#print axioms match_row
#print axioms transfer
#print axioms gap_iff_abs_im_on
#check @gap_iff_abs_im
#print axioms im_zero
#print axioms at_quarter
#print axioms abs_im_eq_sqrt
#print axioms at_cutoff
#print axioms parameter_iff
#print axioms same_rows
#print axioms row_eig
#print axioms row_branch
#print axioms repeated
#print axioms row_iff
#print axioms gap_iff_abs_im

end G20
end R10
end GoldbachBelowTwo.Hydra051.Independent
