import Atlas8
import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

variable {q : ℕ} [NeZero q] {h : ℕ}

theorem negative_on_chart (L : Bare q) (hh : 0 < h)
    (minus : NegativeSeries L.F q h (infinityCol q h)) :
    NegativeSeries L.F q h (fun j => FoldPairs.product (printed (E02.c q) h)
      (printed (E02.c q) (Review101.idx true (j+1)))) := by
  intro j
  obtain ⟨hm,f⟩ := minus j
  have he := printed_ii q (Int.natCast_ne_zero.mpr hh.ne') (idx_ne true (Nat.succ_pos j))
  refine ⟨hm.congr he.symm,?_⟩
  intro u hu
  obtain ⟨d,hd,hi,r⟩ := f u hu
  have eq := (EventuallyEq.refl _ (fun t : ℝ => negK u t)).mul he
  refine ⟨d,hd,hi.congr eq.symm,?_⟩
  exact (congrArg (fun x : ℂ => d + (1 / (4 * Real.pi) : ℂ) * x)
    (integral_congr_ae eq)).trans r

theorem positive_on_chart (L : Bare q) (H : HolData) (hh : 0 < h)
    (plus : Plus L.F H q h (sameII q h)) :
    Plus L.F H q h (fun l => FoldPairs.product (printed (E02.c q) h) (printed (E02.c q) l)) := by
  intro l hl f hf
  obtain ⟨d,k,hd,hk,hi,r⟩ := plus l hl f hf
  have he := printed_ii q (Int.natCast_ne_zero.mpr hh.ne') (Int.natCast_ne_zero.mpr hl.ne')
  have eq := he.mul (EventuallyEq.refl _ (Scalar208.kernel false f))
  refine ⟨d,k,hd,hk,hi.congr eq.symm,?_⟩
  unfold halfValue at r ⊢
  exact r.trans (congrArg (fun x : ℂ => d + k + (1 / (4 * Real.pi) : ℂ) * x)
    (integral_congr_ae eq).symm)

#print axioms negative_on_chart
#print axioms positive_on_chart
#print halfValue
#print T17Data
#print F07Data

end R8
end GoldbachBelowTwo.Hydra051.Independent
