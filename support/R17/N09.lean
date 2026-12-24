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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N09

def rem (d c : ℝ) : ℝ := d - c * (⌊d / c⌋ : ℤ)

theorem bounds (c d : ℝ) (hc : 0 < c) : 0 ≤ rem d c ∧ rem d c < c := by
  unfold rem
  constructor
  · rw [sub_nonneg, mul_comm]
    exact (le_div_iff₀ hc).mp (Int.floor_le (d / c))
  · rw [sub_lt_iff_lt_add, add_comm, mul_comm c]
    simpa only [add_mul, one_mul] using (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (d / c))

theorem recovery (c d : ℝ) : rem d c + c * (⌊d / c⌋ : ℤ) = d :=
  sub_add_cancel _ _

theorem floor_add (c d : ℝ) (k : ℤ) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d < c) :
    ⌊(d + c * k) / c⌋ = k := by
  rw [Int.floor_eq_iff, le_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> linarith only [hd, hd']

theorem rem_add (c d : ℝ) (k : ℤ) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d < c) :
    rem (d + c * k) c = d := by
  rw [rem, floor_add c d k hc hd hd', add_sub_cancel_right]

theorem unique_of_sub_eq (c d e : ℝ) (k : ℤ) (hc : 0 < c)
    (hd : 0 ≤ d) (hd' : d < c) (he : 0 ≤ e) (he' : e < c)
    (h : d - e = c * k) : d = e ∧ k = 0 := by
  have hde : d = e + c * k := by rw [← h, add_comm, sub_add_cancel]
  have hk : k = 0 := calc
    k = ⌊(e + c * k) / c⌋ := (floor_add c e k hc he he').symm
    _ = ⌊d / c⌋ := by rw [← hde]
    _ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg hd hc.le, (div_lt_one hc).mpr hd'⟩
  exact ⟨by simpa [hk] using hde, hk⟩

theorem unique_left (c d e : ℝ) (k : ℤ) (hc : 0 < c)
    (hd : 0 ≤ d) (hd' : d < c) (he : 0 ≤ e) (he' : e < c)
    (h : c * k + d = e) : d = e ∧ k = 0 := by
  obtain ⟨hed, hk⟩ := unique_of_sub_eq c e d k hc he he' hd hd' (sub_eq_iff_eq_add.mpr h.symm)
  exact ⟨hed.symm, hk⟩

#print axioms bounds
#print axioms recovery
#print axioms floor_add
#print axioms rem_add
#print axioms unique_of_sub_eq
#print axioms unique_left

end N09
end R17
end GoldbachBelowTwo.Hydra051.Independent
