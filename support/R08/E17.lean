import E05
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

namespace E17

variable {q m : ℕ} [NeZero q]

/-- Both columns use the same enumeration, with the spectral parameter unchanged. -/
def c (e : Fin m ≃ IndexB q) : Coeff m := fun t j ↦ infinityW q t (e j)

def d (e : Fin m ≃ IndexB q) : Coeff m := fun t j ↦ frickeRows (infinityW q) t (e j)

omit [NeZero q] in
/-- Reindex the mixed product on the whole real axis, before any integration. -/
theorem product_eq_incoming (e : Fin m ≃ IndexB q) (L R : Unscaled q)
    (b : Bool) (h n : ℕ) :
    FoldPairs.product (printed (fun t j ↦ L t (e j)) h)
      (printed (fun t j ↦ R t (e j)) (Review101.idx b n)) = incomingDensity L R b h n := by
  funext t
  unfold FoldPairs.product incomingDensity
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact T17Bridge74.factor b h n t (L t (e j) h) (R t (e j) (Review101.idx b n))

theorem incomingDensity_eq_product (e : Fin m ≃ IndexB q) (b : Bool) (h n : ℕ) :
    incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n =
      FoldPairs.product (printed (c e) h) (printed (d e) (Review101.idx b n)) :=
  (product_eq_incoming e (infinityW q) (frickeRows (infinityW q)) b h n).symm

theorem axisAcross_reindex_iff (e : Fin m ≃ IndexB q) (L R : Unscaled q)
    (F : Maa) (K : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    AxisAcross q F K b h n f (incomingDensity L R b h n) ↔
    AxisAcross q F K b h n f
      (FoldPairs.product (printed (fun t j ↦ L t (e j)) h)
        (printed (fun t j ↦ R t (e j)) (Review101.idx b n))) := by
  rw [product_eq_incoming e L R]

/-- The two whole-axis assertions have identical integrands and discrete witnesses. -/
theorem axisAcross_iff (e : Fin m ≃ IndexB q) (F : Maa) (K : HolData)
    (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    AxisAcross q F K b h n f
      (incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n) ↔
    AxisAcross q F K b h n f
      (FoldPairs.product (printed (c e) h) (printed (d e) (Review101.idx b n))) := by
  rw [incomingDensity_eq_product e]

/-- Pointwise specifications suffice when the two columns are supplied by a caller. -/
theorem axisAcross_iff_of_rows (e : Fin m ≃ IndexB q) {C D : Coeff m}
    (hc : ∀ t j, C t j = infinityW q t (e j))
    (hd : ∀ t j, D t j = frickeRows (infinityW q) t (e j))
    (F : Maa) (K : HolData) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    AxisAcross q F K b h n f
      (incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n) ↔
    AxisAcross q F K b h n f
      (FoldPairs.product (printed C h) (printed D (Review101.idx b n))) := by
  have hC : C = c e := funext fun t ↦ funext (hc t)
  have hD : D = d e := funext fun t ↦ funext (hd t)
  rw [hC, hD]
  exact axisAcross_iff e F K b h n f

variable {F : Maa} {K : HolData} {b : Bool} {h n : ℕ} {f : ℝ → ℂ}

/-- Direct output of E05 for arbitrary fixed rows with the original four hypotheses. -/
theorem axis_of_fixed (e : Fin m ≃ IndexB q) {L R : Unscaled q} {u v : ℂ}
    (hm : HasSum (Fricke64.wm q F b h n f) u)
    (hi : ∀ i, Integrable (sourceTerm b h n f L R i))
    (hk : if b then v = 0 else HasSum (fun k : Weights b ↦
          ∑ i, Fricke64.wk q F K h n f k.val i) v)
    (hv : kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
          u + SeriesBridge.full b h n f L R + v) :
    AxisAcross q F K b h n f
      (FoldPairs.product (printed (fun t j ↦ L t (e j)) h)
        (printed (fun t j ↦ R t (e j)) (Review101.idx b n))) :=
  (axisAcross_reindex_iff e L R F K b h n f).mp (E05.axis_of_fixed hm hi hk hv)

#print axioms product_eq_incoming
#print axioms incomingDensity_eq_product
#print axioms axisAcross_reindex_iff
#print axioms axisAcross_iff
#print axioms axisAcross_iff_of_rows
#print axioms axis_of_fixed

end E17
end R8
end GoldbachBelowTwo.Hydra051.Independent
