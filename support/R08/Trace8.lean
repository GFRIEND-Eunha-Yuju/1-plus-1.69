import Extend8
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

namespace NoGap
variable {q : ℕ} [NeZero q]

theorem equality (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      mainValue D b h n f :=
  (Geometry17.finite_side q b h n hf).trans
    (scalar u v (selected (classical_large (unpack s))) (d14_grh_iff.mpr g) D b h n hh hn f hf)

theorem concrete (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) : Concrete23 := by
  intro q hq
  let L := classical_large (unpack s)
  let D := (R7.fixed L q).toPair
  refine ⟨D.F,D.K,D.base,infinityW q,frickeRows (infinityW q),D.ei,D.ew,D.hol,
    spatial_constructed q,?_⟩
  intro b h n hh hn f hf
  have r := selected L
  have bound := P39.bands_of_pascadi39 (P39.frames_of_selected r) (P39.all_bases r)
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bound D.base D.ei D.ew D.hol b hf.1 hf.2.1 hf.2.2 hh hn
  have hi := mixed_integrable (q:=q) (estimate24 u) (d14_grh_iff.mpr g) b hh hn hf
  have eq := equality u v s g D b hh hn hf
  unfold mainValue at eq
  refine ⟨_,_,hm.hasSum,hi,?_,eq⟩
  cases b
  · exact (hk rfl).hasSum
  · rfl

theorem on_pair (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    AxisAcross q D.F D.K b h n f (incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n) := by
  let t := selected (classical_large (unpack s))
  have a := d14_grh_iff.mpr g
  have bound := P39.bands_of_pascadi39 (P39.frames_of_selected t) (P39.all_bases t)
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bound D.base D.ei D.ew D.hol b hf.1 hf.2.1 hf.2.2 hh hn
  have val := equality u v s g D b hh hn hf
  unfold mainValue at val
  refine E05.axis_of_fixed hm.hasSum (mixed_integrable (estimate24 u) a b hh hn hf) ?_ val
  cases b
  · exact (hk rfl).hasSum
  · rfl

#print axioms equality
#print axioms concrete
#print axioms on_pair
#check @exact_residual
#check @R6.Sources.to_maass
#check @B4.ens215_of_printed
#check @R6.Sources.to_hol
#check @R6.Sources.gap_from_rows
#check @B6.laplacian_iff_gap
#check @R7.get_gap
#check @Cut59.exact_mixed23
end NoGap

end R8
end GoldbachBelowTwo.Hydra051.Independent
