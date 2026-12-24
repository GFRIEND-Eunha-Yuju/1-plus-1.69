import E02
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

variable {q : ℕ} [NeZero q]

theorem result_value (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (k : P26) :
    Scalar151 (selected (classical_large (unpack s))) := by
  let t := selected (classical_large (unpack s))
  have a := d14_grh_iff.mpr g
  have e := gap (classical_large (unpack s)) (specialize k)
  have eq := mixed_to_kuznetsov (Sources.to_mixed (one_to_source u t a e v))
  exact Article5.scalar u (trace_of_paper eq) t a e

/-- Use the *given* complete frame, even when the trace was supplied
on a different Hecke basis. No point or one-frequency bound is used. -/
theorem on_pair (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (k : P26)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    AxisAcross q D.F D.K b h n f (incomingDensity (infinityW q) (frickeRows (infinityW q)) b h n) := by
  let t := selected (classical_large (unpack s))
  have a := d14_grh_iff.mpr g
  have e := gap (classical_large (unpack s)) (specialize k)
  have p := result_value u v s g k q b h n hh hn f hf
  have bound := P39.bands_of_pascadi39 (P39.frames_of_selected t) (P39.all_bases t)
  have ex := gap_frames (P39.frames_of_selected t) (parameterBound_of_topa15 e)
  obtain ⟨hm,hk⟩ := TwoRoot75.sums (estimate24 u) bound ex D.base D.ei D.ew D.hol
    b hf.1 hf.2.1 hf.2.2 hh hn
  have val : kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      mainValue D b h n f :=
    (Geometry17.finite_side q b h n hf).trans
      (p.trans (main_eq u t a e (pick t q) D b hh hn hf))
  unfold mainValue at val
  refine E05.axis_of_fixed hm.hasSum (mixed_integrable (estimate24 u) a b hh hn hf) ?_ val
  cases b
  · exact (hk rfl).hasSum
  · rfl

theorem everywhere (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (k : P26)
    (D : Article4.Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Across q D.F D.K b h n f (FoldPairs.product (printed (E02.c q) h)
      (printed (E02.d q) (Review101.idx b n))) :=
  E05.across_fixed (spatial_constructed q) (on_pair u v s g k D b hh hn hf)
    (E02.enum q) EventuallyEq.rfl (E02.charts q).1 (E02.charts q).2 hh hn

#print axioms on_pair
#print axioms everywhere

end R8
end GoldbachBelowTwo.Hydra051.Independent
