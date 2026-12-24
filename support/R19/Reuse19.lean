import Separate10
import Trace19
import Infinity13
import Back10
import Transfer8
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
namespace R19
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
namespace Reuse19
variable {q : ℕ} [NeZero q] {h : ℕ}

/-- Read the actual coefficients of an arbitrary F07 witness.  These
two transports generalize R8.Transfer8 and do not require a Bare table. -/
theorem minus (F : Maa) (hh : 0 < h)
    (minus : NegativeSeries F q h (infinityCol q h)) :
    NegativeSeries F q h (fun j => FoldPairs.product (printed (E02.c q) h)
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

theorem plus (F : Maa) (H : HolData) (hh : 0 < h)
    (plus : Plus F H q h (sameII q h)) :
    Plus F H q h (fun l => FoldPairs.product (printed (E02.c q) h) (printed (E02.c q) l)) := by
  intro l hl f hf
  obtain ⟨d,k,hd,hk,hi,r⟩ := plus l hl f hf
  have he := printed_ii q (Int.natCast_ne_zero.mpr hh.ne') (Int.natCast_ne_zero.mpr hl.ne')
  have eq := he.mul (EventuallyEq.refl _ (Scalar208.kernel false f))
  refine ⟨d,k,hd,hk,hi.congr eq.symm,?_⟩
  unfold halfValue at r ⊢
  exact r.trans (congrArg (fun x : ℂ => d + k + (1 / (4 * Real.pi) : ℂ) * x)
    (integral_congr_ae eq).symm)

/-- Only the first three components of FDiagonal are needed. The two
estimate columns are taken from the canonical incident family. -/
theorem diag (F : Maa) (hh : 0 < h) (diagF : FDiagonal F q h) :
    Diagonals F h (printed (E02.c q) h)
      (fun j ↦ printed (E02.c q) (Review101.idx true (j+1))) := by
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨u,x,y,_⟩ := diagF
  exact ⟨u,x,y,G19.cont_printed false hh,fun j ↦ G19.cont_printed true (Nat.succ_pos j)⟩

/-- A witness for F07Data need not have been chosen by a trace formula.
Its actual discrete tables, including both expansions, work for T17Data. -/
theorem transfer (s : Mixed18.SieveInfty) (mix : Concrete23) (rows : F07Data) :
    T17Data := by
  have sv := Rotate.sieve s.choose s.choose_spec
  have page := R10.Kuz.Fiber.reverse Proven.topa sv mix
  intro q hq b f hf h n hh hn
  obtain ⟨F,H,base,ei,ew,hol,_,fd,mi,pl⟩ := rows q h hh
  let D : Article4.Pair q := ⟨F,H,base,ei,ew,hol⟩
  have cross := R10.Local.on_pair Proven.topa page sv D b hh hn hf
  refine ⟨F,H,base.discrete,_,E02.U q,E02.c q,E02.d q,ei,ew,
    fun i ↦ ⟨_,base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,G19.squared q,
    diag F hh fd,minus F hh mi,
    fun _ ↦ ⟨fun w i ↦ (hol w).cusp i,plus F H hh pl⟩,
    E05.across_fixed (spatial_constructed q) cross (E02.enum q) EventuallyEq.rfl
      (E02.charts q).1 (E02.charts q).2 hh hn⟩
  filter_upwards [E01.smooth_actual q] with t ht hp j
  exact (ht hp (E02.enum q j)).1

theorem paired_iff (s : Mixed18.SieveInfty) (mix : Concrete23) :
    (T17Data ∧ F07Data) ↔ F07Data :=
  ⟨And.right, fun d => ⟨transfer s mix d,d⟩⟩

#print axioms transfer
#print axioms paired_iff
end Reuse19
end R19
end GoldbachBelowTwo.Hydra051.Independent
