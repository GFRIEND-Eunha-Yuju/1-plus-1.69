import Separate10
import Cover11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Bridge
open R8
variable {q : ℕ} [NeZero q] {h : ℕ}

theorem negative (F : Maa) (hh : 0 < h)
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

theorem positive (F : Maa) (H : HolData) (hh : 0 < h)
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
end Bridge
namespace Bridge
open R8
variable {q : ℕ} [NeZero q] {h : ℕ}

theorem diagonal (F : Maa) (hh : 0 < h) (d : FDiagonal F q h) :
    Diagonals F h (printed (E02.c q) h)
      (fun j => printed (E02.c q) (Review101.idx true (j+1))) := by
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨p,a,b,_,_⟩ := d
  exact ⟨p,a,b,G19.cont_printed false hh,fun j => G19.cont_printed true (Nat.succ_pos j)⟩

theorem lift (u : Topa24) (s : Sieve) (v : Page.One) (forum : F07Data) : T17Data := by
  intro q hq b f hf h n hh hn
  obtain ⟨F,K,base,ei,ew,hol,_,diag,mi,pl⟩ := forum q h hh
  let D : Article4.Pair q := ⟨F,K,base,ei,ew,hol⟩
  have cross := R10.Local.on_pair u v s D b hh hn hf
  refine ⟨F,K,base.discrete,_,E02.U q,E02.c q,E02.d q,ei,ew,
    fun i ↦ ⟨_,base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,G19.squared q,
    diagonal F hh diag,negative F hh mi,
    fun _ ↦ ⟨fun w i ↦ (hol w).cusp i,positive F K hh pl⟩,
    E05.across_fixed (spatial_constructed q) cross (E02.enum q) EventuallyEq.rfl
      (E02.charts q).1 (E02.charts q).2 hh hn⟩
  filter_upwards [E01.smooth_actual q] with t ht hp j
  exact (ht hp (E02.enum q j)).1

theorem from_concrete (u : Topa24) (s : Sieve) (v : Concrete23) :
    F07Data → T17Data := lift u s (Kuz.Fiber.reverse u s v)

theorem drop (u : Topa24) (s : Sieve) (v : Concrete23) :
    T17Data ∧ F07Data ↔ F07Data :=
  ⟨And.right,fun x => ⟨from_concrete u s v x,x⟩⟩

theorem from_atoms (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Sampling.Atoms) : F07Data → T17Data := by
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact lift (R10.Journal.kernels.mp u) w
    (Kuz.Fiber.one (R10.Journal.kernels.mp u) w (Sampling.one (R10.Journal.kernels.mp u) w v))

#print axioms negative
#print axioms positive
#print axioms diagonal
#print axioms lift
#print axioms drop
#print axioms from_concrete
#print axioms from_atoms
end Bridge
end R11
end GoldbachBelowTwo.Hydra051.Independent
