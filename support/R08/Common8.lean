import CommonSystem
import ScalarII8
import Trace8
import E13
import E14
import E15
import E16
import E17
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

theorem system23 (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (w : Same) : Common23 := by
  intro q hq
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨A, val⟩ := w q
  let D := A.toPair
  let e := (Fintype.equivFin (IndexB q)).symm
  refine ⟨D.F,D.K,D.base,_,e.trans (seedEquiv q),fun j => Regular60.E (e j),E16.c e,E17.d e,
    D.ei,D.ew,D.hol,fun i => Regular60.extends_seed (e i),?_,E14.discrete27 s q A.S,
    E15.continuous26 g e,?_⟩
  · filter_upwards [E13.common23_rows q] with t ht i
    exact ht (e i)
  intro h hh
  obtain ⟨neg,pos⟩ := axes u s g A hh (val h hh)
  refine ⟨(E16.axisMinus_iff e).mp neg,(E16.axisPlus_iff e).mp pos,?_⟩
  intro b n hn f hf
  exact (E17.axisAcross_iff e D.F D.K b h n f).mp (NoGap.on_pair u v s g D b hh hn hf)

theorem paired (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (w : Same) :
    T17Data ∧ F07Data :=
  paired_system (system23 u v s g w)

#print axioms system23
#print axioms paired
#check @Independent.trace
#check @B6.ExceptionalGap
#print B6.ExceptionalGap
#print KSReal58.RealGap


end R8
end GoldbachBelowTwo.Hydra051.Independent
