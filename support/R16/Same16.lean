import M05
import M06
import M04
import Every16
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Canon
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R14.Fixed14

theorem change (s : R7.Published.Sieve)
    (q : ℕ) [NeZero q] (C C' : Spatial.CuspBasis q) (H H' : HolData)
    (J J' : Incident q) (a : B2.AreaHol q H) (a' : B2.AreaHol q H')
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f} (hf : FoldPairs.test f) :
    TwoCusps.identity C H J false b h n f ↔ TwoCusps.identity C' H' J' false b h n f := by
  unfold TwoCusps.identity
  rw [M06.maa s q C C' b hh hn hf, M04.cont q J J' b hh hn hf, M05.hol q H H' a a' b hh hn hf]

theorem self_chart (D : Original.Bases) (s : Rotate.Infinity D) :
    All false ↔ Self D := by
  have r := Rotate.sieve D s
  constructor
  · exact fun v q _ b h n hh hn _ => v q (D q) (D.atQ q).H (D.atQ q).J (D.atQ q).area b h n hh hn
  intro v q _ C H J a b h n hh hn f hf
  apply (change r q (D q) C (D.atQ q).H H (D.atQ q).J J (D.atQ q).area a b hh hn hf).mp
  exact (Rows14.same r (D q) (D.atQ q).area (D.atQ q).J b hf).mpr
    (fun i hi p j hj => v q b i j hi hj p f hf) h n hh hn

theorem universal (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ (All false ∧ All true) := by
  have r := Rotate.sieve D s
  refine ⟨fun v => ⟨?_,(mixed_chart D s).mp (Articles.trace ⟨D,s⟩ v)⟩, both D⟩
  intro q _ C H J a b h n hh hn f hf
  obtain ⟨C',H',J',a',w⟩ := v q false
  exact (change r q C' C H' H J' J a' a b hh hn hf).mp (w b h n hh hn f hf)

theorem fixed (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ (Self D ∧ Higher D) := by
  rw [universal D s, self_chart D s, mixed_iff D s]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,at_one D h.1,h.2⟩⟩

theorem gap_to_data (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ (Self D ∧ Concrete23) := by
  rw [fixed D s,Disjoint.trace_iff D s]
  exact ⟨fun h => ⟨h.1,at_one D h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

#print axioms change
#print axioms self_chart
#print axioms universal
#print axioms fixed
#print axioms gap_to_data
end Canon

end R16
end GoldbachBelowTwo.Hydra051.Independent
