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

theorem bases (v : TwoCusps.Theorem23) : Nonempty Original.Bases := by
  apply Original.bases_iff.mpr
  intro q _
  obtain ⟨C,_⟩ := v q false
  exact ⟨C⟩

def All (w : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q),
    B2.AreaHol q H → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
      ∀ f, FoldPairs.test f → TwoCusps.identity C H J w b h n f

theorem mixed_chart (D : Original.Bases) (s : Rotate.Infinity D) :
    Concrete23 ↔ All true := by
  have ds := (Rotate.theorem2 D).mpr s
  have sv := Rotate.sieve D s
  rw [Minimal.trace_iff ⟨D,ds⟩]
  constructor
  · intro v q _ C H J a b h n hh hn f hf
    have t := (K10.first_iff_single Proven.topa sv).mp v
    apply (Rows14.mixed sv C a J b hf).mpr _ h n hh hn
    intro m hm
    rw [TwoCusps.identity, TwoCusps.at_W C H J a b one_pos hm]
    let A := (R7.fixed (classical_large (unpack sv)) q).toPair
    exact (Sampling.frame Proven.topa sv b one_pos hm hf C H J a A).mpr
      (K10.all_valid Proven.topa sv t hm hf A)
  intro v
  apply Special.initial.mpr
  intro q _ b n hn c f hf _ e
  let H := (D.atQ q).H
  let J := (D.atQ q).J
  have a : B2.AreaHol q H := (D.atQ q).area
  have y := v q (D q) H J a b 1 n one_pos hn f hf
  rw [TwoCusps.identity, TwoCusps.at_W (D q) H J a b one_pos hn] at y
  refine ⟨D q,H,J,a,?_⟩
  rw [← Sampling.unit_geo b e]
  exact y

theorem both (D : Original.Bases) (v : All false ∧ All true) : TwoCusps.Theorem23 := by
  intro q _ w
  refine ⟨D q,(D.atQ q).H,(D.atQ q).J,(D.atQ q).area,?_⟩
  cases w
  · exact v.1 q _ _ _ (D.atQ q).area
  · exact v.2 q _ _ _ (D.atQ q).area

theorem mixed_iff (D : Original.Bases) (s : Rotate.Infinity D) :
    All true ↔ One D ∧ Higher D :=
  (mixed_chart D s).symm.trans (Disjoint.trace_iff D s)

#print axioms bases
#print axioms mixed_chart
#print axioms both
#print axioms mixed_iff
end Canon

end R16
end GoldbachBelowTwo.Hydra051.Independent
