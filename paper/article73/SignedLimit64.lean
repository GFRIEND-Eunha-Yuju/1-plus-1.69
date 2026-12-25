import FrickeInput64
import GeomPhase64
import HolPhase64
import MaaPhase64
import SlotPhase64

/-! Transport the whole identity only after orienting the unshifted Fricke pair. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
noncomputable section
open scoped Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17
open Z216.Fold.Print (holo realLine)
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Fricke64
open PairRead60 Gauge62

/-- No assumption on translated columns, parity or phase remains. -/
theorem scalar64 (tr : Formula) : Cut59.Scalar63 := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F, K, base, ei, ew, pe, eq⟩ := tr q b f hf hc hs h n hh hn
  obtain ⟨G, gb, gi, gj, ev, left, right⟩ := complete (NeZero.pos q) base ei ew
  refine ⟨G, K, gb, gi, gj, pe, ?_⟩
  have disc := discrete b hh hn f ev left right K
  have hol := holomorphic (q := q) b h n f G (hshift (NeZero.pos q) hn pe F)
  have axis := continuous (q := q) b h n f (fun i _ ht ↦ sshift i b hn ht)
  rw [disc, hol, axis, Reverse64.geom_phase q (NeZero.pos q), ← eq]
  unfold phase
  ring

#print axioms scalar64
end GoldbachBelowTwo.Hydra051.Fricke64
