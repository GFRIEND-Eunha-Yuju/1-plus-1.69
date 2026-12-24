import Law11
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

namespace Sampling
open R10.Kuz Moves
variable {q h n : ℕ} [NeZero q] {f g : ℝ → ℂ}
def Valid (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ D : Article4.Pair q, F06.ValidFixed D b h n f
theorem frame (u : Topa24) (s : Sieve) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q) (a : B2.AreaHol q H)
    (D : Article4.Pair q) :
    geo q b h n f = side C H J b f h n ↔ F06.ValidFixed D b h n f := by
  let A := Fiber.level C H J a
  unfold side
  rw [← Fiber.raw C H J a b hh hn hf]
  change Paper.line A b h n f hf ↔ _
  let t := selected (classical_large (unpack s))
  obtain ⟨am,ak⟩ := Paper.limits u s A b hh hn hf
  have i := F06.waves u A.J b hh hn hf
  rw [Paper.line,← delta_eq q b h n hf,
      tendsto_nhds_unique am (R8.NoGap.mt u t A.S A.area D b hh hn hf),
      tendsto_nhds_unique ak (R7.D19.ht t A.S A.area D b hh hn hf),
      Page.swap A.J b h n f i,A.J.axis_eq b hh hn f,F06.axis (q:=q) u b hh hn hf]
  constructor
  · intro e _
    cases b <;> exact e
  · intro e
    cases b <;> exact e hf
theorem add (u : Topa24) (s : Sieve) {b : Bool} (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (pf : Valid q b h n f) (pg : Valid q b h n g) : Valid q b h n (f+g) :=
  fun D => F06.add_fixed u (selected (classical_large (unpack s))) D hh hn hf hg (pf D) (pg D)
theorem scale (u : Topa24) (s : Sieve) {b : Bool} (hh : 0 < h) (hn : 0 < n)
    (c : ℂ) (hf : FoldPairs.test f) (pf : Valid q b h n f) : Valid q b h n (c • f) :=
  fun D => F06.smul_fixed u (selected (classical_large (unpack s))) D hh hn c hf (pf D)

#print axioms frame
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
