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

namespace Q11

open R18.ClassicalTrace

variable {q : ℕ} [NeZero q]

/-- The three spectral cutoffs converge along the same natural index.
No equality with the geometric side enters this calculation. -/
theorem spect_limit (s : Anchor.DI) (z : Spatial.SpectralBases)
    (A : Frame q false) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (R18.ClassicalTrace.spect A b h n f) atTop
      (𝓝 (R14.Rows14.rhs A.C A.H A.J b f h n)) := by
  obtain ⟨D⟩ := Original.bases_iff.mpr z
  have d := disc_limit D s A b hh hn hf
  have e := eis_limit A b h n hf
  have k := hol_limit z s A b hh hn hf
  rw [R17.Printed.row_eq] at d
  rw [← Finset.mul_sum] at e
  rw [← R17.N20.regular_eq_tsum] at k
  exact (d.add e).add k

/-- For the given frame the geometric cutoff has the prescribed value
exactly when the same-cusp identity holds at these frequencies and test. -/
theorem geom_limit_iff (A : Frame q false) (b : Bool) {h n : ℕ}
    (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (R18.ClassicalTrace.geom q false b h n f) atTop
      (𝓝 (R14.Rows14.rhs A.C A.H A.J b f h n)) ↔
      TwoCusps.identity A.C A.H A.J false b h n f := by
  have g := R18.ClassicalTrace.geom_limit q false b hh hn hf
  rw [R17.N06.side] at g
  change _ ↔ TwoCusps.geometric q false b h n f = R14.Rows14.rhs A.C A.H A.J b f h n
  exact ⟨fun t => tendsto_nhds_unique g t, fun eq => eq ▸ g⟩

/-- Equivalently, the remaining assertion is vanishing of the difference
of the two finite cutoffs. It requires no equality at finite indices. -/
theorem gap_limit_iff (s : Anchor.DI) (z : Spatial.SpectralBases)
    (A : Frame q false) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (fun N => R18.ClassicalTrace.geom q false b h n f N -
      R18.ClassicalTrace.spect A b h n f N) atTop (𝓝 0) ↔
      TwoCusps.identity A.C A.H A.J false b h n f := by
  have t := spect_limit s z A b hh hn hf
  rw [← geom_limit_iff A b hh hn hf]
  constructor
  · intro u
    simpa only [sub_add_cancel, zero_add] using u.add t
  · intro g
    simpa only [sub_self] using g.sub t

#print axioms spect_limit
#print axioms geom_limit_iff
#print axioms gap_limit_iff

end Q11
end R19
end GoldbachBelowTwo.Hydra051.Independent
