import Heights19
import Trace19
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
namespace OrbitSum19

open Functional19 Grid19
variable {q h n : ℕ} [NeZero q]
/-- A double-height packet tested on the mixed geometric orbits for opposite signs. -/
def read (q h n : ℕ) (B : ℝ → ℝ → ℂ) : ℂ :=
  ∑' c : AdmC q, H10.geoWeight q true h n c *
    Heights19.geometric B (Q06.A q h n / (c.val : ℝ))

theorem unfold_packet (hh : 0 < h) (hn : 0 < n) {g : Tests} (hg : FoldPairs.test g) :
    read q h n (Heights19.packet g) = Kuz.geo q true h n g := by
  rw [read,H10.geo_eq_tsum]
  refine tsum_congr fun c => ?_
  have t := Q06.A_pos (NeZero.pos q) hh hn
  have u := c.property.1
  change _ = H10.geoWeight _ _ _ _ c * g (Sampling.node q h n c)
  rw [Q06.node_eq_div,Heights19.inverse _ hg.1 (div_pos t (Nat.cast_pos.mpr u))]

theorem geometric (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) {g : Tests} (hg : FoldPairs.test g) :
    read q h n (Heights19.packet g) =
      kloostermanSide q 1 (fricke q hq) h (Kuz.signed true n) g :=
  (unfold_packet hh hn hg).trans (N06.side q true true h n g).symm

theorem orbit_shift (hh : 0 < h) (hn : 0 < n) {g : Tests} (hg : FoldPairs.test g) :
    read q h n (Heights19.packet (twist (Q06.A q h n) g)) = 0 := by
  unfold read
  refine Eq.trans (b := ∑' _ : AdmC q, (0:ℂ)) (tsum_congr ?_) (by simp)
  intro c
  rw [Heights19.shift_at (Q06.A_pos (NeZero.pos q) hh hn) hg c.property.1,mul_zero]

theorem orbit_pulse (hh : 0 < h) (hn : 0 < n) {i : ℕ} (hi : 0 < i) :
    read q h n (Heights19.packet (pulse (Q06.A_pos (NeZero.pos q) hh hn) i)) =
      Read19.mWeight q true h n i := by
  have p := Q06.A_pos (NeZero.pos q) hh hn
  rw [unfold_packet hh hn (test_pulse p hi), Read19.mWeight,dite_eq_left hi]
  exact Q06.geo_delta true hi (test_pulse p hi) (fun _ hj => delta p hi hj)

#print axioms geometric
#print axioms orbit_shift
#print axioms orbit_pulse

end OrbitSum19
end R19
end GoldbachBelowTwo.Hydra051.Independent
