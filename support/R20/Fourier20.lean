import Spectral20
import W14
import W15
import W16
import OrbitSum19
import Common19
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
namespace R20
open R19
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
namespace Fourier20
open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {h n : ℕ}

/-- Unscaled spatial Fourier columns. The continuous pairing always uses the
same incident index on both charts. t is the parameter, not the order. -/
def cutoff (A : Frame q true) (h n : ℕ) (P : ℂ → ℂ) (N : ℕ) : ℂ :=
  (∑ i ∈ Finset.range N,
    conj (2 * (Real.sqrt h:ℂ) * A.left i h) *
      (2 * (Real.sqrt n:ℂ) * A.right i (Kuz.signed true n)) * P (A.t i)) +
  (1/(4*Real.pi):ℂ) * ∫ t in -(N:ℝ)..(N:ℝ), ∑ j : A.J.ι,
    conj (2 * (Real.sqrt h:ℂ) * A.J.X t j (h:ℤ)) *
      (2 * (Real.sqrt n:ℂ) * A.J.Y t j (Kuz.signed true n)) * P t

def localValue (B : ℝ → ℝ → ℂ) (t : ℂ) :=
  Spectral20.dual (Complex.I * t) B

theorem local_packet {g : ℝ → ℂ} (hg : FoldPairs.test g) (t : ℂ) :
    localValue (Heights19.packet g) t =
      2 * ∫ x in Ioi (0:ℝ), besselK (2*Complex.I*t) x * g x / (x:ℂ) := by
  rw [localValue,Spectral20.transform (Complex.I * t) hg,← mul_assoc]

theorem finite (A : Frame q true) (h n : ℕ) {g : ℝ → ℂ}
    (hg : FoldPairs.test g) (N : ℕ) :
    cutoff A h n (localValue (Heights19.packet g)) N =
      R18.ClassicalTrace.disc A true h n g N + R18.ClassicalTrace.eis A true h n g N := by
  rw [cutoff,W14.disc_true,W15.eis_mixed_true]
  simp_rw [local_packet hg]

theorem limit (D : Original.Bases) (s : Journals.LargeSieve)
    (q : ℕ) [NeZero q] (hh : 0 < h) (hn : 0 < n) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Tendsto (cutoff (Read19.row D q true) h n (localValue (Heights19.packet g)))
      atTop (𝓝 (Moves.side (D q) (D.atQ q).H (D.atQ q).J true g h n)) :=
  (W16.disc_eis_limit D s q hh hn hg).congr'
    (Eventually.of_forall fun N => (finite (Read19.row D q true) h n hg N).symm)

/-- The opposite sign is equivalent, after the independent local calculation,
to the automorphic spectral resolution for these packets. -/
theorem orbital_iff (D : Original.Bases) (s : Journals.LargeSieve)
    (q : ℕ) [NeZero q] (hh : 0 < h) (hn : 0 < n) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Tendsto (cutoff (Read19.row D q true) h n (localValue (Heights19.packet g)))
      atTop (𝓝 (OrbitSum19.read q h n (Heights19.packet g))) ↔
    Kuz.geo q true h n g = Moves.side (D q) (D.atQ q).H (D.atQ q).J true g h n := by
  rw [OrbitSum19.unfold_packet hh hn hg]
  have e := limit D s q hh hn hg
  exact ⟨fun v => tendsto_nhds_unique v e,fun a => by rw [a]; exact e⟩

#print axioms local_packet
#print axioms finite
#print axioms limit
#print axioms orbital_iff
end Fourier20
end R20
end GoldbachBelowTwo.Hydra051.Independent
