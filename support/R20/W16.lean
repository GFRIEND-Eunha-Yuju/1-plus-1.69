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

namespace W16

variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- For opposite signs every holomorphic summand vanishes on either chart. -/
theorem holPart_true {w : Bool} (A : R18.ClassicalTrace.Frame q w)
    (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) :
    R18.ClassicalTrace.holPart A true h n f N = 0 := by
  unfold R18.ClassicalTrace.holPart
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- The opposite-sign spectral cutoff has only two terms already at finite N. -/
theorem spect_true {w : Bool} (A : R18.ClassicalTrace.Frame q w)
    (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) :
    R18.ClassicalTrace.spect A true h n f N =
      R18.ClassicalTrace.disc A true h n f N + R18.ClassicalTrace.eis A true h n f N := by
  rw [R18.ClassicalTrace.spect, holPart_true, add_zero]

/-- The two finite cutoffs on the chosen mixed row converge to its spectral side. -/
theorem disc_eis_limit (D : Original.Bases) (s : R18.Journals.LargeSieve)
    (q : ℕ) [NeZero q] (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ =>
        R18.ClassicalTrace.disc (R19.Read19.row D q true) true h n f N +
        R18.ClassicalTrace.eis (R19.Read19.row D q true) true h n f N)
      atTop (𝓝 (Moves.side (D q) (D.atQ q).H (D.atQ q).J true f h n)) := by
  obtain ⟨hc, ha, hj⟩ := R19.Read19.columns D q true
  have t := R19.Q10.spec_mixed_of_eq (R18.Journals.sieve_iff.mp s)
    (Original.bases_iff.mp ⟨D⟩) (R19.Read19.row D q true) hc ha hj true hh hn hf
  exact t.congr (spect_true (R19.Read19.row D q true) h n f)

/-- The same limit with the mixed frame named by an explicit equality. -/
theorem disc_eis_limit_of_eq (D : Original.Bases) (s : R18.Journals.LargeSieve)
    (A : R18.ClassicalTrace.Frame q true) (hA : A = R19.Read19.row D q true)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ =>
        R18.ClassicalTrace.disc A true h n f N + R18.ClassicalTrace.eis A true h n f N)
      atTop (𝓝 (Moves.side (D q) (D.atQ q).H (D.atQ q).J true f h n)) := by
  subst A
  exact disc_eis_limit D s q hh hn hf

#print axioms holPart_true
#print axioms spect_true
#print axioms disc_eis_limit
#print axioms disc_eis_limit_of_eq

end W16
end R20
end GoldbachBelowTwo.Hydra051.Independent
