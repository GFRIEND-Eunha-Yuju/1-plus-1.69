import K10
import K11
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K20
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R11.Sampling R11.Moves R11.H10 R10.Kuz

/-- K10.SingleWindow restricted to levels strictly above one. -/
def HigherSingleWindow : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (n : ℕ), 0 < n →
    ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, B17.Piece (Ioo X (2 * X)) g → (∀ x, g x ≤ 1) →
    ∀ c : AdmC q, (∀ d : AdmC q, d ≠ c → g (node q 1 n d) = 0) →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      geoWeight q b 1 n c * (g (node q 1 n c) : ℂ) =
        Moves.side C H J b (B17.liftReal g) 1 n

/-- One fixed triple for the self-cusp first row at level one. -/
def SelfRow (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1) : Prop :=
  ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
    TwoCusps.identity C H J false b 1 n f

/-- For any fixed admissible level-one triple the mixed level-one clause drops out. -/
theorem first_iff_higher_and_self (u : Topa24) (s : R7.Published.Sieve)
    (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1) (a : B2.AreaHol 1 H) :
    R13.Special.First ↔ HigherSingleWindow ∧ SelfRow C H J := by
  rw [K10.first_iff_single u s]
  constructor
  · intro v
    refine ⟨fun q _ _ ↦ v q, ?_⟩
    intro b n hn f hf
    apply (K11.identity_one_iff C H J a b 1 hn f).mp
    rw [TwoCusps.identity, TwoCusps.at_W C H J a b one_pos hn]
    let D := (R7.fixed (classical_large (unpack s)) 1).toPair
    exact (Sampling.frame u s b one_pos hn hf C H J a D).mpr
      (K10.all_valid u s v hn hf D)
  · rintro ⟨higher, same⟩ q hq b n hn X hX g hg top c off
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos q)) with eq | gt
    · subst q
      refine ⟨C, H, J, a, ?_⟩
      have hf := (hg.testOn (fun _ hx ↦ lt_trans hX hx.1)).1
      have r := (K11.identity_one_iff C H J a b 1 hn (B17.liftReal g)).mpr
        (same b n hn _ hf)
      rw [TwoCusps.identity, TwoCusps.at_W C H J a b one_pos hn] at r
      have e : Kuz.geo 1 b 1 n (B17.liftReal g) = Moves.side C H J b (B17.liftReal g) 1 n := r
      rw [geo_eq_tsum, tsum_eq_single c] at e
      · exact e
      · intro d hd
        change geoWeight 1 b 1 n d * (g (node 1 1 n d) : ℂ) = 0
        rw [off d hd, Complex.ofReal_zero, mul_zero]
    · exact higher q gt b n hn X hX g hg top c off

/-- The two inputs suffice without any level-one mixed test as a hypothesis. -/
theorem first_of_higher_and_self (u : Topa24) (s : R7.Published.Sieve)
    (higher : HigherSingleWindow) (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H) (same : SelfRow C H J) : R13.Special.First :=
  (first_iff_higher_and_self u s C H J a).mpr ⟨higher, same⟩

/-- The existential formulation needs just one level-one chart for all signs and tests. -/
theorem first_iff_higher_and_one_chart (u : Topa24) (s : R7.Published.Sieve) :
    R13.Special.First ↔ HigherSingleWindow ∧
      ∃ (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1), B2.AreaHol 1 H ∧ SelfRow C H J := by
  constructor
  · intro v
    obtain ⟨C⟩ := Sampling.basis (R13.Special.initial.mp v 1 false 1 one_pos) one_pos one_pos
    let A := C.rows.level
    obtain ⟨higher, same⟩ := (first_iff_higher_and_self u s C A.H A.J A.area).mp v
    exact ⟨higher, C, A.H, A.J, A.area, same⟩
  · rintro ⟨higher, C, H, J, a, same⟩
    exact first_of_higher_and_self u s higher C H J a same

#print axioms first_iff_higher_and_self
#print axioms first_of_higher_and_self
#print axioms first_iff_higher_and_one_chart
end K20
end R14
end GoldbachBelowTwo.Hydra051.Independent
