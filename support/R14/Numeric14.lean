import Focus14
import Split14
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

namespace Fixed14
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R11.Sampling R11.Moves R11.H10 R10.Kuz
open R8 R10.Journal
variable (D : Original.Bases)

/-- Numerical formula at the identity chart. No quantifier over unknown expansions. -/
def Self : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n → Rows14.supported q h →
    ∀ f, FoldPairs.test f →
      TwoCusps.identity (D q) (D.atQ q).H (D.atQ q).J false b h n f

/-- First mixed row on a bounded test with at most one nonzero sample. -/
def Higher : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (n : ℕ), 0 < n →
    ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, B17.Piece (Ioo X (2 * X)) g → (∀ x, g x ≤ 1) →
    ∀ c : AdmC q, (∀ d : AdmC q, d ≠ c → g (node q 1 n d) = 0) →
      geoWeight q b 1 n c * (g (node q 1 n c) : ℂ) =
        Moves.side (D q) (D.atQ q).H (D.atQ q).J b (B17.liftReal g) 1 n

def One : Prop := K20.SelfRow (D 1) (D.atQ 1).H (D.atQ 1).J

theorem at_one (e : Self D) : One D := by
  intro b n hn f hf
  refine e 1 b 1 n one_pos hn ?_ f hf
  exact fun _ _ d => d

theorem first (s : G17.Hol128 D ∧ G17.Maass129 D) (one : One D) (v : Higher D) :
    R13.Special.First := by
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s))
  refine K20.first_of_higher_and_self Proven.topa w ?_ (D 1) (D.atQ 1).H (D.atQ 1).J (D.atQ 1).area one
  · intro q _ gt b n hn X hX g hg top c off
    exact ⟨D q,(D.atQ q).H,(D.atQ q).J,(D.atQ q).area,v q gt b n hn X hX g hg top c off⟩

theorem fixed_iff (s : G17.Hol128 D ∧ G17.Maass129 D) :
    Concrete23 ↔ One D ∧ Higher D := by
  rw [Minimal.trace_iff ⟨D,s⟩]
  refine ⟨fun v => ?_, fun h => first D s h.1 h.2⟩
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s))
  refine ⟨((K20.first_iff_higher_and_self Proven.topa w (D 1) (D.atQ 1).H
    (D.atQ 1).J (D.atQ 1).area).mp v).2, ?_⟩
  intro q _ _gt b n hn X hX g hg top c off
  have t := hg.nnOn (fun _ hx ↦ lt_trans hX hx.1)
  have e := Sampling.point Proven.topa w one_pos hn (Special.initial.mp v q b n hn)
    t.1.1 t.2 (D q) (D.atQ q).H (D.atQ q).J (D.atQ q).area
  rw [geo_eq_tsum, tsum_eq_single c] at e
  · exact e
  · intro d hd
    change geoWeight q b 1 n d * (g (node q 1 n d) : ℂ) = 0
    rw [off d hd, Complex.ofReal_zero, mul_zero]

theorem rows (s : G17.Hol128 D ∧ G17.Maass129 D) (v : Self D ∧ Higher D) :
    Rows14.Restricted := by
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s))
  have t := (K10.first_iff_single Proven.topa w).mp (first D s (at_one D v.1) v.2)
  intro q _ chart _
  refine ⟨D q,(D.atQ q).H,(D.atQ q).J,(D.atQ q).area,?_⟩
  intro b h n hh hn p f hf
  cases chart
  · exact v.1 q b h n hh hn p f hf
  · change h = 1 at p
    subst h
    rw [TwoCusps.identity,TwoCusps.at_W (D q) (D.atQ q).H (D.atQ q).J (D.atQ q).area b one_pos hn]
    let A := (R7.fixed (classical_large (unpack w)) q).toPair
    exact (Sampling.frame Proven.topa w b one_pos hn hf (D q) (D.atQ q).H
      (D.atQ q).J (D.atQ q).area A).mpr (K10.all_valid Proven.topa w t hn hf A)

theorem trace (s : G17.Hol128 D ∧ G17.Maass129 D) (v : One D ∧ Higher D) :
    Concrete23 := Minimal.trace ⟨D,s⟩ (first D s v.1 v.2)

theorem data (s : G17.Hol128 D ∧ G17.Maass129 D) (v : Self D ∧ Higher D) :
    T17Data ∧ F07Data := Focused.data ⟨D,s⟩ (rows D s v)

#print axioms at_one
#print axioms first
#print axioms fixed_iff
#print axioms rows
#print axioms trace
#print axioms data
end Fixed14
end R14
end GoldbachBelowTwo.Hydra051.Independent
