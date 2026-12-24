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
namespace R18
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
namespace P13

variable {q : ℕ} [NeZero q]

/-- The positive printed coefficients at a scaling matrix are intrinsic to H. -/
theorem printedCoeff {H : HolData} (a : B2.AreaHol q H) {σ : SL2R}
    (s : IsScalingMatrix q σ) {ψ : B7.Columns H} (e : B7.Printed H σ ψ)
    (k : Weights false) (i : Fin (H.dim k.val)) {m : ℕ} (hm : 0 < m) :
    ψ k i m = psiQ k.val (H.form k.val i) σ m := by
  rw [B7.Printed, B7.ordered_iff_coeff (B2.hol_of_area a) s] at e
  simp only [psiQ, Int.toNat_natCast]
  exact (eq_div_iff (B7.scale_ne k.val hm)).mpr (e k i m hm)

/-- T17 pp. 150–151, one weight k = 2*j+2 in the printed Fourier columns. -/
def printedWeight (H : HolData) (ψ ψ' : B7.Columns H) (b : Bool) (h n : ℕ)
    (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  let k := R17.N20.evenWeights j
  if b then 0 else ∑ i : Fin (H.dim k.val),
    ((k.val - 1).factorial : ℂ) * conj (ψ k i h) * ψ' k i n *
      (Real.sqrt ((h : ℝ) * n) : ℂ) *
      (4 * Complex.I ^ k.val *
        ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ))

/-- The zero-frequency cases need no information about the constant columns. -/
theorem printedWeight_eq (H : HolData) (a : B2.AreaHol q H) (w : Bool)
    (ψ ψ' : B7.Columns H) (e : B7.Printed H 1 ψ)
    (e' : B7.Printed H (TwoCusps.chart q w) ψ') (b : Bool) (h n : ℕ)
    (f : ℝ → ℂ) (j : ℕ) :
    printedWeight H ψ ψ' b h n f j = R17.N20.weightTerm q H w b h n f (2*j+2) := by
  cases b with
  | true => rfl
  | false =>
    have s : IsScalingMatrix q (TwoCusps.chart q w) := by
      cases w
      · exact (charts (NeZero.pos q)).1
      · exact B7.scalingW (NeZero.pos q)
    let k := R17.N20.evenWeights j
    change (∑ i : Fin (H.dim k.val), B7.term151 k.val h n f (ψ k i h) (ψ' k i n)) =
      ∑ i : Fin (H.dim k.val), B7.term151 k.val h n f
        (psiQ k.val (H.form k.val i) 1 h) (psiQ k.val (H.form k.val i) (TwoCusps.chart q w) n)
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp [B7.term151]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [B7.term151]
    rw [printedCoeff a (charts (NeZero.pos q)).1 e k i hh, printedCoeff a s e' k i hn]

#print axioms printedWeight_eq
end P13
end R18
end GoldbachBelowTwo.Hydra051.Independent
