import P01
import P02
import P03
import P04
import P05
import P06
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
namespace ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {w : Bool}

/-- Coefficients as in §2.3. They are not defined using a trace formula.
The expansions on the two charts are ordinary positive-frequency or
paired-frequency series. The two Eisenstein columns have the same source. -/
structure Frame (q : ℕ) [NeZero q] (w : Bool) where
  C : Spatial.CuspBasis q
  H : HolData
  area : B2.AreaHol q H
  J : Incident q
  t : ℕ → ℂ
  eig : ∀ i, 1/4 + t i ^ 2 = (C.ev i : ℂ)
  branchRe : ∀ i, 0 ≤ (t i).re
  branchIm : ∀ i, (t i).im ≤ 0
  left : ℕ → ℤ → ℂ
  right : ℕ → ℤ → ℂ
  atI : ∀ i, B9.Fourier (t i) (left i) (C.form i)
  atB : ∀ i, B9.Fourier (t i) (right i) (fun z ↦ C.form i (TwoCusps.chart q w • z))
  psiI : B7.Columns H
  psiB : B7.Columns H
  expI : B7.Printed H 1 psiI
  expB : B7.Printed H (TwoCusps.chart q w) psiB

def geom (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  ∑' γ : modulusSet q 1 (TwoCusps.chart q w), if γ.val ≤ (N:ℝ) then
    kloostermanSum q 1 (TwoCusps.chart q w) h (signed b n) γ.val / (γ.val:ℂ) *
      f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ.val)
    else 0

def disc (A : Frame q w) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, conj (A.left i h) * A.right i (signed b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * A.t i)) *
      P05.K b f (A.t i)

def eis (A : Frame q w) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  (1/(4*Real.pi):ℂ) * ∫ t in -(N:ℝ)..(N:ℝ), ∑ j : A.J.ι,
    conj (A.J.X t j (h:ℤ)) * (if w then A.J.Y else A.J.X) t j (signed b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * P05.K b f t

theorem geom_limit (q : ℕ) [NeZero q] (w b : Bool) {h n : ℕ}
    (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (geom q w b h n f) atTop
      (𝓝 (kloostermanSide q 1 (TwoCusps.chart q w) h (signed b n) f)) := by
  apply (P04.tendsto_cutoff q w b hh hn hf).congr'
  refine Eventually.of_forall fun N => tsum_congr fun γ => ?_
  simp only [show signed b n = Review101.idx b n by cases b <;> rfl,
    Z216.Fold.Print.T17.idx_abs, Complex.ofReal_div, Complex.ofReal_one]
  split <;> ring

theorem disc_limit (D : Original.Bases) (s : Anchor.DI) (A : Frame q w) (b : Bool)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (disc A b h n f) atTop (𝓝 (Printed.row A.C w b h n f)) := by
  apply (P01.limit D s A.C w b hh hn hf).congr'
  refine Eventually.of_forall fun N => Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨te,cv⟩ := P06.lookup A.C w A.t A.left A.right A.eig A.branchRe A.branchIm
    A.atI A.atB i
  have eh := (cv h (by exact_mod_cast hh.ne')).1
  have en := (cv (signed b n) (by cases b <;> simp [Kuz.signed,hn.ne'])).2
  simp only [P01.term, eh, en, te, P05.K_eq_transform b hf]

theorem eis_limit (A : Frame q w) (b : Bool) (h n : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (eis A b h n f) atTop
      (𝓝 (∑ j : A.J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, P03.term A.J w b h n f j t)) := by
  unfold eis
  simp_rw [P05.K_eq_transform b hf]
  exact P03.limit A.J w b h n hf

#print axioms geom_limit
#print axioms disc_limit
#print axioms eis_limit
end ClassicalTrace
end R18
end GoldbachBelowTwo.Hydra051.Independent
