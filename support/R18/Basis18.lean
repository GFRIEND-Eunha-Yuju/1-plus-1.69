import Value18
import P16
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

theorem branch (x : ℝ) : 0 ≤ (spec x).re ∧ (spec x).im ≤ 0 := by
  unfold spec
  split <;> simp [Review207.Scalar216.theta, Real.sqrt_nonneg]

/-- Construct the expansions jointly before any application of the trace law. -/
theorem realize (C : Spatial.CuspBasis q) (H : HolData) (a : B2.AreaHol q H)
    (J : Incident q) (w : Bool) :
    ∃ A : Frame q w, A.C = C ∧ A.H = H ∧ A.J = J := by
  obtain ⟨r,t,m,l⟩ := P16.maass C w
  obtain ⟨x,y,u,v⟩ := P16.hol H a w
  have m' : ∀ i, B9.Fourier (spec (C.ev i)) (r i) (C.form i) := by
    simpa only [one_smul] using m
  exact ⟨⟨C,H,a,J,fun i => spec (C.ev i), fun i => spec_sq _,
    fun i => (branch _).1,fun i => (branch _).2,r,t,m',l,x,y,u,v⟩,rfl,rfl,rfl⟩

theorem supply (C : Spatial.CuspBasis q) (w : Bool) : Nonempty (Frame q w) := by
  let L := C.rows.level
  obtain ⟨A,_⟩ := realize C L.H L.area L.J w
  exact ⟨A⟩

/-- Coverage includes q=1. No analytic summation or identity is required. -/
theorem exactly (w : Bool) :
    (∀ (q : ℕ) [NeZero q], Nonempty (Frame q w)) ↔ Spatial.SpectralBases := by
  constructor
  · intro v q hq
    obtain ⟨A⟩ := v q
    exact ⟨A.C⟩
  intro z q hq
  obtain ⟨C⟩ := z q
  exact supply C w

theorem intrinsic (s : Anchor.DI) (z : Spatial.SpectralBases) (A : Frame q w)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Identity A b h n f ↔ TwoCusps.identity A.C A.H A.J w b h n f :=
  (identity_iff z s A b hh hn hf).trans (Printed.equation_iff _ _ _ _ _ _ _ _)

def Every (w : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (A : Frame q w) (b : Bool) (h n : ℕ),
    0 < h → 0 < n → ∀ f, FoldPairs.test f → Identity A b h n f

theorem all_iff (s : Anchor.DI) (z : Spatial.SpectralBases) :
    Every w ↔ Canon.All w := by
  constructor
  · intro e q _ C H J a b h n hh hn f hf
    obtain ⟨A,c,d,j⟩ := realize C H a J w
    have t := (intrinsic s z A b hh hn hf).mp (e q A b h n hh hn f hf)
    rwa [c,d,j] at t
  intro v q _ A b h n hh hn f hf
  exact (intrinsic s z A b hh hn hf).mpr (v q A.C A.H A.J A.area b h n hh hn f hf)

theorem chooseFrame (z : Spatial.SpectralBases) (e : Every w) : AtChart w := by
  intro q hq
  obtain ⟨A⟩ := (exactly w).mpr z q
  exact ⟨A,e q A⟩

theorem iff_mixed (s : Anchor.DI) :
    AtChart true ↔ Spatial.SpectralBases ∧ Concrete23 := by
  refine ⟨fun v => ⟨bases v,trace s v⟩,?_⟩
  rintro ⟨z,t⟩
  obtain ⟨D⟩ := Original.bases_iff.mpr z
  exact chooseFrame z ((all_iff s z).mpr
    ((Canon.mixed_chart D ((Rotate.theorem2 D).mp (s D))).mp t))

theorem iff_both (s : Anchor.DI) :
    (AtChart true ∧ AtChart false) ↔ TwoCusps.Theorem23 := by
  constructor
  · rintro ⟨v,a⟩ q hq w
    have e : AtChart w := by cases w; exact a; exact v
    obtain ⟨A,t⟩ := e q
    exact ⟨A.C,A.H,A.J,A.area,fun b h n hh hn f hf =>
      (intrinsic s (bases v) A b hh hn hf).mp (t b h n hh hn f hf)⟩
  intro v
  obtain ⟨D⟩ := Canon.bases v
  have z := Original.bases_iff.mp ⟨D⟩
  obtain ⟨x,y⟩ := (Canon.universal D ((Rotate.theorem2 D).mp (s D))).mp v
  exact ⟨chooseFrame z ((all_iff s z).mpr y),chooseFrame z ((all_iff s z).mpr x)⟩

#print axioms realize
#print axioms exactly
#print axioms all_iff
#print axioms iff_mixed
#print axioms iff_both
end ClassicalTrace
end R18
end GoldbachBelowTwo.Hydra051.Independent
