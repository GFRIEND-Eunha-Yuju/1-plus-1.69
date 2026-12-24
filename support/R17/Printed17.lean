import Atom17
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Printed
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Truncated
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def row (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :=
  ∑' i : ℕ, conj (Fiber.rho C 1 i h) *
    Fiber.rho C (TwoCusps.chart q w) i (signed b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * spec (C.ev i))) *
      Kuz.transform b f (spec (C.ev i))

theorem row_eq (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    row C w b h n f = TwoCusps.discrete C w b h n f := by
  unfold row TwoCusps.discrete
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by ring

def Equation (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  kloostermanSide q 1 (TwoCusps.chart q w) h (signed b n) f =
    row C w b h n f +
    (∑ j : J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
      conj (J.X t j (h:ℤ)) * (if w then J.Y else J.X) t j (signed b n) *
        ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t) +
    ∑' j : ℕ, N20.weightTerm q H w b h n f (2*j+2)

theorem equation_iff (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    Equation C H J w b h n f ↔ TwoCusps.identity C H J w b h n f := by
  unfold Equation TwoCusps.identity
  rw [N06.side,row_eq,← Finset.mul_sum,N20.regular_eq_tsum]
  rfl

def InstanceAt (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q),
    B2.AreaHol q H ∧ Equation C H J w b h n f

def Mixed : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q 1 n c f →
      InstanceAt q true b 1 n f

def Same : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h →
    ∀ (c : E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f → White f →
      (∀ d, f (Samples.pt q h n d) = if d = c then 1 else 0) →
        InstanceAt q false b h n f

theorem from_theorem23 (v : TwoCusps.Theorem23) : Mixed ∧ Same := by
  have p (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (hh : 0 < h) (hn : 0 < n)
      (f : ℝ → ℂ) (hf : FoldPairs.test f) : InstanceAt q w b h n f := by
    obtain ⟨C,H,J,a,t⟩ := v q w
    exact ⟨C,H,J,a,(equation_iff C H J w b h n f).mpr (t b h n hh hn f hf)⟩
  exact ⟨fun q _ b n hn _ f hf _ _ => p q true b 1 n one_pos hn f hf,
    fun q _ _ b h n hh hn _ _ f hf _ _ => p q false b h n hh hn f hf⟩

theorem mixed (D : Original.Bases) (s : Rotate.Infinity D) (v : Mixed) : Approx.Mixed D := by
  apply (Approx.iff_trace D s).mpr
  apply (Minimal.trace_iff ⟨D,(Rotate.theorem2 D).mpr s⟩).mpr
  apply Special.initial.mpr
  intro q _ b n hn c f hf hw e
  obtain ⟨C,H,J,a,t⟩ := v q b n hn c f hf hw e
  have y := (equation_iff C H J true b 1 n f).mp t
  rw [TwoCusps.identity,TwoCusps.at_W C H J a b one_pos hn] at y
  refine ⟨C,H,J,a,?_⟩
  rw [← Sampling.unit_geo b e]
  exact y

theorem same (D : Original.Bases) (s : Rotate.Infinity D) (v : Same) : Approx.Same D := by
  intro q _ hq b h n hh hn hs c f hf hw e
  obtain ⟨C,H,J,a,t⟩ := v q hq b h n hh hn hs c f hf hw e
  apply (Approx.at_classical D s q false b hh hn hf).mpr
  exact (Canon.change (Rotate.sieve D s) q C (D q) H (D.atQ q).H J (classicalFamily q)
      a (D.atQ q).area b hh hn hf).mp ((equation_iff C H J false b h n f).mp t)

theorem iff_theorem23 (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ Mixed ∧ Same := by
  refine ⟨from_theorem23,fun ⟨v,a⟩ => ClassicalSeries.of_formula D ?_⟩
  exact (Approx.iff_formula D s).mpr ⟨mixed D s v,same D s a⟩

#print axioms from_theorem23
#print axioms mixed
#print axioms same
#print axioms iff_theorem23
end Printed
end R17
end GoldbachBelowTwo.Hydra051.Independent
