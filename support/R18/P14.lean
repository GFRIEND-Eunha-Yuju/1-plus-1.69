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
namespace P14

attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q]

/-- Only the two expansions are requested of the alternative rows. -/
def Raw (J : Incident q) (A B : ℝ → J.ι → ℤ → ℂ) : Prop :=
  ∀ᵐ t : ℝ, ∀ j : J.ι,
    Independent.Fourier t (fun z => J.E j z (spectral t)) (A t j) ∧
    Independent.Fourier t (fun z => J.E j (fricke q (NeZero.pos q) • z) (spectral t)) (B t j)

variable {J : Incident q} {A B : ℝ → J.ι → ℤ → ℂ}

/-- One exceptional set suffices for all cusps and all nonzero signed modes. -/
theorem Raw.align (p : Raw J A B) :
    ∀ᵐ t : ℝ, ∀ j : J.ι, ∀ k : ℤ, k ≠ 0 →
      A t j k = J.X t j k ∧ B t j k = J.Y t j k := by
  filter_upwards [p, ae_all_iff.mpr J.coeff] with t ht hj
  intro j k hk
  exact ⟨B8.fourier_unique (ht j).1 (hj j).2.1 hk,
    B8.fourier_unique (ht j).2 (hj j).2.2 hk⟩

/-- Retain the original indexing, functions and charts. Analyticity comes from J. -/
def Raw.withRows (p : Raw J A B) : Incident q :=
  { J with
    X := A
    Y := B
    coeff := by
      intro j
      filter_upwards [J.coeff j, p] with t hj ht
      exact ⟨hj.1, ht j⟩ }

private theorem signed_ne (b : Bool) (hn : 0 < n) : Kuz.signed b n ≠ 0 := by
  cases b <;> simp [Kuz.signed, hn.ne']

/-- The two normalized columns agree before any mixing or choice of test. -/
theorem Raw.columns (p : Raw J A B) (w b : Bool) (hh : 0 < h) (hn : 0 < n) :
    ∀ᵐ t : ℝ, H12.X p.withRows t h = H12.X J t h ∧
      (if w then H12.Y p.withRows b t n else K14.YI p.withRows b t n) =
      (if w then H12.Y J b t n else K14.YI J b t n) := by
  filter_upwards [p.align] with t ht
  constructor
  · funext j
    exact congrArg (fun x : ℂ => (Real.sqrt h : ℂ) * x)
      (ht j h (Int.natCast_ne_zero.mpr hh.ne')).1
  · funext j
    obtain ⟨hx,hy⟩ := ht j _ (signed_ne b hn)
    cases w
    · exact congrArg (fun x : ℂ => (Real.sqrt n : ℂ) * x) hx
    · exact congrArg (fun x : ℂ => (Real.sqrt n : ℂ) * x) hy

theorem Raw.pairW_integral (p : Raw J A B) (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (s : Set ℝ) :
    (∫ t in s, pairW p.withRows w b h n f t) = ∫ t in s, pairW J w b h n f t := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [p.columns w b hh hn] with t ht
  unfold pairW
  rw [ht.1, ht.2]
  rfl

/-- Arbitrary common matrix field, including the identity used in R17 windows. -/
theorem Raw.pairK_integral (p : Raw J A B) (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (U : ℝ → Matrix J.ι J.ι ℂ) (s : Set ℝ) :
    (∫ t in s, pairK p.withRows w b h n f U t) = ∫ t in s, pairK J w b h n f U t := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [p.columns w b hh hn] with t ht
  obtain ⟨a,c⟩ := Pairing.scales p.withRows w b t h n
  obtain ⟨d,e⟩ := Pairing.scales J w b t h n
  unfold pairK
  rw [a, c, d, e, ht.1, ht.2]
  rfl

/-- A single unnormalized summand with any scalar weight. -/
theorem Raw.row_integral (p : Raw J A B) (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (j : J.ι) (g : ℝ → ℂ) (s : Set ℝ) :
    (∫ t in s, conj (A t j h) * (if w then B else A) t j (Kuz.signed b n) * g t) =
    ∫ t in s, conj (J.X t j h) * (if w then J.Y else J.X) t j (Kuz.signed b n) * g t := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [p.align] with t ht
  have ha := (ht j h (Int.natCast_ne_zero.mpr hh.ne')).1
  obtain ⟨hx,hy⟩ := ht j _ (signed_ne b hn)
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, ha, hx, hy]

end P14
end R18
end GoldbachBelowTwo.Hydra051.Independent
