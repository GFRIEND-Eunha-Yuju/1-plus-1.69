import Multiplicity21
import S26
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R21
open R20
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
namespace Period21
open Review208
variable {q : ℕ} [NeZero q]

def chart (q : ℕ) [NeZero q] (b : Bool) := TwoCusps.chart q b
theorem valid (b : Bool) : IsScalingMatrix q (chart q b) := (R18.Matrices.valid q b).2

def shape (F : ℝ → ℂ) (n : ℕ) (b : Bool) (y : ℝ) : ℂ :=
  Real.sqrt y * (if b then conj (F (2*Real.pi*n*y)) else F (2*Real.pi*n*y))

def term (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) (F : ℝ → ℂ)
    (i : Cosets (valid (q := q) b)) (z : ℍ) : ℂ :=
  let w := Cosets21.point i z
  shape F n b w.im * eAdd ((Kuz.signed b n:ℝ)*w.re)

def series (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) (F : ℝ → ℂ) (z : ℍ) :=
  ∑' i, term q n b F i z

def diagonal (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) (F : ℝ → ℂ) (z : ℍ) :=
  ∑' i, ‖term q n b F i z‖ ^ 2

def sq (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) (F : ℝ → ℂ) : ℝ :=
  ∫ z, ‖series q n b F z‖ ^ 2 ∂areaAt q

def pairing (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) :=
  ∫ z, series q 1 false F z * conj (series q n true H z) ∂areaAt q

/-- Nonnegative strip unfolding for the square of a single seed, not the
square of its periodization. -/
def Strip (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) : Prop :=
  ∀ F, FoldPairs.test F →
    AEStronglyMeasurable (series q n b F) (areaAt q) ∧
    Integrable (diagonal q n b F) (areaAt q) ∧
    (∫ z, diagonal q n b F z ∂areaAt q) =
       ∫ u in Ioi (0:ℝ), ‖F u‖ ^ 2 / u

theorem finite {n : ℕ} (hn : 0 < n) (b : Bool)
    {a d T : ℝ} (ha : 0 < a) (had : a ≤ d) (hT : 0 < T)
    {F : ℝ → ℂ} (hF : Function.support F ⊆ Icc (a*T) (d*T)) (z : ℍ) :
    ∃ s : Finset (Cosets (valid (q := q) b)),
      (s.card:ℝ) ≤ Multiplicity21.count a d (T/(2*Real.pi*n)) ∧
      ∀ i, i ∉ s → term q n b F i z = 0 := by
  have hp : 0 < 2 * Real.pi * n := by positivity
  let S := Function.support (fun i => term q n b F i z)
  have h (i) (hi : i ∈ S) : (Cosets21.point i z).im ∈
      Icc (a * (T / (2*Real.pi*n))) (d * (T / (2*Real.pi*n))) := by
    have e : F (2 * Real.pi * n * (Cosets21.point i z).im) ≠ 0 := by
      intro he
      apply hi
      simp [term, shape,he]
    obtain ⟨hl,hu⟩ := hF (show _ ∈ Function.support F from e)
    rw [Set.mem_Icc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp,
        mul_comm _ (2*Real.pi*n)]
    exact ⟨hl,hu⟩
  obtain ⟨s,hs,w⟩ := Multiplicity21.bound (hσ := valid (q := q) b) (Cosets21.chart_rows b) ha had
    (div_pos hT hp) z S h
  refine ⟨s,w,fun i hi => ?_⟩
  by_contra hne
  exact hi (show i ∈ (s:Set _) by rw [hs];exact hne)

theorem square {n : ℕ} (hn : 0 < n) (b : Bool) (h : Strip q n b)
    {a d T : ℝ} (ha : 0 < a) (had : a ≤ d) (hT : 0 < T)
    {F : ℝ → ℂ} (hf : FoldPairs.test F) (hF : Function.support F ⊆ Icc (a*T) (d*T)) :
    MemLp (series q n b F) 2 (areaAt q) ∧
    sq q n b F ≤ Multiplicity21.count a d (T/(2*Real.pi*n)) *
      (∫ u in Ioi (0:ℝ), ‖F u‖ ^ 2 / u) := by
  obtain ⟨m,i,e⟩ := h F hf
  rw [← e]
  exact Cell26.memLp_two_tsum_and_integral_le_of_multiplicity
    (term q n b F) (finite hn b ha had hT hF) i m
#print axioms finite
#print axioms square
end Period21
end R21
end GoldbachBelowTwo.Hydra051.Independent
