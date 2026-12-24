import Unfold23
import U02
import Finish22
import Push21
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
namespace R23
open R22
open R21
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
namespace Reading23
open Review208 Unfold23
variable {q n : ℕ} [NeZero q] {F : ℝ → ℂ} {f : ℍ → ℂ}

def pairing (q : ℕ) (f X : ℍ → ℂ) : ℂ := ∫ z, f z * conj (X z) ∂areaAt q

theorem strip (b : Bool) (hn : 0 < n) (hf : FoldPairs.test F) (h : Continuous f) :
    IntegrableOn (twisted q b n f F) Measure22.strip := by
  obtain ⟨a,d,ha,_,ht⟩ := Norm22.band hf
  have t : 0 < 2 * Real.pi * n := by positivity
  apply Part02.strip _ (Unfold23.cont q hf h) (a := a / (2 * Real.pi * n))
    (d := d / (2 * Real.pi * n)) (div_pos ha t)
  intro z hz
  have nz : F (2 * Real.pi * n * z.im) ≠ 0 := by
    intro he
    apply hz
    simp [twisted,Cell29.G,Period21.shape,he]
  have e := ht (Function.mem_support.mpr nz)
  simp only [Set.mem_Icc,mul_one] at e
  exact ⟨(div_le_iff₀' t).mpr e.1,(le_div_iff₀' t).mpr e.2⟩

theorem unfolding (b : Bool) (hn : 0 < n) (hf : FoldPairs.test F)
    (h : Continuous f) (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z) :
    Integrable (fun z => f z * conj (Period21.series q n b F z)) (areaAt q) ∧
    pairing q f (Period21.series q n b F) =
      ∫ y in Ioi (0 : ℝ), (∫ x in Ico (0:ℝ) 1, twisted q b n f F (Strip22.point x y)) / (y:ℂ)^2 := by
  have a := strip (q:=q) b hn hf h
  have hm := (Unfold23.cont (b:=b) (n:=n) q hf h).measurable
  have e := from_strip (Period21.valid (q:=q) b) hm (periodic hi)
    (Unfold23.summable hi hn hf) a
  simp_rw [Unfold23.sum hi] at e
  exact ⟨e.1,e.2.trans (Piece11.strip_integral _ hm a)⟩

def hor (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ) (y : ℝ) :=
  ∫ x in Ico (0:ℝ) 1, f (Period21.chart q b • Strip22.point x y) *
      eAdd (-(Kuz.signed b n : ℝ) * x)

theorem horizontal (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ) (F : ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0:ℝ) 1, twisted q b n f F (Strip22.point x y)) =
      hor q b n f y * conj (Period21.shape F n b y) := by
  rw [hor,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  have e (t : ℝ) : conj (eAdd t) = eAdd (-t) := by
    simpa using Atom22.conj_e (-t)
  simp only [twisted,Cell29.G,(Atom22.coords hy x).1,(Atom22.coords hy x).2,
    map_mul,e,neg_mul]
  ring
#print axioms strip
#print axioms unfolding
#print axioms horizontal
end Reading23
end R23
end GoldbachBelowTwo.Hydra051.Independent
