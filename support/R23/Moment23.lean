import Reading23
import U01
import U03
import U04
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
namespace Moment23
open Review208 Unfold23 Reading23
variable {q n : ℕ} [NeZero q] {F : ℝ → ℂ} {f : ℍ → ℂ}

def mode (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℍ → ℂ) (t c : ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → hor q b n f y = c * W0 (Complex.I * t) (4 * Real.pi * n * y)

theorem positive (hn : 0 < n) (hf : FoldPairs.test F) (h : Continuous f)
    (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z) {t c : ℂ} {a : ℝ}
    (he : 1/4 + t^2 = (a:ℂ)) (hm : mode q false n f t c) :
    conj (Reading23.pairing q f (Period21.series q n false F)) =
      conj (2 * (Real.sqrt n : ℂ) * c) * Opposite20.moment (Complex.I * t) F := by
  rw [(unfolding false hn hf h hi).2, ← integral_conj,map_mul,map_mul,map_ofNat,
    Complex.conj_ofReal,← Part03.integral n hn (Complex.I*t) (conj c) F]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [horizontal q false n f F hy,hm y hy]
  simp only [map_div₀,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_conj,Part04.realKernel he,
    Period21.shape,Bool.false_eq_true,↓reduceIte]

theorem negative (hn : 0 < n) (hf : FoldPairs.test F) (h : Continuous f)
    (hi : ∀ γ, InGamma0 q γ → ∀ z, f (γ • z) = f z) {t c : ℂ}
    (hm : mode q true n f t c) :
    Reading23.pairing q f (Period21.series q n true F) =
      2 * (Real.sqrt n : ℂ) * c * Opposite20.moment (Complex.I * t) F := by
  rw [(unfolding true hn hf h hi).2,← Part03.integral n hn (Complex.I*t) c F]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [horizontal q true n f F hy,hm y hy]
  simp only [Period21.shape,↓reduceIte,map_mul,Complex.conj_ofReal,Complex.conj_conj]

theorem W (y t : ℝ) (n : ℕ) :
    Wzero t y n = W0 (Complex.I * t) (4 * Real.pi * n * y) := by
  have a : 4 * Real.pi * n * y / Real.pi = 4 * ((n:ℝ)*y) := by
    field_simp
  have b : 4 * Real.pi * n * y / 2 = 2 * Real.pi * n * y := by ring
  rw [Wzero,W0,a,b,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num,Complex.ofReal_mul]
  norm_num

theorem eis (q : ℕ) [NeZero q] (b : Bool) (hn : 0 < n)
    {t : ℝ} {r : ℤ → ℂ} (h : Independent.Fourier t (fun z => f (Period21.chart q b • z)) r) :
    mode q b n f t (r (Kuz.signed b n)) := by
  obtain ⟨a,_,_,s,m,_⟩ := h
  have nz : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have ab : (Kuz.signed b n).natAbs = n := by cases b <;> simp [Kuz.signed]
  intro y hy
  unfold hor
  rw [Part01.mode (fun z : ℍ => f (Period21.chart q b • z)) a s y hy (Kuz.signed b n),
      m y hy _ nz,ab,W]
#print axioms positive
#print axioms negative
#print axioms W
#print axioms eis
end Moment23
end R23
end GoldbachBelowTwo.Hydra051.Independent
