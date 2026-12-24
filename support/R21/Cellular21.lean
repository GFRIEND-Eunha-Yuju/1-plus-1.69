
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
namespace Cellular21
open scoped FourierTransform
open R17.N12

def seed (B : ℝ → ℝ → ℂ) (k : ℤ) (u z : ℝ) : ℂ :=
  η (4*z) * B u (Real.exp ((k:ℝ)+4*z))

def first (B : ℝ → ℝ → ℂ) (k l : ℤ) (u : ℝ) : ℂ :=
  𝓕 (seed B k u) (l:ℝ)

def second (χ : ℝ → ℂ) (k l : ℤ) (w : ℝ) : ℂ :=
  if 0 < w then χ (Real.log w - k) *
    Complex.exp (((2*Real.pi*(l:ℝ)*((Real.log w - k)/4):ℝ):ℂ)*Complex.I)
  else 0

def piece (B : ℝ → ℝ → ℂ) (χ : ℝ → ℂ) (i : ℤ × ℤ) (u w : ℝ) : ℂ :=
  first B i.1 i.2 u * second χ i.1 i.2 w

structure Window (χ : ℝ → ℂ) : Prop where
  plateau : ∀ t : ℝ, |t| ≤ 1 → χ t = 1
  edge : ∀ t : ℝ, 2 ≤ |t| → χ t = 0

theorem seed_zero (B : ℝ → ℝ → ℂ) (k : ℤ) (u t : ℝ)
    (h : 1/2 ≤ |t|) : seed B k u t = 0 := by
  have e : η (4*t) = 0 := by
    apply η_zero
    rcases le_abs.mp h with h | h
    · right; linarith
    · left; linarith
  rw [seed,e,zero_mul]

theorem drop_window {χ : ℝ → ℂ} (hχ : Window χ) (y : ℝ) : χ y * η y = η y := by
  rcases le_total |y| 1 with h | h
  · rw [hχ.plateau y h,one_mul]
  · have ez : η y = 0 := by
      apply η_zero
      rcases le_abs.mp h with h | h
      · exact Or.inr h
      · left; linarith
    rw [ez,mul_zero]

theorem cell {B : ℝ → ℝ → ℂ} {χ : ℝ → ℂ} (hχ : Window χ)
    (u : ℝ) {w : ℝ} (hw : 0 < w) (k : ℤ) (hs : ContDiff ℝ (⊤ : ℕ∞) (seed B k u)) :
    HasSum (fun l : ℤ => piece B χ (k,l) u w) (η (Real.log w-k) * B u w) := by
  let y := Real.log w - k
  by_cases hy : |y| ≤ 2
  · have h := (R26.hasSum_fourier_exp _ hs (seed_zero B k u) (y/4)
        (by rw [abs_div, abs_of_pos (show (0:ℝ)<4 by norm_num)]; linarith)).mul_left (χ y)
    have h4 : 4*(y/4) = y := by ring
    have he : Real.exp ((k:ℝ)+y) = w := by
      rw [show (k:ℝ)+y = Real.log w by dsimp [y];ring,Real.exp_log hw]
    have hv : seed B k u (y/4) = η y * B u w := by rw [seed,h4,he]
    rw [hv,← mul_assoc,drop_window hχ] at h
    convert h using 1
    funext l
    simp only [piece,first,second,ite_eq_left hw,y]
    ring
  · have hh := le_of_not_ge hy
    have he : χ (Real.log w-k) = 0 := hχ.edge y hh
    have he' : η (Real.log w-k) = 0 := by rw [← drop_window hχ,he,zero_mul]
    simp only [piece,second,ite_eq_left hw,he,zero_mul,mul_zero,he']
    exact hasSum_zero

def band (x : ℝ) := Finset.Icc ⌈x-2⌉ ⌊x+2⌋

theorem band_out {k : ℤ} {x : ℝ} (hk : k ∉ band x) : 2 ≤ |x-k| := by
  by_contra! hs
  apply hk
  rcases abs_lt.mp hs with ⟨h1,h2⟩
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

theorem partition (x : ℝ) : HasSum (fun k : ℤ => η (x-k)) 1 := by
  have h : Summable (fun k : ℤ => η (x-k)) := by
    apply summable_of_ne_finset_zero (s := band x)
    intro k hk
    apply η_zero
    rcases le_abs.mp (band_out hk) with h | h
    · right; linarith
    · left; linarith
  apply h.hasSum_iff.mpr
  have e := (Equiv.neg ℤ).tsum_eq (fun k : ℤ => η (x+k))
  simpa only [Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg,periodize_η] using e

/-- A genuine unconditionally convergent tensor expansion at each point.
Only finitely many logarithmic windows can meet the chosen height. -/
theorem expansion {B : ℝ → ℝ → ℂ} {χ : ℝ → ℂ} (hχ : Window χ)
    (u : ℝ) {w : ℝ} (hw : 0 < w)
    (hs : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (seed B k u)) :
    HasSum (fun i : ℤ × ℤ => piece B χ i u w) (B u w) := by
  have row (k : ℤ) := cell hχ u hw k (hs k)
  have sm : Summable (fun i : ℤ × ℤ => piece B χ i u w) := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => (row k).summable.norm,?_⟩
    apply summable_of_ne_finset_zero (s := band (Real.log w))
    intro k hk
    simp [piece,second,hw,hχ.edge _ (band_out hk)]
  have out := (partition (Real.log w)).mul_right (B u w)
  rw [one_mul] at out
  exact sm.hasSum_iff.mpr ((sm.hasSum.prod_fiberwise row).unique out)
#print axioms partition
#print axioms cell
#print axioms expansion
end Cellular21
end R21
end GoldbachBelowTwo.Hydra051.Independent
