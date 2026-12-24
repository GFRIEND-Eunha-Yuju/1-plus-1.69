import SeriesR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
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
namespace R28
open R27
open R26
open R25
open R24
open R23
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
namespace Lemma39
open SeriesR28 EKLimit

/-- Separate the two constant waves on the actual open upper half-plane. -/
theorem split_fourier {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}
    (ht : 0 ≤ t) (hf : Fourier t w ρ) :
    ∃ p s : ℂ, ∃ F : ℍ → ℂ, Sym150 (1/4+t^2) ρ F ∧
      ∀ z : ℂ, 0 < z.im → (w ∘ UpperHalfPlane.ofComplex) z =
        F (UpperHalfPlane.ofComplex z) +
          FoldPairs.dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p s z.im := by
  obtain ⟨p, s, hs⟩ := R8.E13.sym_of_fourier ht hf
  refine ⟨p, s, _, hs, ?_⟩
  intro z hz
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (sub_add_cancel _ _).symm

#print axioms split_fourier

/-- Reinsert the zero frequency using absolute summability at each positive height. -/
theorem fourier_iff_split {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ} (ht : 0 ≤ t) :
    Fourier t w ρ ↔
    ∃ p s : ℂ, ∃ F : ℍ → ℂ, Sym150 (1/4+t^2) ρ F ∧
      ∀ z : ℂ, 0 < z.im → (w ∘ UpperHalfPlane.ofComplex) z =
        F (UpperHalfPlane.ofComplex z) +
          FoldPairs.dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p s z.im := by
  refine ⟨split_fourier ht, ?_⟩
  rintro ⟨p, s, F, hs, hw⟩
  let D := FoldPairs.dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p s
  refine ⟨fun y d => if d = 0 then D y else mode150 (1/4+t^2) ρ y d, p, s, ?_, ?_, ?_⟩
  · intro v
    have hv : w v = F v + D v.im := by
      simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using! hw (v : ℂ) v.im_pos
    rw [hv]
    refine ((hs.sum (by positivity) v).add (hasSum_ite_eq (0 : ℤ) (D v.im))).congr_fun ?_
    intro d
    by_cases hd : d = 0
    · subst d
      simp [mode150, eAdd]
    · simp [hd]
  · intro y _ d hd
    have hsp : spec (1/4+t^2) = (t : ℂ) := by
      rw [Spatial70.principal (by linarith [sq_nonneg t]), add_sub_cancel_left, Real.sqrt_sq ht]
    simp only [ite_eq_right hd]
    rw [mode150, ite_eq_right hd, hsp, ← wk_eq]
    rfl
  · intro y _
    exact ite_eq_left rfl

#print axioms fourier_iff_split

/-- The two constant-wave exponents have the same eigenvalue, including at t = 0. -/
theorem scalar_roots (t : ℝ) :
    (1/2+(t:ℂ)*Complex.I) * ((1/2+(t:ℂ)*Complex.I)-1) = -↑(1/4+t^2 : ℝ) ∧
    (1/2-(t:ℂ)*Complex.I) * ((1/2-(t:ℂ)*Complex.I)-1) = -↑(1/4+t^2 : ℝ) := by
  push_cast
  constructor <;> linear_combination (t:ℂ)^2 * Complex.I_sq

#print axioms scalar_roots

end Lemma39
end R28
end GoldbachBelowTwo.Hydra051.Independent
