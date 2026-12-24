import Support24
import V09
import V10
import V16
import V18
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
namespace R24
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
namespace Vertical24
open AnglePlus24
variable {n : ℕ} {c x : ℝ} {g : ℝ → ℂ}
def K (g : ℝ → ℂ) (x s w : ℝ) := AnglePlus24.kernel g x s w / (w:ℂ)
def weighted (n : ℕ) (g : ℝ → ℂ) (c w : ℝ) :=
  (c:ℂ)⁻¹ * (∫ s : ℝ, AnglePlus24.kernel g (Profile22.line n c) s w) / (w:ℂ)
def value (n : ℕ) (g : ℝ → ℂ) (c y : ℝ) :=
  (∫ t : ℝ, AnglePlus24.profile n g y c t) / (y:ℂ)^2

theorem bounds (g : ℝ → ℂ) (hx : 0 < x) (s w : ℝ) (hw : 0 < w) (h : K g x s w ≠ 0) :
    s ∈ Icc (-1) 1 ∧ w ∈ Icc (x / (4 * Real.exp 1)) (x * Real.exp 1) := by
  have a := (div_ne_zero_iff.mp h).1
  have b := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp a).2).1
  exact ⟨⟨le_of_not_ge (fun t => b (N12.η_zero (.inl t))),
    le_of_not_ge (fun t => b (N12.η_zero (.inr t)))⟩,
    Unit09.trace_w_mem_Icc hx hw b (mul_ne_zero_iff.mp a).1⟩

theorem normal (g : ℝ → ℂ) (hx : 0 < x) :
    (∫ w in Ioi (0:ℝ), ∫ s : ℝ, K g x s w) = g x := by
  rw [Unit10.swap (K g x) (by positivity : 0 < x / (4 * Real.exp 1))
    (Unit18.cont g hx) (bounds g hx)]
  exact Unit16.fibre g hx

theorem mass (hn : 0 < n) (hc : 0 < c) (g : ℝ → ℂ) :
    (∫ y in Ioi (0:ℝ), value n g c y) = (c:ℂ)⁻¹ * g (Profile22.line n c) := by
  have hb : 0 < 2 * Real.pi * n := by positivity
  have e : (∫ y in Ioi (0:ℝ), value n g c y) =
      ∫ w in Ioi (0:ℝ), weighted n g c w := by
    unfold value AnglePlus24.profile
    simpa only [add_zero,weighted,integral_const_mul] using
      Piece23.integral_off_diagonal (fun s w => (c:ℂ)⁻¹ * AnglePlus24.kernel g (Profile22.line n c) s w) hb 0
  have t := normal g (Vertical22.line_pos hn hc)
  unfold K at t
  simp_rw [integral_div] at t
  rw [e]
  unfold weighted
  simp_rw [mul_div_assoc,integral_const_mul]
  rw [t]

theorem integrable (hn : 0 < n) (hc : 0 < c) (g : ℝ → ℂ) :
    IntegrableOn (value n g c) (Ioi 0) := by
  by_cases h : g (Profile22.line n c) = 0
  · have a : value n g c = 0 := by
      funext y
      simp only [value,Support24.vanish n y c h,integral_zero,zero_div,Pi.zero_apply]
    rw [a]
    exact integrable_zero _ _ _
  · by_contra z
    have e := mass hn hc g
    rw [integral_undef z] at e
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')) h e.symm
#print axioms bounds
#print axioms normal
#print axioms mass
#print axioms integrable
end Vertical24
end R24
end GoldbachBelowTwo.Hydra051.Independent
