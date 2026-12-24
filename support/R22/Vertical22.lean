import Profile22
import T23
import T15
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
namespace R22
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
namespace Vertical22
open Profile22
variable {n : ℕ} {c : ℝ} {F H : ℝ → ℂ}

def weighted (n : ℕ) (F H : ℝ → ℂ) (c w : ℝ) :=
  (c:ℂ)⁻¹ * (∫ s : ℝ, Profile22.kernel n F H c s w) / (w:ℂ)

def value (n : ℕ) (F H : ℝ → ℂ) (c y : ℝ) :=
  (∫ t : ℝ, Profile22.profile n F H y c t) / (y:ℂ)^2

theorem line_pos (hn : 0 < n) (hc : 0 < c) : 0 < Profile22.line n c := by
  unfold Profile22.line; positivity

theorem weight_eq (n : ℕ) (F H : ℝ → ℂ) (c w : ℝ) :
    weighted n F H c w = (c:ℂ)⁻¹ * ∫ s : ℝ,
        F (Profile22.low n c s w) * H w * Heights19.phase (Profile22.low n c s w) w s /
          (w : ℂ) / (Real.sqrt (1+s^2) : ℂ) := by
  unfold weighted Profile22.kernel
  rw [mul_div_assoc,← integral_div]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun s => by ring)

theorem weight_integrable (hn : 0 < n) (hc : 0 < c) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    IntegrableOn (weighted n F H c) (Ioi 0) := by
  have h := Piece15.integrableOn_geometric F H hf hh _ (line_pos hn hc)
  rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict, Measure.restrict_univ] at h
  rw [show weighted n F H c = _ from funext (weight_eq n F H c)]
  exact h.integral_prod_right.const_mul _

theorem scaled (hn : 0 < n) (F H : ℝ → ℂ) (c : ℝ) {y : ℝ} (hy : 0 < y) :
    value n F H c y =
      (2*Real.pi*n : ℝ) • weighted n F H c (2*Real.pi*n*y) := by
  unfold value Profile22.profile weighted
  rw [integral_const_mul,show (∫ t : ℝ, Profile22.kernel n F H c (t/y) (2*Real.pi*n*y)) =
      (y:ℂ) * ∫ s : ℝ, Profile22.kernel n F H c s (2*Real.pi*n*y) by
        simpa using Piece23.integral_add_div
          (fun s => Profile22.kernel n F H c s (2*Real.pi*n*y)) hy 0]
  rw [Complex.real_smul,Complex.ofReal_mul (2*Real.pi*(n:ℝ)) y]
  have b : (↑(2*Real.pi*n:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have d : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  <;> ring

theorem integrable (hn : 0 < n) (hc : 0 < c) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    IntegrableOn (value n F H c) (Ioi 0) := by
  have hb : 0 < 2 * Real.pi * n := by positivity
  have hw := weight_integrable hn hc hf hh
  have hi := (integrableOn_Ioi_comp_mul_left_iff _ 0 hb).mpr
    (show IntegrableOn (weighted n F H c) (Ioi (2 * Real.pi * n * 0)) by simpa)
  exact (Integrable.smul (2*Real.pi*n : ℝ) hi).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (scaled hn F H c hy).symm)

theorem mass (hn : 0 < n) (hc : 0 < c) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    (∫ y in Ioi (0:ℝ), value n F H c y) = (c:ℂ)⁻¹ *
      Heights19.geometric (fun u w => F u * H w) (Profile22.line n c) := by
  have hb : 0 < 2 * Real.pi * n := by positivity
  have e : (∫ y in Ioi (0:ℝ), value n F H c y) =
      ∫ w in Ioi (0:ℝ), weighted n F H c w := by
    unfold value Profile22.profile
    simpa only [add_zero,weighted,integral_const_mul] using
      Piece23.integral_off_diagonal (fun s w => (c:ℂ)⁻¹ * Profile22.kernel n F H c s w) hb 0
  rw [e,Piece15.geometric_reverse F H hf hh _ (line_pos hn hc)]
  simp_rw [weight_eq]
  rw [integral_const_mul]
  rfl
#print axioms weight_integrable
#print axioms scaled
#print axioms integrable
#print axioms mass
end Vertical22
end R22
end GoldbachBelowTwo.Hydra051.Independent
