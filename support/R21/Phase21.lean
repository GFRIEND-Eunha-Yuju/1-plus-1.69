import Cellular21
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
namespace Phase21
open R17.N12 R19.Orbital19
open scoped FourierTransform
abbrev E := ℝ × ℝ × ℝ × ℝ

def Y (p : E) : ℝ := p.1
def U (p : E) : ℝ := p.2.1
def V (p : E) : ℝ := p.2.2.1
def rad (p : E) : ℝ := p.2.2.2

def amp (g : ℝ → ℂ) (p : E) (z v : ℝ) : ℂ :=
  (η (4*z) * (((V p * Real.exp (4*z) + U p) / (2 * Real.pi) : ℝ) : ℂ)) *
    lifted g (2 * rad p * Real.exp (2*z)) v

def Smooth (A : E → ℝ → ℝ → ℂ) :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x : E × ℝ × ℝ => A x.1 x.2.1 x.2.2)

def Vanish (A : E → ℝ → ℝ → ℂ) := ∀ p z v, 1 ≤ |v| → A p z v = 0

theorem ycd : ContDiff ℝ (⊤ : ℕ∞) Y := contDiff_fst
theorem vcd : ContDiff ℝ (⊤ : ℕ∞) V := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
theorem ucd : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_fst.comp contDiff_snd
theorem rcd : ContDiff ℝ (⊤ : ℕ∞) rad := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

theorem smooth_amp {g : ℝ → ℂ} (hg : FoldPairs.test g) : Smooth (amp g) := by
  have zc : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
  have vc : ContDiff ℝ (⊤ : ℕ∞) (fun z : E × ℝ × ℝ => z.2.2) := contDiff_snd.comp contDiff_snd
  have t := (contDiff_const (c := (4:ℝ))).mul zc
  have h := (((vcd.comp contDiff_fst).mul t.exp).add
    (ucd.comp contDiff_fst)).div_const (2 * Real.pi)
  have r := ((contDiff_const (c := (2:ℝ))).mul (rcd.comp contDiff_fst)).mul
    ((contDiff_const (c := (2:ℝ))).mul zc).exp
  have d := (R20.R08.contDiff_lifted g hg).comp (r.prodMk vc)
  exact ((smooth_η.comp t).mul (Complex.ofRealCLM.contDiff.comp h)).mul d

theorem vanish_amp (g : ℝ → ℂ) : Vanish (amp g) := by
  intro p z v hv
  have e : η v = 0 := by
    apply η_zero
    rcases le_abs.mp hv with h | h
    · right;exact h
    · left;linarith
  simp [amp,lifted,e]

def scale (k : ℤ) := Real.exp (-|(k:ℝ)|)
def par (k : ℤ) (u : ℝ) : E :=
  (scale k, scale k * u, scale k * Real.exp k, Real.sqrt (u * Real.exp k))

theorem root (k : ℤ) (u z : ℝ) :
    2 * rad (par k u) * Real.exp (2*z) =
      2 * Real.sqrt (u * Real.exp ((k:ℝ)+4*z)) := by
  have es : Real.exp (4*z) = Real.exp (2*z) ^ 2 := by
    rw [sq,← Real.exp_add, show 2*z + 2*z = 4*z by ring]
  rw [Real.exp_add,es,← mul_assoc u,Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le,← mul_assoc]
  rfl

theorem identity (g : ℝ → ℂ) (k : ℤ) (u z : ℝ) :
    (scale k:ℂ) * Cellular21.seed (Heights19.packet g) k u z =
      𝓕 (amp g (par k u) z) ((Real.exp k * Real.exp (4*z)-u)/(2*Real.pi)) := by
  have aux : amp g (par k u) z = fun v =>
      (η (4*z) * (((scale k * Real.exp k * Real.exp (4*z) + scale k * u) /
        (2 * Real.pi) : ℝ) : ℂ)) *
      lifted g (2 * Real.sqrt (u * Real.exp ((k:ℝ)+4*z))) v := by
    funext v
    rw [amp,root]
    rfl
  rw [aux,Cellular21.seed, Heights19.packet,Real.exp_add]
  unfold R19.Orbital19.four
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  push_cast
  ring
#print axioms smooth_amp
#print axioms identity
end Phase21
end R21
end GoldbachBelowTwo.Hydra051.Independent
