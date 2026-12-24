import Unfold17
import N06
import N15
import N18
import N12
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

namespace Bruhat
open Orbital R10.Kuz
variable {q h n : ℕ} [NeZero q] {f ρ : ℝ → ℂ}

def scale (h n : ℕ) := 4 * Real.pi * Real.sqrt ((h:ℝ)*n)

def amplitude (h n : ℕ) (f : ℝ → ℂ) := N15.reciprocal (scale h n) f

def packet (b : Bool) (h n : ℕ) (f ρ : ℝ → ℂ) :=
  N18.seed h (signed b n) (amplitude h n f) ρ

def value (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f ρ : ℝ → ℂ) :=
  series q w (fun A x => packet b h n f ρ (coords A x))

theorem test (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    FoldPairs.test (amplitude h n f) :=
  N15.reciprocal_test (by unfold scale; positivity) hf

theorem valid (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (hr : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (packet b h n f ρ) ∧
    IsCompact (tsupport (packet b h n f ρ) ∩ {p | p.1 ∈ Set.Icc 0 1}) ∧
    Function.Periodic (packet b h n f ρ) (1,0,0) := by
  have t := test hh hn hf
  exact ⟨N18.contDiff_seed _ _ t.1 hr,N18.isCompact_tsupport_seed_inter _ _ t.2.1 hc,
    N18.periodic_seed _ _ _ _⟩

def profile (h n : ℕ) (f ρ : ℝ → ℂ) (c z : ℝ) := amplitude h n f c * ρ z

theorem good (q : ℕ) [NeZero q] (w : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (hr : Continuous ρ) (hc : HasCompactSupport ρ) :
    Good q w (profile h n f ρ) := by
  refine ⟨fun c => ⟨continuous_const.mul hr,hc.mul_left⟩,?_⟩
  obtain ⟨a,v,_,_,hs⟩ := N15.test_bounds (test hh hn hf)
  refine (N05.small q w (v^2)).subset ?_
  rintro c ⟨z,hz⟩
  have hne : amplitude h n f c.val ≠ 0 := left_ne_zero_of_mul hz
  have hv := (hs (subset_tsupport _ hne)).2
  exact pow_le_pow_left₀ c.property.1.le hv _

theorem wave_eq (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f ρ : ℝ → ℂ) :
    value q w b h n f ρ = series q w (Orbital.wave h (signed b n) (profile h n f ρ)) := by
  funext x
  refine tsum_congr fun r => ?_
  simp only [packet,N18.seed,Orbital.wave,profile]
  ring

theorem geo (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    (∑' c : Mod q w, kloostermanSum q 1 (TwoCusps.chart q w) h (signed b n) c.val *
      amplitude h n f c.val) = TwoCusps.geometric q w b h n f := by
  rw [← N06.side,N06.normalized_side]
  refine tsum_congr fun c => ?_
  rw [amplitude,N15.reciprocal,scale,Complex.ofReal_div,Complex.ofReal_one]
  ring

theorem coefficient (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (hr : Continuous ρ) (hc : HasCompactSupport ρ)
    (hi : (∫ x : ℝ, ρ x) = 1) :
    (∫ x in (0:ℝ)..1, value q w b h n f ρ x * eAdd (-(signed b n:ℝ)*x)) =
      TwoCusps.geometric q w b h n f := by
  rw [wave_eq,Orbital.coefficient (good q w hh hn hf hr hc),← geo]
  simp only [profile,MeasureTheory.integral_const_mul,hi,mul_one]

#print axioms valid
#print axioms coefficient
end Bruhat
end R17
end GoldbachBelowTwo.Hydra051.Independent
