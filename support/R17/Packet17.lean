import N02
import N05
import N14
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

namespace Orbital

abbrev Mod (q : ℕ) [NeZero q] (w : Bool) := ↥(modulusSet q 1 (TwoCusps.chart q w))
abbrev Pairs {q : ℕ} [NeZero q] {w : Bool} (c : Mod q w) :=
  ↥(doubleCosetReps q 1 (TwoCusps.chart q w) c.val)
variable {q : ℕ} [NeZero q] {w : Bool} {F : ℝ → ℝ → ℂ}

def Good (q : ℕ) [NeZero q] (w : Bool) (F : ℝ → ℝ → ℂ) : Prop :=
  (∀ c : Mod q w, Continuous (F c.val) ∧ HasCompactSupport (F c.val)) ∧
  {c : Mod q w | ∃ t, F c.val t ≠ 0}.Finite

def phase (m n : ℤ) (c : Mod q w) (p : Pairs c) : ℂ :=
  eAdd (((m : ℝ) * p.val.1 + (n : ℝ) * p.val.2) / c.val)

def piece (m n : ℤ) (F : ℝ → ℝ → ℂ) (c : Mod q w) (p : Pairs c) (x : ℝ) : ℂ :=
  phase m n c p * ∑' k : ℤ, F c.val (x + k + p.val.2/c.val)

def block (m n : ℤ) (F : ℝ → ℝ → ℂ) (c : Mod q w) (x : ℝ) : ℂ :=
  ∑' p : Pairs c, piece m n F c p x

theorem phase_sum (m n : ℤ) (c : Mod q w) :
    (∑' p : Pairs c, phase m n c p) =
      kloostermanSum q 1 (TwoCusps.chart q w) m n c.val := by
  let _ : Fintype (Pairs c) := (N05.reps_finite q w c).fintype
  unfold kloostermanSum phase
  rw [tsum_fintype, finsum_mem_eq_toFinset_sum]
  exact Finset.sum_set_coe (f:=fun x : ℝ × ℝ =>
    eAdd (((m:ℝ)*x.1+(n:ℝ)*x.2)/c.val)) (doubleCosetReps q 1 (TwoCusps.chart q w) c.val)

theorem cont_piece (hF : Good q w F) (m n : ℤ) (c : Mod q w) (p : Pairs c) :
    Continuous (piece m n F c p) :=
  continuous_const.mul (N02.continuous_periodization (hF.1 c).1 (hF.1 c).2 _)

theorem cont_block (hF : Good q w F) (m n : ℤ) (c : Mod q w) :
    Continuous (block m n F c) := by
  let _ : Finite (Pairs c) := (N05.reps_finite q w c).to_subtype
  exact N14.continuous_tsum (piece m n F c) (cont_piece hF m n c) (Set.toFinite _)

theorem integral_block (hF : Good q w F) (m n : ℤ) (c : Mod q w) :
    (∫ x in (0:ℝ)..1, block m n F c x) =
      kloostermanSum q 1 (TwoCusps.chart q w) m n c.val * ∫ t : ℝ, F c.val t := by
  let _ : Finite (Pairs c) := (N05.reps_finite q w c).to_subtype
  unfold block
  rw [N14.intervalIntegral_tsum _ (cont_piece hF m n c) (Set.toFinite _),
    ← phase_sum,← tsum_mul_right]
  refine tsum_congr fun p => ?_
  unfold piece
  rw [intervalIntegral.integral_const_mul, N02.unfold_int (hF.1 c).1 (hF.1 c).2]

theorem integral (hF : Good q w F) (m n : ℤ) :
    (∫ x in (0:ℝ)..1, ∑' c : Mod q w, block m n F c x) =
      ∑' c : Mod q w, kloostermanSum q 1 (TwoCusps.chart q w) m n c.val *
        ∫ t : ℝ, F c.val t := by
  have hv : {c : Mod q w | ∃ x, block m n F c x ≠ 0}.Finite := by
    refine hF.2.subset ?_
    rintro c ⟨x,hx⟩
    by_contra h
    have h0 : ∀ t, F c.val t = 0 := fun t => by
      by_contra hh
      exact h ⟨t,hh⟩
    exact hx (by simp [block,piece,h0])
  rw [N14.intervalIntegral_tsum _ (cont_block hF m n) hv]
  exact tsum_congr (integral_block hF m n)

#print axioms phase_sum
#print axioms integral
end Orbital
end R17
end GoldbachBelowTwo.Hydra051.Independent
