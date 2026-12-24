import Height17
import Unfold17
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

namespace Height
open Orbital
variable {Φ : ℝ → ℂ} {a y : ℝ}

theorem good (q : ℕ) [NeZero q] (w : Bool) (ha : 0 < a) (hy : 0 < y)
    (hΦ : Continuous Φ) (van : ∀ u : ℝ, u < a → Φ u = 0) (m n : ℤ) :
    Good q w (weight Φ m n y) := by
  refine ⟨fun c => regularity ha hy c.property.1 hΦ van m n, ?_⟩
  refine (N05.small q w (1/(a*y))).subset ?_
  rintro c ⟨z,hz⟩
  change c.val^2 ≤ 1/(a*y)
  refine le_of_not_gt fun h => hz ?_
  rw [weight,N03.eq_zero_of_one_div_lt_sq ha hy c.property.1 van h z,zero_mul]

theorem mode_eq (g : SL2R) (hc : 0 < ent g 1 0) (hy : 0 < y)
    (Φ : ℝ → ℂ) (m n : ℤ) (x : ℝ) :
    mode Φ m (g • horizontal x y hy) = Orbital.wave m n (weight Φ m n y) g x := by
  apply mul_right_cancel₀ (show eAdd (-(n:ℝ)*x) ≠ 0 from Complex.exp_ne_zero _)
  have e := single g hc.ne' hy Φ m n 0 x
  have v := N16.modulate m n 0 (ent g 0 0) (ent g 1 0) (ent g 1 1) x hc.ne'
  simp only [Int.cast_zero,add_zero] at e v
  simp only [Orbital.wave,coords,e]
  rw [mul_right_comm (_ * _) (weight _ _ _ _ _ _) _,v]

theorem poincare (q : ℕ) [NeZero q] (w : Bool) (ha : 0 < a) (hy : 0 < y)
    (hΦ : Continuous Φ) (van : ∀ u : ℝ, u < a → Φ u = 0) (m n : ℤ) :
    (∫ x in (0:ℝ)..1, (∑' r : Reps q w, mode Φ m ((r.val * TwoCusps.chart q w) •
      horizontal x y hy)) * eAdd (-(n:ℝ)*x)) =
      ∑' c : Mod q w, kloostermanSum q 1 (TwoCusps.chart q w) m n c.val *
        ∫ t : ℝ, weight Φ m n y c.val t := by
  refine Eq.trans ?_ (Orbital.coefficient (good q w ha hy hΦ van m n) m n)
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg (· * eAdd (-(n:ℝ)*x)) (tsum_congr fun r =>
    mode_eq (r.val * TwoCusps.chart q w) r.property.2.1 hy Φ m n x)

#print axioms poincare
end Height
end R17
end GoldbachBelowTwo.Hydra051.Independent
