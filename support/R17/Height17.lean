import N01
import N02
import N03
import N04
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

def horizontal (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

def mode (Φ : ℝ → ℂ) (m : ℤ) (z : ℍ) : ℂ :=
  Φ z.im * eAdd ((m:ℝ) * z.re)

def weight (Φ : ℝ → ℂ) (m n : ℤ) (y c z : ℝ) : ℂ :=
  Φ (y / (c ^ 2 * (z ^ 2 + y ^ 2))) *
    eAdd (-((m:ℝ) * z) / (c ^ 2 * (z ^ 2 + y ^ 2)) - (n:ℝ)*z)

variable {Φ : ℝ → ℂ} {y c a : ℝ}

theorem regularity (ha : 0 < a) (hy : 0 < y) (hc : 0 < c)
    (hΦ : Continuous Φ) (van : ∀ u : ℝ, u < a → Φ u = 0) (m n : ℤ) :
    Continuous (weight Φ m n y c) ∧ HasCompactSupport (weight Φ m n y c) := by
  refine ⟨N03.continuous_weight hy hc hΦ (R := fun z =>
    eAdd (-((m:ℝ) * z) / (c ^ 2 * (z ^ 2 + y ^ 2)) - (n:ℝ)*z)) ?_,
    N03.hasCompactSupport_weight ha hy hc van _⟩
  unfold eAdd
  have hd (z : ℝ) : c^2 * (z^2 + y^2) ≠ 0 := by positivity
  fun_prop (disch := exact hd _)

theorem single (g : SL2R) (hc : ent g 1 0 ≠ 0) (hy : 0 < y)
    (Φ : ℝ → ℂ) (m n k : ℤ) (x : ℝ) :
    mode Φ m (g • horizontal (x+k) y hy) * eAdd (-(n:ℝ)*x) =
    eAdd (((m:ℝ)*ent g 0 0 + (n:ℝ)*ent g 1 1) / ent g 1 0) *
    weight Φ m n y (ent g 1 0) (x+k+ent g 1 1/ent g 1 0) := by
  have r := N01.coords g (horizontal (x+k) y hy) hc
  unfold mode weight
  rw [r.1,r.2,mul_assoc]
  change Φ _ * (eAdd ((m:ℝ) * (ent g 0 0 / ent g 1 0 -
    (x+k+ent g 1 1 / ent g 1 0) /
    ((ent g 1 0)^2 * ((x+k+ent g 1 1 / ent g 1 0)^2 + y^2)))) * _) = _
  rw [N04.split _ _ _ _ _ m n k hc, mul_left_comm]
  rfl

theorem orbit (g : SL2R) (hc : 0 < ent g 1 0) (ha : 0 < a) (hy : 0 < y)
    (hΦ : Continuous Φ) (van : ∀ u : ℝ, u < a → Φ u = 0) (m n : ℤ) :
    (∫ x in (0:ℝ)..1, (∑' k : ℤ, mode Φ m (g • horizontal (x+k) y hy)) *
        eAdd (-(n:ℝ)*x)) =
    eAdd (((m:ℝ)*ent g 0 0 + (n:ℝ)*ent g 1 1) / ent g 1 0) *
        (∫ z : ℝ, weight Φ m n y (ent g 1 0) z) := by
  obtain ⟨h,k⟩ := regularity ha hy hc hΦ van m n
  rw [← N02.unfold_int h k (ent g 1 1 / ent g 1 0), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← tsum_mul_right, ← tsum_mul_left]
  exact tsum_congr fun i => single g hc.ne' hy Φ m n i x

#print axioms orbit
end Height
end R17
end GoldbachBelowTwo.Hydra051.Independent
