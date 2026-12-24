import Transfer6
import Limit6
import C1Tiling
import C2Exchange
import C7Transfer
import C9Conj
import C4Area
import C11Kernel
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
namespace R6

variable {q : ℕ}

theorem exchange_area (hq : 0 < q) : Exchange q :=
  C2.integral_swap_areaAt hq (C7.gamma0_tiling hq C1.sum_map_restrict_fd)

theorem fixed_mass : FixedMass :=
  fun r _ => C11.radial_integral_eq (weight r)

/-- Green symmetry on the quotient, via radial test functions on ℍ.
Requires no growth of derivatives at a cusp, or sign hypothesis on a,b. -/
theorem cross_area (hq : 0 < q) {a b : ℝ} (ne : b ≠ a)
    {u v : ℍ → ℂ} (hu : IsMaassCuspForm q (spec a) u) (hv : IsMaassCuspForm q (spec b) v) :
    (∫ z, u z * conj (v z) ∂areaAt q) = 0 := by
  have hw := C9.maass_conj hv
  exact orthogonal (Complex.ofReal_injective.ne ne) hq fixed_mass (exchange_area hq)
    (C11.prodBound hq) (nice hu) (nice hw) hu.invariant hw.invariant (transfer hu) (transfer hw)

#print axioms cross_area
end R6
end GoldbachBelowTwo.Hydra051.Independent
