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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L09

variable {q : ℕ} {H : HolData}

/-- Petersson conjugates its first argument. Reverse the indices for the area convention. -/
theorem hol_integrable (a : B2.AreaHol q H) (k : Weights false) (i j : Fin (H.dim k.val)) :
    Integrable (fun z ↦ H.form k.val i z * conj (H.form k.val j z) * (z.im : ℂ) ^ k.val)
      (areaAt q) := by
  apply (I23.gram_integrable a k j i).congr
  filter_upwards with z
  simp only [UpperHalfPlane.petersson, zpow_natCast, mul_comm]

/-- The same pairing with the power taken in the reals before coercion. -/
theorem hol_integrable_real_pow (a : B2.AreaHol q H) (k : Weights false)
    (i j : Fin (H.dim k.val)) :
    Integrable (fun z ↦ H.form k.val i z * conj (H.form k.val j z) * (↑(z.im ^ k.val) : ℂ))
      (areaAt q) := by
  simpa only [Complex.ofReal_pow] using hol_integrable a k i j

/-- Both Maass basis vectors lie in L² for the same area measure. -/
theorem maass_integrable (C : Spatial.CuspBasis q) (i j : ℕ) :
    Integrable (fun z ↦ C.form i z * conj (C.form j z)) (areaAt q) :=
  (G04.basis_memLp C i).integrable_mul (G04.basis_memLp C j).star

#print axioms hol_integrable
#print axioms hol_integrable_real_pow
#print axioms maass_integrable

end L09
end R15
end GoldbachBelowTwo.Hydra051.Independent
