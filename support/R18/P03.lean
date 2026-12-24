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
namespace R18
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
namespace P03

attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] (J : Incident q) (w b : Bool) (h n : ℕ)

/-- The integrand for a single incident index in R17.Printed.Equation. -/
def term (f : ℝ → ℂ) (j : J.ι) (t : ℝ) : ℂ :=
  conj (J.X t j (h:ℤ)) * (if w then J.Y else J.X) t j (signed b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t

variable {f : ℝ → ℂ}

theorem term_integrable (hf : FoldPairs.test f) (j : J.ι) :
    Integrable (term J w b h n f j) := by
  unfold term
  rw [Kuz.normalized]
  cases w
  · have hi := K15.waveII_integrable Proven.topa J b hf h n j
    cases b <;> exact hi
  · exact H12.term_integrable J b Proven.topa hf h n j

/-- Symmetric truncation of the full continuous contribution, with the
    limiting expression written literally as in R17.Printed.Equation. -/
theorem limit (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => (1/(4*Real.pi):ℂ) *
      ∫ t in -(N:ℝ)..(N:ℝ), ∑ j : J.ι, term J w b h n f j t)
      atTop (𝓝 (∑ j : J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ,
        conj (J.X t j (h:ℤ)) * (if w then J.Y else J.X) t j (signed b n) *
          ((Real.sqrt ((h:ℝ)*n) : ℂ) / (Real.cosh (Real.pi*t) : ℂ)) * Kuz.transform b f t)) := by
  have hi := term_integrable J w b h n hf
  have hs := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have L := (intervalIntegral_tendsto_integral hs
    (tendsto_neg_atTop_atBot.comp ht) ht).const_mul (1/(4*Real.pi):ℂ)
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum] at L
  exact L

/-- Equivalent convention with the prefactor inside the truncated integral. -/
theorem limit_inside (hf : FoldPairs.test f) :
    Tendsto (fun N : ℕ => ∫ t in -(N:ℝ)..(N:ℝ),
      (1/(4*Real.pi):ℂ) * ∑ j : J.ι, term J w b h n f j t)
      atTop (𝓝 (∑ j : J.ι, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, term J w b h n f j t)) := by
  simp only [intervalIntegral.integral_const_mul]
  exact limit J w b h n hf

#print axioms term_integrable
#print axioms limit
#print axioms limit_inside

end P03
end R18
end GoldbachBelowTwo.Hydra051.Independent
