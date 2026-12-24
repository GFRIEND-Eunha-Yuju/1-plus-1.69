import Route6
import C19Right
import C20Bridge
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

namespace Page
open Article4 Article5 FullTest Sources
variable {q : ℕ} [NeZero q]
attribute [local instance] Incident.fin

/-- Exactly one geometrically normalized incoming wave, in both cusp charts. -/
def UnitIncoming (J : Incident q) : Prop :=
  ∀ j, ∀ᵐ t : ℝ, ∃ r u : ℂ, ∀ (y : ℝ) (hy : 0 < y),
    (∫ x in (0:ℝ)..1, J.E j (upperLine y hy x) (spectral t)) =
      dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
        (if SameCusp q (J.σ j) 1 then 1 else 0) r y ∧
    (∫ x in (0:ℝ)..1, J.E j (fricke q (NeZero.pos q) • upperLine y hy x) (spectral t)) =
      dc (1/2 + (t : ℂ)*Complex.I) (1/2 - (t : ℂ)*Complex.I)
        (if SameCusp q (J.σ j) (fricke q (NeZero.pos q)) then 1 else 0) u y

theorem unit (J : Incident q) : UnitIncoming J := by
  intro j
  filter_upwards [J.coeff j] with t ht
  exact C19.incident_geometric J j t ht.1

def wave (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : J.ι) (t : ℝ) : ℂ :=
  conj (J.X t j h) * J.Y t j (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * kernel151 b f t

/-- The p.151 column order, including the weight on each integral. -/
def continuous (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ j, (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, wave J b h n f j t

/-- The matching uses one equivalence for every signed frequency.
There is no trace identity among the hypotheses. -/
theorem wave_integrable (u : Topa24) (g : Audit217.StandardGRH)
    (J : Incident q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (j : J.ι) :
    Integrable (wave J b h n f j) := by
  obtain ⟨e,he⟩ := J.matching
  apply (mixed_integrable (estimate24 u) g b hh hn hf (e j)).congr
  filter_upwards [he j,ae_value hf b] with t ht hw
  change kernel151 b f t = Scalar208.kernel b f t at hw
  rw [wave, (ht h (Int.natCast_ne_zero.mpr hh.ne')).1,
      (ht (Review101.idx b n) (idx_ne b hn)).2, hw]
  rfl

theorem swap (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (hi : ∀ j, Integrable (wave J b h n f j)) :
    continuous J b h n f = J.axis b h n f := by
  unfold continuous
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (f := wave J b h n f) (fun j _ => hi j)]
  rfl

#print axioms unit
#print axioms wave_integrable
#print axioms swap
end Page
end R6
end GoldbachBelowTwo.Hydra051.Independent
