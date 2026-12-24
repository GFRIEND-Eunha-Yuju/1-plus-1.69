import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J04

attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {I : Type*} [Fintype I]

/-- Complex powers of a positive real base, with any entire exponent. -/
theorem cpow_entire {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s : ℂ => (a : ℂ) ^ f s) :=
  hf.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ha.ne'))

theorem cpow_analytic {a : ℝ} (ha : 0 < a) (s : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => (a : ℂ) ^ u) s :=
  (cpow_entire ha differentiable_id).analyticAt s

/-- Equality on the convergence half-plane determines the values at every
common regular point. The scalar on the left may be zero. -/
theorem continue_at (J : Incident q) (i : J.ι) (c : ℂ) (M : J.ι → ℂ → ℂ)
    (x : I → ℍ) (y : ℍ) (hM : ∀ j, MeromorphicOn (M j) Set.univ)
    (h : ∀ s : HalfPlane, c * (∑ r, J.E i (x r) s.val) =
      ∑ j, M j s.val * J.E j y s.val)
    {u : ℂ} (hMu : ∀ j, AnalyticAt ℂ (M j) u)
    (hEu : ∀ j z, AnalyticAt ℂ (J.E j z) u) :
    c * (∑ r, J.E i (x r) u) = ∑ j, M j u * J.E j y u := by
  let F : ℂ → ℂ := fun s => c * (∑ r, J.E i (x r) s)
  let G : ℂ → ℂ := fun s => ∑ j, M j s * J.E j y s
  have mF : MeromorphicOn F Set.univ :=
    (MeromorphicOn.const c).mul (MeromorphicOn.fun_sum
      (f := fun r => J.E i (x r)) (s := Finset.univ) (fun r _ => (J.cont i (x r)).1))
  have mG : MeromorphicOn G Set.univ :=
    MeromorphicOn.fun_sum (f := fun j => M j * J.E j y) (s := Finset.univ)
      (fun j _ => (hM j).mul (J.cont j y).1)
  have aF : AnalyticAt ℂ F u :=
    (analyticAt_const (v := c)).mul (Finset.analyticAt_fun_sum
      (f := fun r => J.E i (x r)) Finset.univ (fun r _ => hEu i (x r)))
  have aG : AnalyticAt ℂ G u :=
    Finset.analyticAt_fun_sum (f := fun j => M j * J.E j y) Finset.univ
      (fun j _ => (hMu j).mul (hEu j y))
  have he : ∀ s : ℂ, 1 < s.re → F s = 1 * G s := by
    intro s hs
    rw [one_mul]
    exact h ⟨s, hs⟩
  have eq := Review208.continuation_unique mF mG one_ne_zero he u
  rw [one_mul, Review208.regularize_at mF aF, Review208.regularize_at mG aG] at eq
  exact eq

/-- The exceptional set is chosen before the spatial argument. Both sides
may use arbitrary changes of the spatial variable. -/
theorem continue_ae (J : Incident q) (i : J.ι) (c : ℂ) (M : J.ι → ℂ → ℂ)
    (A : I → ℍ → ℍ) (B : ℍ → ℍ) (hM : ∀ j, MeromorphicOn (M j) Set.univ)
    (h : ∀ z, ∀ s : HalfPlane, c * (∑ r, J.E i (A r z) s.val) =
      ∑ j, M j s.val * J.E j (B z) s.val) :
    ∀ᵐ t : ℝ, ∀ z, c * (∑ r, J.E i (A r z) (spectral t)) =
      ∑ j, M j (spectral t) * J.E j (B z) (spectral t) := by
  filter_upwards [ae_all_iff.mpr J.coeff,
    ae_all_iff.mpr (fun j => Review208.regular_ae (hM j))] with t hE ha z
  exact continue_at J i c M (fun r => A r z) (B z) hM (h z) ha (fun j => (hE j).1)

/-- Convert entire rows to the meromorphic input of the continuation lemmas. -/
theorem meromorphic_of_analytic {ι : Type*} {M : ι → ℂ → ℂ}
    (hM : ∀ j s, AnalyticAt ℂ (M j) s) :
    ∀ j, MeromorphicOn (M j) Set.univ :=
  fun j s _ => (hM j s).meromorphicAt

/-- Finite translates, allowing a fixed change of chart on the right. -/
theorem branches_to_smul_ae (J : Incident q) (U : I → SL2R) (W : SL2R)
    (i : J.ι) (c : ℂ) (M : J.ι → ℂ → ℂ) (hM : ∀ j, MeromorphicOn (M j) Set.univ)
    (h : ∀ z : ℍ, ∀ s : HalfPlane, c * (∑ r, J.E i (U r • z) s.val) =
      ∑ j, M j s.val * J.E j (W • z) s.val) :
    ∀ᵐ t : ℝ, ∀ z : ℍ, c * (∑ r, J.E i (U r • z) (spectral t)) =
      ∑ j, M j (spectral t) * J.E j (W • z) (spectral t) :=
  continue_ae J i c M (fun r z => U r • z) (fun z => W • z) hM h

/-- Left-wave identity for an arbitrary finite family of branches. -/
theorem branches_ae (J : Incident q) (U : I → SL2R)
    (i : J.ι) (c : ℂ) (M : J.ι → ℂ → ℂ) (hM : ∀ j, MeromorphicOn (M j) Set.univ)
    (h : ∀ z : ℍ, ∀ s : HalfPlane, c * (∑ r, J.E i (U r • z) s.val) =
      ∑ j, M j s.val * J.E j z s.val) :
    ∀ᵐ t : ℝ, ∀ z : ℍ, c * (∑ r, J.E i (U r • z) (spectral t)) =
      ∑ j, M j (spectral t) * J.E j z (spectral t) :=
  continue_ae J i c M (fun r z => U r • z) id hM h

/-- Apply the branches to the functions z ↦ Eᵢ(W • z), with W arbitrary. -/
theorem branches_right_ae (J : Incident q) (U : I → SL2R) (W : SL2R)
    (i : J.ι) (c : ℂ) (M : J.ι → ℂ → ℂ) (hM : ∀ j, MeromorphicOn (M j) Set.univ)
    (h : ∀ z : ℍ, ∀ s : HalfPlane, c * (∑ r, J.E i (W • (U r • z)) s.val) =
      ∑ j, M j s.val * J.E j (W • z) s.val) :
    ∀ᵐ t : ℝ, ∀ z : ℍ, c * (∑ r, J.E i (W • (U r • z)) (spectral t)) =
      ∑ j, M j (spectral t) * J.E j (W • z) (spectral t) :=
  continue_ae J i c M (fun r z => W • (U r • z)) (fun z => W • z) hM h

/-- A single target cusp, with no nonvanishing requirement on its multiplier. -/
theorem branches_single_ae (J : Incident q) (U : I → SL2R)
    (i j : J.ι) (c : ℂ) (m : ℂ → ℂ) (hm : MeromorphicOn m Set.univ)
    (h : ∀ z : ℍ, ∀ s : HalfPlane, c * (∑ r, J.E i (U r • z) s.val) =
      m s.val * J.E j z s.val) :
    ∀ᵐ t : ℝ, ∀ z : ℍ, c * (∑ r, J.E i (U r • z) (spectral t)) =
      m (spectral t) * J.E j z (spectral t) := by
  let M : J.ι → ℂ → ℂ := fun k => if k = j then m else 0
  have hM : ∀ k, MeromorphicOn (M k) Set.univ := by
    intro k
    by_cases e : k = j
    · simpa only [M, ite_eq_left e] using hm
    · simp only [M, ite_eq_right e]
      exact MeromorphicOn.const 0
  have row (z : ℍ) (s : ℂ) : (∑ k, M k s * J.E k z s) = m s * J.E j z s := by
    rw [Finset.sum_eq_single j]
    · simp [M]
    · intro k _ e
      simp [M, e]
    · simp
  have ht := branches_ae J U i c M hM (fun z s => (h z s).trans (row z s.val).symm)
  filter_upwards [ht] with t he z
  exact (he z).trans (row z (spectral t))

#print axioms cpow_entire
#print axioms cpow_analytic
#print axioms continue_at
#print axioms continue_ae
#print axioms meromorphic_of_analytic
#print axioms branches_to_smul_ae
#print axioms branches_ae
#print axioms branches_right_ae
#print axioms branches_single_ae
end J04
end R13
end GoldbachBelowTwo.Hydra051.Independent
