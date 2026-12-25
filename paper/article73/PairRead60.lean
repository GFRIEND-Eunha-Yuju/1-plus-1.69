import Regular60
import FoldPairs051
import Orbit216_208
/-! Read the two signed slots from the same continued source, before folding.
No averaging over different choices of scaling matrices or over row labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161 Review209.BM
open Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.PairRead60
open Projective59
variable {q h n : ℕ} [NeZero q]

def slot (i : IndexB q) (σ : SL2R) (a : ℤ) (t : ℝ) : ℂ :=
  fromW a t (measuredW (Regular60.E i) σ a t)

def mixed (b : Bool) (h n : ℕ) (i : IndexB q) (t : ℝ) : ℂ :=
  conj (slot i 1 h t) * slot i (sigmaOne q) (Review101.idx b n) t

def folded (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (t : ℝ) : ℂ :=
  ∑ i : IndexB q, (mixed b h n i t + mixed b h n i (-t))

theorem entry (b : Bool) (i : IndexB q) (hh : 0 < h) (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    FoldPairs.entry q b h n (seedEquiv q i) t = mixed b h n i t := by
  change conj (observe critical (seed i) 1 h t) *
    observe critical (seed i) (sigmaOne q) (Review101.idx b n) t = _
  rw [Regular60.read i 1 ht (Int.natCast_ne_zero.mpr hh.ne'),
    Regular60.read i (sigmaOne q) ht (idx_ne b hn)]
  rfl

theorem density (q : ℕ) [NeZero q] (b : Bool) (hh : 0 < h) (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    FoldPairs.density q b h n t = folded q b h n t := by
  unfold FoldPairs.density folded
  rw [← (seedEquiv q).tsum_eq,tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ => congrArg₂ (· + ·) (entry b i hh hn ht)
    (entry b i hh hn (neg_ne_zero.mpr ht)))

theorem phase (hq : 1 ≤ q) (b : Bool) (i : IndexB q) (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    slot i (sigmaOne q) (Review101.idx b n) t =
    eAdd ((Review101.idx b n : ℝ)/q) * slot (Scalar208.turn (seedEquiv q) hq b i) 1 n t := by
  unfold slot
  rw [← Regular60.read _ _ ht (idx_ne b hn), ← Regular60.read _ _ ht (Int.natCast_ne_zero.mpr hn.ne')]
  exact Scalar208.right_turn (seedEquiv q) hq b n i t

theorem truncated (q : ℕ) [NeZero q] (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (j : ℕ) :
    (∫ t in Set.Ioc (0:ℝ) (j:ℝ), FoldPairs.density q b h n t * Scalar208.kernel b f t) =
    ∫ t in Set.Ioc (0:ℝ) (j:ℝ), folded q b h n t * Scalar208.kernel b f t := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  rw [density q b hh hn ht.1.ne']

#print axioms density
#print axioms phase
#print axioms truncated
end GoldbachBelowTwo.Hydra051.PairRead60
