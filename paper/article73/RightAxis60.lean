import FullAxis60
import EKContII051
/-! A single fixed left frequency, on the actual pair (I,J).  Use bare W rows
at J and only opposite-sign data.  No left separation or row matching. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.RightAxis60
open FoldPairs FoldPairs.EKBlock PairRead60 MixedBlock60
variable {q h n : ℕ} [NeZero q] {t : ℝ} {X : Type} [Fintype X]

def left (q h : ℕ) [NeZero q] (t : ℝ) (i : IndexB q × Bool) : ℂ := slot i.1 1 h (branch i t)

def bare (q : ℕ) [NeZero q] (t : ℝ) (i : IndexB q × Bool) (d : ℤ) : ℂ :=
  measuredW (Regular60.E i.1) (sigmaOne q) d (branch i t)

theorem right (d : ℤ) (i : IndexB q × Bool) :
    wCol (bare q) d t i = slot i.1 (sigmaOne q) d (branch i t) := by
  have e : measureFactor (branch i t) = measureFactor t := by
    unfold measureFactor branch
    split <;> simp [Real.cosh_neg]
  unfold wCol contScale bare slot fromW
  rw [e,Real.sqrt_div (Nat.cast_nonneg _),Complex.ofReal_div,div_mul_eq_mul_div]

theorem total (b : Bool) (hh : 0 < h) (hn : 0 < n) (ht : 0 < t) :
    product (left q h) (wCol (bare q) (Review101.idx b n)) t =
      FoldPairs.density q b h n t := by
  rw [PairRead60.density q b hh hn ht.ne', product, Fintype.sum_prod_type, folded]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [right,left,branch,mixed,Bool.false_eq_true,↓reduceIte]
  exact add_comm _ _

/-- Different null sets for different negative frequencies are permitted. Only
    right-chart growth, invariance, differentiability and Fourier expansion enter. -/
theorem sameSign {L : ℝ → X → ℂ} {r : ℝ → X → ℤ → ℂ}
    (hq : 0 < q) (hh : 0 < h)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow q (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow q (1/4+t^2) (bare q t i)))
    (opp : ∀ j : ℕ, ∀ᵐ t : ℝ, 0 < t →
      product L (wCol r (Review101.idx true (j+1))) t = FoldPairs.density q true h (j+1) t) :
    ∀ᵐ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n →
      product L (wCol r (Review101.idx false n)) t = FoldPairs.density q false h n t := by
  have eq : ∀ᵐ t ∂plusMeasure, ∀ j : ℕ,
      product L (wCol r (Review101.idx true (j+1))) t =
      product (left q h) (wCol (bare q) (Review101.idx true (j+1))) t := by
    refine ae_all_iff.mpr (fun j => (ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards [opp j] with t ht hp using
      (ht hp).trans (total true hh (Nat.succ_pos j) hp).symm
  have all := contII_of_neg_rows eq hq rows
  have a := (ae_restrict_iff' measurableSet_Ioi).mp all
  filter_upwards [a] with t ht hp n hn
  exact (ht hp n hn).trans (total false hh hn hp)

open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17
open Z216.Fold.Print (realLine)
open Audit236

/-- Combine the fixed-left sign transfer with the precise same-sign root window.
The supplied full trace is for the other table's continuous density G, not the
reference one.  No same-sign comparison is assumed. -/
theorem sameWindow_right {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    {L : ℝ → X → ℂ} {r : ℝ → X → ℤ → ℂ} {f G : ℝ → ℂ}
    (hq : 0 < q) (hh : 0 < h) (hn : 0 < n)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow q (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow q (1/4+t^2) (bare q t i)))
    (opp : ∀ j : ℕ, ∀ᵐ t : ℝ, 0 < t →
      product L (wCol r (Review101.idx true (j+1))) t = FoldPairs.density q true h (j+1) t)
    (readG : ∀ᵐ t : ℝ, 0 < t → G t + G (-t) = product L (wCol r (Review101.idx false n)) t)
    (hm : Summable (mBook (table F K) q false h n f (realLine false f 0)))
    (hk : Summable (fun k : Weights false => ∑ i, hBook (table F K) q h n f k.val i))
    (hi : Integrable (fun t => G t * Scalar208.kernel false f t))
    (trace : ((∑' i, mBook (table F K) q false h n f (realLine false f 0) i) +
      (∑' k : Weights false, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * (∫ t, G t * Scalar208.kernel false f t) = geom q false h n f) :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q false h n f (realLine false f 0) i) +
      (∑ k ∈ below false j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q false h n t * Scalar208.kernel false f t) atTop (𝓝 (geom q false h n f)) := by
  refine FullAxis60.sameWindow (b := false) base hm (fun _ => hk) hi ?_ trace
  filter_upwards [readG,sameSign hq hh rows opp] with t ht he hp using (ht hp).trans (he hp n hn)

#print axioms sameSign
#print axioms sameWindow_right
end GoldbachBelowTwo.Hydra051.RightAxis60
