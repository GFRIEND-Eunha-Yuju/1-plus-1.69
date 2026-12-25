import RightAxis60
import NegHeight61
/-!
The chart J = T₁ W_q T_{1/q} is NOT the ray chart.  Remove the common
phase before using the lower unipotent, and restore it in the trace.
A *single* permutation works on the entire signed row at infinity.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.PhaseRows61
open Projective59 FoldPairs FoldPairs.EKBlock PairRead60 MixedBlock60 RightAxis60
variable {q h n : ℕ} [NeZero q] {t : ℝ} {X : Type} [Fintype X]

def turnI (q : ℕ) [NeZero q] := Scalar208.turn (seedEquiv q) (NeZero.pos q) false

theorem neg_turn (i : IndexB q) :
    Scalar208.turn (seedEquiv q) (NeZero.pos q) true i = NegHeight61.mirror q (turnI q i) := by
  simp [NegHeight61.mirror,turnI,Scalar208.turn]

theorem signedSlot (i : IndexB q) (b : Bool) (hn : 0 < n) (ht : t ≠ 0) :
    slot i (sigmaOne q) (Review101.idx b n) t =
      eAdd ((Review101.idx b n : ℝ)/q) * slot (turnI q i) 1 (Review101.idx b n) t := by
  rw [PairRead60.phase (NeZero.pos q) b i hn ht]
  cases b
  · rfl
  · rw [neg_turn]
    simp only [slot,Review101.idx,↓reduceIte,fromW,Int.natAbs_neg,NegHeight61.measured_mirror]

def std (q : ℕ) [NeZero q] (t : ℝ) (i : IndexB q × Bool) (d : ℤ) : ℂ :=
  measuredW (Regular60.E (turnI q i.1)) 1 d (branch i t)

theorem atI (d : ℤ) (i : IndexB q × Bool) :
    wCol (std q) d t i = slot (turnI q i.1) 1 d (branch i t) := by
  have e : measureFactor (branch i t) = measureFactor t := by
    unfold measureFactor branch
    split <;> simp [Real.cosh_neg]
  unfold wCol contScale std slot fromW
  rw [e,Real.sqrt_div (Nat.cast_nonneg _),Complex.ofReal_div,div_mul_eq_mul_div]

def marked (q : ℕ) (L : ℝ → X → ℂ) (r : ℝ → X → ℤ → ℂ) (d : ℤ) (t : ℝ) : ℂ :=
  eAdd ((d:ℝ)/q) * product L (wCol r d) t

theorem exactDensity (b : Bool) (hh : 0 < h) (hn : 0 < n) (ht : 0 < t) :
    marked q (left q h) (std q) (Review101.idx b n) t = FoldPairs.density q b h n t := by
  rw [← RightAxis60.total b hh hn ht,marked,product,product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : branch i t ≠ 0 := by unfold branch; split <;> simp [ht.ne']
  rw [RightAxis60.right,signedSlot i.1 b hn hi,atI,mul_left_comm]

/-- The data on the other table are also for the Fricke pullback *before*
translation.  The negative input compares truncated K traces, not the densities. -/
theorem identify {L : ℝ → X → ℂ} {r : ℝ → X → ℤ → ℂ}
    (hh : 0 < h)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow q (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow q (1/4+t^2) (std q t i)))
    (neg : ∀ j : ℕ, windowsAgree (marked q L r (Review101.idx true (j+1)))
      (FoldPairs.density q true h (j+1))) :
    ∀ᵐ t : ℝ, 0 < t → ∀ b : Bool, ∀ n : ℕ, 0 < n →
      marked q L r (Review101.idx b n) t = FoldPairs.density q b h n t := by
  have aux : ∀ᵐ t ∂plusMeasure, ∀ j : ℕ,
      product L (wCol r (Review101.idx true (j+1))) t =
      product (left q h) (wCol (std q) (Review101.idx true (j+1))) t := by
    refine ae_all_iff.mpr (fun j => (ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards [(neg j).eq EKLimit.compact_approx] with t he hp
    have ne (x : ℝ) : eAdd x ≠ 0 := by simp [eAdd]
    exact mul_left_cancel₀ (ne _) ((he hp).trans (exactDensity true hh (Nat.succ_pos j) hp).symm)
  have pos := contII_of_neg_rows aux (NeZero.pos q) rows
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp aux,
    (ae_restrict_iff' measurableSet_Ioi).mp pos] with t hn hp ht b n hpos
  rw [← exactDensity b hh hpos ht, marked, marked]
  apply congrArg (fun w : ℂ => eAdd ((Review101.idx b n : ℝ)/q) * w)
  cases b
  · exact hp ht n hpos
  · obtain _|n := n
    · exact (lt_irrefl _ hpos).elim
    · exact hn ht n

#print axioms signedSlot
#print axioms exactDensity
#print axioms identify
end GoldbachBelowTwo.Hydra051.PhaseRows61
