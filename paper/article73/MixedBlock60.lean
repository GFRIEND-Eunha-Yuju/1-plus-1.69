import PairRead60
/-! Comparison for arbitrary multiplicities on one fixed pair of charts.
No identification, unitary change of basis or branch matching is assumed.
The separation hypotheses are on the span of the actual rows, not on numbers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.MixedBlock60
open PairRead60
variable {W X Y : Type*} [AddCommGroup W] [Module ℂ W] [Fintype X] [Fintype Y]

def gram (u : X → W) (L R : Module.Dual ℂ W) : ℂ := ∑ i, conj (L (u i)) * R (u i)

theorem swap (u : X → W) (L R : Module.Dual ℂ W) : conj (gram u L R) = gram u R L := by
  simp only [gram,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Opposite signs on a single pair imply every mixed pairing, including the
    positive diagonal. Neither column family need be a basis. -/
theorem transfer (u : X → W) (v : Y → W) (L R : ℕ → Module.Dual ℂ W)
    (sl : ∀ w : W, (∀ h, L h w = 0) → w = 0)
    (sr : ∀ w : W, (∀ n, R n w = 0) → w = 0)
    (opp : ∀ h n, gram u (L h) (R n) = gram v (L h) (R n))
    (P Q : Module.Dual ℂ W) : gram u P Q = gram v P Q := by
  have right (h : ℕ) : gram u (L h) Q = gram v (L h) Q :=
    FoldPairs.fixedLeft u v (L h) R sr (opp h) Q
  have a (h : ℕ) : gram u Q (L h) = gram v Q (L h) := by
    rw [← swap,← swap v, right h]
  have b : gram u Q P = gram v Q P := FoldPairs.fixedLeft u v Q L sl a P
  exact (swap u Q P).symm.trans ((congrArg conj b).trans (swap v Q P))

/-- The reference family contains *both* branches, including multiplicities. -/
def branch {q : ℕ} (i : IndexB q × Bool) (t : ℝ) : ℝ := if i.2 then -t else t

theorem readBoth {q h n : ℕ} [NeZero q] (b : Bool) (hh : 0 < h) (hn : 0 < n)
    {t : ℝ} (ht : t ≠ 0) (u : X → W) (v : IndexB q × Bool → W)
    (L R : ℕ → Module.Dual ℂ W) (P Q : Module.Dual ℂ W)
    (sl : ∀ w : W, (∀ k, L k w = 0) → w = 0)
    (sr : ∀ w : W, (∀ k, R k w = 0) → w = 0)
    (opp : ∀ k l, gram u (L k) (R l) = gram v (L k) (R l))
    (left : ∀ i, P (v i) = slot i.1 1 h (branch i t))
    (right : ∀ i, Q (v i) = slot i.1 (sigmaOne q) (Review101.idx b n) (branch i t)) :
    gram u P Q = FoldPairs.density q b h n t := by
  rw [transfer u v L R sl sr opp P Q,density q b hh hn ht,gram,Fintype.sum_prod_type,folded]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [left,right,branch,mixed,if_true,Bool.false_eq_true,if_false]
  exact add_comm _ _

#print axioms transfer
#print axioms readBoth
end GoldbachBelowTwo.Hydra051.MixedBlock60
