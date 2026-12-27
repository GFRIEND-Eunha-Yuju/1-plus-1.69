import Signs80
import Weight80

/-! A single-residue estimate for the pooled discrepancy. Both sign
cancellation within each conductor and the principal term are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Residue80
open Finset Real Wider51 LeanLab.PNTPort Invert80
open A80N05 (Pair atMod proj packet active)
variable {N q m : ℕ} {x U : ℝ}

def tail (N : ℕ) (x : ℝ) (p : Pair) : ℝ :=
  if (p.1:ℝ) ≤ Large80.bound x then 0 else |proj x N p|

theorem tail_nn (N : ℕ) (x : ℝ) (p : Pair) : 0 ≤ tail N x p := by
  unfold tail
  split <;> positivity

theorem high (hQ : capN N ≤ Large80.level x) :
    ∑ p ∈ active N, tail N x p / p.1.totient ≤ A80N05.large x := by
  let f := fun p : Pair => if (p.1:ℝ) ≤ Large80.bound x then proj x N p else 0
  have hf : ∀ p ∈ active N, Large80.bound x < p.1 → f p = 0 := by
    intro p _ hp
    simp [f,not_le.mpr hp]
  have h := A80N05.split_mean hQ hf
  have hz : A80N05.small N x f = 0 := by
    apply sum_eq_zero
    intro p hp
    have ht : (p.1:ℝ) ≤ Large80.bound x := (mem_filter.mp hp).2
    simp [f,ht]
  rw [hz,zero_add] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  simp only [tail,f]
  split <;> simp

theorem low (hn : threshold ≤ N) (he : Even N) (hL : 1 ≤ Large80.bound x)
    (hu : 0 ≤ U) (h : ∀ q ∈ lower N x, Invert80.error N x q ≤ U) :
    ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ * |cut N x q| ≤
      0.324021 * log N * (4 * Large80.bound x * U) := by
  let T := lower N x
  have hi : T ⊆ Icc 1 ⌊Large80.bound x⌋₊ := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,Nat.le_floor hb⟩
  have hw : ∑ d ∈ T, (d:ℝ)*(d.totient:ℝ)⁻¹ ≤ 4 * Large80.bound x :=
    ((sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)*(d.totient:ℝ)⁻¹)
      hi (by intros; positivity)).trans (Weight80.mean _)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  let g := fun q : ℕ => (q.totient:ℝ)⁻¹
  have hl := log_natCast_nonneg N
  refine le_trans (b:=∑ q ∈ slice N, g q * ∑ d ∈ T with True ∧ d ∣ q, (d:ℝ)*U) ?_ ?_
  · refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← truncated hq hL]
    simp only [true_and]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      inverted (mem_filter.mp hd).1 h)
  rw [BV.sum_swap_filter (slice N) T (fun _ => True) (fun d q => d ∣ q)
    g (fun d => (d:ℝ)*U),filter_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hu) (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp (hi hd)).1
  exact (mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he hd1)
    (by positivity : 0 ≤ (d:ℝ)*U)).trans_eq (by ring)

theorem point (hq : q ∈ slice N) (x : ℝ) :
    |F20.psiAP x q N - x / q.totient| ≤ BV.psiBad x q +
      ((q.totient:ℝ)⁻¹ * |cut N x q| + (q.totient:ℝ)⁻¹ *
        ∑ p ∈ atMod (capN N) q, tail N x p) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  have : NeZero q := ⟨by omega⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 x hb.symm) ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_inv_mul,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let s := atMod (capN N) q
  let P := fun p : Pair => (p.1:ℝ) ≤ Large80.bound x
  rw [← sum_filter_add_sum_filter_not s P (proj x N),← sum_filter_add_sum_filter_not s P (tail N x)]
  have hz : ∑ p ∈ s.filter P, tail N x p = 0 :=
    sum_eq_zero fun _ hp => ite_eq_left (mem_filter.mp hp).2
  rw [hz,zero_add,← add_assoc,add_sub_right_comm,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun p hp =>
    (ite_eq_right (mem_filter.mp hp).2).symm)

theorem transfer (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N)
    (hQ : capN N ≤ Large80.level m) (hL : 1 ≤ Large80.bound m)
    (hu : 0 ≤ U) (h : ∀ q ∈ lower N m, Invert80.error N m q ≤ U) :
    Modal79.discrepancy N 1 (fun _ => 0) m ≤ (N:ℝ)/(1+log N)^136 +
      0.324021 * log N * (4 * Large80.bound m * U + A80N05.large m) := by
  have hl := log_natCast_nonneg N
  unfold Modal79.discrepancy
  simp only [Modal79.target,Bias79.bias,zero_div,ite_self,add_zero]
  refine (sum_le_sum (fun q hq => point hq m)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add (0.324021 * log N)]
  exact add_le_add (A80N05.induction_fee hn (Nat.cast_le.mpr hm))
    (add_le_add (low hn he hL hu h) ((A80N05.weight_sum hn he _ (tail_nn N m)).trans
      (mul_le_mul_of_nonneg_left (high hQ) (by positivity))))

#print axioms transfer
end Article169.Residue80
