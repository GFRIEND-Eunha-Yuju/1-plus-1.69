import Article169.Sharp
import Article169.U07
import Article169.U09

/-! Track the discrepancy at the first prime excluding each remainder.
Positive values of deficit count against the principal term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
open scoped Classical
namespace Article169.Moment
open Finset Sift Joint Bonferroni

def model (s : Finset ℕ) (q : ℕ) : ℝ :=
  Q11.density (s.filter (· < q)) / ((q:ℝ)-1)

theorem telescope (s : Finset ℕ) :
    ∑ q ∈ s, model s q = 1 - Q11.density s := by
  induction s using Finset.induction_on_max with
  | empty => simp [Q11.density]
  | @insert a s h ih =>
    have ha : a ∉ s := fun he => lt_irrefl a (h a he)
    have eq : ∀ q ∈ s, model (insert a s) q = model s q := by
      intro q hq
      unfold model
      rw [filter_insert,ite_eq_right (not_lt.mpr (h q hq).le)]
    have e : (insert a s).filter (· < a) = s := by
      rw [filter_insert,ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem h
    rw [sum_insert ha,sum_congr rfl eq,ih,model,e]
    unfold Q11.density
    rw [prod_insert ha]
    ring

def discrepancy (N : ℕ) (q : ℕ) :=
  U07.firstLoss N (small N ordinary) (fun _ => 1) q -
  (pool N).card * model (small N ordinary) q

def marked (N : ℕ) := sumAP N (small N ordinary) (U04.correction N)
def deficit (N : ℕ) := 18 * (∑ q ∈ small N ordinary, discrepancy N q) - marked N
def depth (N : ℕ) := (Nat.log 2 N + 1) / 2

theorem discrepancy_eq (N : ℕ) :
    ∑ q ∈ small N ordinary, discrepancy N q =
      -remainder N (small N ordinary) (fun _ => 1) (pool N).card := by
  unfold discrepancy
  rw [sum_sub_distrib, ← mul_sum, telescope]
  have h := U07.buchstab N _ (fun _ => 1) (is_prime N ordinary)
  rw [euler N ordinary _ (pool N).card, sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h]

theorem split_sum (N : ℕ) :
    sumAP N (small N ordinary) (combined N) = principal N - deficit N := by
  have h : sumAP N (small N ordinary) (combined N) =
      18 * sumAP N (small N ordinary) (fun _ => 1) + marked N := by
    unfold marked
    simp only [expand _ _ _ (is_prime N ordinary),mul_sum,← sum_add_distrib]
    refine sum_congr rfl (fun p _ => ?_)
    rw [U04.combined_eq]
    ring
  rw [h,euler N ordinary _ (pool N).card, principal,deficit,discrepancy_eq]
  ring

theorem depth_eq (N : ℕ) :
    lower N ordinary (depth N) (combined N) = principal N - deficit N := by
  rw [depth,U06.lower_log,split_sum]

theorem criterion (N : ℕ) (er : ℝ) :
    Pooled N er ↔ deficit N ≤ principal N - (R - 18*er)*H N := by
  rw [U06.pooled_iff_log, U06.lower_log, split_sum,le_sub_comm]

theorem raw_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    11523/100 * H N - deficit N < lower N ordinary (depth N) (combined N) := by
  rw [depth_eq]
  exact sub_lt_sub_right (main_bound hn he) _

theorem room {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (2088:ℝ)/100 * H N < principal N - R * H N := by
  have hr : R < (9435:ℝ)/100 := by norm_num [R]
  linarith only [main_bound hn he,mul_lt_mul_of_pos_right hr (P13.hpos (above hn))]

theorem pooled_of_deficit {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : deficit N ≤ (2088/100 + 18*er)*H N) : Pooled N er := by
  apply (criterion N er).mpr
  linarith only [h,room hn he]

theorem signed_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    11523/100 * H N - deficit N - H N / 10^100 < signed N (Tables.W N) := by
  have h := (abs_le.mp (joint_error hn)).1
  rw [split_sum] at h
  linarith only [h,main_bound hn he]

theorem count_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (11523/100 * H N - deficit N - H N / 10^100 - loss N (Tables.W N))/18 -
      (OffDiagonal.count N:ℝ) - H N/10^99 < (D b170 N:ℝ) := by
  linarith only [raw_lower hn he,finite_joint hn (depth N)]

end Article169.Moment
