import Pooled79
import Nodes78

/-! Partial summation with a common secondary term of either sign.
It is only subtracted above the initial segment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Modal79
open Finset Real Wider51 F20 Abel54 Pool54 Sift Charge55
open private Article169.Side75A12.large from Side75A12
variable {N m b : ℕ} {f : ℕ → ℝ}

def target (b : ℕ) (f : ℕ → ℝ) (m q : ℕ) :=
  (m:ℝ)/q.totient + Bias79.bias b (f m) q
def discrepancy (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  ∑ q ∈ slice N, |psiAP m q N - target b f m q|
def amplitude (N : ℕ) (f : ℕ → ℝ) := ∑ m ∈ cuts N, diff N m * f m

theorem amplitude_le (hn : threshold ≤ N) (hf : ∀ m ∈ cuts N, |f m| ≤ m) :
    |amplitude N f| ≤ T09.X N := by
  rw [← Sharp54.mass_eq (Article169.Side75A12.large hn)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul, abs_of_nonneg (pos hm)]
  exact mul_le_mul_of_nonneg_left (hf m hm) (pos hm)

theorem residual (hn : threshold ≤ N) (q : ℕ) (b : ℕ) (f : ℕ → ℝ) :
    Bias79.rest N b (amplitude N f) q =
      ∑ m ∈ cuts N, diff N m * (poolLog N m q - target b f m q) := by
  unfold Bias79.rest Ux17.E T04.err
  rw [← Sharp54.mass_eq (Article169.Side75A12.large hn),Abel54.count]
  unfold target Bias79.bias amplitude mass
  by_cases h : b ∣ q <;>
    simp only [h,ite_true,ite_false,mul_sub,mul_add,mul_div_assoc',
      sum_sub_distrib,sum_add_distrib,← sum_div,mul_zero,sum_const_zero] <;> ring

private theorem correction (b : ℕ) (f : ℕ → ℝ) (hn : threshold ≤ N) (hm : m ≤ N-2) :
    ∑ q ∈ slice N, |poolLog N m q - target b f m q| ≤
      discrepancy N b f m + H N / 10^150 := by
  have hc : ∀ q ∈ slice N, |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Wider51.combined (c := fun _ ↦ 1) hn (filter_subset _ _) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  simp only [abs_one, one_mul, sum_mul] at h
  refine le_trans ?_ (add_le_add (le_refl (discrepancy N b f m)) h)
  rw [discrepancy, Wider51.slice, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm]
  exact (abs_sub_le _ (psiAP m q N) _).trans (add_le_add
    (le_of_eq (abs_sub_comm _ _)) (hh.trans (add_le_add le_rfl hhi)))

/-- No divisor moments or uniform maximal estimate enter this transfer. -/
theorem transfer (hn : threshold ≤ N) (b : ℕ) (f : ℕ → ℝ) :
    Bias79.error N b (amplitude N f) ≤ (∑ m ∈ cuts N, diff N m * discrepancy N b f m) + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction b f hn (cut_bounds hm).2) (pos hm)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))))
  simp only [Bias79.error,residual hn,mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm ↦ by rw [abs_mul, abs_of_nonneg (pos hm)]


open B76N12 (front bill)
open A77N12 (cutoff middle)

def cut (N : ℕ) (f : ℕ → ℝ) (m : ℕ) := if cutoff N 0.000001 < m then f m else 0

theorem front_eq (N b : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ front N (cutoff N 0.000001), diff N m * discrepancy N b (cut N f) m) =
      bill N (front N (cutoff N 0.000001)) := by
  refine sum_congr rfl fun m h ↦ ?_
  have hh : ¬ cutoff N 0.000001 < m := not_lt.mpr (mem_filter.mp h).2.2
  simp [discrepancy,target,Bias79.bias,cut,hh,Side75A12.discrepancy,Prefix54.err]

theorem cut_amp (hn : threshold ≤ N) (hf : ∀ m ≤ N-2, |f m| ≤ m) :
    |amplitude N (cut N f)| ≤ T09.X N := by
  apply amplitude_le hn
  intro m hm
  unfold cut
  split
  · exact hf m (cut_bounds hm).2
  · rw [abs_zero];exact Nat.cast_nonneg _

theorem split (hn : threshold ≤ N) (he : Even N) (b : ℕ) (f : ℕ → ℝ) :
    Bias79.error N b (amplitude N (cut N f)) ≤
      (∑ m ∈ middle N 0.000001, diff N m * discrepancy N b f m) +
      discrepancy N b f (N-2) / log (N-2:ℕ) + 0.000000871 * H N := by
  let F := front N (cutoff N 0.000001)
  have hm : N-2 ∈ cuts N \ F := by
    have hh := Article169.Side75A12.large hn
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hx := transfer hn b (cut N f)
  have hh : F ⊆ cuts N := filter_subset _ _
  rw [← sum_sdiff hh,front_eq,← add_sum_erase _ _ hm] at hx
  have h1 : diff N (N-2) * discrepancy N b (cut N f) (N-2) =
      discrepancy N b f (N-2) / log (N-2:ℕ) := by
    have h2 := A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)
    simp only [diff,invLog,ite_eq_left le_rfl,ite_eq_right (show ¬ N-2+1 ≤ N-2 by omega),
      discrepancy,target,cut,ite_eq_left h2]
    ring
  have h2 : (∑ m ∈ (cuts N \ F).erase (N-2), diff N m * discrepancy N b (cut N f) m) =
      ∑ m ∈ middle N 0.000001, diff N m * discrepancy N b f m := by
    change (∑ m ∈ middle N 0.000001, _) = _
    refine sum_congr rfl fun m h ↦ ?_
    simp only [discrepancy,target,cut,ite_eq_left ((A77N12.middle_spec _).mp h).2.2]
  rw [h1,h2] at hx
  linarith only [hx,A77N12.front_estimate hn he (a:=0.000001) (by norm_num), P13.hpos (above hn)]
#print axioms split
end Article169.Modal79
