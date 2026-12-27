import Residue80
import A80N17

/-! Transfer to the printed threshold from a single residue in each
small modulus. No effective Siegel-Walfisz estimate is assumed by
the algebraic breakdown or by the obstruction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Single80
open Real Finset A78N12 Wider51 Invert80 LeanLab.PNTPort
variable {N q m k : ℕ}

def tolerance (m : ℕ) := 0.053 * m / (10^30 * log m ^ 9)
def Test (N : ℕ) : Prop := ∀ k ∈ Nodes78.indices N, k ≠ 0 →
  ∀ q ∈ lower N (node N k), Prefix54.err N (node N k) q ≤ tolerance (node N k)

theorem powers {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x) :
    4 * log x ^ 2 ≤ x / log x ^ 10 := by
  have hp : 0 < log x := by linarith
  have h := Real.log_le_rpow_div (show 0 ≤ x by linarith)
    (show (0:ℝ) < 1/13 by norm_num)
  have ht := pow_le_pow_left₀ hp.le h 13
  rw [div_pow,← rpow_mul_natCast (by linarith : 0 ≤ x)] at ht
  norm_num at ht
  rw [le_div_iff₀ (by positivity)]
  rw [div_eq_mul_inv,one_div,inv_inv] at ht
  linarith only [ht,hx,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ log x ^ 12)]

theorem bad (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ slice N) :
    BV.psiBad (node N k) q ≤ (node N k:ℝ) / log (node N k) ^ 10 := by
  obtain ⟨hx,hl,_⟩ := Small80.at_node hn hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hl0 : 0 < log (node N k) := by linarith
  have hd : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h5 : log q / log 2 ≤ 4 * log (node N k) := by
    rw [div_le_iff₀ hd]
    linarith only [h4,A80N05.node_log hn hk,hl0,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hl0.le]
  refine (BV.psiBad_le (by linarith : (1:ℝ) ≤ node N k) h1).trans ?_
  exact (mul_le_mul_of_nonneg_right h5 hl0.le).trans
    (by rw [mul_assoc,← sq]; exact powers hx hl)

theorem price (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ lower N (node N k))
    (h : Prefix54.err N (node N k) q ≤ tolerance (node N k)) :
    Invert80.error N (node N k) q ≤ 0.0531 * node N k / (10^30 * log (node N k) ^ 9) := by
  have hl := (Small80.at_node hn hk).2.1
  have hl0 : 0 < log (node N k) := by linarith
  have hx := (Small80.at_node hn hk).1
  have hx0 : (0:ℝ) < node N k := by linarith
  refine (add_le_add h (bad hn hk (mem_filter.mp hq).1)).trans ?_
  unfold tolerance
  field_simp
  linarith only [hl]

theorem sample (hn : threshold ≤ N) (he : Even N) (hk : k ∈ Nodes78.indices N)
    (h : Test N) :
    A79N09.ap N (node N k) N ≤ 0.0689 * N / log N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have heq : A79N09.ap N (node N k) N = Modal79.discrepancy N 1 (fun _ => 0) (node N k) := by
    simp only [Modal79.discrepancy, Modal79.target,Bias79.bias,zero_div,ite_self,add_zero]
    rfl
  rw [heq]
  by_cases hz : k = 0
  · subst k
    simp [node,Modal79.discrepancy,Modal79.target,F20.psiAP,Bias79.bias]
    exact div_nonneg (by positivity) hl.le
  let m := node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,ha⟩ := Small80.at_node hn hz
  have hp : 0 < log m := by unfold m; linarith only [ht]
  have hb : 1 ≤ Large80.bound m := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (show 1 ≤ log m by unfold m; linarith only [ht]))
  let U := 0.0531 * (m:ℝ) / (10^30 * log m ^ 9)
  have hU : 0 ≤ U := by unfold U; positivity
  have hlow : 4 * Large80.bound m * U = 0.2124 * m / log m ^ 2 := by
    unfold Large80.bound U
    field_simp
    ring
  have hg : 4 * Large80.bound m * U + A80N05.large m ≤ 0.21240005 * N / (0.99999 * log N)^2 := by
    rw [hlow]
    refine (add_le_add le_rfl ha).trans ?_
    refine le_trans (b:=0.21240005 * m / log m ^ 2) (le_of_eq (by unfold m; ring)) ?_
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 2))
  have hbase : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ha' := A79N05.tiny hn
    unfold A79N05.remainder at ha'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ha'
  refine (Residue80.transfer hn he hm (A80N05.node_coverage hn hz) hb hU
    (fun q hq => price hn hz hq (h k hk hz q hq))).trans
    ((add_le_add hbase (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 0.324021 * log N))).trans ?_)
  have hpN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  field_simp
  linarith

theorem normal (hn : threshold ≤ N) (he : Even N) (h : Test N) :
    A79N09.normal N ≤ 0.0689 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  exact sup'_le _ _ fun k hk => (div_le_iff₀ hp).mpr
    ((le_div_iff₀ hl).mp (sample hn he hk h))

theorem budget (hn : threshold ≤ N) (he : Even N) (h : Test N) :
    Charge55.totalErr N ≤ 0.10535039 * H N := by
  exact (A79N09.normal_total hn he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [normal hn he h]) (P13.hpos (above hn)).le)

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : Test N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := A80N17.pooled_of_error hn he (by linarith only [budget hn he h,P13.hpos (above hn)])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

theorem locate (hn : threshold ≤ N) (he : Even N) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧ ∃ q ∈ lower N (node N k),
      tolerance (node N k) < Prefix54.err N (node N k) q := by
  have hf : ¬ Test N := fun ht => h (pooled hn he ht).1
  unfold Test at hf
  push Not at hf
  exact hf

#print axioms sample
#print axioms pooled
#print axioms locate
end Article169.Single80
