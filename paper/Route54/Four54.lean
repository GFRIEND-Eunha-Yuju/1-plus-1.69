import Route54.Pair54
import Route54.U18

/-! The positive four-term contribution and the signed amount still needed
from the other 187 marked rows. Both comparisons refer to actual counts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Four54
open Real Sift Kernel53 Root54 Filter GoldbachBelowTwo.Sieve
open Book52 (sift obs)
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {c s v : ℝ}

theorem at_parameter (hn : threshold ≤ N) (hc : 0 < c) (hs : 0 < s)
    (h : s*c ≤ 0.49) (h₁ : v + 1/10^6 ≤ buchstabf cBuchstab s) :
    v ≤ Kernel53.factor false N c (scale N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have h₂ : s ≤ log (Kernel53.level N c (scale N)) / log (Core53.z N c) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (log_pos hN).le
  have h₃ := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le h₂)) h₂
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [h₁,h₃,Positive54.eps_small]

theorem pair (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.42200 * H N < sift N ordinary ∧ 10.28183 * H N < sift N shifted := by
  have ho : ordinary ≤ shifted := by norm_num [ordinary,shifted]
  have h₁ := Pair54.numeric hn he hb le_rfl ho (Ux11.density hn he)
    (at_parameter hn (v:=0.993224) (s:=5.6301) (by norm_num [ordinary]) (by norm_num)
      (by norm_num [ordinary]) (by linarith only [Ux07.ordinary_bound])) (by norm_num) (by norm_num)
  have h₂ := Pair54.numeric hn he hb ho le_rfl (Positive54.density hn he)
    (at_parameter hn (v:=0.991826) (s:=14/3) (by norm_num [shifted]) (by norm_num)
      (by norm_num [shifted]) (by linarith only [Ux07.shift_bound])) (by norm_num) (by norm_num)
  constructor <;> linarith only [h₁,h₂,P13.hpos (above hn)]

theorem roots : ∀ᶠ N : ℕ in atTop, Even N →
    12.42200 * H N < sift N ordinary ∧ 10.28183 * H N < sift N shifted ∧
    212.20868 * H N < 12.6792453 * sift N ordinary + 5.3207547 * sift N shifted := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨h₁,h₂⟩ := pair hn he hb
  exact ⟨h₁,h₂,by linarith only [h₁,h₂,P13.hpos (above hn)]⟩

def contribution (N : ℕ) := T13.block N + 5.3207547 * sift N shifted
def rest (N : ℕ) := Positive54.others N + 3.169811 * Ux13.spread N

theorem positive (hn : threshold ≤ N) (he : Even N)
    (h : 10.28183 * H N < sift N shifted) :
    185.07293 * H N + 3.169811 * Ux13.spread N < contribution N := by
  unfold contribution
  linarith only [h,T13.block_lower hn he,Ux13.block_lower N,Ux13.spread_nonneg N,
    P13.hpos (above hn)]

theorem original (hn : threshold ≤ N) (he : Even N)
    (h : 10.28183 * H N < sift N shifted) :
    185.07293 * H N + rest N < sumAP N (small N ordinary) (Joint.combined N) := by
  have ht := positive hn he h
  rw [T13.ledger_eq, rest, Positive54.others]
  unfold contribution at ht
  linarith only [ht]

theorem four_terms : ∀ᶠ N : ℕ in atTop, Even N →
    185.07293 * H N < contribution N ∧
    185.07293 * H N + rest N < sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [roots,eventually_ge_atTop threshold] with N h hn he
  have hs := (h he).2.1
  exact ⟨by linarith only [positive hn he hs,Ux13.spread_nonneg N],original hn he hs⟩

theorem pooled (hn : threshold ≤ N) (he : Even N) (hs : 10.28183 * H N < sift N shifted)
    (hr : -90.72695 * H N ≤ rest N) : Joint.Pooled N (23333/10^9) := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [original hn he hs,hr,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hs : 10.28183 * H N < sift N shifted)
    (hr : Sharp54.bill N - 185.072868 * H N ≤ rest N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at hr
  exact lt_of_lt_of_le (by linarith only [hr,original hn he hs,P13.hpos (above hn)])
    (Sharp54.account hn)

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    Sharp54.bill N - 185.072868 * H N ≤ rest N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [roots,eventually_ge_atTop threshold] with N h hn he hr
  exact count hn he (h he).2.1 hr

theorem article (h : ∀ N, Even N → threshold ≤ N →
    (Prefix54.Uniform N ∨ 10.28183 * H N < sift N shifted) ∧
      Sharp54.bill N - 185.072868 * H N ≤ rest N) : Statement312 := by
  intro N he hn
  obtain ⟨hs,hr⟩ := h N he hn
  exact count hn he (hs.elim (fun hb => (pair hn he hb).2) id) hr

theorem exclusion (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) + 0.0037312 * (H N / log N) ≤
      (10.50845431 + 2/10^100) * H N :=
  (add_le_add le_rfl (Ux18.correction_uniform hn he)).trans (Ux15.count_corrected hn he 7)

end Article169.Four54
