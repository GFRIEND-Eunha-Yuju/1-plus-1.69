import Route54.Net54
import Route54.T09
import Route54.T14
import Route54.T15
import Route54.T18

/-! Compare the two Abel conventions, then remove the protected part
of the signed discrepancy at the sharper allowance. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Sharp54
open Finset Real Kernel53 Scheme53 Sift Net54 Abel54 Weighted
variable {N q : ℕ} {a : Plan}

theorem mass_eq (hn : 4 ≤ N) : mass N = T09.X N := by
  have row (m : ℕ) (hm : m ∈ cuts N) :
      diff N m * m = ∑ i ∈ range (N-2), if i < m then diff N m else 0 := by
    have hs : (range (N-2)).filter (fun i => i < m) = range m := by
      ext i
      simp only [mem_filter,mem_range]
      have := (cut_bounds hm).2
      omega
    rw [← sum_filter,hs,sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [mass,T09.X,sum_congr rfl row,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hs : (cuts N).filter (fun m => i < m) = Ico (max 2 (i+1)) (N-2+1) := by
    ext m
    simp only [mem_filter,cuts,mem_Ico]
    omega
  have := mem_range.mp hi
  rw [← sum_filter,hs,telescope (by omega),T09.kernel,one_div]

theorem count_corrected (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) + 0.000118 * (H N / log N) ≤
      (10.51152606 + 2/10^100) * H N := by
  have h3 : 1/3 ≤ Y15.a N 3 := by unfold Y15.a; split <;> norm_num
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := div_pos (P13.hpos (above hn)) hl
  linarith only [hp, T15.count_corrected hn he 7, T18.correction_lower hn he (p := 3) (z := 7)
    (by decide) (by decide), mul_le_mul_of_nonneg_right h3 hp.le]

theorem transfer (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (e : ℝ)
    (h : |bound N a (part N a (error N))| ≤ e) :
    net N a - e ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  refine le_trans ?_ (Signed53.finite hn he ha)
  rw [← Net54.identity ha,sub_eq_add_neg]
  exact add_le_add le_rfl (abs_le.mp h).1

/-- One joint price is enough, retaining both the high-rank credit and the fee saving. -/
theorem account (hn : threshold ≤ N) :
    (sumAP N (small N ordinary) (Joint.combined N) + J07a.credit N +
      V17.saving N - Top.total N - 18 * (OffDiagonal.count N:ℝ) - 181 * H N /10^100) / 18
    ≤ (D b170 N:ℝ) := by
  have ht := Five.total_bound hn
  rw [Five.total_eq] at ht
  linarith only [ht,J07a.pooled_upper N,(OffDiagonal.sandwich hn).2]

def bill (N : ℕ) :=
  Top.total N + 18 * (OffDiagonal.count N:ℝ) - J07a.credit N - V17.saving N

theorem pooled (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (hb : Prefix54.Uniform N)
    (h : 94.34597928 * H N ≤ net N a) : Joint.Pooled N (23333/10^9) := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hp := P13.hpos (above hn)
  refine le_trans ?_ (Net54.lower hn he hb ha)
  unfold R
  linarith only [h,hp]

theorem count (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (hb : Prefix54.Uniform N)
    (h : bill N + 0.000061906841 * H N ≤ net N a) :
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  unfold bill at h
  refine lt_of_lt_of_le ?_ (account hn)
  linarith only [h,Net54.lower hn he hb ha,P13.hpos (above hn)]

open Filter

theorem protected_error : ∀ᶠ N : ℕ in atTop, ∀ a : Plan,
    |bound N a (part N a (error N))| ≤ H N / 10^149 := by
  filter_upwards [T09.realAP_small,eventually_ge_atTop 4] with N h hn a
  let c := fun q => |fraction N a q * price N a q|
  have hc : ∀ q ∈ Wider51.slice N, 0 ≤ c q ∧ c q ≤ 54 * tau q ^ 3 := by
    intro q _
    exact ⟨abs_nonneg _, (clipped N a q).le.trans (min_le_right _ _)⟩
  rw [dot]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul (_ * _) (error N _)]
  simp only [error,Pi.sub_apply,Ideal53.ideal,mass_eq hn]
  exact h c hc

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ a : Plan, Legal N a →
    net N a - H N /10^149 ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [protected_error,eventually_ge_atTop threshold] with N h hn he a ha
  exact transfer hn he ha _ (h a)

theorem counts : ∀ᶠ N : ℕ in atTop, Even N → ∀ a : Plan, Legal N a →
    (net N a - bill N - 181 * H N / 10^100 - H N / 10^149) / 18 ≤ (D b170 N : ℝ) := by
  filter_upwards [eventual,eventually_ge_atTop threshold] with N h hn he a ha
  unfold bill
  linarith only [h he a ha,account hn]

end Article169.Sharp54
