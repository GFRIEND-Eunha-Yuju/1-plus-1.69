import Route53.Marked53
import Route53.Test53
import Route53.Scheme53
import Route52.Transfer52

/-! A signed progression bound for the complete ledger, including all negative
triple marks and positive double and quadruple marks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.Signed53
open Finset Tables Sift Joint Core53 Kernel53 Scheme53 Book52
variable {N : ℕ} {a : Plan} {r : Row}

theorem line_le (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (hr : r ∈ marked) :
    line N a (realAP N) r ≤ obs N r := by
  rw [Marked53.exact_obs hr,Scheme53.restrict,line]
  by_cases h : 0 ≤ r.sign
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by exact_mod_cast h)
    rw [subtotal,ite_eq_left h]
    exact Test53.opened_lower hn he _ _ (ha r hr h t ht)
  · refine mul_le_mul_of_nonpos_left (sum_le_sum fun t _ => ?_) (by exact_mod_cast (le_of_not_ge h))
    rw [subtotal,ite_eq_right h]
    exact (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) _ _).2

theorem finite (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) :
    bound N a (realAP N) ≤ sumAP N (small N ordinary) (combined N) := by
  rw [ledger,bound]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Test53.root hn he (by norm_num [ordinary]) _) (by norm_num))
    (mul_le_mul_of_nonneg_left (Test53.root hn he (by norm_num [shifted]) _) (by norm_num)))
    (div_le_div_of_nonneg_right (Scheme53.total_mono _ _ _ (fun _ hr =>
      line_le hn he ha hr)) (by norm_num))

theorem signed (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (x : Data) :
    bound N a x + bound N a (realAP N - x) ≤
      sumAP N (small N ordinary) (combined N) := by
  rw [bound_sub, add_sub_cancel]
  exact finite hn he ha

theorem unconditional (hn : threshold ≤ N) (he : Even N) (D : ℝ) (x : Data) :
    bound N (simple D) x + bound N (simple D) (realAP N - x) ≤
      sumAP N (small N ordinary) (combined N) :=
  signed hn he (legal_simple N D) x

/-- x may be any comparison sequence. Its error is evaluated once with
the same coefficients, including the fourth marks. -/
theorem pooled (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (x : Data)
    {m b e : ℝ} (hm : m * H N ≤ bound N a x)
    (hb : -b * H N ≤ bound N a (realAP N - x))
    (he' : R - 18 * e ≤ m-b) : Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  linarith only [signed hn he ha x,hm,hb,
    mul_le_mul_of_nonneg_right he' (P13.hpos (above hn)).le]

theorem count (hn : threshold ≤ N) (he : Even N) (ha : Legal N a) (x : Data)
    {m b : ℝ} (hm : m * H N ≤ bound N a x)
    (hb : -b * H N ≤ bound N a (realAP N - x))
    (hm' : 94.34597928 ≤ m-b) (hc : Transfer52.Active N (5/10^6))
    (hu : Pricing.Upper N (1/10^5)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp : Pooled N (23333/10^9) :=
    pooled hn he ha x hm hb (le_trans (by norm_num [R]) hm')
  have ht := Transfer52.transfer hn hp (by norm_num) hc hu
    (c:=3439258/10^12) (by norm_num)
  linarith only [ht,J07a.credit_nonneg N,V17.saving_nonneg N]

end Article169.Signed53
