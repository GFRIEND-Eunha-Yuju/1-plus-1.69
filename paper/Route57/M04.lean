import Route57.Anchor57
import Route56.Reprice56

/-! The one-sided price of a marked pair with a logarithmic debit on its second prime. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.BM04
open Finset Sift

/-- Factor the reciprocal totient before applying the common scalar estimate. -/
private theorem price_pair {N p q : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {D f : ℝ}
    (hf : Kernel53.factor true N ordinary D ≤ f) (hf0 : 0 ≤ f) :
    Ideal53.price true N (modulus {p,q}) ordinary D (T09.X N) ≤
      12.902353 * H N * f * (1 / ((p:ℝ)-1)) * (1 / ((q:ℝ)-1)) := by
  have hr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
    intro r h
    rcases mem_insert.mp h with rfl | h
    · exact hp
    · exact (mem_singleton.mp h).symm ▸ hq
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    rw [← Z13.rho_eq hr, Y05.rho, prod_pair hne]
  have h := mul_le_mul_of_nonneg_right (Reprice56.scalar_cap hn he hf hf0)
    (by positivity : (0:ℝ) ≤ 1 / ((modulus {p,q}).totient : ℝ))
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · unfold Ideal53.price Charge55.scalar
    ring
  · rw [hv, ← mul_assoc]
    rfl

/-- The payment is at most one, so each oriented pair costs at most one full error. -/
theorem point {N : ℕ} (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16)
    {f : ℝ} (hf : Kernel53.factor true N Sift.ordinary (Anchor57.levelD N i) ≤ f)
    (hf0 : 0 ≤ f) {x : ℕ × ℕ} (hx : x ∈ Anchor57.pairs N i) :
    Base57.pay N x.2 * Anchor57.actual N x ≤
      12.902353 * H N * f * (1 / ((x.1:ℝ)-1)) * (Base57.pay N x.2 / ((x.2:ℝ)-1)) +
        Anchor57.err N i {x.1,x.2} := by
  obtain ⟨hx',hne⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hx'
  have pp := (Prime55.facts hn (mem_filter.mp hp).1).1
  have pq : x.2.Prime := (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hq)).1).2
  have hpay : 0 ≤ Base57.pay N x.2 := le_max_left _ _
  have hle : Base57.pay N x.2 ≤ 1 := by
    have hs : ordinary ≤ V04.size N x.2 :=
      (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1
    exact max_le zero_le_one ((sub_le_sub_left hs Base57.y).trans
      (by norm_num [Base57.y, ordinary]))
  have ht := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {x.1,x.2}) (Anchor57.levelD N i)).2
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (Anchor57.levelD N i) (T09.X N) +
        Anchor57.err N i {x.1,x.2} := by
    refine ht.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left ha hpay).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) hle)
  exact (mul_le_mul_of_nonneg_left (price_pair hn he pp pq hne hf hf0) hpay).trans_eq (by ring)

end Article169.BM04

