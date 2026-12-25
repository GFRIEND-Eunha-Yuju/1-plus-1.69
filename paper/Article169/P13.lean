import Article169.Basic
import Article169.P11
import Article169.P12

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace Article169.P13

private theorem partial_bound (s : Finset OddPrime) :
    (657 : ℝ) / 1000 * (100 / 101) ≤ ∏ p ∈ s, cFactor p.val := by
  let t := s.image (fun p : OddPrime => p.val)
  have himage : (∏ n ∈ t, cFactor n) = ∏ p ∈ s, cFactor p.val := by
    unfold t
    rw [Finset.prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have small := P12.finite (t.filter fun n => n ≤ 101) (by
    intro n hn
    obtain ⟨ht, hle⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p.property.1, p.property.2, hle⟩)
  have large := P11.telescoping (t.filter fun n => ¬ n ≤ 101) (by
    intro n hn
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2)
  rw [← himage]
  exact (mul_le_mul small.le large (by norm_num)
    (le_trans (by norm_num) small.le)).trans_eq
      (Finset.prod_filter_mul_prod_filter_not t (fun n => n ≤ 101) cFactor)

theorem product_converges : Multipliable (fun p : OddPrime => cFactor p.val) := by
  have hi : Function.Injective (fun p : OddPrime => p.val - 1) := by
    intro p q h
    apply Subtype.ext
    have hp := p.property.2
    have hq := q.property.2
    change p.val - 1 = q.val - 1 at h
    omega
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hi
  have hs : Summable (fun p : OddPrime => (1:ℝ) / ((p.val:ℝ) - 1)^2) := by
    refine h.congr ?_
    intro p
    have hp : 1 ≤ p.val := le_trans (by decide : 1 ≤ 2) p.property.2.le
    simp only [Function.comp_apply, Nat.cast_sub hp, Nat.cast_one]
  exact multipliable_one_sub_of_summable hs.norm

theorem c2 : (65 : ℝ) / 100 < C2 := by
  have lower : (657 : ℝ) / 1000 * (100 / 101) ≤ C2 :=
    ge_of_tendsto product_converges.hasProd (Filter.Eventually.of_forall partial_bound)
  exact lt_of_lt_of_le (by norm_num) lower

theorem hpos {N : ℕ} (hN : 2 ≤ N) : 0 < H N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from hN)
  have hc : 0 < C2 := lt_trans (by norm_num) c2
  unfold H CN
  refine div_pos (mul_pos (mul_pos hc (Finset.prod_pos ?_))
    (zero_lt_one.trans hn)) (pow_pos (Real.log_pos hn) 2)
  intro p hp
  have hp2 : (2 : ℝ) < p := by
    exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (sub_pos.mpr (lt_trans (by norm_num) hp2)) (sub_pos.mpr hp2)

end Article169.P13
