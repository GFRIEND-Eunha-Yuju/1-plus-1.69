import Route58.Base58
import Route57.M13

/-! Isolated divisors in the first band. Keep the first moment and its
ordered pair correction on the same ordinary sieve density. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.BN07
open Finset Sift Anchor57
open private Article169.BF15.weight Article169.BF15.rectangle Article169.BF15.point
  Article169.BF15.weight_nonneg Article169.BF15.budget Article169.BF15.main from Route56.F15

variable {N : ℕ}

/-- Each survivor contributes one ordered pair for every two distinct anchors. -/
theorem block_eq (N : ℕ) :
    block N 0 = ∑ p ∈ V20.survivors N, (((start N p).offDiag.card) : ℝ) := by
  unfold block
  rw [sum_congr rfl (fun _ hx => BM13.actual_of_pair hx), sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole]
  have h : (pairs N 0).filter (fun x => x.1 ∣ N-p ∧ x.2 ∣ N-p) = (start N p).offDiag := by
    ext x
    simp only [pairs, start, mem_filter, mem_product, mem_offDiag]
    tauto
  rw [h]

/-- A single hit contributes one, while any larger multiplicity contributes
at most zero after subtraction of the ordered pairs. -/
theorem isolate (N : ℕ) :
    J12a.bandCount N 0 - block N 0 ≤
      (((V20.survivors N).filter fun p => (start N p).card = 1).card : ℝ) := by
  rw [← BM13.count, block_eq, ← sum_sub_distrib, ← sum_boole]
  refine sum_le_sum fun p _ => ?_
  rw [offDiag_card]
  generalize (start N p).card = k
  by_cases h : k = 1
  · simp [h]
  rw [ite_eq_right h, sub_nonpos]
  have hk : k ≤ k * k - k := by
    by_cases hz : k = 0
    · simp [hz]
    have hm := Nat.mul_le_mul_left k (show 2 ≤ k by omega)
    omega
  exact_mod_cast hk

private theorem early {p : ℕ} (hp : p ∈ J12a.band N 0) : p ∈ Duo55.early N :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1, by rw [(mem_filter.mp hp).2]; decide⟩

/-- On this rectangle the graded tariff is constant. Cancel it after
integrating the two variable prime sizes over the whole rectangle. -/
private theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ pairs N 0, Article169.BF15.main N {x.1,x.2}) ≤
      0.037519738229 * BE11.base N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hnum : (Article169.BF15.budget 0 0 : ℝ) ≤ 10.6415096 * 0.037519738229 := by
    have h : Article169.BF15.budget 0 0 ≤ (10.6415096 : ℚ) * 0.037519738229 := by
      decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    norm_num only [Rat.cast_mul, Rat.cast_ofScientific] at h' ⊢
    exact h'
  have hw : (∑ x ∈ pairs N 0, Article169.BF15.weight N x) ≤
      10.6415096 * 0.037519738229 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
    · intro x hx _
      obtain ⟨hp,hq⟩ := mem_product.mp hx
      exact Article169.BF15.weight_nonneg hn (mem_product.mpr ⟨early hp,early hq⟩)
    · rw [sum_product, sum_comm]
      exact (Article169.BF15.rectangle hn (by decide : 0 < 3) (by decide : 0 < 3)).trans hnum
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10.6415096 by norm_num)
  rw [mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw hb).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hx',hne⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hx'
  have hr : Graded56.rate N {x.1,x.2} = 10.6415096 := by
    rw [BF04.pair hne, (mem_filter.mp hp).2, (mem_filter.mp hq).2]
    norm_num [Graded56.tariff]
  rw [← hr]
  exact Article169.BF15.point hn he (early hp) (early hq) hne

/-- Both orientations use the product level, with the discrepancy charged twice. -/
theorem block_upper (hn : threshold ≤ N) (he : Even N) :
    block N 0 ≤ 0.037519738229 * BE11.base N + 6 * Charge55.totalErr N := by
  refine le_trans ?_ (add_le_add (main_upper hn he) (BM15.error hn he (by decide : 0 < 16)))
  rw [← sum_add_distrib, block]
  refine sum_le_sum fun x _ => ?_
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {x.1,x.2}) (BE07.radius N {x.1,x.2})).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

/-- The first two moments suffice without any estimate for higher multiplicities. -/
theorem one_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.9176624945 * H N <
      (((V20.survivors N).filter fun p => (start N p).card = 1).card : ℝ) := by
  refine lt_of_lt_of_le ?_ (isolate N)
  linarith only [BE11.level0_lower hn he, block_upper hn he, AnchorPrice57.scale hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

theorem one (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    1.75 * H N <
      (((V20.survivors N).filter fun p => (Anchor57.start N p).card = 1).card : ℝ) := by
  linarith only [one_strong hn he hb, P13.hpos (above hn)]

end Article169.BN07
