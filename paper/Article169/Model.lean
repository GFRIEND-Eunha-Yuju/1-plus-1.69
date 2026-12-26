import Article169.Savings
import Article169.G01
import Article169.G02
import Article169.G03
import Article169.G04
import Article169.G05
import Article169.G06
import Article169.G07
import Article169.G08
import Article169.G09

/-! Relate the unrestricted prime-progression model to its clean version.
Each occurrence of a high point is paid for only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.Model
open Finset Band Thin
variable {N p : ℕ}

theorem keep_sum (hn : threshold ≤ N) :
    (∑ p ∈ Cut.keep N, pay N p) = raw N := by
  have h := sum_filter_add_sum_filter_not (Sift.pool N) (fun p => Sector.high (N-p) N) (pay N)
  change (∑ p ∈ Cut.dead N, pay N p) + (∑ p ∈ Cut.keep N, pay N p) = _ at h
  rw [G03.sum_pool, G03.sum_dead hn] at h
  linarith only [h]

theorem clean_sum (hn : threshold ≤ N) :
    (∑ p ∈ Cut.keep N ∩ Exceptions.clean N, pay N p) = Thin.main N := by
  have inc : few N ⊆ Cut.keep N ∩ Exceptions.clean N := by
    intro p hp
    have h := (mem_filter.mp hp).1
    exact mem_inter.mpr ⟨F01.core_subset_keep N h,(mem_filter.mp h).1⟩
  have hz (p : ℕ) (hp : p ∈ Cut.keep N ∩ Exceptions.clean N) (h : p ∉ few N) :
      pay N p = 0 := by
    have hk := (mem_inter.mp hp).1
    have no : ¬(p ∈ whole N ∨ ∃ q ∈ latePrimes N, p ∈ solo N q) := by
      intro a
      obtain ⟨hr,hs⟩ := (G06.classify hn (mem_filter.mp hk).1).mp a
      exact h (mem_filter.mpr ⟨by rw [G08.core_eq]; exact mem_filter.mpr ⟨hp,hr⟩,hs⟩)
    have hw : p ∉ whole N := fun hw => no (Or.inl hw)
    rw [pay, ite_eq_right hw,zero_add]
    exact sum_eq_zero fun q hq => ite_eq_right (fun h' => no (Or.inr ⟨q,hq,h'⟩))
  rw [← sum_subset inc hz, Thin.main]
  exact sum_congr rfl fun _ hp => G07.pay_eq_W hn hp

theorem precision (hn : threshold ≤ N) :
    0 ≤ raw N - Thin.main N ∧ raw N - Thin.main N ≤ 36 * H N / 10^150 := by
  rw [← keep_sum hn,← clean_sum hn]
  exact G08.clean_error hn _ (fun p _ => G01.pay_bounds N p)

theorem lower (hn : threshold ≤ N) :
    raw N - cost N - 36 * H N/10^150 ≤ 18 * (D b170 N:ℝ) := by
  linarith only [(precision hn).2,(CoreFits.interval hn).2]

theorem adjusted (hn : threshold ≤ N) :
    Cut.remainder N - Five.total N + gain N - 2 * H N/10^143 ≤ raw N - cost N := by
  linarith only [(precision hn).1,(abs_le.mp (Savings.transfer hn)).1]

theorem nonneg (hn : threshold ≤ N) : cost N ≤ raw N := by
  linarith only [F06.main_sub_cost_nonneg N,(precision hn).1]

theorem form_lower (hn : threshold ≤ N) {d : ℕ} {w : Finset ℕ → ℝ}
    (hd : 1 ≤ d) (hw : w ∅ = 1) :
    Band.form N d w + (∑ p ∈ Sift.pool N, G09.gap N p) -
      18*((Cut.dead N).card:ℝ) ≤ raw N := by
  rw [G04.form_eq]
  exact sub_le_iff_le_add.mpr ((G09.minor_gap hn hd hw).trans_eq (G03.sum_pool N))

theorem finite_form (hn : threshold ≤ N) {d : ℕ} {w : Finset ℕ → ℝ}
    (hd : 1 ≤ d) (hw : w ∅ = 1) :
    Band.form N d w + (∑ p ∈ Sift.pool N, G09.gap N p) -
      18*((Cut.dead N).card:ℝ) - cost N - 36 * H N/10^150 ≤ 18 * (D b170 N:ℝ) := by
  linarith only [form_lower hn hd hw,lower hn]

end Article169.Model
