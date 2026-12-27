import Side88
import A88N15
/-! Closing the weighted switch on the low-product part of the one-side
triple rows, including the prime outputs below the sieve cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.Band88
open Finset Real Sift A88N15
open Switch88 (Admissible rate)
variable {N : ℕ} {S : Finset ℕ}

theorem admissible (hn : threshold ≤ N) {b : ℝ}
    (hs : S ⊆ products N 0.105 0.1345 0.27 b) :
    Admissible S N := by
  refine ⟨hs.trans (range_bound hn le_rfl),fun m hm => ?_⟩
  obtain ⟨r,s,hr,ht,h1,_,h2,_,_,_,rfl⟩ := mem_products.mp (hs hm)
  exact Switch88.side_tag hn (mem_filter.mp hr).2 (mem_filter.mp ht).2 h1 h2

theorem switch_bill (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    Cut87.bill N (portion N S) ≤ rate N * volume N S + H N / 10^99 := by
  have hu : ∀ m ∈ S, 0 ≤ unit N m ∧ unit N m ≤ 1 := fun m _ =>
    ⟨unit_nonneg N m, (min_le_left _ _).trans (by norm_num)⟩
  have h : switched N S ≤ rate N * volume N S + H N / 10^125 := by
    rw [← A88N15.switch]
    exact Switch88.weighted hn he hs _ hu
  linarith only [charged hn S,h,P13.hpos (above hn)]

theorem rate_nn (N : ℕ) : 0 ≤ rate N :=
  div_nonneg (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)

theorem to_H (N : ℕ) (a : ℝ) :
    rate N * (a * ((N:ℝ)/log N)) = 8.001617522 * a * H N := by
  unfold rate H
  ring

theorem low (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ full N) :
    Cut87.bill N (portion N S) ≤ 0.357529058356537332 * H N := by
  have h := mul_le_mul_of_nonneg_left (volume_bound hn hs) (rate_nn N)
  rw [to_H] at h
  linarith only [h,switch_bill hn he (admissible hn hs),P13.hpos (above hn)]

theorem outputs (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ full N) :
    ((C86N05.outputs S N).card:ℝ) ≤ 2.667806860911868353 * H N := by
  have h := mul_le_mul_of_nonneg_left (region_count hn hs) (rate_nn N)
  rw [to_H] at h
  unfold rate at h
  linarith only [h,Switch88.switch_count S hn he (admissible hn hs),P13.hpos (above hn)]

#print axioms switch_bill
#print axioms low
#print axioms outputs
end Article169.Band88
