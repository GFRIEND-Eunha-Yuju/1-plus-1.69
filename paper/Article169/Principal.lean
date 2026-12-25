import Article169.Normalize
import Article169.U05
import Article169.U04
import Article169.U06

/-! An explicit positive main term for the pooled sieve. The residual marked
contribution and the progression discrepancy are kept as signed sums. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.Moment
open Sift Finset Real Joint

theorem large {N : ℕ} (hn : threshold ≤ N) :
    log N ≤ exp (ordinary * log N) := by
  have h := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hm : 0 ≤ ordinary * log N := by unfold ordinary; positivity
  have he := Real.pow_div_factorial_le_exp _ hm 2
  refine le_trans ?_ he
  norm_num [ordinary,Nat.factorial]
  linarith only [mul_le_mul_of_nonneg_right h hl.le,hl]

theorem tail {N : ℕ} (hn : threshold ≤ N) (s : Finset ℕ)
    (hs : s ⊆ N.primeFactors) (hl : ∀ p ∈ s, log N ≤ p) :
    ∑ p ∈ s, log p / (p+1) ≤ 1 := by
  have hN := above hn
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors (hs h)
  have hd : (∏ p ∈ s, p) ∣ N :=
    (Q10.forall_dvd_iff_prod_dvd s N hp).mp (fun p h => Nat.dvd_of_mem_primeFactors (hs h))
  have hpr := mp hp
  have hpos : ∀ p ∈ s, (p:ℝ) ≠ 0 := fun p h => by exact_mod_cast (hp p h).ne_zero
  calc
    _ ≤ ∑ p ∈ s, log p / log N := by
      apply sum_le_sum
      intro p h
      have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast (hp p h).one_le)
      exact div_le_div_of_nonneg_left hlog hL (by linarith only [hl p h])
    _ ≤ 1 := by
      rw [← sum_div,← log_prod hpos,← Nat.cast_prod,div_le_iff₀ hL, one_mul]
      exact log_le_log (by exact_mod_cast hpr)
        (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) hd)

theorem small_moment {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    ∑ p ∈ whole N, log p / (p+1) ≤ ordinary * log N + 4 := by
  let z := exp (ordinary * log N)
  let n := ⌊z⌋₊
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hz : 1 ≤ z := le_trans (by linarith only [Sector.at_tower hn]) (large hn)
  have hn' : 1 ≤ n := Nat.floor_pos.mpr hz
  have hlog : log n ≤ ordinary * log N := by
    have e := log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn') (Nat.floor_le (exp_pos _).le)
    rwa [Real.log_exp] at e
  have sub : (whole N).filter (fun p => p ≤ n) ⊆ n.primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp',(spec he _ h).1⟩
  have out : (whole N).filter (fun p => ¬ p ≤ n) ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    rcases mem_union.mp h with hv | hv
    · have hpr : 0 < (p:ℝ) := by exact_mod_cast (is_prime _ _ _ hv).pos
      have hc := (div_lt_iff₀ hL).mp (mem_filter.mp hv).2.1
      exact False.elim (hp' (Nat.le_floor (Real.log_lt_iff_lt_exp hpr |>.mp hc |>.le)))
    · exact (mem_filter.mp hv).1
  have ht := tail hn _ out (by
    intro p hp
    have hnlt := (mem_filter.mp hp).2
    exact le_trans (large hn) (le_of_not_ge (fun h => hnlt (Nat.le_floor h))))
  have h4 : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [← sum_filter_add_sum_filter_not (whole N) (fun p => p ≤ n)]
  linarith only [first hn' _ sub,ht,hlog,h4]

theorem mass_bound {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    mass (whole N) ≤ (100/1149:ℝ)*log N + 6 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := spec he
  have h := mass_le _ (fun p h => (hp p h).1)
    (fun h => (lt_irrefl 2) (hp 2 h).2) _ (by unfold ordinary; positivity) (small_moment hn he)
  unfold ordinary at h
  linarith only [h]

theorem density_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (7659:ℝ)/1000 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd := positive_density he ordinary
  rw [div_le_iff₀ hl]
  have h : (7659:ℝ)/1000 * ((100/1149:ℝ)*log N + 6) ≤ (2:ℝ)/3 * log N := by
    linarith only [Sector.at_tower hn]
  have h₁ := normalize he
  have h₂ := mul_le_mul_of_nonneg_right (mass_bound hn he) hd.le
  have h₃ := mul_le_mul_of_nonneg_right h hd.le
  linarith only [h₁,h₂,h₃]

def principal (N : ℕ) : ℝ :=
  18 * ((pool N).card : ℝ) * Q11.density (small N ordinary)

theorem principal_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (9555:ℝ)/100 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := P13.hpos (above hn)
  have hd := positive_density he ordinary
  obtain ⟨hz,hpool⟩ := U05.pool_lower_log_two hn
  have h₁ := mul_le_mul_of_nonneg_left (density_lower hn he) hz.le
  have h₂ := mul_lt_mul_of_pos_right hpool hd
  have h₃ := mul_lt_mul_of_pos_right Real.log_two_gt_d9 hp
  have hid : log 2 * N / log N * (7659/1000 * CN N / log N) =
      7659/1000 * (log 2 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁,h₂,h₃,hid,hp]

end Article169.Moment
