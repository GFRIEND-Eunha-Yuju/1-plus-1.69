import Article169.Q05
import Article169.Q12
import Article169.Q17
import Article169.Q18
import Article169.Q19
import Article169.Q20

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Exceptions
open Tables Sector

def cutoff (N : ℕ) : ℕ := ⌈(1 + Real.log N)^12⌉₊

theorem cutoff_spec {N : ℕ} (hn : threshold ≤ N) :
    0 < cutoff N ∧ (cutoff N:ℝ) < (N:ℝ) ^ (100/1149:ℝ) ∧
    (N:ℝ) / (cutoff N:ℝ) ≤ H N / 10^150 := by
  have h := at_tower hn
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have h1 : 1 ≤ 1 + Real.log N := by linarith
  have hp : 0 < 1 + Real.log N := by linarith
  have hpow : 1 ≤ (1 + Real.log N)^12 := one_le_pow₀ h1
  have hk : (1 + Real.log N)^12 ≤ (cutoff N:ℝ) := Nat.le_ceil _
  have hk' := Nat.ceil_lt_add_one (show 0 ≤ (1 + Real.log N)^12 by positivity)
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_, le_trans
    (div_le_div_of_nonneg_left h0.le (by positivity) hk) (tiny_bound hn)⟩
  have h2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hlog : 2 * (1 + Real.log N)^12 < (N:ℝ) ^ (100/1149:ℝ) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_rpow h0]
    norm_num only [Nat.cast_ofNat]
    linarith only [h,log_cut h,h2]
  unfold cutoff
  linarith only [hlog,hk',hpow]

def squares (N : ℕ) : Finset ℕ :=
  (primes N).filter fun p => rough N (N-p) ∧ ¬ Squarefree (N-p)

theorem square_bound {N : ℕ} (hn : threshold ≤ N) :
    ((squares N).card:ℝ) ≤ H N / 10^150 := by
  obtain ⟨hk,hr,hu⟩ := cutoff_spec hn
  have hN : 4 ≤ N := le_trans tower_facts.2.1 hn
  refine le_trans ?_ (le_trans (Q20.card_large_square_le N (cutoff N) hk) hu)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun p => N-p)
  · intro p hp
    obtain ⟨_,hm,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hp',hd⟩ := Q19.exists_prime_sq_dvd hm.1 hs
    have hgt : cutoff N < r := by exact_mod_cast lt_of_lt_of_le hr (Q19.prime_sq_bounds hN hm hp' hd).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_trans (by decide : 1 ≤ 2) hm.1, Nat.sub_le N p⟩, r,hgt,hd⟩
  · intro p hp q hq he
    have a := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have b := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    change N-p = N-q at he
    omega

def removed (N : ℕ) := Q18.u N ∪ squares N ∪ N.primeFactors
def clean (N : ℕ) := primes N \ removed N

theorem removed_card {N : ℕ} (hn : threshold ≤ N) :
    ((removed N).card:ℝ) ≤ H N / 10^107 := by
  have h : (removed N).card ≤ (Q18.u N).card + (squares N).card + N.primeFactors.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have h' : ((removed N).card:ℝ) ≤ (Q18.u N).card + ((squares N).card:ℝ) +
      (N.primeFactors.card:ℝ) := by exact_mod_cast h
  linarith only [h',Q18.card_u_le hn,square_bound hn,Q17.small hn,P13.hpos (above hn)]

theorem conditions {N p : ℕ} (h : p ∈ clean N) (hr : rough N (N-p)) :
    p.Prime ∧ p < N ∧ ¬p ∣ N ∧ tiny N < ((N-p:ℕ):ℝ) ∧ Squarefree (N-p) := by
  obtain ⟨hm,he⟩ := Finset.mem_sdiff.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hm
  have hp := Finset.mem_range.mp ha
  have hn : N ≠ 0 := by omega
  refine ⟨hb,hp,fun hd => he (Finset.mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hb,hd,hn⟩)), ?_, ?_⟩
  · by_contra! hle
    exact he (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hle⟩)))
  · by_contra hsq
    exact he (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hr,hsq⟩)))

theorem clean_error {N : ℕ} (hn : threshold ≤ N) (F : ℕ → ℝ)
    (hb : ∀ p ∈ primes N, |F p| ≤ 10^7) :
    |(∑ p ∈ primes N, F p) - ∑ p ∈ clean N, F p| ≤ H N / 10^100 := by
  let s := primes N \ clean N
  have hc : clean N ⊆ primes N := Finset.sdiff_subset
  have h : s ⊆ removed N := by
    intro x hx
    obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hx
    exact by_contradiction fun hh => hb' (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
  have hcard : (s.card:ℝ) ≤ H N / 10^107 :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card h)) (removed_card hn)
  rw [← Finset.sum_sdiff_eq_sub hc]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hu : ∑ p ∈ s, |F p| ≤ ∑ _ ∈ s, (10:ℝ)^7 :=
    Finset.sum_le_sum (fun p hp => hb p (Finset.mem_sdiff.mp hp).1)
  rw [Finset.sum_const, nsmul_eq_mul] at hu
  change ∑ p ∈ s, |F p| ≤ _
  linarith only [hu,hcard]

theorem bound_per_term {N : ℕ} (hN : 4 ≤ N) (r : Row) (hr : r ∈ rows)
    (p : ℕ) (hp : p ∈ primes N) : |term N (N-p) r| ≤ 650 := by
  have hp' := (Finset.mem_filter.mp hp).2.pos
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  unfold term
  split
  · rename_i h
    exact Q12.abs_incidence_real_le _ (Q05.marks_length hN (by omega) h) r hr
  · norm_num

theorem every_row {N : ℕ} (hn : threshold ≤ N) (r : Row) (hr : r ∈ rows) :
    |rowSum N r - ∑ p ∈ clean N, term N (N-p) r| ≤ H N / 10^100 :=
  clean_error hn _ (fun p hp => le_trans (bound_per_term (le_trans tower_facts.2.1 hn) r hr p hp)
    (by norm_num))
end Article169.Exceptions
