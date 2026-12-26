import Article169.X02
import Article169.Dilate
import Article169.V20

/-! Two-sided propagation of signed local errors. A negative error at a
small prime earns a positive credit even after every later sieve step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Credit
open Finset Real Sift X02 Moment Joint

theorem suffix_lower {N q : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hq : q ∈ small N ordinary) :
    (36923:ℝ)/10000 * log q / log N ≤
      Q11.density ((small N ordinary).filter (q < ·)) := by
  let s := small N ordinary
  let u := s.filter (· ≤ q)
  let t := s.filter (q < ·)
  have hn' : 1 < N := above hn
  have hL : 0 < log N := log_pos (by exact_mod_cast hn')
  have hu : ∀ p ∈ u, p.Prime := fun p h => is_prime N _ p (mem_filter.mp h).1
  have ht : ∀ p ∈ t, p.Prime := fun p h => is_prime N _ p (mem_filter.mp h).1
  have hsu : ∀ p ∈ divisors N ∪ u, p.Prime :=
    fun p h => (mem_union.mp h).elim (fun hp => divisor_prime hp) (hu p)
  have hd : Disjoint (divisors N) u := by
    refine disjoint_left.mpr fun p hp hu' => ?_
    exact (mem_filter.mp (mem_filter.mp hu').1).2.2
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have htwo : 2 ∉ divisors N ∪ u := by
    intro h
    rcases mem_union.mp h with hh|hh
    · exact lt_irrefl _ (mem_filter.mp hh).2
    · exact (mem_filter.mp (mem_filter.mp hh).1).2.2 (even_iff_two_dvd.mp he)
  have sub : q.primesBelow ⊆ insert 2 (divisors N ∪ u) := by
    intro p hp
    obtain ⟨hpq,hpr⟩ := Nat.mem_primesBelow.mp hp
    by_cases h2 : p = 2
    · exact mem_insert.mpr (.inl h2)
    apply mem_insert_of_mem
    by_cases hdiv : p ∣ N
    · have hh := hpr.two_le
      exact mem_union_left _ (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,hdiv,by omega⟩,by omega⟩)
    obtain ⟨hqr,hc,_⟩ := mem_filter.mp hq
    have hpN := hpq.trans (mem_range.mp (mem_filter.mp hqr).1)
    have hlog : log p ≤ log q := log_le_log (by exact_mod_cast hpr.pos)
      (by exact_mod_cast hpq.le)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hpN,hpr⟩,
        (div_le_div_of_nonneg_right hlog hL.le).trans_lt hc,hdiv⟩,hpq.le⟩)
  have hE := (log_le_euler q).trans (prod_mono sub (by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact hsu _ h))
  rw [prod_insert htwo,prod_union hd,show factor 2 = 2 by norm_num [factor]] at hE
  have eq : Q11.density s = Q11.density u * Q11.density t := by
    unfold Q11.density
    rw [← prod_filter_mul_prod_filter_not s (· ≤ q)]
    simp only [not_le,u,t]
  have h₁ := mul_le_mul_of_nonneg_right (divisor_bound N) (factor_prod_nonneg hu)
  have h₂ := mul_le_mul_of_nonneg_right (Dilate.density hn he) (factor_prod_nonneg hu)
  change _ ≤ Q11.density s * _ at h₂
  rw [eq] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (cancel_density u hu) (Q11.density_nonneg _ ht)
  rw [div_mul_eq_mul_div,div_le_iff₀ hL] at h₂
  rw [div_le_iff₀ hL]
  change _ ≤ Q11.density t * _
  have hqlog : 0 ≤ log q := log_nonneg (by exact_mod_cast (is_prime _ _ _ hq).one_le)
  linarith only [hE,h₁,h₂,mul_le_mul_of_nonneg_right h₃ hL.le,hqlog]

def negativeMoment (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ small N ordinary, max (-V02.localError N (small N ordinary) w q) 0 * log q

def envelope (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  75 * CN N / log N * positiveMoment N w -
    (36923/10000) / log N * negativeMoment N w

theorem signed_error {N : ℕ} (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ) :
    (∑ q ∈ small N ordinary, V02.localError N (small N ordinary) w q *
      Q11.density ((small N ordinary).filter (q < ·))) ≤ envelope N w := by
  have hl : (36923:ℝ)/10000 / log N * negativeMoment N w ≤
      ∑ q ∈ small N ordinary, max (-V02.localError N (small N ordinary) w q) 0 *
        Q11.density ((small N ordinary).filter (q < ·)) := by
    rw [negativeMoment,mul_sum]
    refine sum_le_sum fun q hq => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (suffix_lower hn he hq)
      (le_max_right _ _))
    ring
  apply le_trans _ (sub_le_sub (positive_error_le (above hn) w) hl)
  rw [← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun q _ => by rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self])

theorem sift_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ) :
    (∑ p ∈ pool N, w p) * Q11.density (small N ordinary) -
      envelope N w ≤ sumAP N (small N ordinary) w := by
  rw [V02.sumAP_eq _ _ _ (is_prime N ordinary)]
  exact sub_le_sub_left (signed_error hn he w) _

/-- Carry the signed correction only on remainders with two or more low factors. -/
def debit (N : ℕ) :=
  V20.singleCost N - ∑ p ∈ V20.rest N, U04.correction N p

theorem debit_eq (N : ℕ) : debit N = -marked N := by
  have h := V20.split_sum N (fun x => -x) neg_zero (fun i => neg_neg _)
  simp only [Finset.sum_neg_distrib] at h
  have h' : marked N = ∑ p ∈ V20.survivors N, U04.correction N p := by
    rw [marked,expand _ _ _ (is_prime N ordinary),V20.survivors,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    have hr : Tables.rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
    simp only [indicator,← hr,ite_mul, one_mul, zero_mul]
  rw [h', h, debit,sub_eq_add_neg]

def bound (N : ℕ) := 18 * envelope N (fun _ => 1) + debit N

theorem deficit_le {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    deficit N ≤ bound N := by
  have h := sift_lower hn he (fun _ => 1)
  rw [sum_const,nsmul_eq_mul,mul_one,euler N ordinary _ (pool N).card] at h
  rw [bound,debit_eq,deficit,discrepancy_eq]
  linarith only [h]

theorem pooled {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : bound N ≤ (940555/10000 + 18*er)*H N) : Pooled N er :=
  Dilate.pooled_of_deficit hn he ((deficit_le hn he).trans h)

end Article169.Credit
