import Article169.Budget
import Article169.Exceptions
import Article169.Q08
import Article169.Q09
import Article169.Q10
import Article169.Q11

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Sift
open Tables Budget

def pool (N : ℕ) := (primes N).filter fun p : ℕ => 1 < N-p ∧ ¬ p ∣ N
def small (N : ℕ) (c : ℝ) := (primes N).filter fun p : ℕ =>
  Real.log p / Real.log N < c ∧ ¬ p ∣ N
def weight (N : ℕ) (r : Row) (p : ℕ) : ℝ :=
  incidence (queries (marks N (N-p))) r
def modulus (t : Finset ℕ) := ∏ q ∈ t, q
def ap (N : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ pool N, if p ≡ N [MOD d] then w p else 0

def sumAP (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1:ℝ)^t.card * ap N w (modulus t)

def indicator (s : Finset ℕ) (m : ℕ) : ℝ :=
  if ∀ q ∈ s, ¬q ∣ m then 1 else 0

theorem expand (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) :
    sumAP N s w = ∑ p ∈ pool N, indicator s (N-p) * w p := by
  unfold sumAP ap
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  unfold indicator
  rw [Q09.exact_sift,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have hq : ∀ q ∈ t, q.Prime := fun q h => hs q (Finset.mem_powerset.mp ht h)
  have hmod : (∀ q ∈ t, q ∣ N-p) ↔ p ≡ N [MOD modulus t] :=
    (Q10.forall_dvd_iff_prod_dvd _ _ hq).trans (Q10.dvd_sub_iff_modEq hlt.le)
  by_cases h : p ≡ N [MOD modulus t]
  · rw [ite_eq_left h, ite_eq_left (hmod.mpr h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt hmod.mp h), mul_zero, zero_mul]

theorem is_prime (N : ℕ) (c : ℝ) : ∀ q ∈ small N c, q.Prime :=
  fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2

theorem coprime {N : ℕ} {c : ℝ} {t : Finset ℕ} (ht : t ∈ (small N c).powerset) :
    N.Coprime (modulus t) := by
  unfold modulus
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have h := Finset.mem_powerset.mp ht hp
  exact ((is_prime N c p h).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp h).2.2).symm

theorem positive_density {N : ℕ} (he : Even N) (c : ℝ) : 0 < Q11.density (small N c) := by
  apply Q11.density_pos _ (is_prime N c)
  intro h
  exact (Finset.mem_filter.mp h).2.2 (even_iff_two_dvd.mp he)

def remainder (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :=
  ∑ t ∈ s.powerset, (-1:ℝ)^t.card *
    (ap N w (modulus t) - M / Nat.totient (modulus t))

theorem euler (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (M : ℝ) :
    sumAP N (small N c) w =
      M * Q11.density (small N c) + remainder N (small N c) w M := by
  rw [Q11.density_eq_sum _ (is_prime N c)]
  unfold sumAP remainder modulus
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

def cut (c : ℝ) (N m : ℕ) : Prop :=
  1 < m ∧ ∀ q ∈ m.primeFactors, c ≤ Real.log q / Real.log N

theorem root_iff {N p : ℕ} (hp : p ∈ pool N) (c : ℝ) :
    cut c N (N-p) ↔ ∀ q ∈ small N c, ¬q ∣ N-p := by
  obtain ⟨h,hm,hnd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpN,hp'⟩ := Finset.mem_filter.mp h
  have hlt := Finset.mem_range.mp hpN
  constructor
  · intro hx q hq hd
    have hq' := is_prime N c q hq
    exact not_lt_of_ge (hx.2 q (Nat.mem_primeFactors.mpr ⟨hq',hd,by omega⟩))
      (Finset.mem_filter.mp hq).2.1
  · intro hh
    refine ⟨hm,fun q hq => ?_⟩
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    have qlt : q < N := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd)
      (Nat.sub_lt (by omega) hp'.pos)
    have hqn : ¬ q ∣ N := by
      intro hdN
      exact hnd ((Q10.prime_eq_of_dvd_sub hlt.le hp' hq' hdN hd).symm ▸ hdN)
    by_contra! hb
    exact hh q (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr qlt,hq'⟩,hb,hqn⟩) hd

def ordinary : ℝ := 100/1149
def shifted : ℝ := 21/200

theorem row_pool (N : ℕ) (r : Row) :
    sumAP N (small N ordinary) (weight N r) = ∑ p ∈ pool N, term N (N-p) r := by
  rw [expand _ _ _ (is_prime N ordinary)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p :=
    root_iff hp ordinary
  simp only [term,indicator,← h,weight,ite_mul,one_mul,zero_mul]

theorem root_le (N : ℕ) (c : ℝ) :
    sumAP N (small N c) (fun _ => 1) ≤
      (((primes N).filter fun p => cut c N (N-p)).card:ℝ) := by
  rw [expand _ _ _ (is_prime N c)]
  have eq : (∑ p ∈ pool N, indicator (small N c) (N-p)*1) =
      (((pool N).filter fun p => cut c N (N-p)).card:ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl ?_
    intro p hp
    simp only [indicator, mul_one,root_iff hp c]
  rw [eq]
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
    (show pool N ⊆ primes N from Finset.filter_subset _ _)))

theorem row_error {N : ℕ} (hn : threshold ≤ N) (r : Row) (hr : r ∈ rows) :
    |rowSum N r - sumAP N (small N ordinary) (weight N r)| ≤ H N / 10^100 := by
  rw [row_pool, rowSum, ← Finset.sum_sdiff_eq_sub (show pool N ⊆ primes N from Finset.filter_subset _ _)]
  let f := fun p : ℕ => term N (N-p) r
  let s := ((primes N) \ pool N).filter fun p => p ∣ N
  have eq : (∑ p ∈ (primes N) \ pool N, f p) = ∑ p ∈ s, f p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hm,hout⟩ := Finset.mem_sdiff.mp hp
    split
    · rfl
    · rename_i hd
      have he : ¬ rough N (N-p) := fun h => hout (Finset.mem_filter.mpr ⟨hm,h.1,hd⟩)
      simp [f,term,he]
  have hs : s ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,_⟩ := Finset.mem_sdiff.mp h
    have ha := above hn
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hm).2,hp',by omega⟩
  change |∑ p ∈ primes N \ pool N, f p| ≤ _
  rw [eq]
  have hu : (∑ p ∈ s, |f p|) ≤ ∑ _ ∈ s, (10:ℝ)^8 := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    exact (Exceptions.bound_per_term (le_trans tower_facts.2.1 hn) r hr p
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).trans (by norm_num)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hu.trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
      (by norm_num : (0:ℝ) ≤ 10^8)).trans (Q17.small hn)))
end Article169.Sift
