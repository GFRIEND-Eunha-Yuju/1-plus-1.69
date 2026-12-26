import Route54.Prefix54

/-! Uniformly remove prime powers and prime divisors of N before Abel summation. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Pool54
open Finset Real Weighted F20 Wider51 Prefix54
variable {N q m : ℕ} {c : ℕ → ℝ}

def poolLog (N m q : ℕ) :=
  ∑ p ∈ (Sift.pool N).filter (fun p => p ≤ m), if p ≡ N [MOD q] then log p else 0

theorem thetaAP_sub_logAP_eq (hmn : m ≤ N-2) (hn : 1 < N) (q : ℕ) :
    F20.thetaAP m q N - poolLog N m q =
      ∑ p ∈ N.primeFactors with p ≤ m ∧ p ≡ N [MOD q], log p := by
  have hs : ((Sift.pool N).filter (fun p => p ≤ m)).filter (fun p ↦ p ≡ N [MOD q]) ⊆
      (Icc 1 (m)).filter (fun p ↦ p ≡ N [MOD q] ∧ p.Prime) := by
    intro p hp
    obtain ⟨hm, hc⟩ := mem_filter.mp hp
    obtain ⟨hm0, hpm⟩ := mem_filter.mp hm
    obtain ⟨hpr, hgap, _⟩ := mem_filter.mp hm0
    have h := (mem_filter.mp hpr).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.one_le, by omega⟩, hc, h⟩
  rw [F20.thetaAP, Nat.floor_natCast, poolLog, ← sum_filter, ← sum_sdiff_eq_sub hs]
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  apply Finset.ext; intro p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Sift.pool, primes, Finset.mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨_, hle⟩, hc, hp⟩, hout⟩
    have hd : p ∣ N := by
      by_contra hnd
      exact hout ⟨⟨⟨⟨by omega, hp⟩, by omega, hnd⟩, hle⟩, hc⟩
    exact ⟨⟨hp, hd, by omega⟩, hle, hc⟩
  · rintro ⟨⟨hp, hd, _⟩, hle, hc⟩
    exact ⟨⟨⟨hp.one_le, hle⟩, hc, hp⟩, fun h ↦ h.1.1.2.2 hd⟩

/-- The missing logarithmic mass is bounded uniformly for every modulus. -/
theorem thetaAP_sub_logAP (hmn : m ≤ N-2) (hn : 1 < N) (q : ℕ) :
    0 ≤ F20.thetaAP m q N - poolLog N m q ∧
      F20.thetaAP m q N - poolLog N m q ≤ log N := by
  rw [thetaAP_sub_logAP_eq hmn hn]
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)
  refine ⟨sum_nonneg fun p h ↦ hp p (mem_filter.mp h).1, ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ ↦ hp p h)).trans ?_
  have hne (p : ℕ) (h : p ∈ N.primeFactors) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun _ h ↦ (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod hne, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) (Nat.prod_primeFactors_dvd N))


theorem estimate (hm : m ≤ N-2) (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3)
    (hb : Prefix54.Uniform N) :
    (∑ q ∈ Wider51.slice N, |c q| * |poolLog N m q - (m:ℝ) / q.totient|) ≤
      H N / 10^140 + H N / 10^150 := by
  have h₁ := Prefix54.abs_of_bv hm hn hc hb
  have h₂ := Wider51.combined (c:=c) (s:=Wider51.slice N) hn (filter_subset _ _)
    (fun q hq => hc q (mem_filter.mp hq).1) (fun _ => N) (fun _ => (m:ℝ))
    (fun _ _ => Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  unfold Wider51.slice at *
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm]
  exact (abs_sub_le _ (psiAP m q N) _).trans (add_le_add
    (le_of_eq (abs_sub_comm _ _)) (hh.trans (add_le_add le_rfl hhi)))

end Article169.Pool54
