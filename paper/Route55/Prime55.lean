import Route54.U17
import Route54.U14
import Route54.Four54
import Route52.J12a

/-! The whole set of prime marks is a single disjoint family for the
linear sieve, even when different primes have different levels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Prime55
open Finset Real Sift Thin Kernel53 Ideal53 V20 Ux17
variable {N d q p : ℕ}

theorem count_eq (N d : ℕ) :
    S14.count N d = V04.restricted N ordinary (fun _ => 1) d := by
  rw [S14.count,← sum_boole,V04.restricted,ap,survivors,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : Tables.rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p :=
    Sift.root_iff hp ordinary
  have hle := (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1).le
  simp only [indicator,← h,← Q10.dvd_sub_iff_modEq hle,mul_one]
  split_ifs <;> simp_all

theorem count_zero (hd : d ∉ G19.late N) (ht : d ∈ latePrimes N) : S14.count N d = 0 := by
  have hv : d ∣ N := by
    by_contra hh
    exact hd (mem_filter.mpr ⟨ht,hh⟩)
  have hnc : Nat.gcd N d ≠ 1 := by
    rw [Nat.gcd_eq_right hv]
    exact (F18.mem_late.mp ht).1.ne_one
  rw [count_eq, V04.restricted, S06.ap_eq_zero hnc]

theorem facts (hn : threshold ≤ N) (hd : d ∈ G19.late N) :
    d.Prime ∧ d.Coprime N ∧ separated N d ordinary ∧
    (d:ℝ) < (N:ℝ)^(0.2945:ℝ) := by
  obtain ⟨ht,hnp⟩ := mem_filter.mp hd
  obtain ⟨hp,hlo,hhi⟩ := F18.mem_late.mp ht
  refine ⟨hp,hp.coprime_iff_not_dvd.mpr hnp,?_,Nat.lt_ceil.mp hhi⟩
  intro p h
  rw [R55.small_eq hn] at h
  have hpp := mem_filter.mp (mem_filter.mp h).1
  exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
    (not_lt.mpr (hlo.trans (Nat.le_of_dvd hpp.2.pos hdvd))) (mem_range.mp hpp.1)

theorem coprime (hn : threshold ≤ N) (hd : d ∈ G19.late N)
    (hq : q ∣ modulus (small N ordinary)) : d.Coprime q :=
  Nat.Coprime.of_dvd_right hq (Nat.coprime_prod_right_iff.mpr (facts hn hd).2.2.1)

def pairs (N : ℕ) := G19.late N ×ˢ (modulus (small N ordinary)).divisors

theorem inj (hn : threshold ≤ N) :
    Set.InjOn (fun x : ℕ × ℕ => Nat.lcm x.1 x.2) ↑(pairs N) := by
  rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
  obtain ⟨hd,hq⟩ := mem_product.mp (show (d,q) ∈ pairs N from hx)
  obtain ⟨he,hr⟩ := mem_product.mp (show (e,r) ∈ pairs N from hy)
  have hdq := (Nat.mem_divisors.mp hq).1
  have her := (Nat.mem_divisors.mp hr).1
  change Nat.lcm d q = Nat.lcm e r at h
  rw [(coprime hn hd hdq).lcm_eq_mul,(coprime hn he her).lcm_eq_mul] at h
  have hdv : d ∣ e := (coprime hn hd her).dvd_of_dvd_mul_right
    (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _)
  have de : d = e := ((Nat.dvd_prime (facts hn he).1).mp hdv).resolve_left (facts hn hd).1.ne_one
  change d * q = e * r at h
  rw [← de] at h ⊢
  rw [Nat.eq_of_mul_eq_mul_left (facts hn hd).1.pos h]

def admissible (N : ℕ) (D : ℕ → ℝ) :=
  ∀ d ∈ G19.late N, (d:ℝ) * Kernel53.level N ordinary (D d) ≤ (N:ℝ)^(0.499899:ℝ)

theorem admissible_fixed (hn : threshold ≤ N) :
    admissible N (fun _ => (N:ℝ)^(0.20539:ℝ)) := by
  intro d hd
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  rw [Kernel53.level, Core53.z, max_eq_right
    (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : ordinary ≤ 0.20539))]
  refine (mul_le_mul_of_nonneg_right (facts hn hd).2.2.2.le (by positivity)).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)

end Article169.Prime55
