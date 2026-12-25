import RawFourier59
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! The last row is a genuine Ramanujan exponential sum, not a bound
postulated for the primes of bad reduction. This file includes its joint
estimate with the character means from RawFourier59. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
open Finset
open scoped Classical
namespace GoldbachBelowTwo.Hydra051.RawPacket59
open RawLocal59 RawFourier59
variable {p k : ℕ} [NeZero p] [NeZero k]

lemma all_sum (m : ℕ) : (∑ n ∈ range (p*k), (phase p k m)^n) =
    if p*k ∣ m then (↑(p*k):ℂ) else 0 := by
  have h : phase p k m = 1 ↔ p*k ∣ m := by
    unfold phase
    rw [← (ZMod.stdAddChar (N := p*k)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff, neg_eq_zero, ZMod.natCast_eq_zero_iff]
  split
  · next he => rw [h.mpr he]; simp
  · next he =>
    have nz : phase p k m - 1 ≠ 0 := sub_ne_zero.mpr (mt h.mp he)
    apply (mul_eq_zero.mp _).resolve_right nz
    rw [geom_sum_mul, phase, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, sub_self]

/-- The coprimality test is p ∤ n since the denominator is p^(e+1). -/
def ram (p e m : ℕ) [NeZero p] : ℂ :=
  ∑ n ∈ range (p*p^e), if p ∣ n then 0 else (phase p (p^e) m)^n

lemma remove (z : ℂ) (l : ℕ) :
    (∑ n ∈ range (p*l), if p ∣ n then z^n else 0) = ∑ j ∈ range l, (z^p)^j := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) (NeZero.pos p)),
        dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  · intro i hi
    obtain ⟨hi, j, rfl⟩ := mem_filter.mp hi
    exact ⟨j, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hi)), rfl⟩
  · exact fun j _ => (pow_mul _ _ _).symm

theorem ram_eq (hp : p.Prime) {m : ℕ} (hm : 0 < m) (e : ℕ) :
    ram p e m = (if e+1 ≤ m.factorization p then (p:ℂ)^(e+1) else 0) -
      (if e ≤ m.factorization p then (p:ℂ)^e else 0) := by
  have he : ram p e m = (∑ n ∈ range (p*p^e), phase p (p^e) m ^ n) -
      ∑ n ∈ range (p*p^e), if p ∣ n then phase p (p^e) m ^ n else 0 := by
    rw [ram, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [he, remove, geometric, all_sum]
  simp only [← pow_succ', hp.pow_dvd_iff_le_factorization hm.ne', Nat.cast_pow]

/-- Local polynomial at any unit phase z (the phase need not be independent
of characters at other primes). Its displayed range includes the last term. -/
def packet (p a m : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  ∑ j ∈ range (m.factorization p + 2 - a), ram p (a-1+j) m * (z / p)^j

lemma tail {a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m) (j : ℕ)
    (hj : m.factorization p + 2 - a ≤ j) : ram p (a-1+j) m = 0 := by
  rw [ram_eq hp hm, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

lemma term_le {a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m) (j : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖ram p (a-1+j) m * (z / p)^j‖ ≤ (p:ℝ)^a := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [norm_mul, norm_pow, norm_div, hz, Complex.norm_natCast, div_pow, one_pow,
    ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), ← pow_add, ram_eq hp hm]
  set e := a-1+j
  have h : a+j = e+1 := by omega
  rw [h]
  have le : (p:ℝ)^e ≤ (p:ℝ)^(e+1) := by
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
  split_ifs with h1 h2 h3
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr le)]
    exact sub_le_self _ (by positivity)
  · omega
  · rw [zero_sub, norm_neg, norm_pow, Complex.norm_natCast]; exact le
  · rw [sub_zero, norm_zero]; positivity

lemma packet_bound {a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖packet p a m z‖^2 ≤ (lastRow p a (m.factorization p):ℝ) := by
  set h := m.factorization p
  unfold lastRow packet
  by_cases hl : h+1 < a
  · rw [ite_eq_left hl, show h+2-a = 0 by omega]; simp
  rw [ite_eq_right hl]
  by_cases hb : h+1 = a
  · rw [ite_eq_left hb, show h+2-a = 1 by omega, sum_range_one, add_zero, ram_eq hp hm,
      ite_eq_right (by omega), ite_eq_left (by omega), zero_sub, pow_zero, mul_one, norm_neg,
      norm_pow, Complex.norm_natCast, Nat.cast_pow, Nat.mul_comm, pow_mul]
  rw [ite_eq_right hb, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.mul_comm 2 a, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let n := h-a+1
  have hlen : h+2-a = n+1 := by omega
  rw [hlen, sum_range_succ]
  have hram : ram p (a-1+n) m = -(p:ℂ)^h := by
    rw [ram_eq hp hm, show a-1+n = h by omega, ite_eq_right (by omega), ite_eq_left (by omega), zero_sub]
  have hlast : ‖ram p (a-1+n) m * (z / p)^n‖ = (p:ℝ)^(a-1) := by
    have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [hram, norm_mul, norm_neg, norm_pow, Complex.norm_natCast, norm_pow, norm_div, hz,
      Complex.norm_natCast, div_pow, one_pow, ← mul_div_assoc, mul_one, div_eq_iff (by positivity),
      ← pow_add, show a-1+n = h by omega]
  refine (norm_add_le _ _).trans ?_
  rw [hlast]
  have hr (j : ℕ) (hj : j ∈ range n) :
      ‖ram p (a-1+j) m * (z / p)^j‖ = (p:ℝ)^a - (p:ℝ)^(a-1) := by
    have hn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hj' := mem_range.mp hj
    have le : (p:ℝ)^(a-1+j) ≤ (p:ℝ)^(a-1+j+1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
    rw [ram_eq hp hm, ite_eq_left (by omega), ite_eq_left (by omega), norm_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr le), norm_pow, norm_div, hz,
      Complex.norm_real, Real.norm_of_nonneg hn.le, div_pow, one_pow, ← mul_div_assoc, mul_one,
      div_eq_iff (by positivity), sub_mul, ← pow_add, ← pow_add, show a-1+j+1 = a+j by omega]
  refine (add_le_add_left (norm_sum_le _ _) _).trans ?_
  rw [sum_congr rfl hr, sum_const, card_range, nsmul_eq_mul, mul_sub]
  change (n:ℝ) * (p:ℝ)^a - n * (p:ℝ)^(a-1) + (p:ℝ)^(a-1) ≤ (n:ℝ) * (p:ℝ)^a
  rw [← le_sub_iff_add_le]
  exact sub_le_sub_left (le_mul_of_one_le_left (by positivity) (by exact_mod_cast show 1 ≤ n by omega)) _

#print axioms ram_eq
#print axioms tail
#print axioms packet_bound
end GoldbachBelowTwo.Hydra051.RawPacket59
