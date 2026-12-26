import Article169.Weighted

/-! A pointwise progression error bound at the strict endpoint N - 2. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.H08
open Finset Real Weighted
open ArithmeticFunction hiding log id

variable {N q : ℕ}

/-- For each divisor d of q, the totient of d divides the totient of q. -/
theorem div_totient_le_tau (hq : 1 ≤ q) : (q : ℝ) / q.totient ≤ tau q := by
  have hp : 0 < q.totient := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp : 0 < (q.totient : ℝ)), tau]
  exact_mod_cast h

/-- The quotient (N - n) / q is positive, so the count needs no endpoint correction. -/
theorem card_ap_le (N : ℕ) (hq : 1 ≤ q) :
    ((Icc 1 (N-2)).filter fun n => n ≡ N [MOD q]).card ≤ N / q := by
  let s := (Icc 1 (N-2)).filter fun n => n ≡ N [MOD q]
  have recover (n : ℕ) (hn : n ∈ s) : n < N ∧ (N-n) / q * q = N-n := by
    obtain ⟨hi, hm⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    have hlt : n < N := by omega
    exact ⟨hlt, Nat.div_mul_cancel ((Q10.dvd_sub_iff_modEq hlt.le).mpr hm)⟩
  calc
    s.card ≤ (Ioc 0 (N / q)).card := by
      apply card_le_card_of_injOn (fun n => (N-n) / q)
      · intro n hn
        obtain ⟨hlt, he⟩ := recover n hn
        refine mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hq).mpr (he.le.trans (Nat.sub_le N n))⟩
        apply Nat.pos_of_ne_zero
        intro hz
        change (N-n) / q = 0 at hz
        rw [hz, zero_mul] at he
        exact (Nat.sub_pos_of_lt hlt).ne he
      · intro n hn m hm h
        obtain ⟨hn', en⟩ := recover n hn
        obtain ⟨hm', em⟩ := recover m hm
        have he := en.symm.trans ((congrArg (· * q) h).trans em)
        omega
    _ = N / q := by rw [Nat.card_Ioc, Nat.sub_zero]

theorem psiAP_le (hn : 1 < N) (hq : 1 ≤ q) :
    F20.psiAP (x N) q N ≤ log N * ((N : ℝ) / q) := by
  rw [F20.psiAP, x, Nat.floor_natCast, mul_comm]
  let s := (Icc 1 (N-2)).filter fun n => n ≡ N [MOD q]
  have hc : (s.card : ℝ) ≤ (N : ℝ) / q := by
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < q from hq) : (0 : ℝ) < q)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hq).mp (card_ap_le N hq)
  refine le_trans (b := ∑ _ ∈ s, log N) (sum_le_sum fun n h => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact vonMangoldt_le_log.trans (log_le_log
      (by exact_mod_cast (show 0 < n from h1)) (by exact_mod_cast h2.trans (Nat.sub_le N 2)))
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (log_nonneg (by exact_mod_cast hn.le))

/-- This estimate also holds above N and for non-coprime moduli. -/
theorem psiAP_error_sharp (hn : 1 < N) (hq : 1 ≤ q) :
    |F20.psiAP (x N) q N - x N / q.totient| ≤
      (1 + log N) * tau q * ((N : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hL : 0 ≤ log N := log_nonneg (by exact_mod_cast hn.le)
  have ht : 1 ≤ tau q :=
    (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq) : 0 < (q.totient : ℝ))).mpr
      (Nat.cast_le.mpr (Nat.totient_le q)) |>.trans (div_totient_le_tau hq)
  have hm : x N / q.totient ≤ tau q * ((N : ℝ) / q) := by
    calc
      _ ≤ (N : ℝ) / q.totient := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le N 2)) (Nat.cast_nonneg _)
      _ = ((q : ℝ) / q.totient) * ((N : ℝ) / q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_totient_le_tau hq) (by positivity)
  have hp : 0 ≤ F20.psiAP (x N) q N := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hx : 0 ≤ x N / q.totient := by unfold x; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hp, abs_of_nonneg hx, add_mul, one_mul, add_mul, add_comm (tau q * _)]
  exact add_le_add ((psiAP_le hn hq).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hL ht) (by positivity))) hm

theorem psiAP_error_le (hn : 1 < N) (hq : 1 ≤ q) (hqn : q ≤ N) :
    |F20.psiAP (x N) q N - x N / q.totient| ≤
      3 * (1 + log N) * tau q * ((N : ℝ) / q) := by
  have hL : 0 ≤ log N := log_nonneg (by exact_mod_cast hn.le)
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  have hr : 1 ≤ (N : ℝ) / q :=
    (one_le_div (by exact_mod_cast (show 0 < q from hq) : (0 : ℝ) < q)).mpr (Nat.cast_le.mpr hqn)
  exact (psiAP_error_sharp hn hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) ht)
    (zero_le_one.trans hr))

end Article169.H08
