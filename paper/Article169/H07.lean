import Article169.Weighted
import Article169.G20

/-! Truncation of signed progression coefficients and a finite second moment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.H07
open Finset Real Weighted
open ArithmeticFunction hiding log id

variable {N d q : ℕ} {w : Finset ℕ → ℝ}

def error (N q : ℕ) := |F20.psiAP (x N) q N - x N / (q.totient : ℝ)|

def second (N d : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ q ∈ coprime N d, coeff N d w q ^ 2 * error N q

/-- The endpoint N - 2 excludes zero in the injection n ↦ N - n into multiples of q. -/
theorem psiAP_le (hn : 1 ≤ N) (q : ℕ) :
    F20.psiAP (x N) q N ≤ (N : ℝ) / q * log N := by
  let s := (Icc 1 (N - 2)).filter fun n ↦ n ≡ N [MOD q]
  have hc : s.card ≤ N / q := by
    have sub : s.card ≤ ((range N.succ).filter fun n ↦ n ≠ 0 ∧ q ∣ n).card := by
      apply card_le_card_of_injOn (fun n ↦ N - n)
      · intro n h
        obtain ⟨hn', he⟩ := mem_filter.mp h
        have hi := mem_Icc.mp hn'
        change N - n ∈ (range N.succ).filter (fun k ↦ k ≠ 0 ∧ q ∣ k)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega,
          (Q10.dvd_sub_iff_modEq (by omega : n ≤ N)).mpr he⟩
      · intro n h m h' he
        have h1 := mem_Icc.mp (mem_filter.mp h).1
        have h2 := mem_Icc.mp (mem_filter.mp h').1
        change N - n = N - m at he
        omega
    rwa [Nat.card_multiples'] at sub
  rw [F20.psiAP, x, Nat.floor_natCast]
  refine le_trans (b := ∑ _ ∈ s, log N) (sum_le_sum fun n h ↦ ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast h1)
      (Nat.cast_le.mpr (h2.trans (Nat.sub_le _ _))))
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans Nat.cast_div_le)
      (log_nonneg (by exact_mod_cast hn))

/-- Each divisor has totient at most that of the modulus. -/
theorem totient_bound (hq : 0 < q) : (q : ℝ) / q.totient ≤ tau q := by
  have ht := Nat.totient_pos.mpr hq
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ r ∈ q.divisors, r.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun _ hr ↦
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))
      _ = _ := by simp
  rw [div_le_iff₀ (by positivity), tau]
  exact_mod_cast h

theorem error_le (hn : 1 ≤ N) (hq : 0 < q) :
    error N q ≤ (N : ℝ) / q * (log N + tau q) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hm : x N / (q.totient : ℝ) ≤ (N : ℝ) / q * tau q := by
    calc
      _ ≤ (N : ℝ) / q.totient := div_le_div_of_nonneg_right hx (by positivity)
      _ = (N : ℝ) / q * ((q : ℝ) / q.totient) := by rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (totient_bound hq) (by positivity)
  have hψ : 0 ≤ F20.psiAP (x N) q N := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  unfold error
  rw [mul_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hψ, abs_of_nonneg (by unfold x; positivity)]
  exact add_le_add (psiAP_le hn q) hm

/-- Below the cutoff use the uniform bound, above it use the second moment. -/
theorem psiErr_split (N d : ℕ) (w : Finset ℕ → ℝ) {L : ℝ} (hL : 0 < L) :
    |psiErr N d w| ≤ L * (∑ q ∈ coprime N d, error N q) + 1 / L * second N d w := by
  unfold psiErr second
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [abs_mul, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases le_total |coeff N d w q| L with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le hL.le ?_
  rw [one_div, le_inv_mul_iff₀ hL, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem moment (hn : 1 ≤ N) (hd : smallLevel N d) (k : ℕ) :
    (∑ q ∈ coprime N d, tau q ^ k / q) ≤ (1 + log N) ^ (2^k : ℕ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hD : G12.level N d ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hd.trans ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.498 : ℝ) ≤ 1)).trans_eq
      (rpow_one _))
  have hs : coprime N d ⊆ Icc 1 N := (filter_subset _ _).trans (Icc_subset_Icc le_rfl hD)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by unfold tau; positivity)).trans
    (G20.divisor_moment N k)

/-- Separate the sixth and seventh divisor moments to save a power of the logarithm. -/
theorem second_le (hn : 1 ≤ N) (hd : smallLevel N d)
    (hc : ∀ q ∈ coprime N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    second N d w ≤ 2592 * N * (1 + log N)^128 := by
  have hl := log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ N)
  have h6 : log N * (1 + log N) ^ (2^6 : ℕ) ≤ (1 + log N)^128 := by
    calc
      _ ≤ (1 + log N) ^ 65 := by
        rw [show 65 = (2^6 : ℕ) + 1 by decide, pow_succ (1 + log N) (2^6), mul_comm (log N)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ 1296 * (N : ℝ) *
        (log N * (∑ q ∈ coprime N d, tau q ^ 6 / q) +
          ∑ q ∈ coprime N d, tau q ^ 7 / q) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have ht : 0 ≤ tau q := by unfold tau; positivity
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hc q hq) 2
      rw [sq_abs] at hsq
      refine (mul_le_mul hsq (error_le hn (mem_Icc.mp (mem_filter.mp hq).1).1)
        (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ 1296 * (N : ℝ) * ((1 + log N)^128 + (1 + log N)^128) :=
      mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left (moment hn hd 6) hl).trans h6) (moment hn hd 7))
        (by positivity)
    _ = _ := by
      generalize (1 + log N)^128 = y
      ring

theorem psiErr_log_split (hn : 1 < N) (d : ℕ) (w : Finset ℕ → ℝ) (B : ℕ) :
    |psiErr N d w| ≤ (log N)^B * (∑ q ∈ coprime N d, error N q) +
      1 / (log N)^B * second N d w :=
  psiErr_split N d w (pow_pos (log_pos (by exact_mod_cast hn)) _)

/-- A finite transfer with no prime-distribution assumption in the second term. -/
theorem psiErr_le (hn : 1 < N) (hd : smallLevel N d)
    (hc : ∀ q ∈ coprime N d, |coeff N d w q| ≤ 36 * tau q ^ 3) (B : ℕ) :
    |psiErr N d w| ≤ (log N)^B * (∑ q ∈ coprime N d, error N q) +
      1 / (log N)^B * (2592 * N * (1 + log N)^128) := by
  have hl := log_pos (by exact_mod_cast hn : (1 : ℝ) < N)
  exact (psiErr_log_split hn d w B).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (second_le hn.le hd hc) (by positivity)))

/-- Maximum over integer endpoints through N and reduced residues modulo q. -/
def bvMax (N q : ℕ) : ℝ :=
  let pairs := range (N + 1) ×ˢ ((range q).filter fun a ↦ q.Coprime a)
  let errors := pairs.image fun u ↦
    |F20.psiAP (u.1 : ℝ) q u.2 - (u.1 : ℝ) / (q.totient : ℝ)|
  (insert 0 errors).max' ⟨0, mem_insert_self _ _⟩

theorem error_le_bvMax (hq : 0 < q) (hc : q.Coprime N) : error N q ≤ bvMax N q := by
  have hr : q.Coprime (N % q) :=
    Nat.Coprime.symm ((Nat.mod_modEq N q).gcd_eq.trans hc.symm)
  have he : F20.psiAP (x N) q (N % q) = F20.psiAP (x N) q N := by
    unfold F20.psiAP
    refine sum_congr (filter_congr fun _ _ ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨fun h ↦ h.trans (Nat.mod_modEq N q), fun h ↦ h.trans (Nat.mod_modEq N q).symm⟩
  apply le_max'
  refine mem_insert_of_mem (mem_image.mpr ⟨(N - 2, N % q), mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), hr⟩⟩, ?_⟩)
  change |F20.psiAP (x N) q (N % q) - x N / (q.totient : ℝ)| = _
  rw [he]
  rfl

/-- Only the unweighted sum of maximal errors now requires a distribution estimate. -/
theorem psiErr_le_bv (hn : 1 < N) (hd : smallLevel N d)
    (hc : ∀ q ∈ coprime N d, |coeff N d w q| ≤ 36 * tau q ^ 3) (B : ℕ) :
    |psiErr N d w| ≤ (log N)^B * (∑ q ∈ interval N d, bvMax N q) +
      1 / (log N)^B * (2592 * N * (1 + log N)^128) := by
  have hl := log_pos (by exact_mod_cast hn : (1 : ℝ) < N)
  refine (psiErr_le hn hd hc B).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  rw [coprime, sum_filter]
  refine sum_le_sum fun q hq ↦ ?_
  split
  · exact error_le_bvMax (mem_Icc.mp hq).1 ‹q.Coprime N›
  · exact le_max' _ _ (mem_insert_self _ _)

end Article169.H07
