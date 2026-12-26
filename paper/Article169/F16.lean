import Article169.Thin

/-! A six-factorial correction to the lower prime moment and its density bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.F16
open Finset Real Window

private def test (p : ℕ) : Bool :=
  if p ≤ 44 then decide p.Prime else (List.range 43).all fun d => p % (d+2) != 0

private theorem test_iff {p : ℕ} (h : p < 2001) : test p = true ↔ p.Prime := by
  unfold test
  split
  · simp
  · rename_i hp
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne]
    constructor
    · intro ha
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs => ?_⟩
      have hu : p.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      simpa only [Nat.sub_add_cancel hm] using ha (m-2) (by omega)
    · intro ha d hd hdiv
      exact (Nat.prime_def_lt'.mp ha).2 (d+2) (by omega) (by omega)
        (Nat.dvd_iff_mod_eq_zero.mpr hdiv)

private def front := (List.range 2001).filter test
private def odd := front.filter fun p => decide (p ≠ 2)

private def upper (p : ℕ) : ℚ := (((Nat.log 2 (p^512)) + 1 : ℕ) : ℚ) * (693148/1000000) / 512

private theorem log_upper {p : ℕ} (hp : p.Prime) : log p ≤ (upper p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p^512)
  have hl := log_lt_log (by positivity : (0 : ℝ) < (p : ℝ)^512)
    (show (p : ℝ)^512 < 2^((Nat.log 2 (p^512)) + 1) by exact_mod_cast h)
  rw [log_pow, log_pow, Nat.cast_ofNat] at hl
  have h2 : log 2 ≤ 693148/1000000 := by linarith only [log_two_lt_d9]
  unfold upper
  push_cast at hl ⊢
  linarith only [hl, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (Nat.log 2 (p^512)) + 1)]

private theorem sum_cert :
    (front.map fun p => upper p / ((p : ℚ)-1)).sum ≤ (7051/1000 : ℚ) := by decide +kernel

private theorem prod_cert :
    (odd.map fun p => 1 - 1 / ((p : ℚ)-1)).prod ≤ (97277/1000000 : ℚ) := by decide +kernel

/-- Dyadic upper bounds for the logarithms and an exact rational product. -/
theorem initial :
    Window.B 2000 ≤ 7.051 ∧ Q11.density ((2000 : ℕ).primesLE.erase 2) ≤ 0.097277 := by
  have hf : (2000 : ℕ).primesLE = front.toFinset := by
    ext p
    simp only [Nat.mem_primesLE,front,List.mem_toFinset,List.mem_filter,List.mem_range]
    exact ⟨fun ⟨h,hp⟩ => ⟨by omega, (test_iff (by omega)).mpr hp⟩,
      fun ⟨h,hp⟩ => ⟨by omega, (test_iff h).mp hp⟩⟩
  have ho : (2000 : ℕ).primesLE.erase 2 = odd.toFinset := by
    ext p
    simp [hf, odd, and_comm]
  have hnd : front.Nodup := (List.nodup_range).filter _
  constructor
  · unfold Window.B
    calc
      _ ≤ ∑ p ∈ (2000 : ℕ).primesLE, (upper p : ℝ) / ((p : ℝ)-1) := by
        refine sum_le_sum fun p hp => ?_
        have hpr := Nat.prime_of_mem_primesLE hp
        exact div_le_div_of_nonneg_right (log_upper hpr)
          (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))
      _ ≤ _ := by
        rw [hf, List.sum_toFinset _ hnd]
        have h := (Rat.cast_le (K := ℝ)).mpr sum_cert
        rw [Rat.cast_list_sum, List.map_map] at h
        norm_num only [Function.comp_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
          Rat.cast_one, Rat.cast_ofNat] at h
        exact h.trans (by norm_num)
  · rw [Q11.density, ho, List.prod_toFinset _ (show odd.Nodup from hnd.filter _)]
    have h := (Rat.cast_le (K := ℝ)).mpr prod_cert
    rw [Rat.cast_list_prod, List.map_map] at h
    norm_num only [Function.comp_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat] at h
    exact h.trans (by norm_num)

private def L (n k : ℕ) := log ((10*n/k).factorial : ℝ)

/-- A periodic inequality for the quotients in Legendre's formula. -/
private theorem step (q : ℕ) :
    7*(q/60) + 3*(q/15) + 2*(q/12) + 10*(q/10) ≤ q + 7*(q/30) + 5*(q/20) := by
  have h : ∀ r : Fin 60, 7*(r.val/60) + 3*(r.val/15) + 2*(r.val/12) + 10*(r.val/10)
      ≤ r.val + 7*(r.val/30) + 5*(r.val/20) := by decide +kernel
  have := h ⟨q%60, Nat.mod_lt _ (by decide)⟩
  dsimp only at this
  omega

private theorem expand (n k : ℕ) (hk : 10 ≤ k) :
    L n k = ∑ p ∈ n.primesLE, (((10*n/k).factorial.factorization p : ℕ) : ℝ) * log p := by
  let m := 10*n/k
  have hm : m ≤ n := Nat.div_le_of_le_mul (by simpa [mul_comm] using Nat.mul_le_mul_right n hk)
  have he : ∏ p ∈ n.primesLE, p ^ m.factorial.factorization p = m.factorial := by
    have hsub : m.factorial.primeFactors ⊆ n.primesLE := by
      intro p hp
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(hpr.dvd_factorial.mp hd).trans hm, hpr⟩
    refine (prod_subset hsub ?_).symm.trans
      (Nat.prod_primeFactors_pow_factorization m.factorial_ne_zero).symm
    intro p hp h
    have hpr := Nat.prime_of_mem_primesLE hp
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h
      (Nat.mem_primeFactors.mpr ⟨hpr, hd, m.factorial_ne_zero⟩)), pow_zero]
  have hprod : (m.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ)^m.factorial.factorization p := by
    exact_mod_cast he.symm
  change log (m.factorial : ℝ) = _
  rw [hprod, log_prod]
  · simp only [log_pow, m]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)

private theorem legendre (n p : ℕ) (hp : p.Prime) :
    7 * ((10*n/60).factorial.factorization p : ℝ) +
      3 * ((10*n/15).factorial.factorization p : ℝ) +
      2 * ((10*n/12).factorial.factorization p : ℝ) +
      10 * ((10*n/10).factorial.factorization p : ℝ) ≤
    10 * (n : ℝ) / (p-1) + 7 * ((10*n/30).factorial.factorization p : ℝ) +
      5 * ((10*n/20).factorial.factorization p : ℝ) := by
  have h := sum_le_sum (s := Ico 1 (Nat.log p (10*n) + 1)) fun i _ => step (10*n/p^i)
  have he (k : ℕ) : ∑ i ∈ Ico 1 (Nat.log p (10*n) + 1), 10*n/p^i/k =
      (10*n/k).factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.div_le_self (10*n) k)))]
    exact sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k]
  simp only [sum_add_distrib, ← mul_sum, he, ← Nat.factorization_factorial hp
    (Nat.lt_succ_self (Nat.log p (10*n)))] at h
  have hb : ((10*n).factorial.factorization p : ℝ) ≤ 10 * (n : ℝ) / (p-1) := by
    have u := (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorization_factorial_le_div_pred hp (10*n))).trans
      Nat.cast_div_le
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.one_le, Nat.cast_one] at u
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  linarith only [h', hb]

private theorem weighted_sum (n : ℕ) :
    7*L n 60 + 3*L n 15 + 2*L n 12 + 10*L n 10 ≤
      10*(n : ℝ)*Window.B n + 7*L n 30 + 5*L n 20 := by
  rw [expand n 60 (by decide), expand n 15 (by decide), expand n 12 (by decide),
    expand n 10 (by decide), expand n 30 (by decide), expand n 20 (by decide), Window.B]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE hp
  have h := mul_le_mul_of_nonneg_right (legendre n p hpr)
    (log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p))
  simp only [add_mul, mul_assoc, div_mul_eq_mul_div, mul_div_assoc] at h ⊢
  exact h

private theorem logs (n k : ℕ) (hk : 10 ≤ k) (hn : k ≤ 10*n) :
    let x := 10*(n:ℝ)/k
    x * (log n + log 10 - log k) - x - log n + 1 ≤ L n k ∧
    L n k ≤ x * (log n + log 10 - log k) - x + log n + 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) := by linarith
  have hx : 1 ≤ 10*(n:ℝ)/k := (one_le_div ha).mpr (by exact_mod_cast hn)
  have hlog := log_le_log (by linarith : (0 : ℝ) < 10*n/k)
    (show 10*(n:ℝ)/k ≤ n from (div_le_iff₀ ha).mpr (by nlinarith))
  have h₁ := le_sum_log hx
  have h₂ := sum_log_le hx
  rw [sum_log_eq_log_factorial, ← Nat.cast_ofNat (n := 10), ← Nat.cast_mul,
    Nat.floor_div_natCast, Nat.floor_natCast] at h₁ h₂
  push_cast at h₁ h₂
  rw [log_div (by positivity) ha.ne', log_mul (by norm_num) hp.ne'] at h₁ h₂ hlog
  unfold L
  dsimp only
  constructor <;> linarith only [h₁,h₂,hlog]

private theorem coeff :
    (6.54 : ℝ) ≤ 10*log 2 - 15*log 3 + 10*log 5 := by
  have a := log_le_sub_one_of_pos (show (0:ℝ) < (3:ℝ)^12 / (2:ℝ)^19 by positivity)
  have b := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)^65 / (5:ℝ)^28 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at a b
  norm_num at a b
  linarith only [a,b,log_two_gt_d9,log_two_lt_d9]

/-- Six scaled factorials improve the additive error beyond the prefix. -/
theorem lower {n : ℕ} (hn : 2000 ≤ n) : log n - 0.901 ≤ Window.B n := by
  have hN : (2000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hsmall : log n ≤ 0.004 * n := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < n / 1024 by positivity)
    rw [log_div hp.ne' (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, log_pow] at h
    norm_num at h
    linarith only [h, hN, log_two_lt_d9]
  have a := (logs n 60 (by decide) (by omega)).1
  have b := (logs n 15 (by decide) (by omega)).1
  have c := (logs n 12 (by decide) (by omega)).1
  have d := le_sum_log_nat n
  rw [sum_log_eq_log_factorial, show log (n.factorial : ℝ) = L n 10 by
    simp [L]] at d
  have e := (logs n 30 (by decide) (by omega)).2
  have f := (logs n 20 (by decide) (by omega)).2
  have l10 : log 10 = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l12 : log 12 = log 2 + log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]; norm_num
  have l15 : log 15 = log 3 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l20 : log 20 = log 2 + log 10 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l30 : log 30 = log 3 + log 10 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have l60 : log 60 = log 2 + log 30 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  simp only [Nat.cast_ofNat, l60,l30,l20,l15,l12,l10] at a b c e f
  apply le_of_mul_le_mul_left _ hp
  linarith only [a,b,c,d,e,f,weighted_sum n, hsmall,mul_le_mul_of_nonneg_left coeff hp.le,hp]

/-- The upper half of the weighted window argument with the improved shift. -/
theorem weighted {n : ℕ} (hn : 2000 ≤ n) :
    Q11.density (n.primesLE.erase 2) * (Window.B n + 0.901) ≤
      0.097277 * (7.051 + 0.901) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 0 ≤ log ((2000 : ℕ) : ℝ) := log_nonneg (by norm_num)
    exact mul_le_mul initial.2 (add_le_add_left initial.1 _)
      (h.trans (sub_le_iff_le_add.mp (lower le_rfl))) (by norm_num)
  | succ m hm ih =>
    by_cases hp : (m+1).Prime
    · have he : (m+1).primesLE = insert (m+1) m.primesLE := by
        ext p
        simp only [Nat.mem_primesLE, mem_insert]
        rcases eq_or_ne p (m+1) with h|h
        · simp [h,hp]
        · grind
      have hout : m+1 ∉ m.primesLE := fun h => by
        have := Nat.le_of_mem_primesLE h
        omega
      have hB : Window.B (m+1) =
          log ((m+1:ℕ):ℝ) / (((m+1:ℕ):ℝ)-1) + Window.B m := by
        unfold Window.B
        rw [he, sum_insert hout]
      have hD : Q11.density ((m+1).primesLE.erase 2) =
          (1 - 1/(((m+1:ℕ):ℝ)-1)) * Q11.density (m.primesLE.erase 2) := by
        rw [he, erase_insert_of_ne (by omega : m+1 ≠ 2), Q11.density, Q11.density,
          prod_insert (fun h => hout (mem_of_mem_erase h))]
      have hpos : 0 < ((m+1:ℕ):ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      have h := lower (show 2000 ≤ m+1 by omega)
      have step : (1 - 1/(((m+1:ℕ):ℝ)-1)) * (Window.B (m+1)+0.901) ≤
          Window.B m + 0.901 := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
        linarith only [hB, div_le_div_of_nonneg_right (sub_le_iff_le_add.mp h) hpos.le]
      rw [hD, mul_comm _ (Q11.density _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left step (Q11.density_nonneg _ fun _ h =>
        Nat.prime_of_mem_primesLE (mem_of_mem_erase h))).trans ih
    · have he : (m+1).primesLE = m.primesLE := by
        ext p
        simp only [Nat.mem_primesLE]
        grind
      simpa only [Window.B, he] using ih

/-- Odd-prime density for a strict cutoff at any admissible logarithmic scale. -/
theorem density_bound {N z : ℕ} (hn : threshold ≤ N) (hz : 3 ≤ z)
    (hl : 0.01 * log N ≤ log z) :
    Q11.density ((primes z).erase 2) * log z ≤ 0.774 := by
  let m := z - 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hzm : (z : ℝ) ≤ 2 * m := by exact_mod_cast (show z ≤ 2 * m by unfold m; omega)
  have hlog := log_le_log (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < z) hzm
  rw [log_mul (by norm_num) hm.ne'] at hlog
  have hml : 0.9999 * log z ≤ log m := by
    linarith only [hl, Sector.at_tower hn, hlog, log_two_lt_d9]
  have h2000 : 2000 ≤ m := by
    exact_mod_cast (show (2000 : ℝ) ≤ m by
      linarith only [hl, Sector.at_tower hn, hml, log_le_sub_one_of_pos hm])
  have hd := Q11.density_nonneg (m.primesLE.erase 2) fun _ h =>
    Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  rw [show primes z = m.primesLE from Nat.primesBelow_eq_primesLE_sub_one z]
  linarith only [weighted h2000, mul_le_mul_of_nonneg_left
    (hml.trans (sub_le_iff_le_add.mp (lower h2000))) hd]

/-- Transfer to the ambient logarithm at any slope at least one percent. -/
theorem density_bound_div {N z : ℕ} {b : ℝ} (hn : threshold ≤ N) (hz : 3 ≤ z)
    (hb : 0.01 ≤ b) (hl : b * log N ≤ log z) :
    Q11.density ((primes z).erase 2) * log N ≤ 0.774 / b := by
  have hN : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  have hd := Q11.density_nonneg ((primes z).erase 2) fun _ h =>
    (mem_filter.mp (mem_of_mem_erase h)).2
  rw [le_div_iff₀ (by linarith only [hb]), mul_assoc, mul_comm (log N) b]
  exact (mul_le_mul_of_nonneg_left hl hd).trans
    (density_bound hn hz ((mul_le_mul_of_nonneg_right hb hN).trans hl))

end Article169.F16
