import Article169.Truncation

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
namespace Article169.Q13
open Article169.Tables

private theorem endpoints : ∀ i ∈ Finset.range 24,
    edges.getD (i + 1) 0 ≤ (1647 : ℚ) / 4000 := by
  decide +kernel

private theorem high_ratio (N m : ℕ) (hN : 4 ≤ N) (h : Sector.high m N)
    (p : ℕ) (hp : p ∈ m.primeFactors) :
    (1647 : ℝ) / 4000 < Real.log p / Real.log N := by
  obtain ⟨r, q, hr, hq, hrq, rfl, _, hlog⟩ := h
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hrp : r ≤ p := by
    rcases hp'.dvd_mul.mp hd with hd | hd
    · exact ((Nat.prime_dvd_prime_iff_eq hp' hr).mp hd).symm.le
    · exact hrq.trans ((Nat.prime_dvd_prime_iff_eq hp' hq).mp hd).symm.le
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply (lt_div_iff₀ hpos).mpr
  rw [show (1647 : ℝ) / 4000 = 0.41175 by norm_num]
  exact hlog.trans_le (Real.log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hrp))

theorem high_level (N m : ℕ) (hN : 4 ≤ N) (h : Sector.high m N)
    (p : ℕ) (hp : p ∈ m.primeFactors) : level N p = 24 := by
  unfold level
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro i hi
  have he : ((edges.getD (i + 1) 0 : ℚ) : ℝ) ≤ (1647 : ℝ) / 4000 := by
    have hb := (Rat.cast_le (K := ℝ)).mpr (endpoints i hi)
    push_cast at hb
    exact hb
  exact he.trans (high_ratio N m hN h p hp).le

theorem high_rough (N m : ℕ) (hN : 4 ≤ N) (h : Sector.high m N) : rough N m := by
  constructor
  · obtain ⟨r, q, hr, hq, _, rfl, _⟩ := h
    exact one_lt_mul_of_lt_of_le hr.one_lt hq.one_lt.le
  · intro p hp
    exact le_trans (by norm_num : (100 : ℝ) / 1149 ≤ 1647 / 4000)
      (high_ratio N m hN h p hp).le

theorem full (N m : ℕ) (hN : 4 ≤ N) (h : Sector.high m N) : W N m = 18 := by
  rw [W, ite_eq_left (high_rough N m hN h)]
  have hl := high_level N m hN h
  obtain ⟨r, q, hr, hq, hrq, rfl, _⟩ := h
  have hf : (r * q).primeFactorsList = [r, q] := by
    have hp := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
    rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq] at hp
    exact hp.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise (by simp [hrq])
  simp only [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf] at hl
  have lr := hl r (by simp)
  have lq := hl q (by simp)
  have hm : marks N (r * q) = [24] ∨ marks N (r * q) = [24, 24] := by
    unfold marks
    rw [hf]
    by_cases he : r = q
    · left
      rw [he, List.dedup_cons_of_mem (by simp), List.dedup_eq_self.mpr (by simp),
        List.map_cons, lq]
      rfl
    · right
      rw [List.dedup_eq_self.mpr (by simp [he]), List.map_cons, List.map_cons, lr, lq]
      rfl
  have hu : units (marks N (r * q)) = 180000000 := by
    rcases hm with hm | hm <;> rw [hm] <;> decide +kernel
  rw [hu]
  norm_num

end Article169.Q13
