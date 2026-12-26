import Article169.M50

/-! The logarithmic cutoff and the fixed support of the truncated prime sum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.M62
open Article169.M50 Finset Real Y05 Y15

variable {N p : ℕ} {u : ℝ}

/-- The logarithmic scale exceeds the required threshold. -/
theorem T_gt (hn : threshold ≤ N) : 10^30 < T N := by
  unfold T
  linarith only [K15.huge hn]

/-- The integer level is the floor of the exponential cutoff. -/
theorem cap_eq (hn : threshold ≤ N) : Level.cap N = ⌊exp (T N)⌋₊ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  rw [Level.cap, rpow_def_of_pos hN, T, mul_comm (log N)]

/-- Logarithms of primes in the level lie between zero and the cutoff. -/
theorem log_bounds (hn : threshold ≤ N) (hp : p ∈ (Level.cap N).primesLE) :
    0 ≤ log p ∧ log p ≤ T N := by
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  rw [cap_eq hn] at hle
  refine ⟨log_nonneg (by exact_mod_cast hpr.one_le), ?_⟩
  exact (log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr
    ((Nat.le_floor_iff (exp_pos _).le).mp hle)

/-- The normalized logarithmic weight lies in the unit interval. -/
theorem t_bounds (hn : threshold ≤ N) (hp : p ∈ (Level.cap N).primesLE) :
    0 ≤ t N p ∧ t N p ≤ 1 := by
  have hT : 0 < T N := lt_trans (by norm_num) (T_gt hn)
  obtain ⟨hl, hu⟩ := log_bounds hn hp
  rw [t, ite_eq_left (Nat.le_of_mem_primesLE hp)]
  exact ⟨div_nonneg hl hT.le, (div_le_one hT).mpr hu⟩

/-- The logarithmic filter includes primes exactly at the cutoff. -/
theorem primesLE_eq_filter (hn : threshold ≤ N) (hu : u ≤ T N) :
    (⌊exp u⌋₊).primesLE = (Level.cap N).primesLE.filter (fun p : ℕ => log p ≤ u) := by
  ext p
  simp only [mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hle, hpr⟩
    have hp := (Nat.le_floor_iff (exp_pos u).le).mp hle
    rw [cap_eq hn]
    exact ⟨⟨Nat.le_floor (hp.trans (exp_le_exp.mpr hu)), hpr⟩,
      (log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mpr hp⟩
  · rintro ⟨⟨_, hpr⟩, hl⟩
    exact ⟨Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp hl), hpr⟩

/-- Express the moving prime sum on a fixed support for every upper cutoff. -/
theorem F_eq_sum (hn : threshold ≤ N) (hu : u ≤ T N) :
    F u = ∑ p ∈ (Level.cap N).primesLE, if log p ≤ u then log p / (p : ℝ) else 0 := by
  rw [F, primesLE_eq_filter hn hu, sum_filter]

end Article169.M62
