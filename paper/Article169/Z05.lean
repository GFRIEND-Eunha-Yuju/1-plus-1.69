import Article169.Dilate

/-! An amplified mass bound with an inclusive prime cutoff and all odd prime factors of N. -/

noncomputable section
namespace Article169.Z05
open Finset Real

/-- Odd primes through the cutoff together with the odd prime factors of N. -/
def box (N : ℕ) :=
  ((Nat.primesLE ⌊(N : ℝ) ^ (3 / 25 : ℝ)⌋₊).erase 2) ∪
    N.primeFactors.filter (fun p => 2 < p)

/-- Every prime in the box is strictly greater than two. -/
theorem box_spec (N : ℕ) : ∀ p ∈ box N, p.Prime ∧ 2 < p := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨hne, hle⟩ := mem_erase.mp h
    have hpr := (Nat.mem_primesLE.mp hle).2
    exact ⟨hpr, lt_of_le_of_ne hpr.two_le hne.symm⟩
  · obtain ⟨hf, hlt⟩ := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hf, hlt⟩

/-- Round nB down to a multiple of d. If d < B, every smaller index p
still satisfies pB < M. -/
private theorem round_multiple {n d : ℕ} {B : ℝ} (hn : 0 < n) (hd : 0 < d)
    (h : (d : ℝ) < B) :
    ∃ M : ℕ, d ∣ M ∧ 0 < M ∧ (M : ℝ) ≤ n * B ∧ ∀ p : ℕ, p < n → (p : ℝ) * B < M := by
  let k := ⌊(n : ℝ) * B / d⌋₊
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hB := hd'.trans h
  have hu : (k : ℝ) * d ≤ n * B :=
    (le_div_iff₀ hd').mp (Nat.floor_le (by positivity))
  have hl : (n : ℝ) * B < ((k : ℝ) + 1) * d :=
    (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
  have low (p : ℕ) (hp : p < n) : (p : ℝ) * B < ((k * d : ℕ) : ℝ) := by
    have he := mul_le_mul_of_nonneg_right
      (show (p : ℝ) + 1 ≤ n by exact_mod_cast hp) hB.le
    rw [Nat.cast_mul]
    linarith only [h, hl, he]
  refine ⟨k * d, dvd_mul_left _ _, ?_, by simpa only [Nat.cast_mul] using hu, low⟩
  have h0 := low 0 hn
  rw [Nat.cast_zero, zero_mul] at h0
  exact_mod_cast h0

/-- Transfer the ordinary cutoff to an even multiple of N and the endpoint n.
The endpoint itself divides M, so only primes below n need a strict cutoff. -/
private theorem cover {N : ℕ} (hn : threshold ≤ N) :
    ∃ M : ℕ, threshold ≤ M ∧ Even M ∧ box N ⊆ Moment.whole M ∧
      Sift.ordinary * log M ≤ 3 / 25 * log N := by
  let n := ⌊(N : ℝ) ^ (3 / 25 : ℝ)⌋₊
  -- The scale is chosen so that (100/1149) * (3/25 + 3147/2500) = 3/25.
  let B := exp (3147 / 2500 * log N)
  have hlogB : log B = 3147 / 2500 * log N := log_exp _
  have hN : 2 ≤ N := above hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : 0 < B := exp_pos _
  have hn' : 0 < n := Nat.floor_pos.mpr
    (one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hlog : log n ≤ 3 / 25 * log N := by
    have h := log_le_log hnR (Nat.floor_le (rpow_nonneg hN'.le (3 / 25 : ℝ)))
    rwa [log_rpow hN'] at h
  have hstep : ((2 * N * n : ℕ) : ℝ) < B := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    apply (log_lt_iff_lt_exp (by positivity)).mp
    rw [log_mul (by positivity) hnR.ne', log_mul (by norm_num) hN'.ne']
    linarith only [hlog, Sector.at_tower hn, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨M, hd, hM, hu, hl⟩ := round_multiple hn' (by positivity) hstep
  have hNM : N ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left N 2) n).trans hd
  have hnM : n ∣ M := (dvd_mul_left n (2 * N)).trans hd
  have hm := hn.trans (Nat.le_of_dvd hM hNM)
  have he : Even M := even_iff_two_dvd.mpr
    ((dvd_mul_of_dvd_left (dvd_mul_right 2 N) n).trans hd)
  have hlogM : 0 < log M := by linarith only [Sector.at_tower hm]
  refine ⟨M, hm, he, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr, hodd⟩ := box_spec N p hp
    by_cases hdiv : p ∣ M
    · exact mem_union_right _ (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdiv, hM.ne'⟩, hodd⟩)
    have hpn : p < n := by
      rcases mem_union.mp hp with h | h
      · exact lt_of_le_of_ne (Nat.mem_primesLE.mp (mem_erase.mp h).2).1
          (fun e => hdiv (e ▸ hnM))
      · exact (hdiv ((Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1).trans hNM)).elim
    have hpr' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlow := log_lt_log (mul_pos hpr' hB) (hl p hpn)
    rw [log_mul hpr'.ne' hB.ne', hlogB] at hlow
    have hpl := (log_le_log hpr' (Nat.cast_le.mpr hpn.le)).trans hlog
    refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hpn.trans_le (Nat.le_of_dvd hM hnM)), hpr⟩, ?_, hdiv⟩)
    rw [div_lt_iff₀ hlogM, Sift.ordinary]
    linarith only [hlow, hpl]
  · have hhigh := log_le_log (show (0 : ℝ) < M by exact_mod_cast hM) hu
    rw [log_mul hnR.ne' hB.ne', hlogB] at hhigh
    unfold Sift.ordinary
    linarith only [hhigh, hlog]

/-- The first moment at the inclusive cutoff, with no parity restriction on N. -/
theorem box_moment {N : ℕ} (hn : threshold ≤ N) :
    ∑ p ∈ box N, log p / (p + 1) ≤ 3 / 25 * log N + 4 := by
  obtain ⟨M, hm, he, hsub, hlog⟩ := cover hn
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans
    ((Moment.small_moment hm he).trans (add_le_add hlog le_rfl))
  intro p hp _
  exact div_nonneg (log_nonneg (by exact_mod_cast (Moment.spec he p hp).1.one_le))
    (by positivity)

/-- Odd square dilates amplify the mass of the entire box. -/
theorem box_mass {N : ℕ} (hn : threshold ≤ N) :
    (123 : ℝ) / 100 * Moment.mass (box N) ≤ 3 / 25 * log N + 404 := by
  have h := Dilate.amplified (box N) (fun p hp => (box_spec N p hp).1)
    (fun hp => (lt_irrefl 2) (box_spec N 2 hp).2)
    _ (by linarith only [Sector.at_tower hn]) (box_moment hn)
  linarith only [h]

end Article169.Z05
