import Article169.Joint

/-! The absolute cost of unsupported progressions in the full sieve. -/
noncomputable section
set_option autoImplicit false
namespace Article169.U10
open Sift

/-- Absolute sum before the alternating cancellation in `Sift.remainder`. -/
def cost (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (t : Finset ℕ) : ℝ :=
  |ap N w (modulus t) - M / Nat.totient (modulus t)|

def unsupported (N : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun t => ∀ p ∈ pool N, ¬ p ≡ N [MOD modulus t]

theorem no_hit {N d : ℕ} (hd : N - 2 < d) :
    ∀ p ∈ pool N, ¬ p ≡ N [MOD d] := by
  intro p hp h
  obtain ⟨hp', hsub, _⟩ := Finset.mem_filter.mp hp
  have htwo := (Finset.mem_filter.mp hp').2.two_le
  have hle := Nat.le_of_dvd (show 0 < N - p by omega)
    ((Q10.dvd_sub_iff_modEq (by omega : p ≤ N)).mpr h)
  omega

theorem cost_of_no_hit {N : ℕ} {t : Finset ℕ} (w : ℕ → ℝ) (M : ℝ)
    (h : ∀ p ∈ pool N, ¬ p ≡ N [MOD modulus t]) :
    cost N w M t = |M| / Nat.totient (modulus t) := by
  have hz : ap N w (modulus t) = 0 :=
    Finset.sum_eq_zero fun p hp => ite_eq_right (h p hp)
  rw [cost, hz, zero_sub, abs_neg, abs_div, Nat.abs_cast]

/-- Exact mass of all empty residue classes, including any below the size cutoff. -/
theorem unsupported_eq (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :
    ∑ t ∈ unsupported N s, cost N w M t =
      ∑ t ∈ unsupported N s, |M| / Nat.totient (modulus t) := by
  exact Finset.sum_congr rfl fun _ ht => cost_of_no_hit w M (Finset.mem_filter.mp ht).2

theorem unsupported_le (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :
    (∑ t ∈ unsupported N s, |M| / Nat.totient (modulus t)) ≤
      ∑ t ∈ s.powerset, cost N w M t := by
  rw [← unsupported_eq N s w M]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => abs_nonneg _

theorem tail_le (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :
    (∑ t ∈ s.powerset with N - 2 < modulus t, |M| / Nat.totient (modulus t)) ≤
      ∑ t ∈ s.powerset, cost N w M t := by
  refine le_trans ?_ (unsupported_le N s w M)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, no_hit hd⟩
  · intro t _ _
    positivity

theorem large_term {N : ℕ} {s t : Finset ℕ} {M : ℝ} (hM : 0 < M)
    (ht : t ⊆ s) (hd : N < modulus t) (w : ℕ → ℝ) :
    0 < M / (Nat.totient (modulus t) : ℝ) ∧
    M / (Nat.totient (modulus t) : ℝ) ≤ ∑ u ∈ s.powerset, cost N w M u := by
  have hp := Nat.totient_pos.mpr (Nat.zero_le N |>.trans_lt hd)
  refine ⟨by positivity, ?_⟩
  have he := cost_of_no_hit w M (no_hit (by omega : N - 2 < modulus t))
  rw [abs_of_pos hM] at he
  rw [← he]
  exact Finset.single_le_sum (f := cost N w M) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.mpr ht)

/-- In particular, this cost is present before cancellation in Joint.pooled_iff. -/
theorem joint_lower (N : ℕ) (M : ℝ) :
    (∑ t ∈ unsupported N (small N ordinary), |M| / Nat.totient (modulus t)) ≤
      ∑ t ∈ (small N ordinary).powerset, cost N (Joint.combined N) M t :=
  unsupported_le _ _ _ _

/-- A concrete subset of the ordinary sieve primes for an even input. -/
def witness : Finset ℕ := {3, 5, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

set_option maxHeartbeats 1000000 in
theorem witness_subset : witness ⊆ small (2^69) ordinary := by
  have facts : ∀ p ∈ witness, Nat.Prime p ∧ p < 64 ∧ ¬ p ∣ 2^69 := by decide +kernel
  intro p hp
  obtain ⟨hpr, hlt, hnd⟩ := facts p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hlt.trans (by decide)), hpr⟩, ?_, hnd⟩
  have hlog := Real.log_lt_log (show (0 : ℝ) < p by exact_mod_cast hpr.pos)
    (show (p : ℝ) < 2^6 by exact_mod_cast (show p < 2^6 by omega))
  rw [Real.log_pow] at hlog
  rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ (Real.log_pos (by norm_num)),
    Real.log_pow, ordinary]
  norm_num at hlog ⊢
  linarith only [hlog, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

theorem witness_modulus : modulus witness = 644441655820917422985 := by decide +kernel

/-- A nonzero term for unit weights. This example makes no threshold assumption. -/
theorem unit_obstruction {M : ℝ} (hM : 0 < M) :
    0 < M / (Nat.totient (modulus witness) : ℝ) ∧
    M / (Nat.totient (modulus witness) : ℝ) ≤
      ∑ t ∈ (small (2^69) ordinary).powerset, cost (2^69) (fun _ => 1) M t :=
  large_term hM witness_subset (by rw [witness_modulus]; decide) _

private theorem phi_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Nat.totient (modulus s) = ∏ p ∈ s, (p - 1) := by
  unfold modulus
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpr := hs p (Finset.mem_insert_self p s)
    have hrest : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (Finset.mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes hpr (hrest q hq)).mpr (fun e => hp (e.symm ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hc,
      Nat.totient_prime hpr, ih hrest]

theorem witness_totient : Nat.totient (modulus witness) = 214356493137346560000 := by
  rw [phi_product witness (fun p hp => is_prime _ _ p (witness_subset hp))]
  decide +kernel

private theorem mass_pos {N : ℕ} (hp : 3 ∈ pool N) : 0 < ap N (fun _ => 1) 1 := by
  have he : ap N (fun _ => 1) 1 = ((pool N).card : ℝ) := by simp [ap, Nat.ModEq, Nat.mod_one]
  rw [he]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨3, hp⟩)

private theorem calibrated_lower {N : ℕ} (hp : 3 ∈ pool N)
    (ht : witness ⊆ small N ordinary) (hd : N < modulus witness)
    (hb : 2 * Nat.totient (modulus witness) < N) :
    let M := ap N (fun _ => 1) 1
    0 < M ∧ 2 * M / N < ∑ t ∈ (small N ordinary).powerset, cost N (fun _ => 1) M t := by
  intro M
  have hM : 0 < M := mass_pos hp
  have hphi := Nat.totient_pos.mpr (Nat.zero_le N |>.trans_lt hd)
  have hn : 0 < N := by omega
  refine ⟨hM, lt_of_lt_of_le ?_ (large_term hM ht hd (fun _ => 1)).2⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm 2 M, mul_assoc]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hb) hM

/-- Even calibrating the model at modulus one leaves a cost exceeding 2M/N. -/
theorem calibrated_obstruction :
    let N : ℕ := 2^69
    let M := ap N (fun _ => 1) 1
    0 < M ∧ 2 * M / N < ∑ t ∈ (small N ordinary).powerset, cost N (fun _ => 1) M t :=
  calibrated_lower (N := 2^69) (by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ?_, Nat.prime_three⟩, ?_, ?_⟩ <;> decide)
    witness_subset (by rw [witness_modulus]; decide) (by rw [witness_totient]; decide)

end Article169.U10
