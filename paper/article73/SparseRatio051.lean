import SharpRow051

/-! A good-prime ray through the least nonzero positive mode suffices for sharp Hecke bounds.
The growth constant may depend on the row, the mode, the prime and ε, but not on k. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Review207.Budget Review207.Budget.Fold.Print
namespace GoldbachBelowTwo.Hydra051.Satake

variable {q m p : ℕ} {θ : ℝ} {a u ρ : ℕ → ℂ}

/-- Only the indices `m * p ^ k` for one fixed prime are tested. -/
def PrimeRayGrowth (m p : ℕ) (θ : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ,
    ‖u (m * p ^ k)‖ ≤ C * ((m * p ^ k : ℕ) : ℝ) ^ (θ + ε)

/-- The least positive nonzero mode is unique if it exists. A zero column needs no estimate. -/
def SparseGrowth (q : ℕ) (θ : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → u m ≠ 0 → (∀ b : ℕ, 0 < b → b < m → u b = 0) →
    ∀ p : ℕ, p.Prime → p.Coprime q → PrimeRayGrowth m p θ u

theorem Growth.sparse (g : Growth θ u) (q : ℕ) : SparseGrowth q θ u := by
  intro m hm _ _ p hp _ ε hε
  obtain ⟨C, hC⟩ := g ε hε
  exact ⟨C, fun k ↦ hC (m * p ^ k) (Nat.mul_pos hm (pow_pos hp.pos k))⟩

/-- Even the multiplication law need only hold on this ray. -/
theorem sparse_ratio (hu : u m ≠ 0) (he : ∀ k : ℕ, u (m * p ^ k) = a (p ^ k) * u m)
    (g : PrimeRayGrowth m p θ u) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ,
      ‖a (p ^ k)‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (θ + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := g ε hε
  refine ⟨C * (m : ℝ) ^ (θ + ε) / ‖u m‖, fun k ↦ ?_⟩
  have hk := hC k
  rw [he k, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg (p ^ k))] at hk
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hu), mul_assoc C]
  exact hk

/-- Use the specified minimal mode, not an unrelated existential anchor from `relations`. -/
theorem sparse_ratio_growth (h : Review207.Budget.H q a u) (hm : 0 < m) (hu : u m ≠ 0)
    (hmin : ∀ b : ℕ, 0 < b → b < m → u b = 0) (hp : p.Prime) (hpq : p.Coprime q)
    (g : PrimeRayGrowth m p θ u) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ,
      ‖a (p ^ k)‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (θ + ε) := by
  have hpm := hp.coprime_iff_not_dvd.mpr (bad_support h hm hu hmin hp hpq)
  refine sparse_ratio hu (fun k ↦ ?_) g
  rw [Nat.mul_comm m (p ^ k)]
  exact h.single (pow_pos hp.pos k) (hpq.pow_left k) hm (hpm.pow_left k)

/-- Fixed minimal mode; choose the growth constant only after choosing the good prime. -/
theorem sharp_sparse_at (h : Review207.Budget.H q a u) (hm : 0 < m) (hu : u m ≠ 0)
    (hmin : ∀ b : ℕ, 0 < b → b < m → u b = 0)
    (g : ∀ p : ℕ, p.Prime → p.Coprime q → PrimeRayGrowth m p θ u) :
    ∀ n : ℕ, 0 < n → n.Coprime q → ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  obtain ⟨_, h1, hmul, hrec⟩ := relations h ⟨m, hm, hu⟩
  refine good_product h1 hmul ?_
  intro p hp hpq
  have ep := sparse_ratio_growth h hm hu hmin hp hpq (g p hp hpq)
  have geom := eps_radius (θ := θ) (a := a) hp.one_lt ep
  let v : ℕ → ℂ := fun k ↦ a (p ^ k)
  have v0 : v 0 = 1 := by simp [v, h1]
  have v1 : v 1 = a p := by simp [v]
  have vr : ∀ j : ℕ, v (j + 2) = a p * v (j + 1) - v j := hrec p hp hpq
  have hR := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos : 0 < (p : ℝ)) θ
  obtain ⟨α, β, hs, hd⟩ := exists_pair (a p)
  have ha := root_radius hs hd v0 v1 vr hR geom
  have hb := root_radius ((add_comm β α).trans hs) ((mul_comm β α).trans hd) v0 v1 vr hR geom
  exact norm_le hs hd v0 v1 vr ha hb

/-- Drop-in variant of `sharp` with only sparse row growth. -/
theorem sharp_sparse (h : Review207.Budget.H q a u) (nz : ∃ m, 0 < m ∧ u m ≠ 0)
    (g : SparseGrowth q θ u) :
    ∀ n : ℕ, 0 < n → n.Coprime q → ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  classical
  let m := Nat.find nz
  obtain ⟨hm, hu⟩ := Nat.find_spec nz
  have hmin : ∀ b : ℕ, 0 < b → b < m → u b = 0 := by
    intro b hb hlt
    by_contra hn
    exact Nat.find_min nz hlt ⟨hb, hn⟩
  exact sharp_sparse_at h hm hu hmin (g m hm hu hmin)

/-- As for `sharp_bhm`, a zero positive column permits a replacement label, not a bound on a. -/
theorem sharp_bhm_sparse (h : BHM q a ρ) (g : SparseGrowth q θ (raw ρ)) :
    ∃ b, BHM q b ρ ∧ ∀ n : ℕ, 0 < n → n.Coprime q →
      ‖b n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  by_cases nz : ∃ m, 0 < m ∧ raw ρ m ≠ 0
  · exact ⟨a, h, sharp_sparse h.good nz g⟩
  · refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · intro r n hr hq hn
      have z : raw ρ n = 0 := by by_contra hn'; exact nz ⟨n, hn, hn'⟩
      rw [← h r n hr hq hn, z, mul_zero, mul_zero]
    · intro n _ _
      rw [norm_zero]
      positivity

end GoldbachBelowTwo.Hydra051.Satake
