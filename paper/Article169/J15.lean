import Article169.Selberg

/-! Level dependence of the finite Selberg price. -/
noncomputable section
set_option autoImplicit false
namespace Article169.J15
open Finset Selberg Y05 Y15

variable {N r d D q : ℕ}

theorem family_mono (h : d ≤ D) (r : ℕ) : family r d ⊆ family r D := by
  intro s hs
  obtain ⟨hp, hm⟩ := mem_family.mp hs
  exact mem_family.mpr ⟨hp, hm.trans h⟩

theorem G_mono (he : Even N) (h : d ≤ D) (r : ℕ) : G N r d ≤ G N r D :=
  sum_le_sum_of_subset_of_nonneg (family_mono h r)
    (fun s hs _ => (g_pos (a_bounds he r D s hs)).le)

/-- Every new support contributes strictly positively to the denominator. -/
theorem G_lt_iff (he : Even N) (h : d ≤ D) (r : ℕ) :
    G N r d < G N r D ↔ ∃ s ∈ family r D, d < Sift.modulus s := by
  have hp : ∀ s ∈ family r D \ family r d, 0 < g (a N) s :=
    fun s hs => g_pos (a_bounds he r D s (mem_sdiff.mp hs).1)
  rw [← sub_pos, G, G, ← sum_sdiff_eq_sub (family_mono h r),
    sum_pos_iff_of_nonneg (fun s hs => (hp s hs).le)]
  constructor
  · rintro ⟨s, hs, _⟩
    obtain ⟨hsD, hsd⟩ := mem_sdiff.mp hs
    exact ⟨s, hsD, lt_of_not_ge fun hl => hsd (mem_family.mpr ⟨allowed hsD, hl⟩)⟩
  · rintro ⟨s, hsD, hl⟩
    have hs : s ∈ family r D \ family r d :=
      mem_sdiff.mpr ⟨hsD, fun hsd => hl.not_ge (mem_family.mp hsd).2⟩
    exact ⟨s, hs, hp s hs⟩

theorem G_lt_of_prime (he : Even N) (hq : q.Prime) (hqr : q < r)
    (hdq : d < q) (hqD : q ≤ D) : G N r d < G N r D := by
  have hm : Sift.modulus {q} = q := by simp [Sift.modulus]
  have hp : q ∈ primes r := mem_filter.mpr ⟨mem_range.mpr hqr, hq⟩
  exact (G_lt_iff he (hdq.le.trans hqD) r).mpr
    ⟨{q}, mem_family.mpr ⟨singleton_subset_iff.mpr hp, hm.le.trans hqD⟩, hdq.trans_eq hm.symm⟩

theorem row_le (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) (r : ℕ) :
    ((N / r - r : ℕ) : ℝ) / G N r D ≤ ((N / r - r : ℕ) : ℝ) / G N r d :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (G_pos he hd r) (G_mono he h r)

theorem row_antitone (he : Even N) (r : ℕ) :
    AntitoneOn (fun k => ((N / r - r : ℕ) : ℝ) / G N r k) (Set.Ici 1) :=
  fun _ hd _ _ h => row_le he hd h r

/-- A row of zero length remains zero even when its denominator increases. -/
theorem row_lt_iff (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) (r : ℕ) :
    ((N / r - r : ℕ) : ℝ) / G N r D < ((N / r - r : ℕ) : ℝ) / G N r d ↔
      r < N / r ∧ ∃ s ∈ family r D, d < Sift.modulus s := by
  by_cases hr : r < N / r
  · have hp : 0 < ((N / r - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
    rw [and_iff_right hr, div_lt_div_iff_of_pos_left hp (G_pos he (hd.trans h) r)
      (G_pos he hd r), G_lt_iff he h r]
  · simp [hr, Nat.sub_eq_zero_of_le (le_of_not_gt hr)]

theorem row_lt_of_prime (he : Even N) (hd : 1 ≤ d) (hr : r < N / r)
    (hq : q.Prime) (hqr : q < r) (hdq : d < q) (hqD : q ≤ D) :
    ((N / r - r : ℕ) : ℝ) / G N r D < ((N / r - r : ℕ) : ℝ) / G N r d :=
  div_lt_div_of_pos_left (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)) (G_pos he hd r)
    (G_lt_of_prime he hq hqr hdq hqD)

theorem row_eq_iff (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) (r : ℕ) :
    ((N / r - r : ℕ) : ℝ) / G N r D = ((N / r - r : ℕ) : ℝ) / G N r d ↔
      (r < N / r → ∀ s ∈ family r D, Sift.modulus s ≤ d) := by
  have e := (row_le he hd h r).lt_iff_ne.symm.trans (row_lt_iff he hd h r)
  simpa only [ne_eq, not_not, not_and, not_exists, not_lt] using not_congr e

theorem price_le (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) :
    price N D ≤ price N d :=
  sum_le_sum fun r _ => row_le he hd h r

theorem price_antitone (he : Even N) : AntitoneOn (price N) (Set.Ici 1) :=
  fun _ hd _ _ h => price_le he hd h

/-- The price is constant precisely when no positive-length row gains a
squarefree product of primes below its row index. -/
theorem price_eq_iff (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) :
    price N D = price N d ↔
      ∀ r ∈ U15.rows N, r < N / r → ∀ s ∈ family r D, Sift.modulus s ≤ d := by
  unfold price
  rw [sum_eq_sum_iff_of_le (fun r _ => row_le he hd h r)]
  simp only [row_eq_iff he hd h]

theorem price_lt_iff (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) :
    price N D < price N d ↔
      ∃ r ∈ U15.rows N, r < N / r ∧ ∃ s ∈ family r D, d < Sift.modulus s := by
  rw [(price_le he hd h).lt_iff_ne, ne_eq, price_eq_iff he hd h]
  simp only [not_forall, not_le, exists_prop]

theorem price_lt_of_prime (he : Even N) (hd : 1 ≤ d) (hr : r ∈ U15.rows N)
    (hlen : r < N / r) (hq : q.Prime) (hqr : q < r) (hdq : d < q) (hqD : q ≤ D) :
    price N D < price N d :=
  sum_lt_sum (fun s _ => row_le he hd (hdq.le.trans hqD) s)
    ⟨r, hr, row_lt_of_prime he hd hlen hq hqr hdq hqD⟩

/-- Constancy on the entire level interval is equivalent to identical
endpoint families on all rows of positive length. -/
theorem plateau_iff (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) :
    (∀ k ∈ Icc d D, price N k = price N d) ↔
      ∀ r ∈ U15.rows N, r < N / r → family r D = family r d := by
  constructor
  · intro hc r hr hl
    have hp := (price_eq_iff he hd h).mp (hc D (mem_Icc.mpr ⟨h, le_rfl⟩)) r hr hl
    exact Subset.antisymm (fun s hs => mem_family.mpr ⟨allowed hs, hp s hs⟩)
      (family_mono h r)
  · intro hf k hk
    obtain ⟨hdk, hkD⟩ := mem_Icc.mp hk
    refine (price_eq_iff he hd hdk).mpr fun r hr hl s hs => ?_
    have hm := family_mono hkD r hs
    rw [hf r hr hl] at hm
    exact (mem_family.mp hm).2

end Article169.J15
