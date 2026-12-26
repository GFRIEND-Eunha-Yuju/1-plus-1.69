import Article169.Selberg
import Article169.V11

/-! A single forbidden reduced residue on the prime pool. The main term is
optimal on the specified family. Errors are counted over ordered pairs. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Z13
open Finset Sift Y05

variable {T : Finset (Finset ℕ)} {b : ℕ → ℝ} {s : Finset ℕ}

/-- The Selberg denominator for a local density b. -/
def mass (b : ℕ → ℝ) (T : Finset (Finset ℕ)) : ℝ := ∑ s ∈ T, g b s

def coeff (b : ℕ → ℝ) (T : Finset (Finset ℕ)) (s : Finset ℕ) : ℝ :=
  Y06.c T (g b) s / rho b s

def transform (b : ℕ → ℝ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ)
    (u : Finset ℕ) : ℝ :=
  ∑ s ∈ T, if u ⊆ s then f s * rho b s else 0

section Main
variable (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
  (hb : ∀ s ∈ T, ∀ p ∈ s, 0 < b p ∧ b p < 1)

include h0 hb in
theorem mass_pos : 0 < mass b T :=
  sum_pos (fun s hs => g_pos (hb s hs)) ⟨∅, h0⟩

include h0 hb in
theorem coeff_empty : coeff b T ∅ = 1 := by
  rw [coeff, Y06.c_empty h0 (fun s hs => g_pos (hb s hs))]
  simp [rho]

include hd hb in
theorem coeff_le (hs : s ∈ T) : |coeff b T s| ≤ 1 := by
  have eq : coeff b T s = Y13.selbergWeight T b s := by
    unfold coeff Y06.c Y13.selbergWeight Y13.g Y13.ρ g rho
    ring
  rw [eq]
  exact Y13.abs_selbergWeight_le_one hd hb hs

include hd hb in
theorem transform_coeff {u : Finset ℕ} (hu : u ∈ T) :
    transform b T (coeff b T) u = (-1 : ℝ)^u.card * g b u / mass b T := by
  refine Eq.trans ?_ (Y06.invert (g b) hd hu)
  refine sum_congr rfl fun s hs => ?_
  have hp : 0 < rho b s := prod_pos fun p h => (hb s hs p h).1
  rw [coeff, div_mul_cancel₀ _ hp.ne']

include h0 hd hb in
/-- The density-independent version of the main identity in Selberg.exact_main. -/
theorem exact_main :
    (∑ s ∈ T, ∑ t ∈ T, coeff b T s * coeff b T t * rho b (s ∪ t)) =
      1 / mass b T := by
  have hm := mass_pos h0 hb
  rw [Y05.diagonal _ _ _ hd hb]
  calc
    _ = ∑ u ∈ T, g b u / mass b T ^ 2 := by
      refine sum_congr rfl fun u hu => ?_
      change transform b T (coeff b T) u ^ 2 / g b u = _
      rw [transform_coeff hd hb hu, div_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      have hg := g_pos (hb u hu)
      norm_num
      field_simp
    _ = mass b T / mass b T ^ 2 := by rw [← sum_div]; rfl
    _ = _ := by field_simp

include h0 hd in
private theorem transform_unit (b : ℕ → ℝ) (f : Finset ℕ → ℝ) (hf : f ∅ = 1) :
    ∑ u ∈ T, (-1 : ℝ)^u.card * transform b T f u = 1 := by
  simp only [transform, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single_of_mem ∅ h0]
  · simp [subset_empty, h0, hf, rho]
  intro s hs hne
  have hfilter : T.filter (· ⊆ s) = s.powerset := by
    ext u
    rw [mem_filter, mem_powerset, and_iff_right_of_imp (hd s hs u)]
  rw [← sum_filter, hfilter, ← sum_mul]
  have hz : ∑ u ∈ s.powerset, (-1 : ℝ)^u.card = 0 := by
    have e := prod_one_add (f := fun _ : ℕ => (-1 : ℝ)) s
    simpa [prod_const, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne))] using e.symm
  rw [hz, zero_mul]

include h0 hd hb in
/-- No coefficients normalized at the empty set give a smaller density main term. -/
theorem main_min (f : Finset ℕ → ℝ) (hf : f ∅ = 1) :
    1 / mass b T ≤ ∑ s ∈ T, ∑ t ∈ T, f s * f t * rho b (s ∪ t) := by
  have hm := mass_pos h0 hb
  have h := sum_le_sum (s := T) (fun u hu => show
      2 * ((-1 : ℝ)^u.card * transform b T f u) / mass b T - g b u / mass b T ^ 2 ≤
      transform b T f u ^ 2 / g b u from by
    have hg := g_pos (hb u hu)
    have hsq : ((-1 : ℝ)^u.card)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hpos := sq_nonneg (mass b T * transform b T f u - (-1 : ℝ)^u.card * g b u)
    rw [sub_sq, mul_pow, mul_pow, hsq] at hpos
    field_simp
    linarith only [hpos])
  rw [sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum, transform_unit h0 hd b f hf] at h
  rw [Y05.diagonal _ _ _ hd hb]
  refine le_trans (le_of_eq ?_) h
  change 1 / mass b T = 2 * 1 / mass b T - mass b T / mass b T ^ 2
  field_simp
  ring

end Main

/-- Specializing the general minimum to the original two-form family recovers
the optimality of its normalized plan on that same support. -/
theorem selberg_main_min {N D : ℕ} (he : Even N) (hD : 1 ≤ D) (r : ℕ)
    (f : Finset ℕ → ℝ) (hf : f ∅ = 1) :
    X05.main N (Selberg.plan he hD r) ≤ ((N / r - r : ℕ) : ℝ) *
      ∑ s ∈ Y15.family r D, ∑ t ∈ Y15.family r D, f s * f t * X05.density N (s ∪ t) := by
  rw [Selberg.exact_main he hD, ← mul_one_div]
  have h := main_min (Y15.empty_mem r hD) (Y15.downward r D) (Y15.a_bounds he r D) f hf
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (N / r - r))

/-- One excluded reduced residue at each odd sieving prime. -/
def a (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

abbrev G (T : Finset (Finset ℕ)) : ℝ := mass a T
abbrev lambda (T : Finset (Finset ℕ)) : Finset ℕ → ℝ := coeff a T

variable {N : ℕ} {c : ℝ} {w : ℕ → ℝ}

/-- In the even case, no member of the small prime set is two. -/
theorem two_notMem (he : Even N) (hs : ∀ s ∈ T, s ⊆ small N c) :
    ∀ s ∈ T, 2 ∉ s :=
  fun s h h₂ => (mem_filter.mp (hs s h h₂)).2.2 (even_iff_two_dvd.mp he)

theorem a_bounds (hs : ∀ s ∈ T, s ⊆ small N c) (h₂ : ∀ s ∈ T, 2 ∉ s) :
    ∀ s ∈ T, ∀ p ∈ s, 0 < a p ∧ a p < 1 := by
  intro s ht p hp
  have hp2 : (2 : ℝ) < p := by
    exact_mod_cast (is_prime N c p (hs s ht hp)).two_le.lt_of_ne
      (fun h => h₂ s ht (h.symm ▸ hp))
  have h : (1 : ℝ) < p - (1 : ℝ) := by linarith
  have hpos := zero_lt_one.trans h
  exact ⟨div_pos zero_lt_one hpos, (div_lt_one hpos).mpr h⟩

theorem G_eq (hs : ∀ s ∈ T, s ⊆ small N c) :
    G T = ∑ s ∈ T, ∏ p ∈ s, 1 / ((p : ℝ) - 2) := by
  refine sum_congr rfl fun s ht => prod_congr rfl fun p hp => ?_
  have h : (1 : ℝ) < p := by exact_mod_cast (is_prime N c p (hs s ht hp)).one_lt
  have hn := (sub_pos.mpr h).ne'
  unfold a
  rw [← show ((p : ℝ) - 2) / (p - 1) = 1 - 1 / (p - 1) by field_simp; ring,
    div_div_div_cancel_right₀ hn]

/-- The single-class density is exactly the reciprocal totient on squarefree supports. -/
theorem rho_eq (hp : ∀ p ∈ s, Nat.Prime p) :
    rho a s = 1 / (Nat.totient (modulus s) : ℝ) := by
  have hpos : 0 < ∏ p ∈ s, p := Moment.mp hp
  rw [modulus, Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hp,
    Nat.div_self hpos, one_mul, Nat.cast_prod]
  simp only [rho, a, prod_div_distrib, prod_const_one]
  congr 1
  exact prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).one_le, Nat.cast_one]

theorem union_prime (hs : ∀ s ∈ T, s ⊆ small N c) {t : Finset ℕ} (h : s ∈ T)
    (k : t ∈ T) : ∀ p ∈ s ∪ t, Nat.Prime p :=
  fun p hp => is_prime N c p (union_subset (hs s h) (hs t k) hp)

/-- A pair of supports contributes the reciprocal totient of its union modulus. -/
theorem totient_form (hs : ∀ s ∈ T, s ⊆ small N c) (M : ℝ) (f : Finset ℕ → ℝ) :
    (∑ s ∈ T, ∑ t ∈ T, f s * f t * (M / (Nat.totient (modulus (s ∪ t)) : ℝ))) =
      M * ∑ s ∈ T, ∑ t ∈ T, f s * f t * rho a (s ∪ t) := by
  rw [mul_sum]
  refine sum_congr rfl fun s h => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t k => ?_
  rw [rho_eq (union_prime hs h k), mul_left_comm M, mul_one_div]

/-- The Selberg coefficients attain the main term for any reference mass. -/
theorem exact_totient_main (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (h₂ : ∀ s ∈ T, 2 ∉ s) (M : ℝ) :
    (∑ s ∈ T, ∑ t ∈ T, lambda T s * lambda T t *
      (M / (Nat.totient (modulus (s ∪ t)) : ℝ))) = M / G T := by
  rw [totient_form hs, lambda, exact_main h0 hd (a_bounds hs h₂), mul_one_div]

/-- For nonnegative reference mass the leading term is sharp on this family. -/
theorem totient_min (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (h₂ : ∀ s ∈ T, 2 ∉ s) {M : ℝ} (hM : 0 ≤ M)
    (f : Finset ℕ → ℝ) (hf : f ∅ = 1) :
    M / G T ≤ ∑ s ∈ T, ∑ t ∈ T, f s * f t * (M / (Nat.totient (modulus (s ∪ t)) : ℝ)) := by
  rw [totient_form hs]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (main_min h0 hd (a_bounds hs h₂) f hf) hM

/-- A support contributes when each of its primes divides the remainder. -/
def test (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ s ∈ T, if ∀ q ∈ s, q ∣ m then f s else 0

def form (N : ℕ) (T : Finset (Finset ℕ)) (w : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ T, ∑ t ∈ T, f s * f t * ap N w (modulus (s ∪ t))

/-- Exact expansion over the actual prime pool, valid for signed weights. -/
theorem gram (hs : ∀ s ∈ T, s ⊆ small N c) (w : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    form N T w f = ∑ p ∈ pool N, (test T f (N-p))^2 * w p := by
  simp only [form, test, sq, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := pool N)]
  refine sum_congr rfl fun s h => ?_
  rw [sum_comm (s := pool N)]
  refine sum_congr rfl fun t k => ?_
  rw [ap, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have he : p ≡ N [MOD modulus (s ∪ t)] ↔
      (∀ q ∈ s, q ∣ N-p) ∧ (∀ q ∈ t, q ∣ N-p) := by
    rw [← Q10.dvd_sub_iff_modEq hl.le, modulus,
      ← Q10.forall_dvd_iff_prod_dvd _ _ (union_prime hs h k)]
    simp only [mem_union]
    grind
  simp only [he, mul_ite, ite_mul, mul_zero, zero_mul]
  grind

theorem test_eq_one (h0 : ∅ ∈ T) (hs : ∀ s ∈ T, s ⊆ small N c)
    {f : Finset ℕ → ℝ} (hf : f ∅ = 1) {m : ℕ} (hm : ∀ q ∈ small N c, ¬q ∣ m) :
    test T f m = 1 := by
  unfold test
  rw [sum_eq_single_of_mem ∅ h0]
  · simp [hf]
  intro s h hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  exact ite_eq_right fun he => hm q (hs s h hq) (he q hq)

/-- Nonnegativity is needed only at primes in the pool. -/
theorem majorize (h0 : ∅ ∈ T) (hs : ∀ s ∈ T, s ⊆ small N c)
    {f : Finset ℕ → ℝ} (hf : f ∅ = 1) (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    sumAP N (small N c) w ≤ form N T w f := by
  rw [gram hs, expand _ _ _ (is_prime N c)]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (hw p hp)
  unfold indicator
  split
  · rename_i h
    rw [test_eq_one h0 hs hf h, one_pow]
  · exact sq_nonneg _

/-- Keep multiplicities of the union moduli, including modulus one. -/
def pairError (N : ℕ) (T : Finset (Finset ℕ)) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ s ∈ T, ∑ t ∈ T, |ap N w (modulus (s ∪ t)) - M / Nat.totient (modulus (s ∪ t))|

/-- Cost of replacing the weighted progression sums by reciprocal totients. -/
theorem form_error (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (h₂ : ∀ s ∈ T, 2 ∉ s) (w : ℕ → ℝ) (M : ℝ) :
    |form N T w (lambda T) - M / G T| ≤ pairError N T w M := by
  rw [← exact_totient_main h0 hd hs h₂ M, form, pairError, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s h => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t k => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  have hb := a_bounds hs h₂
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (coeff_le hd hb h)).trans (coeff_le hd hb k))

/-- An arbitrary nonempty downward family of odd small primes suffices. -/
theorem upper_of_odd (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (h₂ : ∀ s ∈ T, 2 ∉ s)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) (M : ℝ) :
    sumAP N (small N c) w ≤ M / G T + pairError N T w M := by
  have hu := majorize h0 hs (coeff_empty h0 (a_bounds hs h₂)) hw
  exact hu.trans (sub_le_iff_le_add'.mp (le_of_abs_le (form_error h0 hd hs h₂ w M)))

/-- The Selberg upper bound for the sifted pool, with an arbitrary reference mass. -/
theorem upper (he : Even N) (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (hw : ∀ p ∈ pool N, 0 ≤ w p) (M : ℝ) :
    sumAP N (small N c) w ≤ M / G T +
      ∑ s ∈ T, ∑ t ∈ T, |ap N w (modulus (s ∪ t)) - M / Nat.totient (modulus (s ∪ t))| :=
  upper_of_odd h0 hd hs (two_notMem he hs) hw M

/-- The same bound written as a sum over surviving primes. -/
theorem sifted_upper (he : Even N) (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N c) (hw : ∀ p ∈ pool N, 0 ≤ w p) (M : ℝ) :
    (∑ p ∈ pool N with cut c N (N-p), w p) ≤ M / G T + pairError N T w M := by
  refine le_trans (le_of_eq ?_) (upper he h0 hd hs hw M)
  rw [sum_filter, expand _ _ _ (is_prime N c)]
  refine sum_congr rfl fun p hp => ?_
  simp only [indicator, root_iff hp c, ite_mul, one_mul, zero_mul]

/-- The odd stopping rule bounds the positive part from below. The negative
part is subtracted after sifting, so it can use the quadratic upper bound. -/
theorem signed_lower (he : Even N) (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N ordinary) (d : ℕ → ℕ) (M : ℝ) :
    Stops.value N 1 d (fun p => max (Joint.combined N p) 0) -
      (M / G T + pairError N T (fun p => max (-(Joint.combined N p)) 0) M) ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hu := upper he h0 hd hs (w := fun p => max (-(Joint.combined N p)) 0)
    (fun _ _ => le_max_right _ _) M
  refine (sub_le_sub_left hu _).trans ?_
  rw [Stops.value_eq, expand _ _ _ (is_prime N ordinary), expand _ _ _ (is_prime N ordinary),
    ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  have hl := (U08.product_bounds _ (is_prime N ordinary) d (N-p)).1
  refine (sub_le_sub (mul_le_mul_of_nonneg_right hl (le_max_right _ _)) le_rfl).trans ?_
  rw [← mul_sub]
  exact le_of_eq (congrArg _ (by grind : max (Joint.combined N p) 0 -
    max (-(Joint.combined N p)) 0 = Joint.combined N p))

/-- A finite sufficient inequality for the joint lower bound. The positive
part uses the distribution sum of V11. Union multiplicities stay explicit. -/
theorem pooled_of_l1 (he : Even N) (h0 : ∅ ∈ T) (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hs : ∀ s ∈ T, s ⊆ small N ordinary) {d : ℕ → ℕ} {D : ℕ} {er M₁ M₂ : ℝ}
    (hl : ∀ t ∈ Stops.terms N 1 d, modulus t ≤ D)
    (h : (R - 18 * er) * H N + V11.l1 N D (fun p => max (Joint.combined N p) 0) M₁ +
      (M₂ / G T + pairError N T (fun p => max (-(Joint.combined N p)) 0) M₂) ≤
      M₁ * V11.density (Stops.terms N 1 d)) :
    Joint.Pooled N er := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  refine le_trans ?_ (signed_lower he h0 hd hs d M₂)
  have hlower := (abs_le.mp (V11.stops_value_error_le
    (fun p => max (Joint.combined N p) 0) M₁ hl)).1
  linarith only [h, hlower]

end Article169.Z13
