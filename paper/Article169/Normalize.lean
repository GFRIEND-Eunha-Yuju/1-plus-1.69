import Article169.Ramp
import Article169.U02

/-! Normalization by the very same singular series as the count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.Moment
open Sift Finset Real

theorem finite_ge_c2 (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    C2 ≤ ∏ p ∈ s, cFactor p := by
  let t := s.subtype (fun p => p.Prime ∧ 2 < p)
  have he : (∏ p ∈ t, cFactor p.val) = ∏ p ∈ s, cFactor p := by
    refine prod_bij (fun p _ => p.val) ?_ ?_ ?_ (by intros; rfl)
    · intro p hp
      exact mem_subtype.mp hp
    · intro p _ q _ hpq
      exact Subtype.ext hpq
    · intro p hp
      exact ⟨⟨p,h p hp⟩,mem_subtype.mpr hp,rfl⟩
  rw [← he]
  refine le_of_tendsto P13.product_converges.hasProd ?_
  filter_upwards [Filter.eventually_ge_atTop t] with v hv
  refine prod_le_prod_of_subset_of_le_one₀ hv ?_ ?_
  · intro i _
    have hi : (2:ℝ) < i.val := by exact_mod_cast i.property.2
    have hpos : 0 < (i.val:ℝ)-1 := by linarith
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith)))
  · intro i _ _
    exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

theorem interval (m : ℕ) (hm : 2 ≤ m) :
    (∏ n ∈ Icc 3 m, (1 - 1/(n:ℝ)^2)) =
      (2:ℝ)/3 * ((m + 1:ℝ) / m) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [prod_Icc_succ_top (Nat.succ_le_succ hm),ih,Nat.cast_succ]
    field_simp
    ring

theorem comparison (s : Finset ℕ) (h : ∀ p ∈ s, 2 < p) :
    2/3 ≤ mass s * ∏ p ∈ s, (1 - 1/(p:ℝ)) := by
  rw [mass,← prod_mul_distrib]
  have eq : (∏ p ∈ s, (1 + 1/(p:ℝ))*(1 - 1/(p:ℝ))) =
      ∏ p ∈ s, (1 - 1/(p:ℝ)^2) := by
    refine prod_congr rfl (fun p _ => ?_)
    ring
  rw [eq]
  let m := 2+s.sup id
  have hm : 2 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Icc 3 m :=
    fun p hp => mem_Icc.mpr ⟨h p hp,(le_sup (f:=id) hp).trans (Nat.le_add_left _ _)⟩
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ (f:=fun p : ℕ => 1 - 1/(p:ℝ)^2)
    hsub ?_ (fun _ _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))))
  · have h0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [interval m hm]
    exact le_mul_of_one_le_right (by norm_num) ((one_le_div h0).mpr (by linarith))
  · intro p hp
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h0 : (0:ℝ) < p := by linarith
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith)))

def whole (N : ℕ) := small N ordinary ∪ N.primeFactors.filter (fun p => 2 < p)

theorem spec {N : ℕ} (he : Even N) (p : ℕ) (hp : p ∈ whole N) :
    p.Prime ∧ 2 < p := by
  rcases mem_union.mp hp with hm|hm
  · have h := is_prime _ _ _ hm
    exact ⟨h,lt_of_le_of_ne h.two_le (fun e =>
      (mem_filter.mp hm).2.2 (e ▸ even_iff_two_dvd.mp he))⟩
  · exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩

theorem corrected (N : ℕ) :
    Q11.density (small N ordinary) = Q11.density (whole N) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
  have hd : Disjoint (small N ordinary) (N.primeFactors.filter (fun p => 2 < p)) :=
    disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.2
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hy).1)
  unfold Q11.density whole
  rw [prod_union hd,mul_assoc,← prod_mul_distrib]
  have e : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      (1 - 1/((p:ℝ)-1))*(((p:ℝ)-1)/((p:ℝ)-2))) = 1 := by
    apply prod_eq_one
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    field_simp
    ring
  rw [e,mul_one]

theorem normalize {N : ℕ} (he : Even N) :
    (2:ℝ)/3 * CN N ≤ mass (whole N) * Q11.density (small N ordinary) := by
  have h := spec he
  have h2 : ∀ p ∈ whole N, 2 < p := fun p hp => (h p hp).2
  have hc := finite_ge_c2 _ h
  have hc0 := P13.c2
  have hm : 0 ≤ mass (whole N) := by unfold mass; positivity
  have hp : 0 ≤ ∏ p ∈ whole N, (1 - 1/(p:ℝ)) :=
    prod_nonneg (fun p hv => sub_nonneg.mpr (div_le_self zero_le_one
      (by exact_mod_cast (h p hv).1.one_le)))
  rw [corrected,U02.density_factorization _ h2,CN,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · rw [mul_left_comm, mul_comm _ C2]
    exact mul_le_mul hc (comparison _ h2) (by norm_num) (by linarith)
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

end Article169.Moment
