import Coupled69

/-! An upper sieve at a smaller cutoff for arbitrary families of marks.
The error is charged once for the entire family. The large prime factors
recover each marked set from its combined modulus as in BM17.mixed_abs_sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.Cut70
open Finset Real Sift Kernel53 Scheme53 Ideal53 Ux17 Charge55
variable {N d : ℕ} {c : ℝ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

theorem monotone (N d : ℕ) (hc : c ≤ ordinary) :
    V04.restricted N ordinary (fun _ ↦ 1) d ≤ V04.restricted N c (fun _ ↦ 1) d := by
  unfold V04.restricted ap
  refine sum_le_sum fun p _ ↦ ?_
  split
  · simp only [indicator,mul_one]
    split
    · next h => rw [ite_eq_left (fun q hq ↦ h q (U09.small_mono N hc hq))]
    · split <;> norm_num
  · exact le_rfl

private theorem extends_dvd (hc : c ≤ ordinary) {q : ℕ}
    (hq : q ∣ modulus (small N c)) : q ∣ modulus (small N ordinary) :=
  hq.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) (U09.small_mono N hc))

/-- Across different label lists, the large prime factors still determine the whole mark. -/
private theorem mixed_tail (hc : c ≤ ordinary) (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N c (D t) ≤
      (N:ℝ)^(0.499899:ℝ)) (up : Bool) :
    (∑ t ∈ s, |test up N (modulus t) c (D t) (realAP N) -
      center up N (modulus t) c (D t)|) ≤ ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  let P := (modulus (small N c)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff up N c (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := extends_dvd hc (Nat.mem_divisors.mp hq).1
    have hd' := extends_dvd hc (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := extends_dvd hc (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (width_le hn (hu t ht))
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨_,hte⟩ := hs t ht
      rw [test_eq (Ideal53.shrink (T02.eligible_separated hte) hc)]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho up
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (ho : 0 < c) (hn : threshold ≤ N) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, |Ux17.E N (modulus t)|) ≤ ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hsub : s.image modulus ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    have hl : 1 ≤ level N c (D t) :=
      (one_le_rpow hN ho.le).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((hu t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Ux17.E N m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _


/-- The survivor set can be enlarged when bounding a negative contribution. -/
theorem upper (hn : threshold ≤ N) (he : Even N) (ho : 0 < c) (hc : c ≤ ordinary)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N c (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ t ∈ s, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)) ≤
      (∑ t ∈ s, price true N (modulus t) c (D t) (T09.X N)) + 3.9 * totalErr N := by
  have hb := mixed_base ho hn hs hu
  have ht := mixed_tail hc ho hn hs D hu true
  have h : (∑ t ∈ s, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)) ≤
      (∑ t ∈ s, price true N (modulus t) c (D t) (T09.X N)) +
      2.9 * (∑ t ∈ s, |Ux17.E N (modulus t)|) +
      ∑ t ∈ s, |test true N (modulus t) c (D t) (realAP N) -
        center true N (modulus t) c (D t)| := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    refine (monotone N (modulus t) hc).trans ((Test53.tests hn he ho _ (D t)).2.trans ?_)
    have hk := mul_le_mul_of_nonneg_right (Ux06.beta_abs hn ho true (D t))
      (abs_nonneg (Ux17.E N (modulus t)))
    rw [← abs_mul] at hk
    rw [← sub_le_iff_le_add']
    refine le_trans ?_ (le_abs_self _)
    rw [sub_le_sub_iff_left,center,T04.center]
    exact add_le_add le_rfl ((le_abs_self _).trans hk)
  unfold totalErr
  linarith only [h,ht,hb]

end Article169.Cut70
#print axioms Article169.Cut70.monotone
#print axioms Article169.Cut70.upper
