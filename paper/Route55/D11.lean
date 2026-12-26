import Route55.Duo55
import Route55.L09

/-! Lower bounds for the reciprocal mass of each late band.
The comparison uses the upper bound for the window product. We charge
the omitted prime divisors of the target against their total logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.BD11
open Real Finset Tables
open Range52 (edge)
variable {N i p : ℕ} {a b : ℝ}

private def block (N : ℕ) (a b : ℝ) :=
  primes (Cut.z N b) \ primes (Cut.z N a)

private theorem inside (hp : p ∈ block N a b) :
    p.Prime ∧ Cut.z N a ≤ p ∧ p < Cut.z N b := by
  obtain ⟨u,l⟩ := mem_sdiff.mp hp
  obtain ⟨m,h⟩ := mem_filter.mp u
  exact ⟨h,le_of_not_gt (fun e => l (mem_filter.mpr ⟨mem_range.mpr e,h⟩)),mem_range.mp m⟩

private theorem big (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hp : p ∈ block N a b) :
    10^30 ≤ (p:ℝ) ∧ 0.01 * log N ≤ log p := by
  have h1 : 0 < log N := by linarith only [K15.huge hn]
  have h2 : (0:ℝ) < Cut.z N a := by
    exact_mod_cast (show 0 < Cut.z N a from lt_of_lt_of_le (by decide) (R51.three_le_z hn ha))
  have hl := (mul_le_mul_of_nonneg_right ha h1.le).trans ((R51.log_z hn ha).1.trans
    (log_le_log h2 (show (Cut.z N a:ℝ) ≤ p by exact_mod_cast (inside hp).2.1)))
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (inside hp).1.pos)
  exact ⟨by linarith only [hl,h3,K15.huge hn],hl⟩

private theorem product_upper (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    Q11.density (block N a b) ≤ (a+1/10^16)/(b-1/10^16) := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hz := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.z N a ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hu : (b-1/10^16)*log N ≤ log u := by
    have h : (Cut.z N b : ℝ) ≤ 2 * u := by
      exact_mod_cast (show Cut.z N b ≤ 2 * u by unfold u; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn (ha.trans hab)).1, log_two_lt_d9, K15.huge hn]
  have hlow : log l ≤ a * log N := by
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.z N a by unfold l; omega)).le
  unfold block
  rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N a) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  change Window.V l u ≤ _
  rw [le_div_iff₀ (by linarith only [ha,hab])]
  apply le_of_mul_le_mul_right _ (log_pos hN)
  rw [mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hu (Window.V_nonneg l u)).trans
    (Window.comparison hl hlu).2).trans ?_
  linarith only [hlow,K15.huge hn]

private theorem log_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    log (b/a) - 1/10^12 ≤ ∑ p ∈ block N a b, 1/((p:ℝ)-2) := by
  have a0 : 0 < a := by linarith
  have b0 := a0.trans_le hab
  have a1 : 0 < a+1/10^16 := by positivity
  have b1 : 0 < b-1/10^16 := by linarith
  have hpos (p : ℕ) (hp : p ∈ block N a b) : 0 < 1-1/((p:ℝ)-1) := by
    have h := (big hn ha hp).1
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  have h := log_le_log (prod_pos hpos) (product_upper hn ha hab)
  rw [log_prod (fun p hp => (hpos p hp).ne'),log_div a1.ne' b1.ne'] at h
  have e1 := log_le_sub_one_of_pos (div_pos a1 a0)
  have e2 := log_le_sub_one_of_pos (div_pos b0 b1)
  have c1 : (a+1/10^16)/a ≤ 1+1/10^13 := by rw [div_le_iff₀ a0]; linarith
  have c2 : b/(b-1/10^16) ≤ 1+1/10^13 := by rw [div_le_iff₀ b1]; linarith
  rw [log_div a1.ne' a0.ne'] at e1
  rw [log_div b0.ne' b1.ne'] at e2
  refine le_trans (b := ∑ p ∈ block N a b, -log (1-1/((p:ℝ)-1))) ?_ ?_
  · rw [sum_neg_distrib,log_div b0.ne' a0.ne']
    linarith only [h,e1,e2,c1,c2]
  refine sum_le_sum fun p hp => ?_
  have h1 := hpos p hp
  have h2 := (big hn ha hp).1
  have h3 : 0 < (p:ℝ)-2 := by linarith
  have h4 : 0 < (p:ℝ)-1 := by linarith
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr h1)).trans_eq ?_
  rw [show 1-1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) by field_simp; ring,inv_div]
  field_simp
  ring

private theorem removed (hn : threshold ≤ N) (ha : 0.01 ≤ a) :
    ∑ p ∈ (block N a b).filter (fun p => p ∣ N), 1/((p:ℝ)-2) ≤ 1/10^15 := by
  let s := (block N a b).filter (fun p => p ∣ N)
  have hN : 0 < N := lt_trans (by decide) (show 1 < N from above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : ∀ p ∈ s, p.Prime := fun _ h => (inside (mem_filter.mp h).1).1
  have hd : (∏ p ∈ s, p) ∣ N :=
    (Q10.forall_dvd_iff_prod_dvd s N hs).mp (fun _ h => (mem_filter.mp h).2)
  have hp : ∀ p ∈ s, (p:ℝ) ≠ 0 := fun p h => by exact_mod_cast (hs p h).ne_zero
  have hsum : ∑ p ∈ s, log p ≤ log N := by
    rw [← log_prod hp,← Nat.cast_prod]
    exact log_le_log (by exact_mod_cast (prod_pos fun p h => (hs p h).pos))
      (by exact_mod_cast Nat.le_of_dvd hN hd)
  calc
    _ ≤ ∑ p ∈ s, log p / (10^15 * log N) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hbig,hlog⟩ := big hn ha (mem_filter.mp h).1
      have h2 : 0 < (p:ℝ)-2 := by linarith
      rw [div_le_div_iff₀ h2 (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hbig hl.le, hl,
        mul_le_mul_of_nonneg_right hlog h2.le]
    _ ≤ 1/10^15 := by
      rw [← sum_div, div_le_iff₀ (by positivity)]
      linarith only [hsum]

/-- A uniform lower estimate after removing every prime divisor of the target. -/
theorem interval_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    log (b/a) - 2/10^12 ≤ ∑ p ∈ (primes (Cut.z N b) \ primes (Cut.z N a)).filter
      (fun p => ¬ p ∣ N), 1/((p:ℝ)-1) := by
  have h := log_lower hn ha hab
  rw [← sum_filter_add_sum_filter_not (block N a b) (fun p => p ∣ N)] at h
  have h' : (∑ p ∈ (block N a b).filter (fun p => ¬ p ∣ N), 1/((p:ℝ)-2)) ≤
      (1+1/10^15) * ∑ p ∈ (block N a b).filter (fun p => ¬ p ∣ N), 1/((p:ℝ)-1) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hh := (big hn ha (mem_filter.mp hp).1).1
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    field_simp
    linarith
  have h0 : 0 < a := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)
  have hba : b/a ≤ 100 := by rw [div_le_iff₀ h0]; linarith
  have hr := removed (b:=b) hn ha
  unfold block at h h' hr
  linarith only [h,h',hr,hlog,hba]

private theorem edges_bound (hi : i < 16) :
    Sift.ordinary ≤ edge i ∧ edge (i+1) ≤ 0.2945 := by
  have h : ∀ j ∈ range 16, (100/1149 : ℚ) ≤ edges.getD j 0 ∧
      edges.getD (j+1) 0 ≤ 589/2000 := by decide +kernel
  obtain ⟨l,u⟩ := h i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  push_cast at l' u'
  exact ⟨l',u'.trans (by norm_num)⟩

theorem band_eq (hn : threshold ≤ N) (hi : i < 16) :
    J12a.band N i = (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter
      (fun p => ¬ p ∣ N) := by
  refine Subset.antisymm (fun p h => mem_filter.mpr
    ⟨BL09.band_subset hn hi h,(mem_filter.mp (mem_filter.mp h).1).2⟩) ?_
  intro p hp
  obtain ⟨h,hnd⟩ := mem_filter.mp hp
  obtain ⟨pr,l,u⟩ := inside (N:=N) (a:=edge i) (b:=edge (i+1)) h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hmon : Monotone (Cut.z N) := fun _ _ h =>
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  obtain ⟨h0,h1⟩ := edges_bound hi
  have hl : p ∈ Thin.latePrimes N := F18.mem_late.mpr
    ⟨pr,(hmon h0).trans l,u.trans_le (hmon h1)⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hnd⟩,le_antisymm ?_ ?_⟩
  · exact Nat.le_of_lt_succ (lt_of_not_ge fun e =>
      u.not_ge ((L10.edge_iff hn pr (by omega : 1 ≤ i+1) (by omega)).mp e))
  · by_cases e : i = 0
    · omega
    exact (L10.edge_iff hn pr (by omega : 1 ≤ i) (by omega)).mpr l

theorem band_lower (hn : threshold ≤ N) (hi : i < 16) :
    log (edge (i+1)/edge i) - 2/10^12 ≤ ∑ p ∈ J12a.band N i, 1/((p:ℝ)-1) := by
  rw [band_eq hn hi]
  exact interval_lower hn (BL09.endpoints hi).1 (BL09.endpoints hi).2
    ((edges_bound hi).2.trans (by norm_num))

private def poly (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private theorem certificate : ∀ j ∈ range 16,
    let x := BL09.width j - 2/10^9 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ poly x ≤ edges.getD (j+1) 0 / edges.getD j 0 := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of two billionths in every band. -/
theorem band_numeric (hn : threshold ≤ N) (hi : i < 16) :
    (BL09.width i:ℝ) - 2/10^9 ≤ ∑ p ∈ J12a.band N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold poly at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb⟩ := BL09.endpoints hi
  have ha0 : 0 < edge i := by linarith
  refine le_trans ?_ (band_lower hn hi)
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

theorem band0 (hn : threshold ≤ N) :
    0.187682162 ≤ ∑ p ∈ J12a.band N 0, 1/((p:ℝ)-1) := by
  refine le_trans ?_ (band_numeric hn (by decide : 0 < 16))
  norm_num [BL09.width,List.getD]

theorem band1 (hn : threshold ≤ N) :
    0.129356020 ≤ ∑ p ∈ J12a.band N 1, 1/((p:ℝ)-1) := by
  refine le_trans ?_ (band_numeric hn (by decide : 1 < 16))
  norm_num [BL09.width,List.getD]

theorem band2 (hn : threshold ≤ N) :
    0.118247826 ≤ ∑ p ∈ J12a.band N 2, 1/((p:ℝ)-1) := by
  refine le_trans ?_ (band_numeric hn (by decide : 2 < 16))
  norm_num [BL09.width,List.getD]

/-- The second layer omits exactly the diagonal terms in the ordered square. -/
theorem layers (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Z10.layer s 1 = Z10.mass s ∧
    2 * Z10.layer s 2 = Z10.mass s ^ 2 - ∑ p ∈ s, (1/((p:ℝ)-1))^2 := by
  induction s using Finset.induction_on with
  | empty => simp [Z10.layer,Z10.mass,
      powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < 1 by simp),
      powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < 2 by simp)]
  | @insert p s hp ih =>
    have pr := hs p (mem_insert_self _ _)
    have h : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have he : Z10.mass (insert p s) = 1/((p:ℝ)-1) + Z10.mass s := sum_insert hp
    obtain ⟨a,b⟩ := ih h
    rw [Z10.layer_insert pr hp h 0,Z10.layer_insert pr hp h 1,Z10.layer_zero,
      he,sum_insert hp,a]
    constructor
    · ring
    · linarith only [b]

/-- For any subfamily of eligible late primes, the loss from requiring
two distinct prime factors is at most one part in ten to the twentieth
of the first layer. -/
theorem pair_lower (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ G19.late N)
    {m : ℝ} (hm : 1/10^20 ≤ m) (hl : m ≤ Z10.mass s) :
    m * (m - 1/10^20) / 2 ≤ Z10.layer s 2 := by
  have hp : ∀ p ∈ s, p.Prime := fun _ h => (F18.mem_late.mp (mem_filter.mp (hs h)).1).1
  have hd : ∑ p ∈ s, (1/((p:ℝ)-1))^2 ≤ Z10.mass s * (1/10^20) := by
    rw [Z10.mass,sum_mul]
    refine sum_le_sum fun p h => ?_
    obtain ⟨pr,l,u⟩ := F18.mem_late.mp (mem_filter.mp (hs h)).1
    have hb : p ∈ block N Sift.ordinary 0.2945 := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr u,pr⟩,fun he => l.not_gt (mem_range.mp (mem_filter.mp he).1)⟩
    have hbig := (big hn (by norm_num [Sift.ordinary] : 0.01 ≤ Sift.ordinary) hb).1
    have h1 : 0 < (p:ℝ)-1 := by linarith
    rw [sq]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num)
      (by linarith)) (by positivity)
  have h := mul_le_mul hl (sub_le_sub hl (le_refl (1/10^20:ℝ)))
    (sub_nonneg.mpr hm) (Z10.mass_nonneg s hp)
  linarith only [h,hd,(layers s hp).2]

/-- The unordered diagonal pair of labels [0,0]. -/
theorem pair00 (hn : threshold ≤ N) :
    0.0176122969 ≤ Z10.layer (J12a.band N 0) 2 :=
  le_trans (by norm_num) (pair_lower hn (filter_subset _ _) (by norm_num) (band0 hn))

theorem pair11 (hn : threshold ≤ N) :
    0.0083664899 ≤ Z10.layer (J12a.band N 1) 2 :=
  le_trans (by norm_num) (pair_lower hn (filter_subset _ _) (by norm_num) (band1 hn))

theorem pair22 (hn : threshold ≤ N) :
    0.0069912741 ≤ Z10.layer (J12a.band N 2) 2 :=
  le_trans (by norm_num) (pair_lower hn (filter_subset _ _) (by norm_num) (band2 hn))

/-- Distinct labels force distinct prime factors, so there is no diagonal
correction or division by two. -/
theorem cross {i j : ℕ} (N : ℕ) (h : i ≠ j) :
    (∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, 1 / ((p*q).totient:ℝ)) =
      Z10.mass (J12a.band N i) * Z10.mass (J12a.band N j) := by
  rw [Z10.mass,Z10.mass,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have qr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hne : p ≠ q := by
    rintro rfl
    exact h ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  rw [Nat.totient_mul ((Nat.coprime_primes pr qr).mpr hne),Nat.totient_prime pr,
    Nat.totient_prime qr,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub qr.one_le,
    Nat.cast_one,one_div,one_div,one_div,mul_inv]

theorem pair01 (hn : threshold ≤ N) :
    0.0242778175 ≤ ∑ p ∈ J12a.band N 0, ∑ q ∈ J12a.band N 1, 1 / ((p*q).totient:ℝ) := by
  rw [cross N (by decide : 0 ≠ 1)]
  exact le_trans (by norm_num) (mul_le_mul (band0 hn) (band1 hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.187682162).trans (band0 hn)))

theorem pair02 (hn : threshold ≤ N) :
    0.0221930076 ≤ ∑ p ∈ J12a.band N 0, ∑ q ∈ J12a.band N 2, 1 / ((p*q).totient:ℝ) := by
  rw [cross N (by decide : 0 ≠ 2)]
  exact le_trans (by norm_num) (mul_le_mul (band0 hn) (band2 hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.187682162).trans (band0 hn)))

theorem pair12 (hn : threshold ≤ N) :
    0.0152960681 ≤ ∑ p ∈ J12a.band N 1, ∑ q ∈ J12a.band N 2, 1 / ((p*q).totient:ℝ) := by
  rw [cross N (by decide : 1 ≠ 2)]
  exact le_trans (by norm_num) (mul_le_mul (band1 hn) (band2 hn) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 0.129356020).trans (band1 hn)))

theorem early_mass (hn : threshold ≤ N) : 0.435286008 ≤ Z10.mass (Duo55.early N) := by
  have hm : ∀ q ∈ Duo55.early N, level N q ∈ range 3 :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have he (i : ℕ) (hi : i < 3) :
      (Duo55.early N).filter (fun q => level N q = i) = J12a.band N i := by
    ext q
    simp only [Duo55.early, J12a.band, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt hi⟩, h.2⟩⟩
  rw [Z10.mass,← sum_fiberwise_of_maps_to hm]
  simp only [sum_range_succ,sum_range_zero,zero_add,he 0 (by decide),he 1 (by decide),
    he 2 (by decide)]
  linarith only [band0 hn,band1 hn,band2 hn]

/-- All unordered pairs in the first three eligible bands. -/
theorem reciprocal_lower (hn : threshold ≤ N) : 0.0947369543 ≤ Duo55.reciprocal N :=
  le_trans (by norm_num) (pair_lower hn (filter_subset _ _) (by norm_num) (early_mass hn))

end Article169.BD11
