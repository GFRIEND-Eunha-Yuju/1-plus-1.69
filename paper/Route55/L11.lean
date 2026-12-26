import Route54.U11

/-! An explicit one-sided Mertens estimate. Compare the finite prime
product at one with the absolutely convergent product at 1 + 6/T.
The cost of this shift is controlled by finite logarithmic moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.BL11
open Real Finset Sift Moment Filter
variable {T : ℝ} {N p : ℕ}

private theorem zeta_bound {d : ℝ} (hd : 0 < d) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 - (p:ℝ)^(-1-d))⁻¹) ≤ 1 + 1/d := by
  let a : ℝ := -1-d
  have ha : a < -1 := by unfold a; linarith
  let f : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)^a
    map_one' := by simp
    map_mul' := by intro x y; rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
  have hsum : Summable f := Real.summable_nat_rpow.mpr ha
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum s
  rw [filter_true_of_mem hs] at he
  refine he.le.trans ((Summable.tsum_subtype_le f _ (fun n =>
    show 0 ≤ (n:ℝ)^a by positivity) hsum).trans ?_)
  have anti : AntitoneOn (fun t : ℝ => t^a) (Set.Ici (1:ℝ)) :=
    fun _ hx _ _ h => rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) h (by linarith)
  have hu := AntitoneOn.tsum_comp_add_le_integral (f:=fun t : ℝ => t^a) 1
    (by simpa using anti) (integrableOn_Ioi_rpow_of_lt ha (by norm_num))
    (fun t ht => rpow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ ↑(1:ℕ)) ht.le) _)
  rw [integral_Ioi_rpow_of_lt ha (by norm_num), Nat.cast_one, Real.one_rpow,
    show a+1 = -d by unfold a; ring, neg_div_neg_eq] at hu
  rw [← hsum.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one]
  change (↑(0:ℕ):ℝ)^a + (↑(1:ℕ):ℝ)^a + _ ≤ _
  rw [Nat.cast_zero, zero_rpow (by linarith : a ≠ 0), Nat.cast_one, one_rpow, zero_add]
  exact add_le_add le_rfl hu

private def box (T : ℝ) := ⌊exp T⌋₊.primesLE
private def w (p : ℕ) := log p / ((p:ℝ)-1)
private def mom (T : ℝ) (j : ℕ) :=
  ∑ p ∈ box T, (log p / T)^(j+1) / ((p:ℝ)-1)

private theorem box_mem (hp : p.Prime) : p ∈ box T ↔ log p ≤ T := by
  rw [box, Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ)<p)]

private theorem window_sum (hT : 0 ≤ T) :
    T - 5 ≤ ∑ p ∈ box T, w p ∧ (∑ p ∈ box T, w p) ≤ T + 5 := by
  let n := ⌊exp T⌋₊
  have hf : exp T < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : 2 ≤ n
  · have h2 : (2:ℝ) ≤ n := by exact_mod_cast h
    have h0 : (0:ℝ) < n := by linarith
    have hu := (log_le_iff_le_exp h0).mpr (Nat.floor_le (exp_pos T).le)
    have hl := log_le_log (exp_pos T) (show exp T ≤ 2*(n:ℝ) by linarith)
    rw [log_exp, log_mul (by norm_num) h0.ne'] at hl
    obtain ⟨l,r⟩ := Window.bracket h
    change T - 5 ≤ Window.B n ∧ Window.B n ≤ T + 5
    constructor <;> linarith only [hu,hl,l,r,log_two_lt_d9]
  have h1 : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  have e : box T = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp =>
    h ((Nat.prime_of_mem_primesLE hp).two_le.trans (Nat.le_of_mem_primesLE hp))
  rw [e,sum_empty]
  constructor <;> linarith only [hT,hf,h1,add_one_le_exp T]

private theorem moment_algebra {S B : ℝ} (hT : 10^30 ≤ T) {j : ℕ}
    (h : |S - T| ≤ 5)
    (hh : |(S * T^j - B) - (j:ℝ)/(j+1)*T^(j+1)| ≤ 5 * T^j) :
    |B / T^(j+1) - 1/((j:ℝ)+1)| ≤ 1/10^20 := by
  have ht : 0 < T := by linarith
  have E : B / T^(j+1) - 1/((j:ℝ)+1) =
      ((S-T)*T^j - ((S*T^j-B)-(j:ℝ)/(j+1)*T^(j+1)))/T^(j+1) := by
    rw [pow_succ]; field_simp; ring
  rw [E,abs_div,abs_of_pos (by positivity :0<T^(j+1)),div_le_iff₀ (by positivity)]
  have h₁ : |(S-T)*T^j| ≤ 5*T^j := by
    rw [abs_mul,abs_of_pos (by positivity : 0<T^j)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (abs_sub _ _).trans ((add_le_add h₁ hh).trans ?_)
  rw [pow_succ T]
  linarith only [mul_le_mul_of_nonneg_left hT (pow_nonneg ht.le j),pow_nonneg ht.le j]

private theorem moment_error (hT : 10^30 ≤ T) (j : ℕ) :
    |mom T j - 1/((j:ℝ)+1)| ≤ 1/10^20 := by
  have ht : 0 < T := by linarith
  have h := abs_le.mpr (show -5 ≤ (∑ p ∈ box T, w p) - T ∧
      (∑ p ∈ box T, w p) - T ≤ 5 by
    constructor <;> linarith only [(window_sum ht.le).1,(window_sum ht.le).2])
  have eq : mom T j = (∑ p ∈ box T, w p * (log p)^j) / T^(j+1) := by
    rw [mom,sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [w, div_pow, pow_succ (log p)]
    ring
  rw [eq]
  refine moment_algebra hT h ?_
  by_cases hj : j = 0
  · subst j; simp
  have hj' : 1 ≤ j := by omega
  have hh := M61.weighted_integral_error (E:=5) ht.le hj' (f:=fun u =>
      ∑ p ∈ box T, if log p ≤ u then w p else 0) (by
        intro u hu
        have e : (box T).filter (fun p : ℕ => log p ≤ u) = box u := by
          ext p
          by_cases hp : p.Prime
          · rw [mem_filter,box_mem hp,box_mem hp]
            exact and_iff_right_of_imp fun h => h.trans hu.2
          simp [box,Nat.mem_primesLE,hp]
        rw [← sum_filter,e]
        exact window_sum hu.1)
    (M60.layer_integrable (box T) w (fun p => log p) T j)
  rw [M60.layer_integral _ _ _ ht hj' (by
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    exact ⟨log_nonneg (by exact_mod_cast pr.one_le),(box_mem pr).mp hp⟩)] at hh
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hh
  exact hh

private def P (n : ℕ) (x : ℝ) := ∑ i ∈ range n, (-x)^i / (i.factorial:ℝ)
private def b (j : ℕ) := -((-6:ℝ)^(j+1)/((j+1).factorial:ℝ))

private theorem derivP (n : ℕ) (x : ℝ) : HasDerivAt (P (n+1)) (-P n x) x := by
  have eq : P (n+1) = fun u => (∑ i ∈ range n, (-u)^(i+1)/((i+1).factorial:ℝ)) + 1 := by
    funext u
    rw [P,sum_range_succ']
    simp
  rw [eq,P,← sum_neg_distrib]
  apply HasDerivAt.add_const
  refine HasDerivAt.fun_sum (A := fun i u => (-u)^(i+1)/((i+1).factorial:ℝ)) ?_
  intro i _
  convert ((((hasDerivAt_id' x).neg).pow (i+1)).div_const ((i+1).factorial:ℝ)) using 1
  simp only [Pi.neg_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

private theorem taylor_aux (n : ℕ) (hn : Odd n) {y : ℝ} (hy : 0 ≤ y) :
    1-exp (-(6*y)) ≤ ∑ j ∈ range n, b j * y^(j+1) := by
  have hm : AntitoneOn (fun u => exp u * P (n+1) u) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u => exp u * P (n+1) u + exp u * (-P n u)) (convex_Ici _)
      (by
        apply Continuous.continuousOn
        apply Continuous.mul (Real.continuous_exp)
        unfold P
        exact continuous_finsetSum _ fun i _ => by fun_prop) (fun u _ =>
        ((Real.hasDerivAt_exp u).mul (derivP n u)).hasDerivWithinAt) ?_
    intro u hu
    have h : 0 ≤ u := interior_subset hu
    have e : P (n+1) u = P n u + (-u)^n/(Nat.factorial n:ℝ) := Finset.sum_range_succ _ n
    rw [e]
    have hneg : (-u)^n ≤ 0 := by
      rw [hn.neg_pow]
      exact neg_nonpos.mpr (pow_nonneg h n)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (exp_pos u).le
      (div_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg (α:=ℝ) (Nat.factorial n)))]
  have hx : 0 ≤ 6*y := by positivity
  have h := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have p0 : P (n+1) 0 = 1 := by rw [P,sum_range_succ']; simp
  dsimp only at h
  rw [p0,exp_zero,one_mul] at h
  have hlo : P (n+1) (6*y) ≤ exp (-(6*y)) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]; exact h
  refine (sub_le_sub_left hlo 1).trans_eq ?_
  rw [P,sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,add_comm _ (1:ℝ),
    sub_add_cancel_left,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← neg_mul, mul_pow]
  unfold b
  ring

private theorem taylor {y : ℝ} (hy : 0 ≤ y) :
    1-exp (-(6*y)) ≤ ∑ j ∈ range 19, b j * y^(j+1) :=
  taylor_aux 19 (by decide) hy

private def shift (T : ℝ) (p : ℕ) := (1-exp (-(6*(log p/T))))/((p:ℝ)-1)

private theorem numerical :
    ∑ j ∈ range 19, (b j * (1/((j:ℝ)+1)) + |b j| *(1/10^20)) ≤ 2.3694 := by
  norm_num [b,sum_range_succ,Nat.factorial]

private theorem exp_bound : exp 2.3695 ≤ 10.693 := by
  rw [show (2.3695:ℝ) = (3:ℕ)* (2.3695/3:ℝ) by norm_num,exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le
    (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by norm_num)) _).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

private theorem cost (hT : 10^30 ≤ T) : ∑ p ∈ box T, shift T p ≤ 2.3694 := by
  calc
    _ ≤ ∑ p ∈ box T, ∑ j ∈ range 19, b j * ((log p/T)^(j+1)/((p:ℝ)-1)) := by
      refine sum_le_sum fun p hp => ?_
      have pr := Nat.prime_of_mem_primesLE hp
      simp only [← mul_div_assoc,← sum_div]
      exact div_le_div_of_nonneg_right
        (taylor (div_nonneg (log_nonneg (by exact_mod_cast pr.one_le)) (by linarith)))
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
    _ = ∑ j ∈ range 19, b j * mom T j := by rw [sum_comm]; simp only [mom,mul_sum]
    _ ≤ ∑ j ∈ range 19, (b j * (1/((j:ℝ)+1)) + |b j| *(1/10^20)) := by
      refine sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_left (moment_error hT j) (abs_nonneg (b j))
      rw [← abs_mul] at h
      linarith only [(le_abs_self _).trans h]
    _ ≤ 2.3694 := numerical

private theorem all_cost (hn : threshold ≤ N) (he : Even N)
    (hT : 10^30 ≤ T) (et : T = ordinary * log N) :
    ∑ p ∈ insert 2 (whole N), shift T p ≤ 2.3695 := by
  have ht : 0 < T := by linarith
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  have hs : ∀ p ∈ s, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    exact (spec he p h).1
  let out := s.filter (fun p : ℕ => ¬ log p ≤ T)
  have sub : out ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    rcases mem_insert.mp h with rfl|h
    · exact False.elim (hp' (by push_cast; linarith only [hT,log_two_lt_d9]))
    rcases mem_union.mp h with hv | hv
    · exact False.elim (hp' (by rw [et]; exact ((div_lt_iff₀ hl).mp (mem_filter.mp hv).2.1).le))
    exact (mem_filter.mp hv).1
  have ht' := Moment.tail hn _ sub (by
    intro p hp
    have h := lt_of_not_ge (mem_filter.mp hp).2
    rw [et] at h
    exact (Moment.large hn).trans (lt_log_iff_exp_lt (show (0:ℝ) < p by
      exact_mod_cast (hs p (mem_filter.mp hp).1).pos) |>.mp h).le)
  rw [← sum_filter_add_sum_filter_not s (fun p : ℕ => log p ≤ T)]
  refine (add_le_add (le_trans ?_ (cost hT))
    (le_trans ?_ (mul_le_mul_of_nonneg_left ht' (show 0 ≤ 18/T by positivity)))).trans ?_
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp =>
      (box_mem (hs p (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).2) ?_
    intro p hp _
    have h := (Nat.prime_of_mem_primesLE hp).one_le
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast h
    have l := log_nonneg h1
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))) (sub_nonneg.mpr h1)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p (mem_filter.mp hp).1).two_le
    have h1 : (0:ℝ) < p-1 := by linarith
    have l := log_nonneg (show (1:ℝ) ≤ p by linarith)
    unfold shift
    refine (div_le_div_of_nonneg_right (show 1-exp (-(6*(log p/T))) ≤ 6*(log p/T)
      by linarith only [add_one_le_exp (-(6*(log p/T)))]) h1.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h2 l]
  · rw [mul_one,← le_sub_iff_add_le',div_le_iff₀ ht]
    linarith

private theorem compare_factor (ht : 0 < T) (hp : p.Prime) :
    (1-1/(p:ℝ))⁻¹ ≤ exp (shift T p) * (1-(p:ℝ)^(-1-6/T))⁻¹ := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have he : (p:ℝ)^(-1-6/T) = (p:ℝ)⁻¹ * exp (-(6*(log p/T))) := by
    rw [sub_eq_add_neg, rpow_add hp0,rpow_neg_one,rpow_def_of_pos hp0]
    congr 2
    ring
  have l := log_nonneg h.le
  have h1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  have h2 : (p:ℝ)⁻¹ * exp (-(6*(log p/T))) ≤ (p:ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [he,←div_eq_mul_inv, le_div_iff₀ (by linarith)]
  refine le_trans (le_of_eq ?_) (add_one_le_exp _)
  have h3 : (0:ℝ) < p-1 := by linarith
  have h4 : 0 < 1-1/(p:ℝ) := by rw [one_div]; linarith
  unfold shift
  field_simp
  ring

/-- Finite odd prime product with the prime divisors of the target included. -/
theorem product_lower (hn : threshold ≤ N) (he : Even N) :
    12.89 / log N ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) := by
  let T := ordinary * log N
  have hT : 10^30 ≤ T := by unfold T ordinary; linarith only [K15.huge hn]
  have ht : 0 < T := by linarith
  have hl : 0 < log N := by linarith only [K15.huge hn]
  let s := insert 2 (whole N)
  have hs : ∀ p ∈ s, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    exact (spec he p h).1
  have pos (p : ℕ) (hp : p ∈ s) : 0 < 1-1/(p:ℝ) :=
    sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt))
  have hb : (∏ p ∈ s, (1-1/(p:ℝ))⁻¹) ≤ 10.693 * (1+1/(6/T)) := by
    calc
      _ ≤ ∏ p ∈ s, exp (shift T p) * (1-(p:ℝ)^(-1-6/T))⁻¹ :=
        prod_le_prod₀ (fun p hp => (inv_pos.mpr (pos p hp)).le)
          (fun p hp => compare_factor ht (hs p hp))
      _ ≤ _ := by
        rw [prod_mul_distrib,← exp_sum]
        exact mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr (all_cost hn he hT rfl)).trans exp_bound)
          (prod_nonneg fun p hp => nonneg_of_mul_nonneg_right
            ((inv_pos.mpr (pos p hp)).le.trans (compare_factor ht (hs p hp))) (exp_pos _))
          |>.trans (mul_le_mul_of_nonneg_left (zeta_bound (by positivity : 0 < 6/T) s hs)
            (by norm_num))
  rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (prod_pos pos)] at hb
  have htwo : 2 ∉ whole N := fun h => (lt_irrefl 2) (spec he 2 h).2
  have ha : 12.89 * (10.693 * (1+1/(6/T))) ≤ 2*log N := by
    rw [one_div,inv_div]
    unfold T ordinary
    linarith only [K15.huge hn]
  have hp : 0 ≤ ∏ p ∈ whole N, (1-1/(p:ℝ)) :=
    prod_nonneg fun p h => (pos p (mem_insert_of_mem h)).le
  unfold s at hb
  rw [prod_insert htwo, Nat.cast_ofNat] at hb
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ha hp,hb]

/-- Ordinary density, uniformly from the project's explicit threshold. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    12.89 * CN N / log N ≤ Q11.density (small N ordinary) := by
  have h := spec he
  have hc := finite_ge_c2 _ h
  have hc0 := P13.c2
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [corrected,U02.density_factorization _ (fun p hp => (h p hp).2),CN,
    show 12.89 * (C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p:ℝ)-1)/((p:ℝ)-2)) / log N = C2 * (12.89 / log N) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) by ring]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul hc (product_lower hn he) (by positivity) (by linarith)
  · refine prod_nonneg fun p hv => ?_
    have h3 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hv).2
    exact div_nonneg (by linarith) (by linarith)

theorem rough_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    11.05233 * H N < sumAP N (small N ordinary) (fun _ => 1) := by
  filter_upwards [J11a.bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  refine lt_of_lt_of_le ?_ (J11a.rough_of_density hn he hb (density hn he))
  exact mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn))

end Article169.BL11
