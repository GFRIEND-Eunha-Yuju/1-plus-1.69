import Route55.Duo55
import Route55.L12
import Route54.U12

/-! Joint bounds for the signed charges and the off-diagonal count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.BD12
open Finset Real Sift Selberg Y15 Thin Filter
variable {N : ℕ}

/-- The original high-sector estimate with the new first-moment input. -/
theorem joint_wide (hn : threshold ≤ N) (he : Even N)
    (h : (∑ q ∈ Thin.latePrimes N, S14.count N q) ≤ 19 * H N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1012.381521 * H N := by
  exact (BL12.aggregate hn h (Ux12.wide hn he)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- The improved linear sieve estimate retains its finite distribution error. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N)
    (h : (∑ q ∈ Thin.latePrimes N, S14.count N q) ≤ 19 * H N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      312.621801 * H N + 70.2 * BL12.error N := by
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [T12.aggregate hn, h, ho, R56.highB_le hn, BL12.high_upper hn he,
    P13.hpos (above hn)]

theorem joint_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ q ∈ Thin.latePrimes N, S14.count N q) ≤ 19 * H N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 312.621802 * H N := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N hE hn he h
  change BL12.error N ≤ H N / 10^149 at hE
  linarith only [joint_error hn he h, hE, P13.hpos (above hn)]


private theorem nested {i j : ℕ} (h : i ≤ j) : primes i ⊆ primes j := by
  intro p hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le h),hp⟩

/-- Insert a unique largest prime from a fresh interval. The original family
and the inserted family are disjoint, even when the residual cutoff is smaller. -/
private theorem insert_gain (he : Even N) {u v w d D : ℕ} {P : Finset ℕ}
    (hwu : w ≤ u) (huv : u ≤ v) (hD : v * d ≤ D)
    (hp : ∀ p ∈ P, p ∈ primes v ∧ p ∉ primes u ∧ ¬p ∣ N) :
    G N u D + 2 * (∑ p ∈ P, Z13.a p) * G N w d ≤ G N v D := by
  let S := P ×ˢ family w d
  let f : ℕ × Finset ℕ → Finset ℕ := fun x => insert x.1 x.2
  have out {p t} (h : p ∈ P) (ht : t ∈ family w d) : p ∉ t :=
    fun hm => (hp p h).2.1 (nested hwu (allowed ht hm))
  have inj : Set.InjOn f (↑S) := by
    rintro ⟨p,t⟩ hx ⟨q,s⟩ hy h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨h₃,h₄⟩ := mem_product.mp hy
    change insert p t = insert q s at h
    have hpq : p = q := (mem_insert.mp (h ▸ mem_insert_self p t : p ∈ insert q s)).resolve_right
      (out h₁ h₄)
    subst q
    have ht := congrArg (fun r : Finset ℕ => r.erase p) h
    simp only [erase_insert (out h₁ h₂),erase_insert (out h₁ h₄)] at ht
    exact Prod.ext rfl ht
  have sub : family u D ∪ S.image f ⊆ family v D := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact mem_family.mpr ⟨(allowed h).trans (nested huv),(mem_family.mp h).2⟩
    obtain ⟨⟨p,r⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    have hv := (hp p h₁).1
    refine mem_family.mpr ⟨insert_subset hv ((allowed h₂).trans (nested (hwu.trans huv))),?_⟩
    change modulus (insert p r) ≤ D
    rw [modulus,prod_insert (out h₁ h₂)]
    exact (Nat.mul_le_mul (mem_range.mp (mem_filter.mp hv).1).le (mem_family.mp h₂).2).trans hD
  have hd : Disjoint (family u D) (S.image f) := by
    rw [disjoint_left]
    intro t ht hx
    obtain ⟨⟨p,r⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,_⟩ := mem_product.mp hy
    exact (hp p h₁).2.1 (allowed ht (mem_insert_self p r))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Y05.g (a N)) sub
    (fun _ ht _ => (Y05.g_pos (a_bounds he v D _ ht)).le))
  rw [sum_union hd,sum_image inj]
  refine add_le_add le_rfl ?_
  unfold S
  rw [sum_product,mul_sum,sum_mul]
  refine sum_le_sum fun p h => ?_
  rw [G,mul_sum]
  refine sum_le_sum fun t ht => ?_
  change _ ≤ Y05.g (a N) (insert p t)
  rw [Y05.g,Y05.g,prod_insert (out h ht)]
  refine mul_le_mul_of_nonneg_right ?_ (Y05.g_pos (a_bounds he w d t ht)).le
  have hpr := (mem_filter.mp (hp p h).1).2
  have hpos : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have ha := (a_mem_Ioo he hpr).2
  rw [a,ite_eq_right (hp p h).2.2] at ha ⊢
  rw [Z13.a,mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
  have h₀ : (0:ℝ) < p := by linarith
  field_simp
  linarith

variable {x y w d C : ℝ}
private def band (N : ℕ) (x y : ℝ) :=
  F11.eligible N (L12.primeBand N y) \ L12.primeBand N x

private theorem band_lower (hn : threshold ≤ N) (hx : ordinary ≤ x)
    (hy : x ≤ y) (hu : y ≤ 0.16) :
    2 * ((y-x)/(y+x)) - 0.000002 ≤ ∑ p ∈ band N x y, Z13.a p := by
  have h0 : 0 < x := lt_of_lt_of_le (by norm_num [ordinary]) hx
  have h1 := h0.trans_le hy
  have lo := L12.prefix_lower hn (hx.trans hy) (by linarith only [hu])
  have hi := G10.prefix_lt hn hx (C:=log (x / 0.0870321)) (by
    rw [exp_log (by positivity),← mul_div_assoc,lt_div_iff₀ (by norm_num)]
    linarith only [h0])
  have hm : (∑ p ∈ F11.eligible N (L12.primeBand N y) ∩ L12.primeBand N x, Z13.a p)
      ≤ log (x / 0.0870321) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (inter_subset_right) ?_) hi.le
    intro p hp _
    have hp' := (mem_filter.mp (mem_sdiff.mp hp).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp'.one_le))
  have hl := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ y+x))
    ((div_lt_one (by positivity : 0 < y+x)).mpr (show y-x < y+x by linarith)) 1
  rw [show (1+(y-x)/(y+x))/(1-(y-x)/(y+x)) = y/x by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)) |>.ne')]
    field_simp
    ring] at hl
  norm_num only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at hl
  have hlog := log_le_sub_one_of_pos (by norm_num [ordinary] : 0 < ordinary / 0.0870321)
  rw [log_div (by norm_num [ordinary]) (by norm_num)] at hlog
  rw [log_div h1.ne' (by norm_num [ordinary])] at lo
  rw [log_div h0.ne' (by norm_num)] at hm
  rw [log_div h1.ne' h0.ne'] at hl
  have heq := sum_inter_add_sum_sdiff (F11.eligible N (L12.primeBand N y)) (L12.primeBand N x) Z13.a
  unfold band
  unfold ordinary at lo hlog
  linarith only [hl,hm,lo,hlog,heq]


private def mass (N : ℕ) (x d : ℝ) := CN N * G N (Cut.z N x) (Cut.z N d)

/-- Cantelli at an arbitrary residual logarithmic level. -/
private theorem start (hn : threshold ≤ N) (he : Even N) (x d c q C : ℝ)
    (hx : 0.01 ≤ x) (hd : 0.01 ≤ d) (hc : 0 < c) (hq : 0 < q) (hq' : q ≤ 1)
    (hp : 0 < d-2*x+c-0.000001)
    (hr : (x+0.000001)^2+c^2 ≤ (1-q)*(d-2*x+c-0.000001)^2)
    (hC : C * 0.774^2 ≤ 0.8713 * q * x^2) :
    C * log N ^ 2 ≤ mass N x d := by
  let z := Cut.z N x
  let D := Cut.z N d
  have hz : 3 ≤ z := R51.three_le_z hn hx
  have hD : 2 ≤ D := le_trans (by decide) (R51.three_le_z hn hd)
  have hl := Sector.at_tower hn
  have hL : 0 < log N := by linarith only [hl]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  have hx0 : 0 < x := by linarith
  let t := log D - K13.L N z + c * log N
  have hu : log z ≤ x * log N + 1 := (R51.log_z hn hx).2
  have ht : (d-2*x+c-0.000001)*log N ≤ t := by
    unfold t
    linarith only [hl,hu,(R51.log_z hn hd).1,M68.first N (show 2 ≤ z by omega)]
  have ht0 := (mul_pos hp hL).trans_le ht
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have ht' : log z + 25 ≤ (x+0.000001)*log N := by linarith only [hl,hu]
  have hret : q ≤ 1 - ((log z)^2 + 50 * log z + (c*log N)^2) / t^2 := by
    rw [le_sub_comm,div_le_iff₀ (pow_pos ht0 2)]
    linarith only [pow_le_pow_left₀ (by positivity) ht' 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hp hL).le ht 2) (sub_nonneg.mpr hq'),
      mul_le_mul_of_nonneg_right hr (sq_nonneg (log N))]
  have hg : K13.A N z * q ≤ G N z D := by
    refine (mul_le_mul_of_nonneg_left hret ha.le).trans
      (F15.cantelli he hD (mul_pos hc hL) ht0 ?_)
    rw [F14.variance he]
    exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) ha.le
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun _ h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hf : v * log N * x ≤ 0.774 :=
    (le_div_iff₀ hx0).mp (F16.density_bound_div hn hz hx (R51.log_z hn hx).1)
  have hprod : 0.8713 ≤ CN N * K13.A N z * v^2 :=
    G13.product_lower_strong (zero_lt_one.trans (above hn)) he hz
  change _ ≤ CN N * G N z D
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hcn.le)
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 0.774^2)
  linarith only [mul_le_mul_of_nonneg_right hprod (show 0 ≤ log N ^ 2 * q * x^2 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2)
      (show 0 ≤ CN N * K13.A N z * q by positivity),
    mul_le_mul_of_nonneg_right hC (sq_nonneg (log N))]


/-- Peel one interval of large primes from the Selberg mass. -/
private theorem step (hn : threshold ≤ N) (he : Even N) (x y w d e R : ℝ)
    (hx : ordinary ≤ x) (hy : x ≤ y) (hu : y ≤ 0.16) (hw : w ≤ x)
    (he' : 0.01 ≤ e) (hd : y+e+0.00001 ≤ d)
    (hr : R ≤ 2 * (2 * ((y-x)/(y+x)) - 0.000002)) :
    mass N x d + R * mass N w e ≤ mass N y d := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hy' : 0.01 ≤ y := le_trans (by norm_num [ordinary]) (hx.trans hy)
  have hz : 0.01 ≤ d := by linarith
  have mono {u v : ℝ} (h : u ≤ v) : Cut.z N u ≤ Cut.z N v :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le h)
  have hmul : Cut.z N y * Cut.z N e ≤ Cut.z N d := by
    have pos {b : ℝ} (hb : 0.01 ≤ b) : 0 < (Cut.z N b:ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
    have hp := pos hy'
    have hp' := pos he'
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,← log_le_log_iff (mul_pos hp hp') (pos hz),
      log_mul hp.ne' hp'.ne']
    linarith only [Sector.at_tower hn,(R51.log_z hn hy').2,(R51.log_z hn he').2,
      (R51.log_z hn hz).1,mul_le_mul_of_nonneg_right hd (log_pos hN).le]
  have h := insert_gain (P:=band N x y) he (mono hw) (mono hy) hmul (by
    intro p hp
    obtain ⟨hm,hout⟩ := mem_sdiff.mp hp
    obtain ⟨hm,hnd⟩ := mem_filter.mp hm
    obtain ⟨hm,hlo⟩ := mem_sdiff.mp hm
    exact ⟨hm,fun hp' => hout (mem_sdiff.mpr ⟨hp',hlo⟩),hnd⟩)
  have hg := G_pos he (show 1 ≤ Cut.z N e from le_trans (by decide) (R51.three_le_z hn he'))
    (Cut.z N w)
  have hb := hr.trans (mul_le_mul_of_nonneg_left (band_lower hn hx hy hu) (by norm_num))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  unfold mass
  rw [mul_left_comm R, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hg.le)).trans h) hc

/-- The numerical Selberg level leaves room for the endpoint error, as in U12. -/
private theorem endpoint (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    Selberg.norm N (Cut.z N 0.49999) z ^ 2 ≤ H N / 10^100 := by
  let D := Cut.z N 0.49999
  have hd : 3 ≤ D := R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999)
  have hu : log D ≤ 0.49999 * log N + 1 := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999)).2
  have hL := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have h : Selberg.norm N D z ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (show log D ≤ log N by linarith only [hu,hL]) 1) hd'.le)
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family z D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  refine (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) h 2).trans ?_
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hd'.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul (by norm_num) hN.ne']
  norm_num only [Nat.cast_ofNat]
  have h₀ := log_le_sub_one_of_pos (show 0 < ((65:ℝ)/100)⁻¹ by norm_num)
  rw [log_inv] at h₀
  linarith only [hu, hL, h₀, Sector.log_cut hL, log_le_log hp (show log N ≤ 1 + log N by linarith),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

private theorem residual100 (hn : threshold ≤ N) (he : Even N) :
    0.011569658 * log N ^ 2 ≤ mass N 0.1 0.39398 := by
  have base : 0.0096845 * log N ^ 2 ≤ mass N 0.088 0.39398 := by
    apply start hn he 0.088 0.39398 0.035526 0.8598567 <;> norm_num
  have m88 : 0.007489116 * log N ^ 2 ≤ mass N 0.088 0.29997 := by
    apply start hn he 0.088 0.29997 0.062467 0.6649354 <;> norm_num
  have s88 : mass N 0.088 0.39398 + 0.1318641 * mass N 0.088 0.29997 ≤
      mass N 0.094 0.39398 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.007255942 * log N ^ 2 ≤ mass N 0.09018 0.29397 := by
    apply start hn he 0.09018 0.29397 0.071582 0.6134619 <;> norm_num
  have s94 : mass N 0.094 0.39398 + 0.1237073 * mass N 0.09018 0.29397 ≤
      mass N 0.1 0.39398 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, sq_nonneg (log N)]

private theorem residual106 (hn : threshold ≤ N) (he : Even N) :
    0.012200462 * log N ^ 2 ≤ mass N 0.106 0.38798 := by
  have base : 0.009607203 * log N ^ 2 ≤ mass N 0.088 0.38798 := by
    apply start hn he 0.088 0.38798 0.036532 0.8529938 <;> norm_num
  have m88 : 0.007236209 * log N ^ 2 ≤ mass N 0.088 0.29397 := by
    apply start hn he 0.088 0.29397 0.065644 0.6424806 <;> norm_num
  have s88 : mass N 0.088 0.38798 + 0.1318641 * mass N 0.088 0.29397 ≤
      mass N 0.094 0.38798 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.006962771 * log N ^ 2 ≤ mass N 0.08833 0.28797 := by
    apply start hn he 0.08833 0.28797 0.070094 0.6135923 <;> norm_num
  have s94 : mass N 0.094 0.38798 + 0.1237073 * mass N 0.08833 0.28797 ≤
      mass N 0.1 0.38798 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.006675646 * log N ^ 2 ≤ mass N 0.08649 0.28197 := by
    apply start hn he 0.08649 0.28197 0.068635 0.6135864 <;> norm_num
  have s100 : mass N 0.1 0.38798 + 0.1165008 * mass N 0.08649 0.28197 ≤
      mass N 0.106 0.38798 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, sq_nonneg (log N)]

private theorem residual112 (hn : threshold ≤ N) (he : Even N) :
    0.012687004 * log N ^ 2 ≤ mass N 0.112 0.38198 := by
  have base : 0.009524445 * log N ^ 2 ≤ mass N 0.088 0.38198 := by
    apply start hn he 0.088 0.38198 0.037596 0.8456459 <;> norm_num
  have m88 : 0.006962293 * log N ^ 2 ≤ mass N 0.088 0.28797 := by
    apply start hn he 0.088 0.28797 0.069161 0.6181604 <;> norm_num
  have s88 : mass N 0.088 0.38198 + 0.1318641 * mass N 0.088 0.28797 ≤
      mass N 0.094 0.38198 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.006675646 * log N ^ 2 ≤ mass N 0.08649 0.28197 := by
    apply start hn he 0.08649 0.28197 0.068635 0.6135864 <;> norm_num
  have s94 : mass N 0.094 0.38198 + 0.1237073 * mass N 0.08649 0.28197 ≤
      mass N 0.1 0.38198 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.006394566 * log N ^ 2 ≤ mass N 0.08465 0.27597 := by
    apply start hn he 0.08465 0.27597 0.067176 0.6135803 <;> norm_num
  have s100 : mass N 0.1 0.38198 + 0.1165008 * mass N 0.08465 0.27597 ≤
      mass N 0.106 0.38198 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.006119532 * log N ^ 2 ≤ mass N 0.08281 0.26997 := by
    apply start hn he 0.08281 0.26997 0.065716 0.6135739 <;> norm_num
  have s106 : mass N 0.106 0.38198 + 0.1100877 * mass N 0.08281 0.26997 ≤
      mass N 0.112 0.38198 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, sq_nonneg (log N)]

private theorem residual118 (hn : threshold ≤ N) (he : Even N) :
    0.013047105 * log N ^ 2 ≤ mass N 0.118 0.37598 := by
  have base : 0.009435738 * log N ^ 2 ≤ mass N 0.088 0.37598 := by
    apply start hn he 0.088 0.37598 0.038724 0.8377699 <;> norm_num
  have m88 : 0.006675646 * log N ^ 2 ≤ mass N 0.08649 0.28197 := by
    apply start hn he 0.08649 0.28197 0.068635 0.6135864 <;> norm_num
  have s88 : mass N 0.088 0.37598 + 0.1318641 * mass N 0.08649 0.28197 ≤
      mass N 0.094 0.37598 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.006394566 * log N ^ 2 ≤ mass N 0.08465 0.27597 := by
    apply start hn he 0.08465 0.27597 0.067176 0.6135803 <;> norm_num
  have s94 : mass N 0.094 0.37598 + 0.1237073 * mass N 0.08465 0.27597 ≤
      mass N 0.1 0.37598 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.006119532 * log N ^ 2 ≤ mass N 0.08281 0.26997 := by
    apply start hn he 0.08281 0.26997 0.065716 0.6135739 <;> norm_num
  have s100 : mass N 0.1 0.37598 + 0.1165008 * mass N 0.08281 0.26997 ≤
      mass N 0.106 0.37598 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.005850543 * log N ^ 2 ≤ mass N 0.08097 0.26397 := by
    apply start hn he 0.08097 0.26397 0.064257 0.6135672 <;> norm_num
  have s106 : mass N 0.106 0.37598 + 0.1100877 * mass N 0.08097 0.26397 ≤
      mass N 0.112 0.37598 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.005587599 * log N ^ 2 ≤ mass N 0.07913 0.25797 := by
    apply start hn he 0.07913 0.25797 0.062798 0.6135602 <;> norm_num
  have s112 : mass N 0.112 0.37598 + 0.1043438 * mass N 0.07913 0.25797 ≤
      mass N 0.118 0.37598 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, sq_nonneg (log N)]

private theorem residual124 (hn : threshold ≤ N) (he : Even N) :
    0.013297501 * log N ^ 2 ≤ mass N 0.124 0.36998 := by
  have base : 0.009340547 * log N ^ 2 ≤ mass N 0.088 0.36998 := by
    apply start hn he 0.088 0.36998 0.039922 0.8293182 <;> norm_num
  have m88 : 0.006394566 * log N ^ 2 ≤ mass N 0.08465 0.27597 := by
    apply start hn he 0.08465 0.27597 0.067176 0.6135803 <;> norm_num
  have s88 : mass N 0.088 0.36998 + 0.1318641 * mass N 0.08465 0.27597 ≤
      mass N 0.094 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.006119532 * log N ^ 2 ≤ mass N 0.08281 0.26997 := by
    apply start hn he 0.08281 0.26997 0.065716 0.6135739 <;> norm_num
  have s94 : mass N 0.094 0.36998 + 0.1237073 * mass N 0.08281 0.26997 ≤
      mass N 0.1 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.005850543 * log N ^ 2 ≤ mass N 0.08097 0.26397 := by
    apply start hn he 0.08097 0.26397 0.064257 0.6135672 <;> norm_num
  have s100 : mass N 0.1 0.36998 + 0.1165008 * mass N 0.08097 0.26397 ≤
      mass N 0.106 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.005587599 * log N ^ 2 ≤ mass N 0.07913 0.25797 := by
    apply start hn he 0.07913 0.25797 0.062798 0.6135602 <;> norm_num
  have s106 : mass N 0.106 0.36998 + 0.1100877 * mass N 0.07913 0.25797 ≤
      mass N 0.112 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.005330701 * log N ^ 2 ≤ mass N 0.07729 0.25197 := by
    apply start hn he 0.07729 0.25197 0.061338 0.6135528 <;> norm_num
  have s112 : mass N 0.112 0.36998 + 0.1043438 * mass N 0.07729 0.25197 ≤
      mass N 0.118 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s118 : mass N 0.118 0.36998 + 0.0991695 * mass N 0.07545 0.24597 ≤
      mass N 0.124 0.36998 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, sq_nonneg (log N)]

private theorem residual130 (hn : threshold ≤ N) (he : Even N) :
    0.013450602 * log N ^ 2 ≤ mass N 0.13 0.36398 := by
  have base : 0.009238282 * log N ^ 2 ≤ mass N 0.088 0.36398 := by
    apply start hn he 0.088 0.36398 0.041196 0.8202384 <;> norm_num
  have m88 : 0.006119532 * log N ^ 2 ≤ mass N 0.08281 0.26997 := by
    apply start hn he 0.08281 0.26997 0.065716 0.6135739 <;> norm_num
  have s88 : mass N 0.088 0.36398 + 0.1318641 * mass N 0.08281 0.26997 ≤
      mass N 0.094 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.005850543 * log N ^ 2 ≤ mass N 0.08097 0.26397 := by
    apply start hn he 0.08097 0.26397 0.064257 0.6135672 <;> norm_num
  have s94 : mass N 0.094 0.36398 + 0.1237073 * mass N 0.08097 0.26397 ≤
      mass N 0.1 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.005587599 * log N ^ 2 ≤ mass N 0.07913 0.25797 := by
    apply start hn he 0.07913 0.25797 0.062798 0.6135602 <;> norm_num
  have s100 : mass N 0.1 0.36398 + 0.1165008 * mass N 0.07913 0.25797 ≤
      mass N 0.106 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.005330701 * log N ^ 2 ≤ mass N 0.07729 0.25197 := by
    apply start hn he 0.07729 0.25197 0.061338 0.6135528 <;> norm_num
  have s106 : mass N 0.106 0.36398 + 0.1100877 * mass N 0.07729 0.25197 ≤
      mass N 0.112 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s112 : mass N 0.112 0.36398 + 0.1043438 * mass N 0.07545 0.24597 ≤
      mass N 0.118 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.004835042 * log N ^ 2 ≤ mass N 0.07361 0.23997 := by
    apply start hn he 0.07361 0.23997 0.05842 0.6135371 <;> norm_num
  have s118 : mass N 0.118 0.36398 + 0.0991695 * mass N 0.07361 0.23997 ≤
      mass N 0.124 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 : 0.00459628 * log N ^ 2 ≤ mass N 0.07177 0.23397 := by
    apply start hn he 0.07177 0.23397 0.05696 0.6135286 <;> norm_num
  have s124 : mass N 0.124 0.36398 + 0.0944841 * mass N 0.07177 0.23397 ≤
      mass N 0.13 0.36398 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, sq_nonneg (log N)]

private theorem residual136 (hn : threshold ≤ N) (he : Even N) :
    0.013517098 * log N ^ 2 ≤ mass N 0.136 0.35798 := by
  have base : 0.009128294 * log N ^ 2 ≤ mass N 0.088 0.35798 := by
    apply start hn he 0.088 0.35798 0.042554 0.8104729 <;> norm_num
  have m88 : 0.005850543 * log N ^ 2 ≤ mass N 0.08097 0.26397 := by
    apply start hn he 0.08097 0.26397 0.064257 0.6135672 <;> norm_num
  have s88 : mass N 0.088 0.35798 + 0.1318641 * mass N 0.08097 0.26397 ≤
      mass N 0.094 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.005587599 * log N ^ 2 ≤ mass N 0.07913 0.25797 := by
    apply start hn he 0.07913 0.25797 0.062798 0.6135602 <;> norm_num
  have s94 : mass N 0.094 0.35798 + 0.1237073 * mass N 0.07913 0.25797 ≤
      mass N 0.1 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.005330701 * log N ^ 2 ≤ mass N 0.07729 0.25197 := by
    apply start hn he 0.07729 0.25197 0.061338 0.6135528 <;> norm_num
  have s100 : mass N 0.1 0.35798 + 0.1165008 * mass N 0.07729 0.25197 ≤
      mass N 0.106 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s106 : mass N 0.106 0.35798 + 0.1100877 * mass N 0.07545 0.24597 ≤
      mass N 0.112 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.004835042 * log N ^ 2 ≤ mass N 0.07361 0.23997 := by
    apply start hn he 0.07361 0.23997 0.05842 0.6135371 <;> norm_num
  have s112 : mass N 0.112 0.35798 + 0.1043438 * mass N 0.07361 0.23997 ≤
      mass N 0.118 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.00459628 * log N ^ 2 ≤ mass N 0.07177 0.23397 := by
    apply start hn he 0.07177 0.23397 0.05696 0.6135286 <;> norm_num
  have s118 : mass N 0.118 0.35798 + 0.0991695 * mass N 0.07177 0.23397 ≤
      mass N 0.124 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 : 0.004363563 * log N ^ 2 ≤ mass N 0.06993 0.22797 := by
    apply start hn he 0.06993 0.22797 0.055501 0.6135196 <;> norm_num
  have s124 : mass N 0.124 0.35798 + 0.0944841 * mass N 0.06993 0.22797 ≤
      mass N 0.13 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  have m130 : 0.004136892 * log N ^ 2 ≤ mass N 0.06809 0.22197 := by
    apply start hn he 0.06809 0.22197 0.054042 0.6135102 <;> norm_num
  have s130 : mass N 0.13 0.35798 + 0.0902215 * mass N 0.06809 0.22197 ≤
      mass N 0.136 0.35798 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, m130, s130, sq_nonneg (log N)]

private theorem residual142 (hn : threshold ≤ N) (he : Even N) :
    0.013506284 * log N ^ 2 ≤ mass N 0.142 0.35198 := by
  have base : 0.009009866 * log N ^ 2 ≤ mass N 0.088 0.35198 := by
    apply start hn he 0.088 0.35198 0.044005 0.7999581 <;> norm_num
  have m88 : 0.005587599 * log N ^ 2 ≤ mass N 0.07913 0.25797 := by
    apply start hn he 0.07913 0.25797 0.062798 0.6135602 <;> norm_num
  have s88 : mass N 0.088 0.35198 + 0.1318641 * mass N 0.07913 0.25797 ≤
      mass N 0.094 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.005330701 * log N ^ 2 ≤ mass N 0.07729 0.25197 := by
    apply start hn he 0.07729 0.25197 0.061338 0.6135528 <;> norm_num
  have s94 : mass N 0.094 0.35198 + 0.1237073 * mass N 0.07729 0.25197 ≤
      mass N 0.1 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s100 : mass N 0.1 0.35198 + 0.1165008 * mass N 0.07545 0.24597 ≤
      mass N 0.106 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.004835042 * log N ^ 2 ≤ mass N 0.07361 0.23997 := by
    apply start hn he 0.07361 0.23997 0.05842 0.6135371 <;> norm_num
  have s106 : mass N 0.106 0.35198 + 0.1100877 * mass N 0.07361 0.23997 ≤
      mass N 0.112 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.00459628 * log N ^ 2 ≤ mass N 0.07177 0.23397 := by
    apply start hn he 0.07177 0.23397 0.05696 0.6135286 <;> norm_num
  have s112 : mass N 0.112 0.35198 + 0.1043438 * mass N 0.07177 0.23397 ≤
      mass N 0.118 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.004363563 * log N ^ 2 ≤ mass N 0.06993 0.22797 := by
    apply start hn he 0.06993 0.22797 0.055501 0.6135196 <;> norm_num
  have s118 : mass N 0.118 0.35198 + 0.0991695 * mass N 0.06993 0.22797 ≤
      mass N 0.124 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 : 0.004136892 * log N ^ 2 ≤ mass N 0.06809 0.22197 := by
    apply start hn he 0.06809 0.22197 0.054042 0.6135102 <;> norm_num
  have s124 : mass N 0.124 0.35198 + 0.0944841 * mass N 0.06809 0.22197 ≤
      mass N 0.13 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m130 : 0.003916266 * log N ^ 2 ≤ mass N 0.06625 0.21597 := by
    apply start hn he 0.06625 0.21597 0.052583 0.6135002 <;> norm_num
  have s130 : mass N 0.13 0.35198 + 0.0902215 * mass N 0.06625 0.21597 ≤
      mass N 0.136 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  have m136 : 0.003701686 * log N ^ 2 ≤ mass N 0.06441 0.20997 := by
    apply start hn he 0.06441 0.20997 0.051123 0.6134897 <;> norm_num
  have s136 : mass N 0.136 0.35198 + 0.0863269 * mass N 0.06441 0.20997 ≤
      mass N 0.142 0.35198 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, m130, s130, m136, s136, sq_nonneg (log N)]

private theorem residual148 (hn : threshold ≤ N) (he : Even N) :
    0.013426268 * log N ^ 2 ≤ mass N 0.148 0.34598 := by
  have base : 0.008882215 * log N ^ 2 ≤ mass N 0.088 0.34598 := by
    apply start hn he 0.088 0.34598 0.045558 0.7886243 <;> norm_num
  have m88 : 0.005330701 * log N ^ 2 ≤ mass N 0.07729 0.25197 := by
    apply start hn he 0.07729 0.25197 0.061338 0.6135528 <;> norm_num
  have s88 : mass N 0.088 0.34598 + 0.1318641 * mass N 0.07729 0.25197 ≤
      mass N 0.094 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s94 : mass N 0.094 0.34598 + 0.1237073 * mass N 0.07545 0.24597 ≤
      mass N 0.1 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.004835042 * log N ^ 2 ≤ mass N 0.07361 0.23997 := by
    apply start hn he 0.07361 0.23997 0.05842 0.6135371 <;> norm_num
  have s100 : mass N 0.1 0.34598 + 0.1165008 * mass N 0.07361 0.23997 ≤
      mass N 0.106 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.00459628 * log N ^ 2 ≤ mass N 0.07177 0.23397 := by
    apply start hn he 0.07177 0.23397 0.05696 0.6135286 <;> norm_num
  have s106 : mass N 0.106 0.34598 + 0.1100877 * mass N 0.07177 0.23397 ≤
      mass N 0.112 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.004363563 * log N ^ 2 ≤ mass N 0.06993 0.22797 := by
    apply start hn he 0.06993 0.22797 0.055501 0.6135196 <;> norm_num
  have s112 : mass N 0.112 0.34598 + 0.1043438 * mass N 0.06993 0.22797 ≤
      mass N 0.118 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.004136892 * log N ^ 2 ≤ mass N 0.06809 0.22197 := by
    apply start hn he 0.06809 0.22197 0.054042 0.6135102 <;> norm_num
  have s118 : mass N 0.118 0.34598 + 0.0991695 * mass N 0.06809 0.22197 ≤
      mass N 0.124 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 : 0.003916266 * log N ^ 2 ≤ mass N 0.06625 0.21597 := by
    apply start hn he 0.06625 0.21597 0.052583 0.6135002 <;> norm_num
  have s124 : mass N 0.124 0.34598 + 0.0944841 * mass N 0.06625 0.21597 ≤
      mass N 0.13 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m130 : 0.003701686 * log N ^ 2 ≤ mass N 0.06441 0.20997 := by
    apply start hn he 0.06441 0.20997 0.051123 0.6134897 <;> norm_num
  have s130 : mass N 0.13 0.34598 + 0.0902215 * mass N 0.06441 0.20997 ≤
      mass N 0.136 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m136 : 0.003493151 * log N ^ 2 ≤ mass N 0.06257 0.20397 := by
    apply start hn he 0.06257 0.20397 0.049664 0.6134785 <;> norm_num
  have s136 : mass N 0.136 0.34598 + 0.0863269 * mass N 0.06257 0.20397 ≤
      mass N 0.142 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  have m142 : 0.003290662 * log N ^ 2 ≤ mass N 0.06073 0.19797 := by
    apply start hn he 0.06073 0.19797 0.048205 0.6134667 <;> norm_num
  have s142 : mass N 0.142 0.34598 + 0.0827546 * mass N 0.06073 0.19797 ≤
      mass N 0.148 0.34598 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, m130, s130, m136, s136, m142, s142, sq_nonneg (log N)]

private theorem residual154 (hn : threshold ≤ N) (he : Even N) :
    0.013284131 * log N ^ 2 ≤ mass N 0.154 0.33998 := by
  have base : 0.008744477 * log N ^ 2 ≤ mass N 0.088 0.33998 := by
    apply start hn he 0.088 0.33998 0.047225 0.776395 <;> norm_num
  have m88 : 0.005079848 * log N ^ 2 ≤ mass N 0.07545 0.24597 := by
    apply start hn he 0.07545 0.24597 0.059879 0.6135451 <;> norm_num
  have s88 : mass N 0.088 0.33998 + 0.1318641 * mass N 0.07545 0.24597 ≤
      mass N 0.094 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m94 : 0.004835042 * log N ^ 2 ≤ mass N 0.07361 0.23997 := by
    apply start hn he 0.07361 0.23997 0.05842 0.6135371 <;> norm_num
  have s94 : mass N 0.094 0.33998 + 0.1237073 * mass N 0.07361 0.23997 ≤
      mass N 0.1 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m100 : 0.00459628 * log N ^ 2 ≤ mass N 0.07177 0.23397 := by
    apply start hn he 0.07177 0.23397 0.05696 0.6135286 <;> norm_num
  have s100 : mass N 0.1 0.33998 + 0.1165008 * mass N 0.07177 0.23397 ≤
      mass N 0.106 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 : 0.004363563 * log N ^ 2 ≤ mass N 0.06993 0.22797 := by
    apply start hn he 0.06993 0.22797 0.055501 0.6135196 <;> norm_num
  have s106 : mass N 0.106 0.33998 + 0.1100877 * mass N 0.06993 0.22797 ≤
      mass N 0.112 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 : 0.004136892 * log N ^ 2 ≤ mass N 0.06809 0.22197 := by
    apply start hn he 0.06809 0.22197 0.054042 0.6135102 <;> norm_num
  have s112 : mass N 0.112 0.33998 + 0.1043438 * mass N 0.06809 0.22197 ≤
      mass N 0.118 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 : 0.003916266 * log N ^ 2 ≤ mass N 0.06625 0.21597 := by
    apply start hn he 0.06625 0.21597 0.052583 0.6135002 <;> norm_num
  have s118 : mass N 0.118 0.33998 + 0.0991695 * mass N 0.06625 0.21597 ≤
      mass N 0.124 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 : 0.003701686 * log N ^ 2 ≤ mass N 0.06441 0.20997 := by
    apply start hn he 0.06441 0.20997 0.051123 0.6134897 <;> norm_num
  have s124 : mass N 0.124 0.33998 + 0.0944841 * mass N 0.06441 0.20997 ≤
      mass N 0.13 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m130 : 0.003493151 * log N ^ 2 ≤ mass N 0.06257 0.20397 := by
    apply start hn he 0.06257 0.20397 0.049664 0.6134785 <;> norm_num
  have s130 : mass N 0.13 0.33998 + 0.0902215 * mass N 0.06257 0.20397 ≤
      mass N 0.136 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m136 : 0.003290662 * log N ^ 2 ≤ mass N 0.06073 0.19797 := by
    apply start hn he 0.06073 0.19797 0.048205 0.6134667 <;> norm_num
  have s136 : mass N 0.136 0.33998 + 0.0863269 * mass N 0.06073 0.19797 ≤
      mass N 0.142 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m142 : 0.003094218 * log N ^ 2 ≤ mass N 0.05889 0.19197 := by
    apply start hn he 0.05889 0.19197 0.046745 0.6134541 <;> norm_num
  have s142 : mass N 0.142 0.33998 + 0.0827546 * mass N 0.05889 0.19197 ≤
      mass N 0.148 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  have m148 : 0.00290382 * log N ^ 2 ≤ mass N 0.05705 0.18597 := by
    apply start hn he 0.05705 0.18597 0.045286 0.6134408 <;> norm_num
  have s148 : mass N 0.148 0.33998 + 0.0794661 * mass N 0.05705 0.18597 ≤
      mass N 0.154 0.33998 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m88, s88, m94, s94, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, m130, s130, m136, s136, m142, s142, m148, s148, sq_nonneg (log N)]

private theorem combined_mass (hn : threshold ≤ N) (he : Even N) :
    0.025234973 * log N ^ 2 ≤ mass N 0.16 0.49999 := by
  have base : 0.013089534 * log N ^ 2 ≤ mass N 0.1 0.49999 := by
    apply start hn he 0.1 0.49999 0.033334 0.8999915 <;> norm_num
  have m100 := residual100 hn he
  have s100 : mass N 0.1 0.49999 + 0.1165008 * mass N 0.1 0.39398 ≤
      mass N 0.106 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m106 := residual106 hn he
  have s106 : mass N 0.106 0.49999 + 0.1100877 * mass N 0.106 0.38798 ≤
      mass N 0.112 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m112 := residual112 hn he
  have s112 : mass N 0.112 0.49999 + 0.1043438 * mass N 0.112 0.38198 ≤
      mass N 0.118 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m118 := residual118 hn he
  have s118 : mass N 0.118 0.49999 + 0.0991695 * mass N 0.118 0.37598 ≤
      mass N 0.124 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m124 := residual124 hn he
  have s124 : mass N 0.124 0.49999 + 0.0944841 * mass N 0.124 0.36998 ≤
      mass N 0.13 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m130 := residual130 hn he
  have s130 : mass N 0.13 0.49999 + 0.0902215 * mass N 0.13 0.36398 ≤
      mass N 0.136 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m136 := residual136 hn he
  have s136 : mass N 0.136 0.49999 + 0.0863269 * mass N 0.136 0.35798 ≤
      mass N 0.142 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m142 := residual142 hn he
  have s142 : mass N 0.142 0.49999 + 0.0827546 * mass N 0.142 0.35198 ≤
      mass N 0.148 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m148 := residual148 hn he
  have s148 : mass N 0.148 0.49999 + 0.0794661 * mass N 0.148 0.34598 ≤
      mass N 0.154 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  have m154 := residual154 hn he
  have s154 : mass N 0.154 0.49999 + 0.0764291 * mass N 0.154 0.33998 ≤
      mass N 0.16 0.49999 := by
    apply step hn he <;> norm_num [ordinary]
  linarith only [base, m100, s100, m106, s106, m112, s112, m118, s118, m124, s124, m130, s130, m136, s136, m142, s142, m148, s148, m154, s154, sq_nonneg (log N)]

/-- Use the extended Selberg family at the actual high cutoff. -/
theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤ 39.6276 * H N := by
  have hd : 1 ≤ Cut.z N 0.49999 := le_trans (by decide)
    (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999))
  have hm : log N ^ 2 ≤ 39.627599999 * CN N * G N (Cut.high N) (Cut.z N 0.49999) := by
    have h := combined_mass hn he
    unfold mass at h
    unfold Cut.high
    linarith only [h,sq_nonneg (log N)]
  refine (R54.base_upper hn he hd (R51.z_le hn (by norm_num : (0.01:ℝ) ≤ 0.16)
    (by norm_num)) hm (endpoint hn he _)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

/-- Retain the first moment as a free input for subsequent optimization. -/
theorem joint_of_moment (hn : threshold ≤ N) (he : Even N)
    (h : (∑ q ∈ Thin.latePrimes N, S14.count N q) ≤ C * H N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      (8.2022 * C + 18 * 39.6276 + 18 / 10^100) * H N :=
  BL12.aggregate hn h (high_upper hn he)

/-- The moment bound is the only extra input beyond size and parity. -/
theorem joint (hn : threshold ≤ N) (he : Even N)
    (h : (∑ q ∈ Thin.latePrimes N, S14.count N q) ≤ 19 * H N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 869.139 * H N := by
  exact (joint_of_moment hn he h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

end Article169.BD12
