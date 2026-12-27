import Nodes78

/-! Removing a finite union of possible conductor families from the interior
nodes.  The varying sieve is applied at the original modulus q, even after
expanding the Euler correction of q/d. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A79N11
open Finset Real Sift Wider51 Charge55 F20 Side75A12 A77N12 A78N12 Nodes78
open A76N12 (multiples)
open private Article169.A77N12.log_limit Article169.A77N12.slope_facts
  Article169.A77N12.base Article169.A77N12.weight Article169.A77N12.factor
  Article169.A77N12.localFactor Article169.A77N12.product_bound Article169.A77N12.harmonic
  Article169.A77N12.base_spec Article169.A77N12.weight_pos Article169.A77N12.expand
  Article169.A77N12.cn Article169.A77N12.log_floor Article169.A77N12.varying_cost from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
variable {N m q d k : ℕ} {D : Finset ℕ}
local notation "primes" => Article169.A77N12.base
local notation "wgt" => Article169.A77N12.weight
local notation "lf" => Article169.A77N12.localFactor

private theorem pos (hq : q ∈ slice N) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

private theorem slope_nn (hn : threshold ≤ N) (hq : q ∈ slice N) :
    0 ≤ slope (log N) (log q) :=
  zero_le_one.trans (Article169.A77N12.slope_facts (Sector.at_tower hn)
    (log_natCast_nonneg q) (Article169.A77N12.log_limit hn hq)).1

/-- Expand only the cofactor. Each inner modulus test is then a single
divisibility condition by d times a squarefree modulus, with no coprimality
condition on these two numbers. -/
private theorem factor_out (he : Even N) (hd : 0 < d) (hq : q ∈ multiples N d) :
    (q.totient:ℝ)⁻¹ ≤
    (d:ℝ) * (d.totient:ℝ)⁻¹ * ∑ s ∈ (primes N).powerset,
      wgt s * (if modulus s * d ∣ q then (q:ℝ)⁻¹ else 0) := by
  obtain ⟨hq',hdq⟩ := mem_filter.mp hq
  have ht := Article169.A77N12.expand he (A76N12.down hq' (Nat.div_dvd_of_dvd hdq))
  have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd (pos hq') hdq) hd
  have hp := Nat.totient_super_multiplicative (q/d) d
  rw [Nat.div_mul_cancel hdq] at hp
  have h1 : (q.totient:ℝ)⁻¹ ≤ ((q/d).totient:ℝ)⁻¹ * (d.totient:ℝ)⁻¹ := by
    rw [← mul_inv,← Nat.cast_mul]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos
      (Nat.totient_pos.mpr hdiv) (Nat.totient_pos.mpr hd))) (Nat.cast_le.mpr hp)
      |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
  refine h1.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
  have heq : ((q/d:ℕ):ℝ)⁻¹ = d * (q:ℝ)⁻¹ := by
    rw [Nat.cast_div_charZero hdq,inv_div,div_eq_mul_inv]
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [Nat.dvd_div_iff_mul_dvd hdq,Nat.mul_comm d (modulus s),heq]
  split <;> ring

theorem weighted_multiples (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    ∑ q ∈ multiples N d, slope (log N) (log q) * (q.totient:ℝ)⁻¹ ≤
      0.574537 * log N * (d.totient:ℝ)⁻¹ := by
  have hl := log_natCast_nonneg N
  have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  refine (sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (factor_out he hd hq)
    (slope_nn hn (mem_filter.mp hq).1)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (b := (0.443199 * log N * ∏ p ∈ primes N, lf p) * (d.totient:ℝ)⁻¹) ?_ ?_
  · simp only [Article169.A77N12.localFactor,prod_one_add,mul_sum,sum_mul]
    refine sum_le_sum fun s hs ↦ ?_
    have hs' := Moment.mp (t := s) (fun p h ↦ (Article169.A77N12.base_spec he p (mem_powerset.mp hs h)).1)
    have h := mul_le_mul_of_nonneg_left (Article169.A77N12.harmonic hn he (Nat.mul_pos hs' hd))
      (mul_nonneg (Article169.A77N12.weight_pos he hs)
        (show 0 ≤ (d:ℝ) * (d.totient:ℝ)⁻¹ by positivity))
    rw [A76N12.multiples,sum_filter,mul_sum] at h
    rw [A76N12.multiples,sum_filter]
    refine le_trans ?_ (h.trans_eq ?_)
    · refine le_of_eq (sum_congr rfl fun q _ ↦ ?_)
      by_cases ha : modulus s * d ∣ q
      · rw [ite_eq_left (dvd_trans (dvd_mul_left _ _) ha),ite_eq_left ha,ite_eq_left ha]
        ring
      · simp [ha]
    · simp only [Article169.A77N12.weight,modulus,Nat.cast_mul,Nat.cast_prod,prod_mul_distrib,
        prod_inv_distrib,mul_inv]
      field_simp
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (Article169.A77N12.product_bound _
      (Article169.A77N12.base_spec he)) hl,hl]

def removed (N : ℕ) (D : Finset ℕ) :=
  (slice N).filter fun q ↦ ∃ d ∈ D, d ∣ q
def kept (N : ℕ) (D : Finset ℕ) := slice N \ removed N D
def load (D : Finset ℕ) := ∑ d ∈ D, (d.totient:ℝ)⁻¹

theorem mem_kept : q ∈ kept N D ↔ q ∈ slice N ∧ ∀ d ∈ D, ¬d ∣ q := by
  simp [kept,removed]
  tauto

theorem split (N m : ℕ) (D : Finset ℕ) :
    discrepancy N m = err N m (kept N D) + err N m (removed N D) :=
  (sum_sdiff (show removed N D ⊆ slice N from filter_subset _ _)).symm

private theorem union_price {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ q ∈ slice N, 0 ≤ f q)
    (hc : ∀ d : ℕ, 0 < d → ∑ q ∈ multiples N d, f q ≤ a * (d.totient:ℝ)⁻¹) (D : Finset ℕ) :
    ∑ q ∈ removed N D, f q ≤ a * load D := by
  rw [load,mul_sum]
  have hall (d : ℕ) : ∑ q ∈ multiples N d, f q ≤ a * (d.totient:ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · have h : multiples N 0 = ∅ := eq_empty_of_forall_notMem fun q hq ↦
        (pos (mem_filter.mp hq).1).ne' (zero_dvd_iff.mp (mem_filter.mp hq).2)
      simp [h]
    exact hc d hd
  refine le_trans ?_ (sum_le_sum fun d (_ : d ∈ D) ↦ hall d)
  simp only [A76N12.multiples,sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show removed N D ⊆ slice N from filter_subset _ _)
    (fun q hq _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (hf q hq) le_rfl))
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hq',d,hd,hf'⟩ := mem_filter.mp hq
  have hh := single_le_sum (f := fun i ↦ if i ∣ q then f q else 0)
    (fun _ _ ↦ ite_nonneg (hf q hq') le_rfl) hd
  rwa [ite_eq_left hf'] at hh

theorem phi_union (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ) :
    ∑ q ∈ removed N D, (q.totient:ℝ)⁻¹ ≤ 0.324021 * log N * load D :=
  union_price (fun _ _ ↦ by positivity) (fun _ hd ↦ multiple_phi hn he hd) D

theorem weighted_union (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ) :
    ∑ q ∈ removed N D, slope (log N) (log q) * (q.totient:ℝ)⁻¹ ≤
      0.574537 * log N * load D :=
  union_price (fun _ hq ↦ mul_nonneg (slope_nn hn hq) (by positivity))
    (fun _ hd ↦ weighted_multiples hn he hd) D

/-- Pay for prime powers and the sieve remainders only once, even when
many conductors divide one modulus. -/
theorem removed_prefix (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) (D : Finset ℕ) :
    err N m (removed N D) ≤
      m * (0.574537 * log N * load D) + 2 * ((N:ℝ) / (1 + log N)^136) := by
  have sub : removed N D ⊆ slice N := filter_subset _ _
  have hl := log_natCast_nonneg N
  have hc : (removed N D).card ≤ capN N := by
    refine (card_le_card (show removed N D ⊆ Icc 1 (capN N) from
      sub.trans (filter_subset _ _))).trans ?_
    rw [Nat.card_Icc]; omega
  unfold err
  refine (sum_le_sum fun q hq ↦ varying_progression hn hm (sub hq)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    two_mul ((N:ℝ) / (1+log N)^136),← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (weighted_union hn he D) (Nat.cast_nonneg m)
  · have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q:ℝ)⁻¹)
      sub (fun _ _ _ ↦ by positivity)).trans (Next75A12.full_odd_cost hn he)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (Article169.A77N12.varying_cost hn)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (B76N12.power_cost hn)

private theorem tiny (hn : threshold ≤ N) :
    2 * ((N:ℝ)/(1+log N)^136) ≤ 0.000000001 * N / scale N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hb := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + log N) (show 2 ≤ 136 by decide)
  have hs : scale N ≤ 0.02 * log N := by
    rw [scale,log_mul (by norm_num) hp.ne']
    linarith only [hl,Sector.log_cut hl,log_le_sub_one_of_pos (show (0:ℝ) < 1000000 by norm_num),
      log_le_log hp (by linarith : log N ≤ 1+log N)]
  have h : 2 * scale N ≤ 0.000000001 * (1 + log N)^136 := by
    nlinarith only [hs,hb,hl,mul_le_mul_of_nonneg_right hl hp.le]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (scale_pos hn)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]

theorem node_error (hn : threshold ≤ N) (he : Even N) (k : ℕ) (D : Finset ℕ) :
    discrepancy N (node N k) ≤ err N (node N k) (kept N D) +
      node N k * (0.574537 * log N * load D) + 0.000000001 * N / scale N := by
  rw [split N _ D]
  linarith only [removed_prefix hn he (show node N k ≤ N-2 from min_le_left _ _) D,tiny hn]

theorem node_single (hn : threshold ≤ N) (he : Even N)
    (hd : 1500 * log N * scale N ≤ d.totient) (k : ℕ) :
    err N (node N k) (multiples N d) ≤ 0.000383026 * N / scale N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hs := scale_pos hn
  have hp := lt_of_lt_of_le (by positivity) hd
  have hx := removed_prefix hn he (show node N k ≤ N-2 from min_le_left _ _) {d}
  simp only [removed,mem_singleton,exists_eq_left,load,sum_singleton] at hx
  refine hx.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show node N k ≤ N from (min_le_left _ _).trans (Nat.sub_le N 2)))
    (by positivity)) (tiny hn)).trans ?_)
  rw [← div_eq_mul_inv,← mul_div_assoc,← le_sub_iff_add_le,← sub_div,
    div_le_div_iff₀ hp hs]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg N) hp.le]

/-- Pointwise deletion, allowing the exceptional conductor to change
between nodes. -/
theorem interior (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ indices N, ∃ d : ℕ, 1500 * log N * scale N ≤ d.totient ∧
      err N (node N k) (kept N {d}) ≤ 0.000016974 * N / scale N) :
    Interior N := by
  intro k hk
  obtain ⟨d,hd,hk'⟩ := h k hk
  have h1 := node_single hn he hd k
  have h2 : removed N {d} = multiples N d := by simp [removed,A76N12.multiples]
  rw [split N _ {d},h2]
  exact (add_le_add hk' h1).trans_eq (by ring)

open private Article169.A78N12.mesh_ge from A78N12
/-- In the middle interval even the first cell has index at least 2·10^8 - 1.
The constant and rounding terms in the squared mesh are thus very small. -/
private theorem fine_mesh (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    200000000 * mesh N ≤ √(m:ℝ) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh := ((middle_spec 0.000001).mp hm).2.2.le
  rw [cutoff] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mesh,mul_pow,div_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  refine le_trans ?_ hh
  rw [div_le_div_iff₀ (by positivity) hp]
  have hu : 200000000^2 * log N ≤ 0.000001 * (4096 * log N)^2 := by
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)]

theorem spacing (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    (node N (cell N m + 1):ℝ) - node N (cell N m) ≤ 2.00000001 * mesh N * √(m:ℝ) := by
  let k := cell N m
  have hr := Article169.A78N12.mesh_ge hn
  have hp := zero_lt_one.trans_le hr
  have ht : m ≤ N-2 := ((middle_spec 0.000001).mp hm).2.1.le
  have ha : (k:ℝ) * mesh N ≤ √(m:ℝ) :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have h1 : ⌊((k:ℝ) * mesh N)^2⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity))
  change (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) -
    ↑(min (N-2) ⌊((k:ℝ) * mesh N)^2⌋₊) ≤ _
  rw [min_eq_right (h1.trans ht)]
  have hu : (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) ≤
      (((k:ℝ)+1)*mesh N)^2 := by
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hd := Nat.lt_floor_add_one (((k:ℝ) * mesh N)^2)
  linarith only [hu,hd,mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_right (fine_mesh hn hm) hp.le,one_le_mul_of_one_le_of_one_le hr hr]

def sample (N : ℕ) (D : Finset ℕ) (k : ℕ) :=
  ∑ q ∈ kept N D,
    max 0 (max (-A78N12.signed N (node N k) q) (A78N12.signed N (node N (k+1)) q))
def grid (N : ℕ) (D : Finset ℕ) :=
  ∑ k ∈ cells N, cellMass N k * A79N11.sample N D k

theorem grid_eq (hn : threshold ≤ N) (D : Finset ℕ) :
    A79N11.grid N D = ∑ m ∈ middle N 0.000001, A79N11.sample N D (cell N m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := cell N) (fun _ h ↦ cell_mem hn h), A79N11.grid]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

private theorem line (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ)
    (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ A79N11.sample N D (cell N m) / m +
      2.00000001 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ +
      0.574537 * log N * load D + (0.000000001 * N / scale N) * (m:ℝ)⁻¹ := by
  obtain ⟨ha,hb,_⟩ := cell_spec hn hm
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    (show kept N D ⊆ slice N from sdiff_subset) (fun _ _ _ ↦ by positivity)).trans
      (A77N12.phi_sum hn he)
  have h := sum_le_sum (s := kept N D) fun q _ ↦ A78N12.interpolate (m:=m) ha hb N q
  rw [sum_add_distrib,← mul_sum] at h
  have hu := mul_le_mul (spacing hn hm) hh (sum_nonneg (fun _ _ ↦ by positivity))
    (by have := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn); positivity)
  have hm' := ((middle_spec 0.000001).mp hm).2.1.le
  have hf := (removed_prefix hn he hm' D).trans (add_le_add le_rfl (tiny hn))
  rw [split N _ D,add_div,add_assoc _ (0.574537 * log N * load D)]
  refine add_le_add ?_ ((div_le_div_of_nonneg_right hf hp.le).trans_eq ?_)
  · refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hu)) hp.le).trans_eq ?_
    rw [add_div]
    unfold A79N11.sample
    congr 1
    have hr := Real.sqrt_pos.mpr hp
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
    linarith only [congrArg (fun x : ℝ ↦ 2.00000001 * mesh N * (0.324021 * log N) * x)
      (sq_sqrt hp.le)]
  · rw [add_div,mul_div_cancel_left₀ _ hp.ne',div_eq_mul_inv]

/-- Summing the exceptional term at m, before interpolation, removes the
iterated logarithm in its price. The remaining grid uses only kept moduli. -/
theorem harmonic (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ) :
    harmonicError N 0.000001 ≤ A79N11.grid N D +
      N * (0.574537 * log N * load D) + 0.000316428 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have hc : (middle N 0.000001).card ≤ N := by
    have hs : middle N 0.000001 ⊆ Icc 1 N := by
      intro m hm
      obtain ⟨ha,hb,_⟩ := (middle_spec 0.000001).mp hm
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  have hw : 2.00000001 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.0003164267593946337890625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s := middle N 0.000001) fun m hm ↦ line hn he D hm
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← A79N11.grid_eq hn] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 2.00000001 * mesh N * (0.324021 * log N))
  rw [hw] at h1
  have hs := scale_pos hn
  have h2 := mul_le_mul_of_nonneg_left (Nodes78.mass hn) (by positivity : 0 ≤ 0.000000001 * N / scale N)
  rw [div_mul_cancel₀ _ hs.ne'] at h2
  have hx : 0 ≤ load D := sum_nonneg fun _ _ ↦ by positivity
  have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity : 0 ≤ 0.574537 * log N * load D)
  unfold harmonicError
  linarith only [h,h1,h2,h3,Nat.cast_nonneg (α := ℝ) N]

/-- Unnormalised cost. The endpoint is untouched and can be estimated separately. -/
def bill (N : ℕ) (D : Finset ℕ) :=
  1.0000001 * (A79N11.grid N D + N * (0.574537 * log N * load D)) +
    log N ^ 2 * A77N12.terminal N

theorem total (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ) :
    totalErr N ≤ A79N11.bill N D / log N ^ 2 + 0.0004803 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr := grid_rest_bound hn (a:=0.000001) le_rfl
  have hs := mul_le_mul_of_nonneg_left (A79N11.harmonic hn he D)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hx : 1.0000001 / log N ^ 2 * (0.000316428 * N) ≤ 0.00047941 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  have heq : A79N11.bill N D / log N ^ 2 =
      1.0000001 / log N ^ 2 * (A79N11.grid N D + N * (0.574537 * log N * load D)) +
      A77N12.terminal N := by
    unfold A79N11.bill
    field_simp
  rw [heq]
  linarith only [A77N12.total_split hn he (a:=0.000001) (by norm_num),hr,hs,hx,
    P13.hpos (above hn)]

theorem pooled_of_bill (hn : threshold ≤ N) (he : Even N)
    (hb : A79N11.bill N D ≤ 0.021158 * N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx : A79N11.bill N D / log N ^ 2 ≤ 0.0320557 * H N := by
    rw [H]
    field_simp
    linarith only [hb,mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  have hp := Effective78.pooled_of_error hn he (by
    linarith only [A79N11.total hn he D,hx,P13.hpos (above hn)])
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

private theorem strip_log (j : ℕ) :
    (E j 14000:ℝ) ≤ log (E (j+1) 14000) := by
  rw [E_step j,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_three.le.trans (by norm_num)))

theorem twice_large (hn : threshold ≤ N) : 10^20 ≤ log (log N) := by
  have lower (t : ℕ) (ht : 20 ≤ t) : 10 ^ 20 ≤ E 5 t := by
    have h : E 1 t ≤ E 5 t := (P20.steps t (by omega)).monotone (by decide : 1 ≤ 5)
    rw [E_one] at h
    exact (Nat.pow_le_pow_right (by decide) ht).trans h
  have posE (j : ℕ) : 0 < (E j 14000:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 14000)
      ((P20.steps 14000 (by decide)).monotone (Nat.zero_le j)))
  have hl := (strip_log 6).trans (log_le_log (posE 7) (Nat.cast_le.mpr hn))
  have hm := (strip_log 5).trans (log_le_log (posE 6) hl)
  exact (show (10:ℝ)^20 ≤ E 5 14000 by exact_mod_cast (lower 14000 (by decide))).trans hm

/-! A smooth common majorant for the two adjacent cell masses. A discrepancy
with positive sign is used on the incoming cell only, a negative one on
the outgoing cell only. -/
private def shift (N : ℕ) := √(log N) / 100000
def envelope (N k : ℕ) := 2.0001 / ((k:ℝ) + 1 + shift N)

private theorem shift_pos (hn : threshold ≤ N) : 0 < shift N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  unfold shift
  positivity

private theorem root_cut (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    4 * √(log N) * mesh N ≤ √(m:ℝ) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh := ((middle_spec 0.000001).mp hm).2.2.le
  rw [cutoff] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mesh,mul_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine le_trans ?_ hh
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (log N))]

private theorem index_bound (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001)
    (hc : cell N m = k) : (k:ℝ) + 2 + shift N ≤ 1.00001 * k ∧ 1 ≤ (k:ℝ) := by
  have hp := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have h : √(m:ℝ) < ((k:ℝ)+1) * mesh N := by
    rw [← hc]
    exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h1 := lt_of_mul_lt_mul_right ((fine_mesh hn hm).trans_lt h) hp.le
  have h2 := lt_of_mul_lt_mul_right ((root_cut hn hm).trans_lt h) hp.le
  unfold shift
  constructor <;> linarith only [h1,h2]

theorem cell_envelope (hn : threshold ≤ N) (k : ℕ) :
    cellMass N k ≤ envelope N (k+1) ∧ envelope N (k+1) ≤ envelope N k := by
  have hshift := shift_pos hn
  have hr := Article169.A78N12.mesh_ge hn
  have hp := zero_lt_one.trans_le hr
  constructor
  · let S := (middle N 0.000001).filter (fun m ↦ cell N m = k)
    change (∑ m ∈ S, (m:ℝ)⁻¹) ≤ _
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty,envelope]; positivity
    let a := S.min' h
    let b := S.max' h
    have ha : a ∈ S := S.min'_mem h
    have hb : b ∈ S := S.max'_mem h
    have hab : a ≤ b := S.min'_le _ hb
    have hc : (S.card:ℝ) ≤ (b:ℝ) + 1 - a := by
      have hsub : S ⊆ Icc a b := fun m hm ↦ mem_Icc.mpr ⟨S.min'_le _ hm,S.le_max' _ hm⟩
      have hcnt := card_le_card hsub
      rw [Nat.card_Icc] at hcnt
      rw [le_sub_iff_add_le]
      exact_mod_cast (by omega : S.card + a ≤ b + 1)
    obtain ⟨hm,hk⟩ := mem_filter.mp ha
    have hk' := (mem_filter.mp hb).2
    have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr
      ((show 0 < 2 by decide).trans_le ((middle_spec 0.000001).mp hm).1)
    have hlow : ((k:ℝ) * mesh N)^2 ≤ a := by
      have h1 : (k:ℝ) * mesh N ≤ √(a:ℝ) := by
        rw [← hk]
        exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (sq_sqrt ha0.le)
    have hhigh : (b:ℝ) ≤ (((k:ℝ)+1) * mesh N)^2 := by
      have h1 : √(b:ℝ) ≤ ((k:ℝ)+1) * mesh N := by
        rw [← hk']
        exact (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
      exact (sq_sqrt (Nat.cast_nonneg b)).symm.le.trans (pow_le_pow_left₀ (by positivity) h1 2)
    have hcnt : (S.card:ℝ) ≤ 2 * ((k:ℝ)+1) * mesh N ^ 2 := by
      linarith only [hc,hlow,hhigh,one_le_mul_of_one_le_of_one_le hr hr]
    have hmass : ∑ m ∈ S, (m:ℝ)⁻¹ ≤ ∑ _m ∈ S, (a:ℝ)⁻¹ := by
      refine sum_le_sum fun m hmem ↦ ?_
      exact one_div_le_one_div_of_le ha0 (Nat.cast_le.mpr (S.min'_le _ hmem))
        |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
    obtain ⟨hks,_⟩ := index_bound hn hm hk
    have hkl : (k:ℝ)+1 ≤ 1.00001 * k := by linarith
    refine hmass.trans ?_
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,envelope,Nat.cast_add,Nat.cast_one,
      div_le_div_iff₀ ha0 (by positivity)]
    have hcnt' := hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkl (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
    have hf := mul_le_mul hcnt' (show (k:ℝ)+1+1+shift N ≤ 1.00001 * k by linarith)
      (by positivity) (by positivity)
    linarith only [hf,hlow,Nat.cast_nonneg (α:=ℝ) a]
  · unfold envelope
    rw [Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private theorem log_step {x : ℝ} (hx : 0 < x) :
    2.0001 / (x+1) ≤ 2.0001 * (log (x+1) - log x) := by
  have hx1 : 0 < x+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hx hx1)
  rw [log_div hx.ne' hx1.ne'] at h
  have he : 2.0001 / (x+1) + 2.0001 * (x/(x+1)) = 2.0001 := by field_simp; ring
  linarith

theorem envelope_sum (hn : threshold ≤ N) :
    ∑ k ∈ indices N, envelope N k ≤ 1.0001 * scale N := by
  let M := ⌊4096 * log N⌋₊ + 2
  have hs := shift_pos hn
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have h : (M:ℝ) + shift N ≤ 10000 * log N := by
    have hr := sq_sqrt hp.le
    have hb : √(log N) ≤ log N := by nlinarith only [hr,hl,sq_nonneg (√(log N) - 1)]
    have hm : (M:ℝ) ≤ 4096 * log N + 2 := by
      unfold M
      rw [Nat.cast_add,Nat.cast_ofNat]
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    unfold shift
    linarith
  let f (k : ℕ) := 2.0001 * log ((k:ℝ)+shift N)
  refine le_trans (b := ∑ k ∈ range M, (f (k+1) - f k)) (sum_le_sum fun k _ ↦ ?_) ?_
  · simp only [f,envelope,Nat.cast_add,Nat.cast_one,add_right_comm (k:ℝ) 1,← mul_sub]
    exact log_step (by positivity)
  rw [sum_range_sub]
  have hh := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hp.ne'] at hh
  have heq : log (shift N) = log (log N)/2 - log 100000 := by
    rw [shift,log_div (by positivity) (by norm_num),log_sqrt hp.le]
  have hscale : log (log N) ≤ scale N := by
    rw [scale,log_mul (by norm_num) hp.ne']
    linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 1000000)]
  simp only [f,Nat.cast_zero,zero_add,heq]
  linarith only [hh,twice_large hn,hscale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100000)]

private def incoming (N : ℕ) (D : Finset ℕ) (k : ℕ) :=
  ∑ q ∈ kept N D, max 0 (A78N12.signed N (node N k) q)

private theorem incoming_bounds (N : ℕ) (D : Finset ℕ) (k : ℕ) :
    0 ≤ incoming N D k ∧ incoming N D k ≤ err N (node N k) (kept N D) := by
  refine ⟨sum_nonneg fun _ _ ↦ le_max_left _ _,sum_le_sum fun q _ ↦ ?_⟩
  exact max_le (abs_nonneg _) (le_abs_self _)

private theorem adjacent (N : ℕ) (D : Finset ℕ) (k : ℕ) :
    A79N11.sample N D k ≤
      (err N (node N k) (kept N D) - incoming N D k) + incoming N D (k+1) := by
  rw [incoming,incoming,err,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  let x := A78N12.signed N (node N k) q
  let y := A78N12.signed N (node N (k+1)) q
  change max 0 (max (-x) y) ≤ (|x| - max 0 x) + max 0 y
  have hx := sub_nonneg.mpr (max_le (abs_nonneg x) (le_abs_self x))
  have hy := le_max_left (0:ℝ) y
  refine max_le (add_nonneg hx hy) (max_le ?_ (le_add_of_nonneg_of_le hx (le_max_right _ _)))
  refine le_add_of_le_of_nonneg ?_ hy
  rcases le_total 0 x with h|h
  · exact (neg_nonpos.mpr h).trans hx
  · rw [max_eq_left h,sub_zero]
    exact neg_le_abs _

/-- A charge at an interior node splits exactly into the negative half used
on the right and the positive half used on the left. The latter telescopes. -/
theorem shared_grid (hn : threshold ≤ N) (D : Finset ℕ) :
    A79N11.grid N D ≤ ∑ k ∈ indices N, envelope N k * err N (node N k) (kept N D) := by
  let f (k : ℕ) := envelope N k * incoming N D k
  let g (k : ℕ) := envelope N k * err N (node N k) (kept N D)
  have he (k : ℕ) : 0 ≤ envelope N k := by
    have hs := shift_pos hn
    unfold envelope
    positivity
  have step (k : ℕ) :
      cellMass N k * A79N11.sample N D k ≤ g k + (f (k+1) - f k) := by
    have hc : 0 ≤ cellMass N k := sum_nonneg fun _ _ ↦ by positivity
    obtain ⟨ha,hb⟩ := cell_envelope hn k
    refine (mul_le_mul_of_nonneg_left (adjacent N D k) hc).trans ?_
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right (ha.trans hb)
      (sub_nonneg.mpr (incoming_bounds N D k).2))
      (mul_le_mul_of_nonneg_right ha (incoming_bounds N D (k+1)).1)).trans_eq ?_
    unfold g f
    ring
  let M := ⌊4096 * log N⌋₊ + 1
  have h := sum_le_sum (s:=range M) fun k _ ↦ step k
  rw [sum_add_distrib,sum_range_sub] at h
  change A79N11.grid N D ≤ ∑ k ∈ range (M+1), g k
  rw [sum_range_succ]
  exact h.trans (add_le_add le_rfl ((sub_le_self _
    (mul_nonneg (he 0) (incoming_bounds N D 0).1)).trans
      (mul_le_mul_of_nonneg_left (incoming_bounds N D M).2 (he M))))

theorem shared_bound (hn : threshold ≤ N) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ k ∈ indices N, err N (node N k) (kept N D) ≤ a * N / scale N) :
    A79N11.grid N D ≤ 1.0001 * a * N := by
  have hs := scale_pos hn
  have ht := shift_pos hn
  have h := mul_le_mul_of_nonneg_right (envelope_sum hn) (show 0 ≤ a * N / scale N by positivity)
  rw [sum_mul] at h
  refine (shared_grid hn D).trans (le_trans ?_ (h.trans_eq ?_))
  · exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hg k hk) (by unfold envelope; positivity)
  · field_simp

theorem end_cost (hn : threshold ≤ N) (ht : Endpoint N) :
    log N ^ 2 * A77N12.terminal N ≤ 0.020000001 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have hv : 0 < log (N-2:ℕ) := by linarith
  unfold A77N12.terminal
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hv.le)
    (sq_nonneg _)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg N) hl.le]

/-- The conductor family can consume the equivalent of one totient 600 log N,
with half of the old uniform node allowance still available. -/
theorem pooled (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (hd : 600 * log N * load D ≤ 1)
    (hg : ∀ k ∈ indices N, err N (node N k) (kept N D) ≤ 0.0002 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  apply pooled_of_bill hn he (D:=D)
  unfold A79N11.bill
  linarith only [shared_bound hn (by norm_num) hg,end_cost hn ht,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]

/-! Eliminate the unknown Euler ratio of the conductor. A floor sum over the actual
prime divisors gives a bound using only elementary estimates. -/

private theorem odd_factors (he : Even N) (hd : d ∈ slice N) (p : ℕ)
    (hp : p ∈ d.primeFactors) : 2 < p := by
  obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := by
    intro hh
    subst p
    exact Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left hp' (mem_filter.mp hd).2) (even_iff_two_dvd.mp he)
  exact lt_of_le_of_ne pr.two_le (Ne.symm hne)

/-- Apply the elementary factorial moment with an auxiliary integer n, not
the largest prime divisor. The entire floor loss is at most log d. -/
theorem prime_moment {n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∑ p ∈ d.primeFactors, log p / ((p:ℝ)+1) ≤ log n + log d / n := by
  have hs (p : ℕ) (hp : p ∈ d.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hlog : ∑ p ∈ d.primeFactors, log p ≤ log d := by
    have hp : ∀ p ∈ d.primeFactors, (p:ℝ) ≠ 0 := fun p h ↦ (Nat.cast_pos.mpr (hs p h).pos).ne'
    rw [← log_prod hp,← Nat.cast_prod]
    exact log_le_log (Nat.cast_pos.mpr (prod_pos (fun p h ↦ (hs p h).pos)))
      (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sum,mul_add,show (n:ℝ) * (log d / n) = log d by field_simp]
  have hu : (∑ p ∈ d.primeFactors, (n:ℝ) * (log p / (p+1))) ≤
      ∑ p ∈ d.primeFactors, (((n/p : ℕ):ℝ)*log p + log p) := by
    refine sum_le_sum fun p h ↦ ?_
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (hs p h).pos
    have hl := log_natCast_nonneg p
    have hh : (n:ℝ) < (((n/p : ℕ):ℝ)+1)*p := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (hs p h).pos).mp (Nat.lt_succ_self (n / p))
    rw [← mul_div_assoc, mul_comm (n:ℝ), mul_div_assoc]
    rw [← add_one_mul, mul_comm _ (log _)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) hl
  rw [sum_add_distrib] at hu
  exact hu.trans (add_le_add (Moment.floors _ hs n) hlog)

theorem euler {n : ℕ} (he : Even N) (hd : d ∈ slice N) (hn : 1 < n) :
    (2/3:ℝ) * d ≤ (log n + log d / n + 2) * (d.totient:ℝ) := by
  have hφ : (d.totient:ℝ) = d * ∏ p ∈ d.primeFactors, (1 - 1/(p:ℝ)) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
      Rat.cast_inv,one_div] using h
  have ho : 2 ∉ d.primeFactors := fun h ↦ (odd_factors he hd 2 h).false
  have hh := Moment.mass_le d.primeFactors (fun _ h ↦ Nat.prime_of_mem_primeFactors h)
    ho _ (add_pos_of_pos_of_nonneg (log_pos (by exact_mod_cast hn))
      (div_nonneg (log_natCast_nonneg d) (Nat.cast_nonneg n))) (prime_moment (pos hd) (by omega))
  have ht := mul_le_mul_of_nonneg_left (Moment.comparison _ (odd_factors he hd)) (Nat.cast_nonneg d)
  rw [mul_left_comm (d:ℝ) (Moment.mass _), ← hφ, mul_comm (d:ℝ)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))

def aux (N : ℕ) := ⌈scale N⌉₊
def correction (N : ℕ) := 3 + log (aux N)

theorem scale_large (hn : threshold ≤ N) : 51 ≤ scale N := by
  have hl := Sector.at_tower hn
  have hh : (2:ℝ)^73 ≤ 1000000 * log N := by linarith only [hl]
  have h := log_le_log (by norm_num) hh
  rw [log_pow,Nat.cast_ofNat] at h
  unfold scale
  linarith only [h,Real.log_two_gt_d9]

theorem correction_bound (hn : threshold ≤ N) : correction N ≤ 0.137 * scale N := by
  have hs := scale_large hn
  have ht : scale N ≤ (aux N:ℝ) := Nat.le_ceil _
  have hu : (aux N:ℝ) < scale N + 1 := Nat.ceil_lt_add_one (by linarith)
  have hp : (0:ℝ) < aux N := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<64))
  have hl : log 64 = 6 * log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow,Nat.cast_ofNat]
  rw [log_div hp.ne' (by norm_num),hl] at h
  unfold correction
  linarith only [hs,hu,h,Real.log_two_lt_d9]

/-- A real weight w lets the same Euler estimate serve both the uniform
node budget and the integrated budget. -/
private theorem large_phi (hn : threshold ≤ N) (he : Even N) (hd : d ∈ slice N)
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1500 * scale N)
    (hsize : 1.504 * w * log N * correction N ≤ d) :
    w * log N ≤ d.totient := by
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (pos hd)
  have hs := scale_large hn
  have ha : scale N ≤ (aux N:ℝ) := Nat.le_ceil _
  have hn' : (1:ℝ) < aux N := by linarith
  have ha' : (0:ℝ) < aux N := by linarith
  have h := log_le_sub_one_of_pos (div_pos hd' (show 0 < 1000000 * log N by positivity))
  rw [log_div hd'.ne' (by positivity)] at h
  have hu : log d ≤ (aux N:ℝ) + d / (1000000 * log N) := by
    unfold scale at ha
    linarith only [h,ha]
  have heul := euler he hd (show 1 < aux N by exact_mod_cast hn')
  by_contra! hsmall
  have hf : 0 < log (aux N) + log d / aux N + 2 :=
    add_pos_of_nonneg_of_pos (add_nonneg (log_natCast_nonneg _)
      (div_nonneg (log_natCast_nonneg _) ha'.le)) (by norm_num)
  have hv : log (aux N) + log d / aux N + 2 ≤
      correction N + (d:ℝ) / (1000000 * log N * aux N) := by
    rw [correction,← div_div]
    linarith only [show log d / aux N ≤ 1 + d / (1000000 * log N) / aux N by
      simpa only [add_div,div_self ha'.ne'] using div_le_div_of_nonneg_right hu ha'.le]
  have hc : (d:ℝ) / (1000000 * log N * aux N) * (w * log N) ≤ 0.0015 * d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show w ≤ 1500 * (aux N:ℝ) by linarith only [ha,hw'])
      (mul_pos hd' hL).le]
  linarith only [heul,mul_lt_mul_of_pos_left hsmall hf,mul_le_mul_of_nonneg_right hv
    (mul_pos hw hL).le,hc,hsize,hd']

theorem uniform_size (hn : threshold ≤ N) (he : Even N) (hd : d ∈ slice N)
    (hsize : 2256 * log N * scale N * correction N ≤ d) :
    1500 * log N * scale N ≤ d.totient := by
  have hs := scale_pos hn
  rw [mul_right_comm]
  exact large_phi hn he hd (by positivity) le_rfl (by linarith only [hsize])

theorem integrated_size (hn : threshold ≤ N) (he : Even N) (hd : d ∈ slice N)
    (hsize : 902.4 * log N * correction N ≤ d) :
    600 * log N ≤ d.totient :=
  large_phi hn he hd (by norm_num) (by linarith only [scale_large hn]) (by linarith only [hsize])

theorem correction_small (hn : threshold ≤ N) :
    150400000 * correction N ≤ log (log N) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hs := scale_pos hn
  have ht : scale N ≤ (aux N:ℝ) := Nat.le_ceil _
  have hu : (aux N:ℝ) < scale N + 1 := Nat.ceil_lt_add_one hs.le
  have hp := hs.trans_le ht
  have h := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<10^12))
  rw [log_div hp.ne' (by norm_num),log_pow,Nat.cast_ofNat] at h
  rw [scale,log_mul (by norm_num) hl.ne'] at hu
  unfold correction
  linarith only [h,hu,twice_large hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]

/-- At the explicit tower threshold the log N log log N range already
gives a negligible cost in the integrated estimate. -/
theorem loglog_size (hn : threshold ≤ N) (he : Even N) (hd : d ∈ slice N)
    (hsize : log N * log (log N) ≤ d) :
    100000000 * log N ≤ d.totient := by
  have h : log (log N) ≤ scale N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [scale,log_mul (by norm_num) hl.ne']
    linarith only [log_nonneg (show (1:ℝ) ≤ 1000000 by norm_num)]
  refine large_phi hn he hd (by norm_num) (by linarith only [twice_large hn,h]) ?_
  linarith only [hsize,mul_le_mul_of_nonneg_left (correction_small hn) (log_natCast_nonneg N)]

private theorem empty_multiples (hd : d ∉ slice N) : multiples N d = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ hd (A76N12.down (mem_filter.mp h).1 (mem_filter.mp h).2)

theorem uniform_delete (hn : threshold ≤ N) (he : Even N)
    (hsize : 2256 * log N * scale N * correction N ≤ d) (k : ℕ) :
    err N (node N k) (multiples N d) ≤ 0.000383026 * N / scale N := by
  by_cases h : d ∈ slice N
  · exact node_single hn he (uniform_size hn he h hsize) k
  rw [err,empty_multiples h,sum_empty]
  have hs := scale_pos hn
  positivity

/-- Clip the conductor set to the slice. Outside it all multiples are absent. -/
private def active (N d : ℕ) := if d ∈ slice N then ({d} : Finset ℕ) else ∅

private theorem kept_active (N d : ℕ) : kept N (active N d) = kept N {d} := by
  unfold active
  split
  · rfl
  next hd =>
    have hr : removed N {d} = multiples N d := by simp [removed,A76N12.multiples]
    rw [kept,kept,hr,empty_multiples hd]
    simp [removed]

private theorem active_price {w : ℝ} (hw : 0 < w)
    (h : d ∈ slice N → w ≤ d.totient) : w * load (active N d) ≤ 1 := by
  rw [active]
  split
  next hd =>
    rw [load,sum_singleton,← div_eq_mul_inv,div_le_iff₀ (hw.trans_le (h hd)),one_mul]
    exact h hd
  · simp [load]

theorem pooled_integrated (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (hsize : 902.4 * log N * correction N ≤ d)
    (hg : ∀ k ∈ indices N, err N (node N k) (kept N {d}) ≤ 0.0002 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine A79N11.pooled hn he ht (D:=active N d) (active_price (by positivity)
    (fun h ↦ integrated_size hn he h hsize)) ?_
  rwa [kept_active]

private theorem grid_active (N d : ℕ) : A79N11.grid N (active N d) = A79N11.grid N {d} := by
  unfold A79N11.grid A79N11.sample
  rw [kept_active]

/-- The sum of all non-node, nonterminal charges after deletion.
The grid is evaluated on the actual complement of the multiples of d. -/
theorem total_loglog (hn : threshold ≤ N) (he : Even N)
    (hsize : log N * log (log N) ≤ d) :
    totalErr N ≤ 1.0000001 / log N ^ 2 * A79N11.grid N {d} +
      A77N12.terminal N + 0.00048031 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := active_price (show 0 < 100000000 * log N by positivity)
    (fun hd ↦ loglog_size hn he (d:=d) hd hsize)
  have hp : 1.0000001 * (N * (0.574537 * log N * load (active N d))) / log N ^ 2 ≤
      0.00000001 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]
  refine (A79N11.total hn he (active N d)).trans ?_
  rw [A79N11.bill,grid_active,mul_add,add_div,add_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne')]
  rw [mul_div_right_comm]
  linarith only [hp]

/-- Only the complementary progression errors at the original grid nodes
remain, with the original terminal budget. -/
theorem pooled_loglog (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (hsize : log N * log (log N) ≤ d)
    (hg : ∀ k ∈ indices N, err N (node N k) (kept N {d}) ≤ 0.00115787 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := active_price (show 0 < 100000000 * log N by positivity)
    (fun hd ↦ loglog_size hn he (d:=d) hd hsize)
  apply pooled_of_bill hn he (D:=active N d)
  rw [A79N11.bill,grid_active]
  linarith only [shared_bound hn (by norm_num) hg,end_cost hn ht,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]

/-- A smaller conductor suffices with the original 0.0004 allowance on
the complementary family. -/
theorem pooled_short (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (hsize : 1142 * log N * correction N ≤ d)
    (hg : ∀ k ∈ indices N, err N (node N k) (kept N {d}) ≤ 0.0004 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hc : 0 ≤ correction N := add_nonneg (by norm_num) (log_natCast_nonneg _)
  have h := active_price (show 0 < 759 * log N by positivity)
    (fun hd ↦ large_phi hn he (d:=d) hd (by norm_num) (by linarith only [scale_large hn])
      (by linarith only [hsize,mul_nonneg hl.le hc]))
  apply pooled_of_bill hn he (D:=active N d)
  rw [A79N11.bill,grid_active]
  linarith only [shared_bound hn (by norm_num) hg,end_cost hn ht,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]


/-- Endpoint-weighted node bounds do not incur a factor of log log N. -/
theorem envelope_first (hn : threshold ≤ N) :
    ∑ k ∈ indices N, envelope N k * node N k ≤ 1.0001 * N := by
  let M := ⌊4096 * log N⌋₊ + 2
  let f (k : ℕ) := 1.00005 * ((k:ℝ)*mesh N)^2
  have hs := shift_pos hn
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hm := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have step (k : ℕ) : envelope N k * node N k ≤ f (k+1) - f k := by
    have hb : (node N k:ℝ) ≤ ((k:ℝ)*mesh N)^2 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    refine (mul_le_mul_of_nonneg_left hb (by unfold envelope; positivity)).trans ?_
    refine le_trans (b := 2.0001 * k * mesh N ^ 2) ?_ ?_
    · unfold envelope
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (mesh N)))
        (show 0 ≤ 1 + shift N by positivity)]
    · unfold f
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [sq_nonneg (mesh N)]
  have h := sum_le_sum (s:=range M) fun k _ ↦ step k
  rw [sum_range_sub] at h
  have hu : (M:ℝ) ≤ 1.00001 * (4096 * log N) := by
    unfold M
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.floor_le (show 0 ≤ 4096 * log N by positivity),hl]
  have ht : (M:ℝ) * mesh N ≤ 1.00001 * √(N:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hu hm.le).trans_eq ?_
    rw [mesh]
    field_simp
  refine h.trans ?_
  unfold f
  rw [Nat.cast_zero,zero_mul]
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow (1.00001:ℝ),sq_sqrt (Nat.cast_nonneg N)] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) N]

private theorem no_drop (N m : ℕ) : err N m (kept N ∅) = discrepancy N m := by
  simp [kept,removed,err,discrepancy]

/-- An affine envelope for the full discrepancies, with the constant
and linear parts summed against different moments of the same weights. -/
theorem affine_grid (hn : threshold ≤ N) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ k ∈ indices N, discrepancy N (node N k) ≤ a * N / scale N + c * node N k) :
    A79N11.grid N ∅ ≤ 1.0001 * (a + c) * N := by
  have hs := scale_pos hn
  have ht := shift_pos hn
  have hu := mul_le_mul_of_nonneg_right (envelope_sum hn) (show 0 ≤ a * N / scale N by positivity)
  have hv := mul_le_mul_of_nonneg_right (envelope_first hn) hc
  rw [sum_mul] at hu hv
  refine (shared_grid hn ∅).trans (le_trans ?_ ((add_le_add hu hv).trans_eq ?_))
  · rw [← sum_add_distrib]
    refine sum_le_sum fun k hk ↦ ?_
    rw [no_drop]
    exact (mul_le_mul_of_nonneg_left (h k hk) (by unfold envelope; positivity)).trans_eq (by ring)
  · field_simp

/-- Families may be selected independently at each *strictly* interior
node. The endpoint uses its own estimate, including any repeated copies. -/
theorem pooled_adaptive (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    {a c : ℝ} (ha : 0.0004 ≤ a) (hc : 0 ≤ c) (hb : a + c ≤ 0.001157876)
    (h : ∀ k ∈ indices N, node N k < N-2 → ∃ D : Finset ℕ,
      0.574537 * log N * load D ≤ c ∧ err N (node N k) (kept N D) ≤ a * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hs := scale_pos hn
  have hh : ∀ k ∈ indices N, discrepancy N (node N k) ≤
      (a + 0.000000001) * N / scale N + c * node N k := by
    intro k hk
    rcases lt_or_eq_of_le (show node N k ≤ N-2 from min_le_left _ _) with hl|hl
    · obtain ⟨D,hc',ha'⟩ := h k hk hl
      have hx := node_error hn he k D
      rw [add_mul,add_div]
      linarith only [hx,ha',mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (node N k))]
    · rw [hl]
      refine (le_trans ht (threshold_compare hn)).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [ha]) (Nat.cast_nonneg N)) hs.le
  have hg := affine_grid hn (by linarith only [ha]) hc hh
  apply pooled_of_bill hn he (D:=∅)
  rw [A79N11.bill,load,sum_empty]
  linarith only [hg,end_cost hn ht,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem pooled_variable (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (h : ∀ k ∈ indices N, node N k < N-2 → ∃ d : ℕ, log N * log (log N) ≤ d ∧
      err N (node N k) (kept N {d}) ≤ 0.00115787 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine pooled_adaptive hn he ht (a:=0.00115787) (c:=0.000000006)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro k hk ht'
  obtain ⟨d,hd,hk'⟩ := h k hk ht'
  have hx := active_price (show 0 < 100000000 * log N by positivity)
    (fun hmem ↦ loglog_size hn he (d:=d) hmem hd)
  exact ⟨active N d,by linarith only [hx],by rwa [kept_active]⟩

/-- With the old allowance on the remaining moduli, even the smaller
conductor threshold may be used independently at each nonterminal node. -/
theorem pooled_variable_short (hn : threshold ≤ N) (he : Even N) (ht : Endpoint N)
    (h : ∀ k ∈ indices N, node N k < N-2 → ∃ d : ℕ, 1142 * log N * correction N ≤ d ∧
      err N (node N k) (kept N {d}) ≤ 0.0004 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hc : 0 ≤ correction N := add_nonneg (by norm_num) (log_natCast_nonneg _)
  refine pooled_adaptive hn he ht (a:=0.0004) (c:=0.000757)
    le_rfl (by norm_num) (by norm_num) ?_
  intro k hk ht'
  obtain ⟨d,hsize,hk'⟩ := h k hk ht'
  have hx := active_price (show 0 < 759 * log N by positivity)
    (fun hd ↦ large_phi hn he (d:=d) hd (by norm_num) (by linarith only [scale_large hn])
      (by linarith only [hsize,mul_nonneg hl.le hc]))
  exact ⟨active N d,by linarith only [hx],by rwa [kept_active]⟩

#print axioms Article169.A79N11.weighted_multiples
#print axioms Article169.A79N11.mem_kept
#print axioms Article169.A79N11.split
#print axioms Article169.A79N11.phi_union
#print axioms Article169.A79N11.weighted_union
#print axioms Article169.A79N11.removed_prefix
#print axioms Article169.A79N11.node_error
#print axioms Article169.A79N11.node_single
#print axioms Article169.A79N11.interior
#print axioms Article169.A79N11.spacing
#print axioms Article169.A79N11.grid_eq
#print axioms Article169.A79N11.harmonic
#print axioms Article169.A79N11.total
#print axioms Article169.A79N11.pooled_of_bill
#print axioms Article169.A79N11.twice_large
#print axioms Article169.A79N11.cell_envelope
#print axioms Article169.A79N11.envelope_sum
#print axioms Article169.A79N11.shared_grid
#print axioms Article169.A79N11.shared_bound
#print axioms Article169.A79N11.end_cost
#print axioms Article169.A79N11.pooled
#print axioms Article169.A79N11.prime_moment
#print axioms Article169.A79N11.euler
#print axioms Article169.A79N11.scale_large
#print axioms Article169.A79N11.correction_bound
#print axioms Article169.A79N11.uniform_size
#print axioms Article169.A79N11.integrated_size
#print axioms Article169.A79N11.correction_small
#print axioms Article169.A79N11.loglog_size
#print axioms Article169.A79N11.uniform_delete
#print axioms Article169.A79N11.pooled_integrated
#print axioms Article169.A79N11.total_loglog
#print axioms Article169.A79N11.pooled_loglog
#print axioms Article169.A79N11.pooled_short
#print axioms Article169.A79N11.envelope_first
#print axioms Article169.A79N11.affine_grid
#print axioms Article169.A79N11.pooled_adaptive
#print axioms Article169.A79N11.pooled_variable
#print axioms Article169.A79N11.pooled_variable_short

end Article169.A79N11
