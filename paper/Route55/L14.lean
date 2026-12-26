import Route54.U14
import Route52.J12a

/-! A lower bound for the signed pool from the sixteen singleton moments.
The tariff uses the left endpoint of each band, so no distribution
assumption within a band is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.BL14
open Finset Real Sift Tables Thin V20 Joint
variable {N p q i : ℕ} {K : ℝ}

/-- Largest residual charge on a label after allocating the constant term. -/
def tariff (i : ℕ) : ℝ :=
  max 0 ((T14.bill 0 i : ℝ) / 10^7 - 18 * Range52.edge i)

theorem tariff_nonneg (i : ℕ) : 0 ≤ tariff i := le_max_left _ _

theorem tariff_last : tariff 15 = 0 := by
  norm_num [tariff,T14.bill,T14.tariff,debits,Range52.edge,edges,List.getD,max_def]

private theorem label_lt (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    level N q < 16 := by
  obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
  exact (F18.low_iff (above hn) hp).mpr hu

theorem charge_le (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    Ux14.charge N q ≤ tariff (level N q) := by
  have hi := label_lt hn hq
  have hx : Range52.edge (level N q) ≤ log q / log N :=
    (Range52.band_of_level (by omega : level N q < 24) rfl (I17.late_range hn hq).1).1
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left hx (by norm_num)) _)

private theorem group (hn : threshold ≤ N) (f : ℕ → ℝ) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, f q) = ∑ q ∈ G19.late N, f q :=
  sum_fiberwise_of_maps_to (g := level N) (fun _ hq =>
    mem_range.mpr (label_lt hn (mem_filter.mp hq).1)) _

/-- Each prime is counted once even when its square divides the complement. -/
def hits (N i p : ℕ) : ℝ :=
  ∑ q ∈ J12a.band N i, if q ∣ N-p then (1:ℝ) else 0

theorem bandCount_eq (N i : ℕ) :
    J12a.bandCount N i = ∑ p ∈ survivors N, hits N i p := by
  simp only [J12a.bandCount,F11.siftedAP,expand _ _ _ (is_prime N ordinary)]
  rw [sum_comm,survivors,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hr : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ N-p := root_iff hp ordinary
  simp only [hits,indicator,← hr]
  by_cases h : rough N (N-p) <;> simp [h]

theorem bandCount_nonneg (N i : ℕ) : 0 ≤ J12a.bandCount N i := by
  rw [bandCount_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

/-- The only omitted primes divide N and hence cannot hit a pool complement. -/
theorem pointwise (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    max (-W N (N-p)) 0 ≤ ∑ i ∈ range 16, tariff i * hits N i p := by
  have h := Ux14.pointwise hn hp
  let f := fun q : ℕ => if q ∣ N-p then tariff (level N q) else 0
  have eq : (∑ i ∈ range 16, tariff i * hits N i p) = ∑ q ∈ G19.late N, f q := by
    refine Eq.trans ?_ (group hn f)
    refine sum_congr rfl fun i _ => ?_
    rw [hits,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    simp [f,(mem_filter.mp hq).2]
  rw [eq]
  refine max_le ?_ (sum_nonneg fun q _ => by
    unfold f
    split
    · exact tariff_nonneg _
    · exact le_rfl)
  have he : (∑ q ∈ G19.late N, f q) = ∑ q ∈ latePrimes N, f q := by
    refine sum_subset (filter_subset _ _) fun q hq hout => ?_
    exact ite_eq_right fun hd => hout (mem_filter.mpr ⟨hq,
      F11.not_dvd_of_hit (mem_filter.mp hp).1 (F18.mem_late.mp hq).1 hd⟩)
  rw [he]
  unfold f
  rw [← sum_filter]
  exact (neg_le.mp h).trans (sum_le_sum fun _ hq => charge_le hn (mem_filter.mp hq).1)

/-- Exact moment input, allowing distinct bounds or errors in each band. -/
theorem negative_le (hn : threshold ≤ N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤
      ∑ i ∈ range 16, tariff i * J12a.bandCount N i := by
  refine (sum_le_sum fun _ hp => pointwise hn hp).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [bandCount_eq,mul_sum]

theorem sumAP_ge_tariff (hn : threshold ≤ N) :
    -(∑ i ∈ range 16, tariff i * J12a.bandCount N i) ≤
      sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  have h := (sum_le_sum fun p _ => le_max_left (-W N (N-p)) 0).trans (negative_le hn)
  rw [sum_neg_distrib,eq] at h
  exact neg_le.mp h

/-- The finite product bounds the exponential of the negative reciprocal sum. -/
private theorem product_le (q n : ℕ) :
    Window.V q n ≤ exp (-(∑ p ∈ n.primesLE \ q.primesLE, 1 / ((p : ℝ)-1))) := by
  rw [Window.V, Q11.density, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
  · intro p _
    simpa only [sub_eq_add_neg, add_comm] using add_one_le_exp (-(1 / ((p : ℝ)-1)))


/-- Compare adjacent endpoints directly to avoid accumulating errors
from subtracting two estimates for longer intervals. -/
private theorem interval_upper (hn : threshold ≤ N) {a b c : ℝ}
    (ha : 0.01 ≤ a) (hab : a ≤ b) (hc : b < (a - 1/10^15) * exp c) :
    (∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / ((p:ℝ)-1)) < c := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hL := Sector.at_tower hn
  have hp := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have he : Cut.z N a ≤ Cut.z N b := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)
  have hlu : l ≤ u := Nat.sub_le_sub_right he 1
  have h0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlow : (a - 1/10^15) * log N < log l - 5.78 := by
    have h : (Cut.z N a : ℝ) ≤ 2*l := by
      exact_mod_cast (show Cut.z N a ≤ 2*l by unfold l; omega)
    have hm := log_le_log (show (0:ℝ) < Cut.z N a by
      exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) h0.ne'] at hm
    linarith only [(R51.log_z hn ha).1,hm,log_two_lt_d9,hL]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have hv : a - 1/10^15 < Window.V l u * b := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc]
    exact (hlow.trans_le (Window.comparison hl hlu).1).trans_le
      (mul_le_mul_of_nonneg_left hhigh (Window.V_nonneg l u))
  have hh := hv.trans_le (mul_le_mul_of_nonneg_right (product_le l u) (by linarith : 0 ≤ b))
  rw [exp_neg, inv_mul_eq_div, lt_div_iff₀ (exp_pos _)] at hh
  rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N a) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  exact exp_lt_exp.mp (lt_of_mul_lt_mul_left (hh.trans hc) (by linarith))

private theorem band_subset (hn : threshold ≤ N) (hi : i < 16) :
    J12a.band N i ⊆ primes (Cut.z N (Range52.edge (i+1))) \ primes (Cut.z N (Range52.edge i)) := by
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have hq' := (mem_filter.mp hq).1
  have hp := (F18.mem_late.mp hq').1
  have hl := (Range52.band_of_level (by omega : i < 24) he (I17.late_range hn hq').1).1
  have hu : log q / log N < Range52.edge (i+1) := by
    exact lt_of_not_ge fun h => (show ¬ i+1 ≤ level N q by omega)
      ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hn' := zero_lt_one.trans hN
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp.pos
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩,?_⟩
  · rw [Cut.z,Nat.lt_ceil,← log_lt_log_iff hq0 (rpow_pos_of_pos hn' _),log_rpow hn']
    exact (div_lt_iff₀ (log_pos hN)).mp hu
  · intro h
    have hge : Cut.z N (Range52.edge i) ≤ q := by
      rw [Cut.z,Nat.ceil_le,← log_le_log_iff (rpow_pos_of_pos hn' _) hq0,log_rpow hn']
      exact (le_div_iff₀ (log_pos hN)).mp hl
    exact (mem_range.mp (mem_filter.mp h).1).not_ge hge

/-- Rational upper bounds for the sixteen reciprocal masses. -/
def cap (i : ℕ) : ℝ :=
  ([0.18768216303608, 0.12935602121407, 0.11824782767035, 0.05953064949425,
    0.06113958140351, 0.09426125485615, 0.09708045329723, 0.06102470183780,
    0.01492802058426, 0.01626052087180, 0.08670115517857, 0.04450122467053,
    0.04884197898332, 0.05836666461266, 0.02700260492534, 0.11407599333460] : List ℝ).getD i 0

theorem band_mass (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) < cap i := by
  have cert : 0.01 ≤ Range52.edge i ∧ Range52.edge i ≤ Range52.edge (i+1) ∧
      0 ≤ cap i ∧ Range52.edge (i+1) < (Range52.edge i - 1/10^15) *
        ∑ j ∈ range 12, (cap i)^j / (j.factorial : ℝ) := by
    interval_cases i <;> norm_num [Range52.edge,edges,cap,List.getD,sum_range_succ,Nat.factorial]
  obtain ⟨ha,hab,hc,h⟩ := cert
  have hu := interval_upper hn ha hab (h.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hc 12) (by linarith only [ha])))
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (band_subset hn hi) ?_) hu
  intro q hq _
  have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem reciprocal (hn : threshold ≤ N) :
    (∑ i ∈ range 16, tariff i * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) ≤
      21.6068010354 := by
  calc
    _ ≤ ∑ i ∈ range 16, tariff i * cap i := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (band_mass hn (mem_range.mp hi)).le (tariff_nonneg i)
    _ ≤ _ := by
      norm_num [sum_range_succ,tariff,T14.bill,T14.tariff,debits,Range52.edge,edges,
        List.getD,cap,max_def]

/-- Nonnegativity follows from the moment inequalities and the positive
reciprocal mass of the union of the eligible bands. -/
theorem factor_nonneg (hn : threshold ≤ N)
    (h : ∀ i < 16, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) : 0 ≤ K := by
  have hm : 0 < ∑ q ∈ G19.late N, 1 / ((q:ℝ)-1) :=
    lt_of_lt_of_le (by norm_num) (L12.late_lower hn)
  have ht := sum_le_sum (s := range 16) fun i hi => h i (mem_range.mp hi)
  rw [← mul_sum,group hn (fun q => 1 / ((q:ℝ)-1))] at ht
  have hx := (sum_nonneg (s := range 16) fun i _ => bandCount_nonneg N i).trans ht
  by_contra! hk
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk (P13.hpos (above hn))) hm).not_ge hx

/-- The uniform moment estimate is only needed on the first fifteen bands
when a nonnegative factor is supplied. -/
theorem debit_total (hn : threshold ≤ N) (hk : 0 ≤ K)
    (h : ∀ i < 15, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) :
    (∑ i ∈ range 16, tariff i * J12a.bandCount N i) ≤ 21.6068010354 * K * H N := by
  calc
    _ ≤ (∑ i ∈ range 16, tariff i * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) *
        (K * H N) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      rcases (show i ≤ 15 from Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with rfl | hlt
      · simp [tariff_last]
      rw [mul_assoc, mul_comm _ (K * H N)]
      exact mul_le_mul_of_nonneg_left (h i hlt) (tariff_nonneg i)
    _ ≤ _ := by
      rw [mul_assoc 21.6068010354 K]
      exact mul_le_mul_of_nonneg_right (reciprocal hn)
        (mul_nonneg hk (P13.hpos (above hn)).le)

theorem negative_total (hn : threshold ≤ N)
    (h : ∀ i < 16, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 21.6068010354 * K * H N :=
  (negative_le hn).trans (debit_total hn (factor_nonneg hn h)
    (fun i hi => h i (by omega)))

/-- A lower bound for the original signed pool from singleton moments alone. -/
theorem sumAP_lower (hn : threshold ≤ N)
    (h : ∀ i < 16, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) :
    -(21.6068010354 * K) * H N ≤ sumAP N (small N ordinary) (combined N) := by
  rw [neg_mul]
  exact (neg_le_neg (debit_total hn (factor_nonneg hn h)
    (fun i hi => h i (by omega)))).trans (sumAP_ge_tariff hn)

/-- A caller may round the coefficient upward independently of N. -/
theorem sumAP_lower_of_le (hn : threshold ≤ N)
    (h : ∀ i < 16, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1))
    {C : ℝ} (hc : 21.6068010354 * K ≤ C) :
    -C * H N ≤ sumAP N (small N ordinary) (combined N) :=
  (mul_le_mul_of_nonneg_right (neg_le_neg hc) (P13.hpos (above hn)).le).trans
    (sumAP_lower hn h)

theorem pooled (hn : threshold ≤ N)
    (h : ∀ i < 16, J12a.bandCount N i ≤
      K * H N * ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)) :
    Joint.Pooled N ((R + 21.6068010354 * K) / 18) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  linarith only [sumAP_lower hn h]

end Article169.BL14
