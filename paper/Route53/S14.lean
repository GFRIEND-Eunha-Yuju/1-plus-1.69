import Route53.Core53
import Route52.J14a
import Route52.L12
import Route52.J11a

/-! A band-dependent Selberg level for the original signed sum.
The charge for each label is unchanged. The excess over the first row
constant is paid only on three terminal intervals of primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.S14
open Core53 Finset Real Tables Thin Sift Joint V20 Y15 Selberg
variable {N q : ℕ} {b d r a C : ℝ}

private theorem base_mass (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 90.7725 * CN N * K13.A N (Cut.low N) := by
  let z := Cut.low N
  have hb : 0.01 ≤ ordinary := by norm_num [ordinary]
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hp : 0 < log N := by linarith only [Sector.at_tower hn]
  have hn' : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun _ h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hv' : v * log N ≤ 0.774 / ordinary :=
    F16.density_bound_div hn hz hb (R51.log_z hn hb).1
  have ht : (v * log N)^2 ≤ 90.7725 * 0.8713 :=
    (pow_le_pow_left₀ (by positivity) hv' 2).trans (by norm_num [ordinary])
  have hprod : 0.8713 ≤ CN N * K13.A N z * v^2 := G13.product_lower_strong hn' he hz
  change _ ≤ 90.7725 * CN N * K13.A N z
  linarith only [mul_le_mul_of_nonneg_right hprod (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_left ht (mul_pos hc ha).le]

/-- A numerical test for the retained mass when the level is rounded up. -/
private theorem retained (hn : threshold ≤ N) (he : Even N) (hd : 0.35 ≤ d)
    (ha : 0 < a) (hr : r ≤ 1)
    (ht : 0.087033^2 + a^2 ≤ (1-r) * (d - 0.174067 + a)^2) :
    K13.A N (Cut.low N) * r ≤ G N (Cut.low N) (Cut.z N d) := by
  let z := Cut.low N
  let D := Cut.z N d
  have hb : 0.01 ≤ ordinary := by norm_num [ordinary]
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hd' : 0.01 ≤ d := by linarith
  have hD : 2 ≤ D := le_trans (by decide) (R51.three_le_z hn hd')
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hu : log z ≤ ordinary * log N + 1 := (R51.log_z hn hb).2
  unfold ordinary at hu
  have hD' : d * log N ≤ log D := (R51.log_z hn hd').1
  let t := log D - K13.L N z + a * log N
  have hgap : (d - 0.174067 + a) * log N ≤ t := by
    unfold t
    linarith only [hD',hl,hu,M68.first N (show 2 ≤ z by omega)]
  have hg : 0 < d - 0.174067 + a := by linarith
  have hpos := (mul_pos hg hp).trans_le hgap
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have htop : log z + 25 ≤ 0.087033 * log N := by linarith only [hl,hu]
  have hret : r ≤ 1 - ((log z)^2 + 50 * log z + (a*log N)^2) / t^2 := by
    rw [le_sub_comm,div_le_iff₀ (pow_pos hpos 2)]
    linarith only [pow_le_pow_left₀ (by positivity) htop 2,
      mul_le_mul_of_nonneg_right ht (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hg hp).le hgap 2) (sub_nonneg.mpr hr)]
  have hA : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  refine (mul_le_mul_of_nonneg_left hret hA.le).trans
    (F15.cantelli he hD (mul_pos ha hp) hpos ?_)
  rw [F14.variance he]
  exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) hA.le

private theorem endpoint (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N)
    (hd : 0.35 ≤ d) (hb : log q / log N + 2*d ≤ 0.9999) :
    (q:ℝ) * (Cut.low N + Selberg.norm N (Cut.z N d) (Cut.low N)^2) ≤ H N / 10^150 := by
  let D := Cut.z N d
  let z := Cut.low N
  have hpq := (F18.mem_late.mp hq).1
  have hq0 : (1:ℝ) < q := by exact_mod_cast hpq.one_lt
  have hq' := zero_lt_one.trans hq0
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hrow := (div_le_iff₀ hp).mp (le_sub_iff_add_le.mpr hb)
  have hd' : 0.01 ≤ d := by linarith
  have hD : 3 ≤ D := R51.three_le_z hn hd'
  have hD0 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog : d * log N ≤ log D ∧ log D ≤ d * log N + 1 := R51.log_z hn hd'
  have hlog' : log D ≤ log N := by linarith only [hrow,log_pos hq0,hlog.2,hl]
  have hnorm : Selberg.norm N D z ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hD0.le)
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family z D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num [ordinary])
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ ordinary * log N + 1 := (R51.log_z hn (by norm_num [ordinary])).2
  have hz' : (z:ℝ) ≤ ((D:ℝ) * (1 + log N))^2 := by
    apply (log_le_log_iff hz0 (by positivity)).mp
    rw [log_pow,log_mul hD0.ne' (by positivity),Nat.cast_ofNat]
    unfold ordinary at hzL
    linarith only [hzL,hlog.1,hl,mul_le_mul_of_nonneg_right hd hp.le,
      log_nonneg (show 1 ≤ 1 + log N by linarith)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hz'
    (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2)) hq'.le).trans ?_
  refine le_trans ?_ (Sector.tiny_bound hn)
  rw [← two_mul,Sector.tiny]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hq'.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_mul hD0.ne' (by positivity),log_div hN.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog.2,hrow,hl,Sector.log_cut hl,log_two_lt_d9]

def count (N q : ℕ) : ℝ := ((survivors N).filter fun p => q ∣ N-p).card

/-- Price a row using any admissible exponent and Cantelli shift. -/
theorem row_at (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N)
    (hd : 0.35 ≤ d) (hb : log q / log N + 2*d ≤ 0.9999)
    (ha : 0 < a) (hr : r ≤ 1) (hc : 0.0001 < C)
    (ht : 0.087033^2 + a^2 ≤ (1-r) * (d - 0.174067 + a)^2)
    (hC : 90.7725 ≤ (C - 0.0001) * r) :
    count N q ≤ C * H N / ((q:ℝ)-1) := by
  let D := Cut.z N d
  let z := Cut.low N
  have hD : 1 ≤ D := le_trans (by decide) (R51.three_le_z hn (by linarith : 0.01 ≤ d))
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hA : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  have hm : (N:ℝ) / G N z D ≤ (C - 0.0001) * H N := by
    apply R54.main_term hn he hD
    refine (base_mass hn he).trans ?_
    have hg : K13.A N z * r ≤ G N z D := retained hn he hd ha hr ht
    change 90.7725 * CN N * K13.A N z ≤ _
    linarith only [mul_le_mul_of_nonneg_right hC (mul_pos hcn hA).le,
      mul_le_mul_of_nonneg_left hg (mul_pos (sub_pos.mpr hc) hcn).le]
  have hp : (1:ℝ) < q := by exact_mod_cast (F18.mem_late.mp hq).1.one_lt
  have hq0 := zero_lt_one.trans hp
  have hH := P13.hpos (above hn)
  have hc' : 0 < C := by linarith
  refine (J14a.row hn he hD hq).trans (le_trans (b := C * H N / (q:ℝ)) ?_
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)))
  have h := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=q))
    (G_pos he hD (Cut.low N)).le
  rw [div_right_comm (N:ℝ)] at h
  rw [le_div_iff₀ hq0]
  have h' : (q:ℝ) * (Cut.low N + Selberg.norm N D (Cut.low N)^2) ≤ H N / 10^150 :=
    endpoint hn he hq hd hb
  unfold z at hm
  linarith only [(le_div_iff₀ hq0).mp h,hm,h',hH]

/-- Row costs at the upper endpoints of five groups of labels. -/
def price (i : ℕ) : ℝ :=
  if i < 1 then 99.98 else if i < 2 then 100.49 else if i < 5 then 101.78
  else if i < 10 then 104.34 else 112.33

theorem row_upper (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    count N q ≤ price (level N q) * H N / ((q:ℝ)-1) := by
  have edge (i : ℕ) (h : level N q < i) (hi : i ≤ 24) :
      log q / log N < (edges.getD i 0 : ℝ) :=
    lt_of_not_ge fun h' => h.not_ge ((V18.le_level_iff (by omega) hi).mpr h')
  unfold price
  split
  · rename_i h
    have hb := edge 1 h (by decide)
    norm_num [edges,List.getD] at hb
    apply row_at hn he hq (d:=0.44745) (a:=0.02771) (r:=0.90797)
    all_goals first | norm_num1; done | linarith only [hb]
  split
  · rename_i h
    have hb := edge 2 h (by decide)
    norm_num [edges,List.getD] at hb
    apply row_at hn he hq (d:=0.4402) (a:=0.02846) (r:=0.90338)
    all_goals first | norm_num1; done | linarith only [hb]
  split
  · rename_i h
    have hb := edge 5 h (by decide)
    norm_num [edges,List.getD] at hb
    apply row_at hn he hq (d:=0.424075) (a:=0.0303) (r:=0.89191)
    all_goals first | norm_num1; done | linarith only [hb]
  split
  · rename_i h
    have hb := edge 10 h (by decide)
    norm_num [edges,List.getD] at hb
    apply row_at hn he hq (d:=0.3992) (a:=0.03365) (r:=0.86998)
    all_goals first | norm_num1; done | linarith only [hb]
  have hb := (I17.late_range hn hq).2
  apply row_at hn he hq (d:=0.3527) (a:=0.0424) (r:=0.80815)
  all_goals first | norm_num1; done | linarith only [hb]

private def flag (i j : ℕ) : ℝ := if i ≤ j then 1 else 0

private theorem surcharge (i : ℕ) :
    (J14a.tariff i : ℝ) * price i ≤ 99.98 * (J14a.tariff i : ℝ) +
      20.91 * flag 1 i + 36.69 * flag 2 i + 53.55 * flag 10 i := by
  unfold flag price J14a.tariff
  by_cases hi : i < 10
  · interval_cases i <;> norm_num
  split_ifs <;> first | omega | norm_num

private def tail (N i : ℕ) : ℝ :=
  ∑ q ∈ latePrimes N, flag i (level N q) / ((q:ℝ)-1)

/-- The eligible prefix already removes the required amount from the full
reciprocal sum, even if some prime divisors of N occur in the interval. -/
private theorem tail_le (hn : threshold ≤ N) (i n : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 24)
    (hb : ordinary ≤ b) (hu : b ≤ 0.2945) (hedge : b ≤ (edges.getD i 0 : ℝ))
    (hc : C + 1/10^11 ≤ 2 * ∑ j ∈ range n,
      ((b-ordinary)/(b+ordinary))^(2*j+1) / (2*(j:ℝ)+1)) :
    tail N i ≤ 1.21901 - C := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hb' := ho.trans_le hb
  have hx := div_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b + ordinary by positivity)
  have hy : (b-ordinary)/(b+ordinary) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [ho])
  have hs := sum_range_le_log_div hx hy n
  have hid : (1 + (b-ordinary)/(b+ordinary))/(1 - (b-ordinary)/(b+ordinary)) =
      b/ordinary := by
    rw [div_eq_iff (sub_pos.mpr hy).ne']
    field_simp
    ring
  rw [hid] at hs
  have hlow : C ≤ ∑ p ∈ F11.eligible N (L12.primeBand N b), Z13.a p := by
    linarith only [hc,hs,L12.prefix_lower hn hb hu]
  have sub : F11.eligible N (L12.primeBand N b) ⊆
      (latePrimes N).filter (fun q => level N q < i) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_sdiff.mp (mem_filter.mp hp).1
    obtain ⟨h,pr⟩ := mem_filter.mp hm
    have hlt : p < Cut.z N b := mem_range.mp h
    have hle : Cut.z N b ≤ highStart N := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hu)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hlt.trans_le hle),pr⟩,hl⟩,?_⟩
    have hlog : log p / log N < b := by
      rw [div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
      exact log_lt_log (by exact_mod_cast pr.pos) (Nat.lt_ceil.mp hlt)
    exact lt_of_not_ge fun hh => hlog.not_ge (hedge.trans ((V18.le_level_iff hi hi').mp hh))
  have hpref : C ≤ ∑ p ∈ latePrimes N with level N p < i, Z13.a p := by
    refine hlow.trans (sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_)
    exact div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp (mem_filter.mp hp).1).1.one_le))
  have heq : (∑ p ∈ latePrimes N with level N p < i, Z13.a p) + tail N i =
      ∑ p ∈ latePrimes N, 1 / ((p:ℝ)-1) := by
    rw [tail,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases lt_or_ge (level N p) i with h | h
    · simp [flag,h,h.not_ge,Z13.a]
    · simp [flag,h,h.not_gt]
  linarith only [hpref,heq,G10.late_mass_lt hn]

theorem reciprocal (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, J14a.rate N q * price (level N q) / ((q:ℝ)-1)) ≤ 3165.516 := by
  have h1 : tail N 1 ≤ 1.21901 - 0.18768 := by
    apply tail_le hn 1 5 (by decide) (by decide) (b:=0.105)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have h2 : tail N 2 ≤ 1.21901 - 0.31703 := by
    apply tail_le hn 2 6 (by decide) (by decide) (b:=0.1195)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have h10 : tail N 10 ≤ 1.21901 - 0.8395 := by
    apply tail_le hn 10 12 (by decide) (by decide) (b:=0.2015)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  calc
    _ ≤ 99.98 * (∑ q ∈ latePrimes N, J14a.rate N q / ((q:ℝ)-1)) +
        20.91 * tail N 1 + 36.69 * tail N 2 + 53.55 * tail N 10 := by
      simp only [tail,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      simp only [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (surcharge (level N q))
        (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hq).1.one_le))
    _ ≤ _ := by linarith only [J14a.reciprocal hn,h1,h2,h10]

/-- Transpose the unchanged charges and use the level selected for each row. -/
theorem debit_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, J14a.debitSum N p) ≤ 3165.516 * H N := by
  have hH := P13.hpos (above hn)
  calc
    _ = ∑ q ∈ latePrimes N, J14a.rate N q * count N q := by
      simp only [J14a.debitSum,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ (∑ q ∈ latePrimes N, J14a.rate N q * price (level N q) / ((q:ℝ)-1)) * H N := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      exact (mul_le_mul_of_nonneg_left (row_upper hn he hq)
        (J14a.rate_bounds N q).1).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (reciprocal hn) hH.le

theorem negative_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 3043.252 * H N := by
  refine (sum_le_sum (fun _ hp => J14a.negative_le hn hp)).trans ?_
  rw [← mul_sum]
  linarith only [debit_total hn he,P13.hpos (above hn)]

/-- Both estimates apply to the original signed weight without removing exceptions. -/
theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (-3043.252 * H N) (18 * ((survivors N).card:ℝ) - 3165.516 * H N) ≤
      sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  rw [← eq]
  apply max_le
  · have ht := (sum_le_sum fun p _ => le_max_left (-W N (N-p)) 0).trans (negative_total hn he)
    rw [sum_neg_distrib] at ht
    linarith only [ht]
  · have ht : (∑ p ∈ survivors N, (18 - J14a.debitSum N p)) ≤
        ∑ p ∈ survivors N, W N (N-p) := sum_le_sum fun _ hp => J14a.pointwise hn hp
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
    linarith only [ht,debit_total hn he]

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -3043.252 * H N ≤ sumAP N (small N ordinary) (combined N) :=
  (le_max_left _ _).trans (original_lower hn he)

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 174.312 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 174.312 ≤ -3043.252)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

open Filter

/-- The asymptotic survivor estimate improves the second branch. -/
theorem eventual_lower : ∀ᶠ N : ℕ in atTop, Even N →
    -2990.17225746 * H N < sumAP N (small N ordinary) (combined N) := by
  filter_upwards [J11a.survivors_eventually,eventually_ge_atTop threshold] with N h hn he
  exact lt_of_lt_of_le (by linarith only [h he])
    ((le_max_right _ _).trans (original_lower hn he))

end Article169.S14
