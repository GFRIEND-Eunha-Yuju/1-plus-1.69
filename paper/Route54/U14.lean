import Route54.T14
import Route52.Range52

/-! Affine charges on the original signed weight. Allocate the constant
term by actual logarithms and price each label at its own sieve level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Ux14
open Finset Tables Thin Sift Joint V20 Real
variable {N q p : ℕ}

def charge (N q : ℕ) := max 0 (T14.rate N 0 q - 18 * (log q / log N))

theorem pointwise (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    -(∑ q ∈ latePrimes N with q ∣ N-p, charge N q) ≤ W N (N-p) := by
  let s := (latePrimes N).filter fun q => q ∣ N-p
  have hm := (mem_filter.mp hp).2.1
  have hpos : 0 < N-p := by omega
  have hx : (∑ q ∈ s, log q / log N) ≤ 1 := by
    rw [← sum_div,div_le_one (by linarith only [Sector.at_tower hn] : 0 < log N)]
    refine le_trans ?_ ((V09.divisor_logs hpos).trans (log_le_log
      (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le N p)))
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hq,hd⟩ := mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp hq).1,hd,hpos.ne'⟩
    · exact fun _ hq _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
  have h : ∑ q ∈ s, (T14.rate N 0 q - 18 * (log q / log N)) ≤ ∑ q ∈ s, charge N q :=
    sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib,← mul_sum] at h
  have hw := T14.pointwise hn hp 0
  norm_num [T14.debitSum] at hw
  unfold s at h hx
  linarith only [h,hx,hw]

theorem moment_lower (hn : threshold ≤ N) :
    0.2074677 ≤ ∑ q ∈ latePrimes N, (log q / log N) / ((q:ℝ)-1) := by
  let l := Cut.low N - 1
  let u := highStart N - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.low N ≤ highStart N :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [Sift.ordinary] : Sift.ordinary ≤ 0.2945))
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hsub : l.primesLE ⊆ u.primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans hlu,hp'⟩
  have hlow : log l ≤ ordinary * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.low N by unfold l; omega)).le
  have hhigh : 0.2945 * log N ≤ log u + 1 := by
    have hh : (highStart N:ℝ) ≤ 2*u := by
      exact_mod_cast (show highStart N ≤ 2*u by unfold u; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < highStart N by omega)) hh
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    have he : 0.2945 * log N ≤ log (highStart N) := (R51.log_z hn (by norm_num)).1
    linarith only [hm,he,log_two_lt_d9]
  have he : latePrimes N = u.primesLE \ l.primesLE := by
    rw [latePrimes, show primes (highStart N) = u.primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _, show primes (Cut.low N) = l.primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _]
  simp only [he, div_right_comm (log _) (log N) _, ← sum_div]
  rw [sum_sdiff_eq_sub hsub, le_div_iff₀ (log_pos hN)]
  change _ ≤ Window.B u - Window.B l
  unfold Sift.ordinary at hlow
  linarith only [(Window.bracket hl).2, (Window.bracket (hl.trans hlu)).1,
    hlow,hhigh,Sector.at_tower hn]

def price (i : ℕ) : ℝ := ([99.98, 100.49, 101.06, 101.39, 101.78, 102.47, 103.33, 103.98, 104.15, 104.34, 105.51, 106.22, 107.1, 108.32, 108.95, 112.33] : List ℝ).getD i 0

private theorem test (i : ℕ) (hi : i < 16) :
    ∃ d a r : ℝ, 0.35 ≤ d ∧ Range52.edge (i+1) + 2*d ≤ 0.9999 ∧
      0 < a ∧ r ≤ 1 ∧ 0.0001 < price i ∧
      0.087033^2 + a^2 ≤ (1-r)*(d-0.174067+a)^2 ∧ 90.7725 ≤ (price i-0.0001)*r := by
  interval_cases i
  · refine ⟨0.44745,0.02771,0.90797,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.4402,0.02846,0.90338,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.4327,0.02929,0.89827,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.428575,0.02976,0.8953,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.424075,0.0303,0.89191,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.416575,0.03124,0.88589,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.408075,0.03237,0.87848,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.40229375,0.03319,0.87303,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.400825,0.0334,0.8716,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.3992,0.03365,0.86998,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.390075,0.03507,0.86033,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.385075,0.0359,0.8546,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.379325,0.0369,0.8476,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.372075,0.03825,0.83808,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.368575,0.03894,0.83318,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]
  · refine ⟨0.3527,0.0424,0.80815,?_⟩
    norm_num [Range52.edge,edges,price,List.getD]

private theorem band (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    level N q < 16 ∧ Range52.InBand (level N q) (log q / log N) := by
  obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
  have hi := (F18.low_iff (above hn) hp).mpr hu
  exact ⟨hi,Range52.band_of_level (by omega) rfl (I17.late_range hn hq).1⟩

theorem row_upper (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    S14.count N q ≤ price (level N q) * H N / ((q:ℝ)-1) := by
  obtain ⟨hi,_,hu⟩ := band hn hq
  obtain ⟨d,a,r,hd,hb,ha,hr,hc,ht,hC⟩ := test _ hi
  exact S14.row_at hn he hq hd ((add_le_add_left hu _).trans hb) ha hr hc ht hC

-- Prefix certificates as in T14, with the additional break at label ten.
open G10
private theorem below_lt (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hc : (b : ℝ) < 0.0870322 * exp C) :
    below N i < C := by
  simp only [below, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine lt_of_le_of_lt ?_ (prefix_lt hn hb hc)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    have hp := (F18.mem_late.mp h).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩, (mem_sdiff.mp h).2⟩
    have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hp.pos : (0 : ℝ) < q)
      (rpow_pos_of_pos h0 _), log_rpow h0, ← div_lt_iff₀ (log_pos hN)]
    by_contra! hge
    refine hl.not_ge ((card_range i).symm.le.trans (card_le_card ?_))
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le hi),
      ((Rat.cast_le (K := ℝ)).mpr (hedge j hj)).trans hge⟩
  · intro q hq _
    have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem certificate (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hc : (b : ℝ) < 0.0870322 * ∑ j ∈ range 9, C^j / (j.factorial : ℝ)) :
    below N i < C :=
  below_lt hn i hi b hedge hb (hc.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hC 9) (by norm_num)))




/-- Add back the common linear term before bounding the remaining
piecewise affine function at both endpoints of each band. -/
private theorem affine (i : ℕ) (hi : i < 16) (x : ℝ) (hx : Range52.InBand i x) :
    max 0 ((T14.bill 0 i:ℝ) / 10^7 - 18*x) * price i + 1800*x ≤
        1687.5 * (if i < 1 then 1 else 0) +
        2632.5 * (if i < 2 then 1 else 0) +
        304.3 * (if i < 3 then 1 else 0) +
        36.8 * (if i < 4 then 1 else 0) +
        75.3 * (if i < 5 then 1 else 0) +
        75.6 * (if i < 6 then 1 else 0) +
        47.6 * (if i < 7 then 1 else 0) +
        42.1 * (if i < 8 then 1 else 0) +
        23.5 * (if i < 10 then 1 else 0) +
        28.3 * (if i < 11 then 1 else 0) +
        94.1 * (if i < 12 then 1 else 0) +
        83.1 * (if i < 13 then 1 else 0) +
        87.0 * (if i < 14 then 1 else 0) +
        107.1 * (if i < 15 then 1 else 0) +
        530.1 * (if i < 16 then 1 else 0) := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases i <;>
    norm_num [Range52.edge,edges,price,List.getD,T14.bill,T14.tariff,debits] at hl hu ⊢ <;>
    rw [max_def] <;> split <;> linarith only [hl,hu]

theorem reciprocal (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, charge N q * price (level N q) / ((q:ℝ)-1)) ≤ 2170 := by
  have h1 : below N 1 < 0.18772 := by
    apply certificate hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h2 : below N 2 < 0.31707 := by
    apply certificate hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h3 : below N 3 < 0.43532 := by
    apply certificate hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h4 : below N 4 < 0.49485 := by
    apply certificate hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h5 : below N 5 < 0.55599 := by
    apply certificate hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h6 : below N 6 < 0.65025 := by
    apply certificate hn 6 (by decide) (667/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h7 : below N 7 < 0.74733 := by
    apply certificate hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h8 : below N 8 < 0.80836 := by
    apply certificate hn 8 (by decide) (25/128) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h10 : below N 10 < 0.83955 := by
    apply certificate hn 10 (by decide) (403/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h11 : below N 11 < 0.92625 := by
    apply certificate hn 11 (by decide) (879/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h12 : below N 12 < 0.97075 := by
    apply certificate hn 12 (by decide) (919/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h13 : below N 13 < 1.01959 := by
    apply certificate hn 13 (by decide) (193/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h14 : below N 14 < 1.07796 := by
    apply certificate hn 14 (by decide) (1023/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h15 : below N 15 < 1.10496 := by
    apply certificate hn 15 (by decide) (1051/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h16 : below N 16 < 1.21904 := by
    apply certificate hn 16 (by decide) (589/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h : (∑ q ∈ latePrimes N, charge N q * price (level N q) / ((q:ℝ)-1)) +
      1800 * (∑ q ∈ latePrimes N, (log q / log N) / ((q:ℝ)-1)) ≤
        1687.5 * below N 1 +
        2632.5 * below N 2 +
        304.3 * below N 3 +
        36.8 * below N 4 +
        75.3 * below N 5 +
        75.6 * below N 6 +
        47.6 * below N 7 +
        42.1 * below N 8 +
        23.5 * below N 10 +
        28.3 * below N 11 +
        94.1 * below N 12 +
        83.1 * below N 13 +
        87.0 * below N 14 +
        107.1 * below N 15 +
        530.1 * below N 16 := by
    simp only [below,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hi,hx⟩ := band hn hq
    have ht := affine _ hi _ hx
    rw [← mul_div_assoc,← add_div,div_eq_mul_one_div]
    simp only [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right ht
      (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hq).1.one_le)))
  linarith only [h,moment_lower hn,h1,h2,h3,h4,h5,h6,h7,h8,h10,h11,h12,h13,h14,h15,h16]

theorem debit_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, ∑ q ∈ latePrimes N with q ∣ N-p, charge N q) ≤ 2170 * H N := by
  calc
    _ = ∑ q ∈ latePrimes N, charge N q * S14.count N q := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ (∑ q ∈ latePrimes N, charge N q * price (level N q) / ((q:ℝ)-1)) * H N := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      exact (mul_le_mul_of_nonneg_left (row_upper hn he hq)
        (show 0 ≤ charge N q from le_max_left _ _)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (reciprocal hn) (P13.hpos (above hn)).le

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -2170 * H N ≤ sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  have h := sum_le_sum (s := survivors N) (fun _ hp => pointwise hn hp)
  rw [sum_neg_distrib,eq] at h
  linarith only [h,debit_total hn he]

theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (-2170 * H N) (18 * ((survivors N).card:ℝ) - 2553.04 * H N) ≤
      sumAP N (small N ordinary) (combined N) :=
  max_le (floor_original hn he) ((le_max_right _ _).trans (T14.original_lower hn he))

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 125.8 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 125.8 ≤ -2170)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

end Article169.Ux14
