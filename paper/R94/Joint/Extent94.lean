import Wide94

/-! Count the full rectangle. The discarded second primes below N^0.58824
cost at most one part in log N of the theta main term in each row.
The theta argument follows A86N05 with a moving lower cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Extent94
open Finset Real Annulus94
open A88N05 (region survivors)
open A76N09 (z)
open A86N05 (kernel)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
local notation "ω" => Article169.BE13.w
variable {N : ℕ} {x : ℝ}

def partners (N r : ℕ) := (tall N).filter fun q ↦ r*q ≤ N
def box (N : ℕ) := region (small N) (tall N) N

theorem area (N : ℕ) :
    ((box N).card:ℝ) = ∑ r ∈ small N, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ small N, ((region {r} (tall N) N).card:ℝ) = ((box N).card:ℝ) := by
    simpa [box] using Clip94.fibers N (small N) (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem cutoff (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N) :
    1.5 * (N:ℝ)^(0.58824:ℝ) ≤ 1/log N * ((N:ℝ)/r) := by
  have hl := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hrp : (0:ℝ) < r := Nat.cast_pos.mpr (Wide94.facts hn hr).1.pos
  have hv := (div_le_iff₀ hl).mp (Wide94.facts hn hr).2.2
  have hs := log_le_sub_one_of_pos (by positivity : 0 < log N / 1000000)
  rw [log_div hl.ne' (by norm_num)] at hs
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_rpow hp,log_mul (by positivity) (by positivity),log_div one_ne_zero hl.ne',log_one,
    log_div hp.ne' hrp.ne']
  linarith only [hv,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.5),Grid80.tall hn]

private theorem theta_cover (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N)
    (hx : x = (N:ℝ)/r) (hxN : log N / 2 ≤ log x) :
    Chebyshev.theta x ≤ ((partners N r).card:ℝ) * log x + 1.5 * (N:ℝ)^(0.58824:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hr' := (Wide94.facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hx' : 0 ≤ x := by rw [hx]; positivity
  let P := Nat.primesLE ⌊x⌋₊
  have hf (q : ℕ) (hq : q ∈ P) : (q:ℝ) ≤ x :=
    (Nat.le_floor_iff hx').mp (Nat.mem_primesLE.mp hq).1
  have hsub : (P.filter fun (q : ℕ) => (N:ℝ)^(0.58824:ℝ) < (q:ℝ)) ⊆ partners N r := by
    intro q hq
    obtain ⟨h,hgt⟩ := mem_filter.mp hq
    have hq' := Nat.prime_of_mem_primesLE h
    have he : (q:ℝ) ≤ (N:ℝ)/r := hx ▸ hf _ h
    have hqr : r*q ≤ N := by
      have h' := (le_div_iff₀ hr0).mp he
      rw [mul_comm] at h'; exact_mod_cast h'
    have hqn : q < N := (show q < r*q from by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr'.one_lt hq'.pos).trans_le hqr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hq',hgt⟩,hqr⟩
  have ht : (∑ q ∈ P.filter (fun (q : ℕ) => (N:ℝ)^(0.58824:ℝ) < (q:ℝ)), log q) ≤ ((partners N r).card:ℝ) * log x := by
    refine le_trans (sum_le_sum (g := fun _ => log x) (fun q hq => log_le_log
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)
      (hf q (mem_filter.mp hq).1))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (by linarith only [hxN,hL])
  rw [Chebyshev.theta_eq_sum_primesLE]
  rw [← sum_filter_add_sum_filter_not P (fun (q : ℕ) => (N:ℝ)^(0.58824:ℝ) < (q:ℝ))]
  exact add_le_add ht ((Article169.A86N05.logs_le (fun _ h =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,not_lt.mp (mem_filter.mp h).2⟩)).trans
      (Article169.A86N05.theta_short _ (by positivity)))

theorem row_lower (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N)
    (hz : z N r ≤ 0.5) :
    ((1 - 2/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) ≤
      ((partners N r).card:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (Wide94.facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  let x := (N:ℝ)/r
  have hx : 0 < x := by unfold x; positivity
  have hlog : log x = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log x := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have he : (1 - 2/log N) * ((N:ℝ)/log N) * (ω N r * kernel (z N r)) =
      (1 - 2/log N) * x / log x := by
    have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
    rw [hlog]
    unfold Article169.BE13.w kernel z x
    rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
    field_simp
  rw [he,div_le_iff₀ (by linarith only [hxN,hL] : 0 < log x)]
  have hy : 10^38 ≤ log x := by linarith only [K15.huge hn,hxN]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hy' : 2*log N ≤ log x ^ 14 := by
    have h3 : log x ^ 2 ≤ log x ^ 14 :=
      pow_le_pow_right₀ (by linarith only [hy]) (by decide)
    linarith only [h3,hxN,mul_le_mul_of_nonneg_right hy (show 0 ≤ log x by linarith only [hy]),hy]
  have he' : 2 * x / log x ^ 14 ≤ 1 / log N * x := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith only [hy',hL]) hL]
    linarith only [mul_le_mul_of_nonneg_left hy' hx.le]
  have ht := theta_cover hn hr (x := x) rfl hxN
  have hc : 1.5 * (N:ℝ)^(0.58824:ℝ) ≤ 1/log N * x := cutoff hn hr
  rw [show (2:ℝ)/log N = 1/log N + 1/log N by ring]
  linarith only [(abs_le.mp (A81N11.theta_fourteen h2 hy)).1,he',hc,ht]

theorem volume (hn : threshold ≤ N) :
    1.25270225388437821462 * ((N:ℝ)/log N) < ((box N).card:ℝ) := by
  have hL := Grid80.tall hn
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hv : 2/log N ≤ 2/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hc : 1.25270225388437821462 < (1-2/log N)*1.25270225388437821463 := by
    linarith only [hv]
  have h := sum_le_sum (s:=small N) fun r hr ↦
    row_lower hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← area] at h
  refine lt_of_lt_of_le ?_ h
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (hc.trans_le
    (mul_le_mul_of_nonneg_left (Wide94.weighted hn) (by linarith only [hv]))) (div_pos hp hl)

#print axioms row_lower
#print axioms volume
end Article169.Extent94
