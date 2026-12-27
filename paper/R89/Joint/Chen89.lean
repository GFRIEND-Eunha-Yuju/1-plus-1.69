import Switch89
import Close88

/-! Conversion from a Chen triple to a switched prime output.
The witness set may be a convenient superset, since the sieve
can be applied after restricting it to the tagged elements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Shift89
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open A88N05 (PrimeBand region onAP proj twist)
variable {N n q r u : ℕ} {S B : Finset ℕ}

open Switch88 (atom total test Tagged Admissible single_cost tau moment)

open V04 (size)
open A88N05 (outputs abovePrimes)
open C86N05 (rem)


theorem side_large (hn : threshold ≤ N) (pr : r.Prime) (hr : 0.087 ≤ size N r) :
    log N ^ 6 ≤ (r:ℝ)-1 := by
  have hl : 10^20 ≤ log N := by linarith only [Grid80.tall hn]
  have hl0 : 0 < log N := by linarith
  have h1 := one_le_pow₀ (show 1 ≤ log N by linarith) (n:=6)
  have he : (0.087*log N)^7 / (Nat.factorial 7:ℝ) ≤ r :=
    (pow_div_factorial_le_exp _ (by positivity) 7).trans
      ((exp_le_exp.mpr ((le_div_iff₀ hl0).mp hr)).trans_eq
        (exp_log (Nat.cast_pos.mpr pr.pos)))
  norm_num [Nat.factorial] at he
  linarith only [he,h1,mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 6)]

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.087 ≤ size N r) (hs : 1/3 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.166633 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]


def third (N : ℕ) := abovePrimes N (1/3)
def restrict (S : Finset ℕ) (N : ℕ) :=
  (S ∩ Ioc (w N) N).filter fun m => Tagged N m

theorem admissible (S : Finset ℕ) (N : ℕ) : Admissible (restrict S N) N :=
  ⟨fun _ hm => (mem_inter.mp (mem_filter.mp hm).1).2,
   fun _ hm => (mem_filter.mp hm).2⟩

theorem third_band (hn : threshold ≤ N) : PrimeBand (third N) N :=
  A88N05.band_above hn (by norm_num)

theorem enter (hn : threshold ≤ N) {p r s t : ℕ}
    (hp : p ∈ primes N) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hr : 0.087 ≤ size N r) (hs : 1/3 ≤ size N s) (hst : s < t)
    (eq : r*s*t = N-p) (hS : r*s ∈ S) :
    p ∈ outputs (restrict S N) (third N) N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hpN := mem_range.mp (mem_filter.mp hp).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hpN)
  have hle := eq.trans_le (Nat.sub_le N p)
  have hst' : (N:ℝ)^(1/3:ℝ) < t := by
    have hx := log_lt_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_lt.mpr hst)
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact lt_of_le_of_lt ((le_div_iff₀ hl).mp hs) hx
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans hle
  have ht : t ∈ third N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htN),pt,hst'⟩
  have hw : w N < r := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [h1,hl,(le_div_iff₀ hl).mp hr,Product85.w_upper hn]
  have hm : r*s ∈ restrict S N :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨hS,mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),
      (Nat.le_mul_of_pos_right _ pt.pos).trans hle⟩⟩,side_tag hn pr ps hr hs⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(r*s,t),
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,ht⟩,hle⟩,?_⟩,(mem_filter.mp hp).2⟩
  change N-r*s*t = p
  rw [eq,Nat.sub_sub_self hpN.le]

theorem output_cap (hn : threshold ≤ N) (he : Even N) {X S : Finset ℕ}
    (hX : X ⊆ outputs (restrict S N) (third N) N) :
    (X.card:ℝ) ≤ (8.001617522 * CN N/log N) * (region S (third N) N).card + H N / 10^99 := by
  have hsub : region (restrict S N) (third N) N ⊆ region S (third N) N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (Nat.cast_le.mpr (card_le_card hX)).trans ?_
  exact (switch_count _ _ hn (third_band hn) he (admissible S N)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (by positivity)) le_rfl)

theorem cap (hn : threshold ≤ N) (he : Even N) {X S : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict S N) (third N) N)
    (hv : ((region S (third N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) ≤ (8.001617522 * a + 1/10^99) * H N := by
  have h := mul_le_mul_of_nonneg_left hv (Band88.rate_nn N)
  rw [Band88.to_H] at h
  unfold Switch88.rate at h
  linarith only [h,output_cap hn he hX]

#print axioms enter
#print axioms cap
end Article169.Shift89
