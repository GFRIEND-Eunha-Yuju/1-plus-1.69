import A90N05
import A90N18

/-! The same prime switch, now with a moving lower limit on both
of the larger primes. Only the smallest prime can cause a nonunit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Move90
open Finset Real
open Product85 (w)
open A90N05 (Tagged Admissible switch_count)
open A88N05 (PrimeBand region outputs abovePrimes)
open A90N18 (Y)
open V04 (size)
open Shift89 (side_large)
variable {N n q r u : ℕ} {S B : Finset ℕ}

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.087 ≤ size N r) (hs : 371/1149 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.166666 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]


def high (N : ℕ) := abovePrimes N (371/1149)
def restrict (S : Finset ℕ) (N : ℕ) :=
  (S ∩ Ioc (w N) N).filter fun m => Tagged N m

theorem admissible (S : Finset ℕ) (N : ℕ) : Admissible (restrict S N) N :=
  ⟨fun _ hm => (mem_inter.mp (mem_filter.mp hm).1).2,
   fun _ hm => (mem_filter.mp hm).2⟩

theorem high_band (hn : threshold ≤ N) : PrimeBand (high N) N :=
  A88N05.band_above hn (by norm_num)

theorem high_cut (hn : threshold ≤ N) :
    ∀ t ∈ high N, 0.166666 * log N ≤ log t := by
  intro t ht
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have h := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp ht).2.2
  rw [log_rpow hN] at h
  linarith only [h, Grid80.tall hn]

theorem enter (hn : threshold ≤ N) {p r s t : ℕ}
    (hp : p ∈ primes N) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hr : 0.087 ≤ size N r) (hs : 371/1149 ≤ size N s) (hst : s < t)
    (eq : r*s*t = N-p) (hS : r*s ∈ S) :
    p ∈ outputs (restrict S N) (high N) N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hpN := mem_range.mp (mem_filter.mp hp).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hpN)
  have hle := eq.trans_le (Nat.sub_le N p)
  have hst' : (N:ℝ)^(371/1149:ℝ) < t := by
    have hx := log_lt_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_lt.mpr hst)
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact lt_of_le_of_lt ((le_div_iff₀ hl).mp hs) hx
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans hle
  have ht : t ∈ high N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htN),pt,hst'⟩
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
    (hX : X ⊆ outputs (restrict S N) (high N) N) :
    (X.card:ℝ) ≤ (8.000033196 * CN N/log N) * (region S (high N) N).card + H N / 10^99 := by
  have hsub : region (restrict S N) (high N) N ⊆ region S (high N) N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (Nat.cast_le.mpr (card_le_card hX)).trans ?_
  exact (switch_count _ _ hn he (high_band hn) (admissible S N) (high_cut hn)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (by positivity)) le_rfl)

theorem cap (hn : threshold ≤ N) (he : Even N) {X S : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict S N) (high N) N)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) ≤ (8.000033196 * a + 1/10^99) * H N := by

  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (output_cap hn he hX).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 8.000033196 * CN N / log N)) le_rfl).trans_eq ?_
  unfold H
  ring

open A90N18 (core wing)

theorem wing_bound (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} {a : ℝ}
    (cover : ∀ {r s : ℕ}, r ∈ primes N → s ∈ primes N → 100/1149 ≤ size N r →
      size N r < 371/1149 → 371/1149 ≤ size N s → size N r + 2 * size N s < 1 →
      r*s ≤ N → r*s ∈ S)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((wing N Y).card:ℝ) ≤ (8.000033196 * a + 1/10^99) * H N := by
  rw [mul_div_assoc] at hv
  refine cap hn he ?_ hv
  intro p hp
  obtain ⟨hw,heq⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hb⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (cover hr hs ha (hb heq) hc (Shift89.below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

theorem core_bound (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} {a : ℝ}
    (cover : ∀ {r s : ℕ}, r ∈ primes N → s ∈ primes N → 371/1149 ≤ size N r →
      size N r < 1/3 → size N r ≤ size N s → size N r + 2 * size N s < 1 →
      r*s ≤ N → r*s ∈ S)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((core N Y).card:ℝ) ≤ (8.000033196 * a + 1/10^99) * H N := by
  rw [mul_div_assoc] at hv
  refine cap hn he ?_ hv
  intro p hp
  obtain ⟨hw,heq⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hlt,hc,hb,_⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  have hd := Shift89.below hn pr ps hst hle
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (cover hr hs (hb heq) (by linarith only [hlt,hd]) hlt.le hd
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

#print axioms cap
#print axioms wing_bound
#print axioms core_bound
end Article169.Move90
