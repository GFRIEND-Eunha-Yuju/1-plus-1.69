import Variation100

/-! The balanced box admits one aggregate error estimate for all its
small-prime rows. Both directions are kept, including the loss for primes
below the sieve threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 512
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Box100
open Finset Real
open Variation100 (drift positive)
open Centered100 (score kept clean pool)
open Annulus94 (small tall support)
open A90N09.Joint (cutPrimes z)
open A88N05 (PrimeBand)
open C86N05 (rem)
open Cover94 (primeBox)
variable {N : ℕ}

theorem hs (N : ℕ) : small N ⊆ support N := filter_subset _ _
theorem ht (hn : threshold ≤ N) : tall N ⊆ support N :=
  (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
theorem hb (hn : threshold ≤ N) : PrimeBand (tall N) N :=
  A88N05.band_above hn (by norm_num)

theorem sub (N : ℕ) : kept N (small N) (tall N) ⊆ primeBox N := by
  intro x hx
  obtain ⟨hc,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hp⟩

theorem above_cut (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) - (kept N (small N) (tall N)).card ≤ H N / 10^300 := by
  have hr : (primeBox N \ kept N (small N) (tall N)).card ≤ (range (z N+1)).card := by
    refine card_le_card_of_injOn (rem N) ?_ ((Composite94.residue_injective hn).mono
      (sdiff_subset.trans (filter_subset _ _)))
    intro x hx
    obtain ⟨hx,hc⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    apply mem_range.mpr
    by_contra! h
    apply hc
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,hp⟩
    intro p hq hd
    have hpp := Sift.is_prime N 0.16666666666666666666 p hq
    have he := (Nat.dvd_prime hp).mp hd
    have hle : p ≤ z N := Nat.le_floor (S10.small_lt_z hn hq).le
    have e : p = rem N x := he.resolve_left hpp.ne_one
    omega
  rw [card_range,card_sdiff_of_subset (sub N)] at hr
  have h := Nat.cast_le (α:=ℝ) |>.mpr hr
  rw [Nat.cast_sub (card_le_card (sub N)),Nat.cast_add,Nat.cast_one] at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hp := zero_lt_one.trans_le hN
  have hu : (z N:ℝ) + 1 ≤ 2*(N:ℝ)^(0.16666666666666666666:ℝ) := by
    have hf : (z N:ℝ) ≤ (N:ℝ)^(0.16666666666666666666:ℝ) :=
      Nat.floor_le (by unfold Core53.z; positivity)
    linarith only [hf,one_le_rpow hN (by norm_num : (0:ℝ) ≤ 0.16666666666666666666)]
  have hh : 2*(N:ℝ)^(0.16666666666666666666:ℝ)*10^150 ≤ Sector.tiny N := by
    have hp' : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
    rw [← log_le_log_iff (by positivity) hp',log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hp,log_pow]
    push_cast
    linarith only [D89N06.tiny_log_fine hn,Grid80.tall hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  linarith only [h,hu,hh,Sector.tiny_bound hn]

theorem box_le (hn : threshold ≤ N) : (primeBox N).card ≤ D b170 N := by
  change _ ≤ (A93N10.fitsRows N).card
  refine card_le_card_of_injOn (rem N) ?_
    ((Composite94.residue_injective hn).mono (filter_subset _ _))
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨ht,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp ht
  have hl := Nat.mul_pos (Wide94.facts hn hr).1.pos (mem_filter.mp hq).2.1.pos
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.sub_lt (zero_lt_one.trans (above hn)) hl),hp⟩,by
      unfold rem
      rw [Nat.sub_sub_self hu]
      exact (Cover94.fits hn hr hq).2.2⟩

def price (N : ℕ) := positive N (small N) (tall N)
def variation (N : ℕ) := ∑ r ∈ small N, |score N {r} (tall N)|

theorem two_sided (hn : threshold ≤ N) (he : Even N) :
    price N - H N / 10^241 ≤ ((primeBox N).card:ℝ) ∧
    ((primeBox N).card:ℝ) ≤ price N + H N / 10^241 + H N / 10^300 := by
  have h := abs_le.mp (Variation100.clipped hn he (hs N) (ht hn) (hb hn))
  have hle := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sub N))
  unfold price
  constructor <;> linarith only [h.1,h.2,hle,above_cut hn]

theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ small N, |drift N (tall N) r|) ≤ 2 * (H N / 10^241) :=
  Variation100.total hn he (hs N) (ht hn) (hb hn)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    variation N ≤ ((primeBox N).card:ℝ) + 2 * (H N / 10^241) := by
  have hu : variation N ≤ (∑ r ∈ small N, ((kept N {r} (tall N)).card:ℝ)) +
      (∑ r ∈ small N, |drift N (tall N) r|) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun r _ ↦ ?_
    have h := Nat.cast_nonneg (α:=ℝ) (kept N {r} (tall N)).card
    unfold drift
    rw [abs_le]
    constructor <;> linarith only [h,le_abs_self (((kept N {r} (tall N)).card:ℝ) -
      score N {r} (tall N)),neg_le_abs (((kept N {r} (tall N)).card:ℝ) - score N {r} (tall N))]
  rw [Variation100.kept_add] at hu
  exact hu.trans (add_le_add (Nat.cast_le.mpr (card_le_card (sub N))) (errors hn he))

theorem zero (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    price N ≤ H N / 10^241 ∧ variation N ≤ 2 * (H N / 10^241) := by
  have h : ((primeBox N).card:ℝ) ≤ 0 := by exact_mod_cast ((box_le hn).trans_eq hz)
  constructor <;> linarith only [h,(two_sided hn he).1,lower hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (3439258/10^12 + 1e-241) * H N < price N) : Statement312 := by
  intro N he hn
  linarith only [h N he hn,(two_sided hn he).1,Nat.cast_le (α:=ℝ) |>.mpr (box_le hn)]

#print axioms above_cut
#print axioms box_le
#print axioms two_sided
#print axioms errors
#print axioms zero
#print axioms article
end Article169.Box100
