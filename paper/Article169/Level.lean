import Article169.Barrier
import Article169.J05
import Article169.J06
import Article169.J14
import Article169.J15
import Article169.K14

/-! A strict improvement in the quadratic upper bound and a limitation
of every plan restricted to the old level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Level
open Finset Real Selberg
variable {N d : ℕ}

def cap (N : ℕ) := ⌊(N:ℝ) ^ (249/1000:ℝ)⌋₊

theorem cap_le (N : ℕ) : (cap N:ℝ) ≤ (N:ℝ) ^ (249/1000:ℝ) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) _)

theorem twice (hn : threshold ≤ N) : 2 * K14.D N ≤ cap N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have h : (2:ℝ) ≤ (N:ℝ) ^ (129/1000:ℝ) := by
    rw [rpow_def_of_pos hN]
    exact (log_le_iff_le_exp (by norm_num)).mp (by
      linarith only [Sector.at_tower hn,log_two_lt_d9])
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  convert mul_le_mul h (K14.D_le N) (Nat.cast_nonneg _) (by positivity) using 1
  rw [← rpow_add hN]
  norm_num

theorem pos (hn : threshold ≤ N) : 1 ≤ cap N := by
  have := twice hn
  have := K14.two_le_D hn
  omega

theorem better (hn : threshold ≤ N) (he : Even N) :
    price N (cap N) < price N (K14.D N) := by
  have hne : (Width.strip N).Nonempty := by
    by_contra hempty
    have h := Barrier.reciprocal hn
    rw [not_nonempty_iff_eq_empty.mp hempty,sum_empty] at h
    norm_num at h
  obtain ⟨r,hr⟩ := hne
  have hrow := Width.support hn hr
  have hpr := (mem_filter.mp (mem_filter.mp hrow).1).1
  have hrp := (mem_filter.mp hpr).2.pos
  have hr' : r < N / r := by
    have hx := (Z14.length_lower hn hpr (Z15.prime_interval N r hr).2).2
    have hN : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
    have hpos : (0:ℝ) < ((N / r - r:ℕ):ℝ) := lt_of_lt_of_le (by positivity) hx
    have hx' : 0 < N / r - r := by exact_mod_cast hpos
    omega
  have hd := K14.two_le_D hn
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (K14.D N) (by omega)
  have hx : p ≤ cap N := hu.trans (twice hn)
  have hqr : p < r := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (above hn))
    have hu' := (Nat.cast_le (α:=ℝ)).mpr hx
    exact_mod_cast (((hu'.trans (cap_le N)).trans (Real.rpow_le_rpow_of_exponent_le
      hN (show (249:ℝ)/1000 ≤ 1647/4000 by norm_num))).trans_lt (Z15.prime_interval N r hr).1)
  exact J15.price_lt_of_prime he (by omega) hrow hr' hp hqr hl hx

theorem upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ price N (cap N) + 2 * (H N / 10^100) :=
  J05.upper hn he (pos hn) (cap_le N)

/-- The optimum among expanded main terms on all allowed supports. -/
theorem optimum (he : Even N)
    (v : ∀ r, Quadratic.Plan r)
    (hv : ∀ r ∈ U15.rows N, (v r).family ⊆ Y15.family r (cap N)) :
    price N (cap N) ≤ ∑ r ∈ U15.rows N, X05.main N (v r) := by
  exact J06.price_le he v hv

theorem no_small_plan (hn : threshold ≤ N) (he : Even N)
    (v : ∀ r, Quadratic.Plan r)
    (hv : ∀ r ∈ U15.rows N, (v r).family ⊆ Y15.family r (K14.D N))
    {e : ℝ} (he' : e ≤ 1/25000) :
    2 * ((Pricing.adjusted * log (500000/349999) + e) * H N) <
      ∑ r ∈ U15.rows N, X05.main N (v r) :=
  (Barrier.double_target hn he (le_trans (by decide) (K14.two_le_D hn))
    (K14.D_le N) he').trans_le (J06.price_le he v hv)

end Article169.Level
