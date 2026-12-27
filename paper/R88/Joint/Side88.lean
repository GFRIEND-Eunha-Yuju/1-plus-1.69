import Weight88
/-! The actual first two factors of a side triple meet the weakened
support condition even when the side prime is itself a sieving prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Switch88
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open C86N05 (region onAP proj twist)
variable {N n q r u : ℕ} {S : Finset ℕ}

open V04 (size)

theorem side_large (hn : threshold ≤ N) (pr : r.Prime) (hr : 0.105 ≤ size N r) :
    log N ^ 6 ≤ (r:ℝ)-1 := by
  have hl : 10^20 ≤ log N := by linarith only [Grid80.tall hn]
  have hl0 : 0 < log N := by linarith
  have h1 := one_le_pow₀ (show 1 ≤ log N by linarith) (n:=6)
  have he : (0.105*log N)^7 / (Nat.factorial 7:ℝ) ≤ r :=
    (pow_div_factorial_le_exp _ (by positivity) 7).trans
      ((exp_le_exp.mpr ((le_div_iff₀ hl0).mp hr)).trans_eq
        (exp_log (Nat.cast_pos.mpr pr.pos)))
  norm_num [Nat.factorial] at he
  linarith only [he,h1,mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 6)]

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.105 ≤ size N r) (hs : 0.16675 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.166633 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]

#print axioms side_tag
end Article169.Switch88
