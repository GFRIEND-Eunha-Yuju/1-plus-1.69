import R73PooledSharperAudit
import R71A14
import R64A01

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.MomentPool74
open Finset Filter Sift Charge55
variable {N : ℕ}

def credit (N : ℕ) : ℝ :=
  max (4 / 11 * (R64A01.moment N 4 : ℝ))
    ((R64A01.moment N 4 : ℝ) - R64A01.moment N 5)

theorem fourth_eq (N : ℕ) : (R64A01.moment N 4 : ℝ) = Quartic70.fourth N := by
  simp only [R64A01.moment, Nat.cast_sum, Quartic70.fourth]

theorem credit_le_fourth (N : ℕ) : credit N ≤ Quartic70.fourth N := by
  rw [← fourth_eq]
  apply max_le
  · linarith only [Nat.cast_nonneg (α := ℝ) (R64A01.moment N 4)]
  · exact sub_le_self _ (Nat.cast_nonneg _)

-- Direct use of the two exported results, counting their common sum only once.
theorem direct (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    max (62.138537736308 * H N + 5.3207547 * credit N) (63.55007878819 * H N) <
      sumAP N (small N ordinary) (Joint.combined N) :=
  max_lt (R64A01.moment_lower hn he hb) (R73PooledSharperAudit.sharp_sum_lower hn he hb)

def L (N : ℕ) : ℝ :=
  63.55007878819338957544 * H N + 232.26573920932482 * (H N / Real.log N) +
    5.3207547 * credit N - 447.6854255201258 * totalErr N

-- Preserve the refund from the raw sieve before the R73 rounding.
theorem retained (hn : threshold ≤ N) (he : Even N) :
    L N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : credit N ≤ Third58.refund N := R64A01.refund_floor hn
  unfold L
  linarith only [R70A06.sieve hn he, R71A10.explicit_sharp hn he, h]

theorem capped (hn : threshold ≤ N) (he : Even N) :
    L N < 63.560487383921 * H N := by
  have hp := P13.hpos (above hn)
  have hl : H N / Real.log N ≤ H N / 10^240 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (K15.huge hn)
  have hu := (credit_le_fourth N).trans (R71A14.bound_refined hn he)
  unfold L
  linarith only [hp, hl, hu, Band55.total_nonneg N]

-- This excludes a proposed sufficient certificate, never an upper bound on sumAP.
theorem shortfall (hn : threshold ≤ N) (he : Even N) :
    L N + 0.185947885959 * H N < (R - 18 * 1.699998) * H N := by
  unfold R
  linarith only [capped hn he, P13.hpos (above hn)]

-- Keep the actual triple term. This is the exact scalar condition for this sieve.
theorem pooled_of_balance (hn : threshold ≤ N) (he : Even N) (e : ℝ)
    (h : 16.4389292 * Base58.triples N - 5.3207547 * credit N +
        398.3686379201258 * totalErr N ≤
      (63.89133247382543 - (R - 18 * e)) * H N +
        232.26573920932482 * (H N / Real.log N)) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hf : credit N ≤ Third58.refund N := R64A01.refund_floor hn
  linarith only [R70A06.sieve hn he, hf, h]

end Article169.MomentPool74
