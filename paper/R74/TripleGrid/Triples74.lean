import R70A06
import TripleScale74
import TripleGrid74

/-! Upper bound for Base58.triples and direct substitution into the R70A06 sieve.
The first-band sieve argument follows R71A10 and R74Triple36. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Triples74
open Finset Filter Real Sift Duo55 Charge55
open private Article169.BN17.first_sub from Route58.N17
variable {N : ℕ}

theorem triples_mass (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤
      0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) +
        3 * totalErr N := by
  rw [Base58.triples, BM17.anchor_eq]
  have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h, hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N), hc⟩
  exact (BM17.sieve hn he hs).trans (add_le_add (TripleGrid74.main000 hn he) le_rfl)

theorem explicit_tight (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758821427014538269406886381453619352474368 * H N + 3 * totalErr N := by
  linarith only [triples_mass hn he, scale hn he, P13.hpos (above hn)]

/-- Change only the input to the original sieve. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    63.5500796781112950380185296687828397583809240196332544 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, explicit_tight hn he, P13.hpos (above hn)]

theorem uniform (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base58.triples N ≤ 0.020758821427014538270 * H N := by
  linarith only [explicit_tight hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → Base58.triples N ≤ 0.020758821427014538270 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact uniform hn he hb

theorem strict_improvement (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N < 0.020758875399581371646 * H N + 3 * totalErr N := by
  linarith only [explicit_tight hn he, P13.hpos (above hn)]

/-- R70A06 alone, with the explicit error absorbed. -/
theorem direct_uniform (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.550079678111295038 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [direct hn he, Band55.small_error hn hb, hr, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem gain144 :
    (0.020758821427014538269406886381453619352474368 : ℝ) <
      0.0207588753995606148455355604451492769648020489088 := by norm_num

#print axioms direct_uniform
#print axioms gain144
#print axioms triples_mass
#print axioms explicit_tight
#print axioms direct
#print axioms uniform
#print axioms eventual
#print axioms strict_improvement
end Article169.Triples74
