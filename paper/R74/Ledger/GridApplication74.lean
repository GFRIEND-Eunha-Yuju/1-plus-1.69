import GridLedger74
import Triples74

/-! Combine the 144-cell first-band input with the common-scale ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Article169.GridApplication74
open Finset Filter Sift Charge55 MinimalPooledNonImplication74
open TripleLedgerCountermodel74 GridLedger74
variable {N : ℕ}

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Grid (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N) :=
  ⟨CommonLedger74.realized hn he hb, Triples74.scale hn he,
    Triples74.triples_mass hn he, Triples74.explicit_tight hn he⟩

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N gridEr := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hc : R - 18 * gridEr ≤ gridBest := by unfold gridEr; linarith only
  exact (grid_iff _).mpr hc _ _ _ _ _ _ _ _ _ _ (realized hn he hb)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N gridEr ∧ Budget64.rowFee N ≤ gridEr := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

theorem pooled_of_remaining (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hg : 0.17815150194459064644 * H N ≤
      remaining (Base58.triples N) (totalErr N) (mass N) (allTriples N)) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  linarith only [mul_le_mul_of_nonneg_right grid_bounds.2.2.2.le (P13.hpos (above hn)).le,
    hg, grid_lower (realized hn he hb)]

#print axioms realized
#print axioms pooled
#print axioms eventual
#print axioms pooled_of_remaining
end Article169.GridApplication74
