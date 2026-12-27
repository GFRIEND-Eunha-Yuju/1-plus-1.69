import R70A06
import R71A10

/-!
# First-band triples with the original 36 cells

Recheck the compressed rows before rounding their weighted cost. All constants
are exact. The last estimate changes the upper bound on the triple count and
retains the original multiplier, logarithmic correction and refund.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical

namespace Article169.R74Triple36
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open private Article169.R66A10.valueQ Article169.R66A10.compression
  Article169.R66A10.row000 Article169.R66A10.main_le
  Article169.R66A10.cover000 from R66A10
open private Article169.BN17.first_sub from Route58.N17
variable {N : ℕ}

private theorem cost36 :
    Article169.R66A10.valueQ 36 ≤ 6 * 0.001608923366003996712 := by
  refine (Article169.R66A10.compression Article169.R66A10.row000
    (by decide : 36 ≤ 95) ?_ ?_).trans ?_
  all_goals decide +kernel

theorem main36 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.001608923366003996712 * (T09.X N * Q11.density (small N ordinary)) := by
  refine Article169.R66A10.main_le hn he (Article169.R66A10.cover000 hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr cost36
  norm_num at h ⊢
  exact h

theorem triples_mass (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤
      0.001608923366003996712 * (T09.X N * Q11.density (small N ordinary)) +
        3 * totalErr N := by
  rw [Base58.triples, BM17.anchor_eq]
  have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h, hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N), hc⟩
  exact (BM17.sieve hn he hs).trans (add_le_add (main36 hn he) le_rfl)

theorem explicit_sharper (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758875561722245103 * H N + 3 * totalErr N := by
  linarith only [triples_mass hn he, R71A10.scale_sharp hn he, P13.hpos (above hn)]

theorem sieve36 (hn : threshold ≤ N) (he : Even N) :
    63.55007878819466778 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, explicit_sharper hn he, P13.hpos (above hn)]

#print axioms main36
#print axioms triples_mass
#print axioms explicit_sharper
#print axioms sieve36
end Article169.R74Triple36
