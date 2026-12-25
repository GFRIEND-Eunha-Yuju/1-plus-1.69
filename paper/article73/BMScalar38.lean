import EndJournal37
import CoreBMUniform209

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open GoldbachBelowTwo.Audit209.Budget
open Scalar208 (positiveBM root)
open GoldbachBelowTwo.V7Port.Spectral Review208

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- One constant for all levels and positive frequencies, on the canonical
    critical observations indexed by the seeds themselves. -/
theorem pos_diag (h : SmallDiagonals) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z →
    ∀ [Fintype (Review205.Seeds z)], ∀ n : ℕ, 0 < n →
    positiveBM C e z (root z) n
      (fun i t => whittaker n
        (fun S : Review205.Seeds z => observe critical S 1 (n : ℤ)) i t) := by
  intro e he
  obtain ⟨C, _, hs⟩ := small_diagonals_iff.mp h e he
  refine ⟨C, ?_⟩
  intro z hz inst n hn
  have hb : InfinityBound C e z n := every_sample_iff.mp hs z n
  -- With the identity numbering, leftCol is definitionally the requested column.
  exact ((infinity_iff_printed (Equiv.refl (Review205.Seeds z)) hz hn).mp hb).positive hz

#check @pos_diag
#print axioms pos_diag

end GoldbachBelowTwo.Hydra051.Bridge38
