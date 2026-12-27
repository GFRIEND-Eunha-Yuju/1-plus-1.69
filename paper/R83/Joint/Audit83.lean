import Close83
import Fade83
import Island83
import Merge83
import Range83
import Rank83
import Select83
import Tight83

set_option autoImplicit false
open Filter Article169

example : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl
example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Charge55.totalErr N ≤ 0.000285 * H N ∨
      ∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2 := Range83.unique hn he

example {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    Close83.Over N 0.20057475053654379483 0.001294515401382328 0.1997089978997789436 :=
  Close83.alternative hn he hd

example (h : ∀ N : ℕ, Even N → threshold ≤ N → Close83.Remaining N) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Close83.printed h

#print axioms Article169.Close83.point
#print axioms Article169.Close83.printed
#print axioms Article169.Close83.public_point
#print axioms Article169.Close83.losses
#print axioms Article169.Close83.plain
#print axioms Article169.Close83.alternative
#print axioms Article169.Close83.obstruction
#print axioms Article169.Fade83.grid_bound
#print axioms Article169.Fade83.bias
#print axioms Article169.Fade83.curves
#print axioms Article169.Fade83.restore
#print axioms Article169.Fade83.restore_model
#print axioms Article169.Fade83.decaying
#print axioms Article169.Island83.draw_four
#print axioms Article169.Island83.island_short
#print axioms Article169.Merge83.lower8
#print axioms Article169.Merge83.transfer8
#print axioms Article169.Merge83.joined
#print axioms Article169.Range83.locate
#print axioms Article169.Range83.unique
#print axioms Article169.Range83.conductor
#print axioms Article169.Rank83.joint
#print axioms Article169.Select83.excluded
#print axioms Article169.Select83.tilted
#print axioms Article169.Select83.effective
#print axioms Article169.Select83.simplified
#print axioms Article169.Select83.net_charge
#print axioms Article169.Tight83.common
#print axioms Article169.Tight83.net_nn
#print axioms Article169.Tight83.budgets
#print axioms Article169.Tight83.medium
#print axioms Article169.Tight83.row_margin
