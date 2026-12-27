import Model92
import Margin92

/-! Test the scalar projection also against the shared mixed-row credits
and the restriction on the net survivor charge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Mixed92
open B90N20
open Projection91 (Extra conditions exampleData record)
open Model92 (corrected equalities)
open A92N20 (repair extension feasible)
open A92N04 (joint linked capped)
variable {N : ℕ}

def restrictions (s : Data) (t : Detail) (e : Extra) : Prop :=
  joint s e ∧ linked s t e ∧ capped s t e ∧
  (t.small ≤ 3.1*s.h → 0.31*s.h ≤ t.reserve → s.surv ≤ 0.22015*s.h)

theorem project (hn : threshold ≤ N) (he : Even N) :
    restrictions (actual N) (observed N) (record N) :=
  ⟨A92N04.joint_actual hn he,A92N04.linked_actual hn he,
   A92N04.capped_actual hn he,A92N10.exclude_023 hn he⟩

theorem rejects (f g : ℝ) (e : Extra) :
    ¬ restrictions (repair f g) corrected e := by
  intro h
  have ht := h.2.2.2
  norm_num [repair,witness,corrected,sample] at ht

def costs : Data := {repair 0 0 with surv := 0.2, three := 0.27}
def detail : Extra := {extension 0 with credits := 0.03, bonus := 0.02}

theorem compatible :
    feasible costs corrected detail ∧
    Reverse92.required costs corrected ∧ A92N01.consistent costs ∧
    equalities costs corrected detail ∧ restrictions costs corrected detail := by
  refine ⟨⟨rfl,rfl,?_,?_,⟨2.4,1.6,?_⟩,?_,?_,?_,?_,?_,?_,?_,⟨2.4,1.6,0,0,?_⟩⟩,?_,?_,?_,?_⟩
  all_goals
    norm_num [Data.failure,Data.tests,Data.legacy,Data.bounds,Data.waves,Data.linearBounds,
      Data.bills,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,Data.gap,
      Data.due,Data.best,density,anchor,conditions,A92N20.arithmetic,repair,extension,
      costs,detail,witness,corrected,sample,exampleData,C89N08.mainRate,R,max_def,min_def,not_or,
      Reverse92.required,A92N01.consistent,equalities,restrictions,joint,linked,capped,A92N04.room]

#print axioms project
#print axioms rejects
#print axioms compatible
end Article169.Mixed92
