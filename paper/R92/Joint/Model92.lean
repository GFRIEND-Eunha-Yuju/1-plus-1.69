import A92N20
import A92N01
import Reverse92

/-! A family of real scalar tests. No integer is asserted to realize these data. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Model92
open A92N20
open B90N20
open Projection91 (Extra conditions exampleData)

theorem fails_reverse (f g : ℝ) : ¬ Reverse92.required (repair f g) sample := by
  norm_num [Reverse92.required,repair,witness,sample]

def corrected : Detail := {sample with excess := 0.543}

def equalities (s : Data) (t : Detail) (e : Extra) : Prop :=
  2*s.b = 2*t.mass - t.first + t.excess - t.wing - 2*t.core ∧
  12*s.b = e.w6 + e.mass ∧
  66.841546145623182611*s.h + 23.3191542*s.plus < e.rowSum ∧
  1.532971647325989145102*s.h + 4/3*s.plus < 2*s.b ∧
  s.sw ≤ 3.290550067119844871*s.h

theorem saturated (f g : ℝ) :
    Reverse92.required (repair f g) corrected ∧
    A92N01.consistent (repair f g) ∧
    equalities (repair f g) corrected (extension f) := by
  norm_num [Reverse92.required,A92N01.consistent,equalities,corrected,
    repair,witness,sample,extension,exampleData]

theorem corrected_polygon {f g : ℝ} (h : polygon f g) :
    feasible (repair f g) corrected (extension f) := by
  obtain ⟨hg,hgf,hc,hd⟩ := h
  have hf : 0 ≤ f := hg.trans hgf
  have hu : f ≤ 0.8 := by linarith
  have hbest : (repair f g).best = 2.140066806514026978 - (5.6+4*f)/8 := by
    norm_num [Data.best,repair,witness]
    exact le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨rfl,rfl,?_,?_,⟨2.4+f-g,1.6-f-3*g,?_⟩,?_,?_,?_,?_,?_,?_,?_,
    ⟨2.4,1.6-2*f-4*g/3,g,f+g/3,?_⟩⟩
  all_goals
    try simp only [density,Data.due,hbest]
  all_goals
    norm_num [Data.failure,Data.tests,Data.legacy,Data.bounds,Data.waves,Data.linearBounds,
      Data.bills,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,Data.gap,
      anchor,conditions,arithmetic,repair,extension,witness,corrected,sample,exampleData,
      C89N08.mainRate,R,max_def,not_or]
  all_goals
    repeat' apply And.intro
  all_goals linarith only [hf,hu,hg,hgf,hc,hd]


theorem still_possible : ∃ s : Data, ∃ t : Detail, ∃ e : Extra,
    feasible s t e ∧ Reverse92.required s t ∧ A92N01.consistent s ∧ equalities s t e :=
  ⟨_,_,_,corrected_polygon (f:=0) (g:=0) (by norm_num [polygon]),saturated _ _⟩

#print axioms fails_reverse
#print axioms saturated
#print axioms corrected_polygon
#print axioms still_possible
end Article169.Model92
