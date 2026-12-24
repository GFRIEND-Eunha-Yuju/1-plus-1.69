import N07
import N08
import N09
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Cells
open Review205 (shift)

abbrev Representatives (q : ℕ) (σ : SL2R) :=
  {g : SL2R // InGamma0 q g ∧ 0 < ent (g*σ) 1 0 ∧
    0 ≤ ent (g*σ) 0 0 ∧ ent (g*σ) 0 0 < ent (g*σ) 1 0}

abbrev Index (q : ℕ) (σ : SL2R) :=
  Σ c : modulusSet q 1 σ, ↥(doubleCosetReps q 1 σ c.val) × ℤ

variable {q : ℕ} {σ : SL2R}

def Rel (u : Index q σ) (r : Representatives q σ) : Prop :=
  ent (r.val*σ) 1 0 = u.1.val ∧ ent (r.val*σ) 0 0 = u.2.1.val.1 ∧
    ent (r.val*σ) 1 1 = u.2.1.val.2 + u.1.val * (u.2.2:ℝ)

theorem exists_rep (hs : IsScalingMatrix q σ) (u : Index q σ) :
    ∃ r : Representatives q σ, Rel u r := by
  rcases u with ⟨c,p,k⟩
  obtain ⟨ha,ha',_,_,g,hg,hc,hA,hD⟩ := p.property
  simp only [inv_one, one_mul] at hc hA hD
  obtain ⟨g',hg',e⟩ := N07.right q σ hs k g hg
  obtain ⟨ea,ec,ed⟩ := N07.entries (g*σ) k
  rw [← e,hA] at ea
  rw [← e,hc] at ec
  rw [← e,hc,hD,add_comm] at ed
  exact ⟨⟨g',hg',ec.symm ▸ c.property.1,ea.symm ▸ ha,by rw [ea,ec]; exact ha'⟩,ec,ea,ed⟩

theorem exists_index (hs : IsScalingMatrix q σ) (r : Representatives q σ) :
    ∃ u : Index q σ, Rel u r := by
  let g := r.val
  let c := ent (g*σ) 1 0
  let a := ent (g*σ) 0 0
  let d := ent (g*σ) 1 1
  let k := ⌊d/c⌋
  obtain ⟨hg,hc,ha,ha'⟩ := r.property
  have h : c ∈ modulusSet q 1 σ := ⟨hc,g,hg,by simp [c]⟩
  obtain ⟨hd,hd'⟩ := N09.bounds c d hc
  obtain ⟨g',hg',e⟩ := N07.right q σ hs (-k) g hg
  obtain ⟨ea,ec,ed⟩ := N07.entries (g*σ) (-k)
  have hp : (a,N09.rem d c) ∈ doubleCosetReps q 1 σ c := by
    refine ⟨ha,ha',hd,hd',g',hg',?_⟩
    simp only [inv_one,one_mul,e]
    refine ⟨ec,ea,ed.trans ?_⟩
    change c * ((-k:ℤ):ℝ) + d = d - c * (k:ℝ)
    rw [Int.cast_neg,mul_neg,add_comm,sub_eq_add_neg]
  exact ⟨⟨⟨c,h⟩,⟨(a,N09.rem d c),hp⟩,k⟩,rfl,rfl,(N09.recovery c d).symm⟩

theorem index_unique {u v : Index q σ} {r : Representatives q σ}
    (hu : Rel u r) (hv : Rel v r) : u = v := by
  rcases u with ⟨c,p,k⟩
  rcases v with ⟨c',p',k'⟩
  have hh : c = c' := Subtype.ext (hu.1.symm.trans hv.1)
  subst c'
  have ha : p.val.1 = p'.val.1 := hu.2.1.symm.trans hv.2.1
  have hd : p.val.2 + c.val * k = p'.val.2 + c.val * k' := hu.2.2.symm.trans hv.2.2
  have eqk := N09.floor_add c.val p.val.2 k c.property.1 p.property.2.2.1 p.property.2.2.2.1
  rw [hd,N09.floor_add _ _ _ c.property.1 p'.property.2.2.1 p'.property.2.2.2.1] at eqk
  subst k'
  have eqp : p = p' := Subtype.ext (Prod.ext ha (add_right_cancel hd))
  subst p'
  rfl

theorem rep_unique {r s : Representatives q σ} {u : Index q σ}
    (hr : Rel u r) (hs : Rel u s) : r = s :=
  Subtype.ext (mul_right_cancel (N08.unique (A:=r.val*σ) (B:=s.val*σ)
    r.property.2.1.ne' (hr.2.1.trans hs.2.1.symm) (hr.1.trans hs.1.symm)
    (hr.2.2.trans hs.2.2.symm)))

def enumerate (hs : IsScalingMatrix q σ) : Index q σ ≃ Representatives q σ :=
  ⟨fun u => (exists_rep hs u).choose,fun r => (exists_index hs r).choose,
    fun u => index_unique (exists_index hs _).choose_spec (exists_rep hs u).choose_spec,
    fun r => rep_unique (exists_rep hs _).choose_spec (exists_index hs r).choose_spec⟩

theorem entries (hs : IsScalingMatrix q σ) (u : Index q σ) : Rel u (enumerate hs u) :=
  (exists_rep hs u).choose_spec

#print axioms enumerate
#print axioms entries
end Cells
end R17
end GoldbachBelowTwo.Hydra051.Independent
