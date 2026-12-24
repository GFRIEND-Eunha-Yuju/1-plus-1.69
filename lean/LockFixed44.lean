import JournalR44
import BoundR43
import PeakR43
import PublishedR43
import SelectedR42
import BoundR42
import ThinR42
import SourceR42
import Local18
import Matrices18
import Upper17
import LockSeven
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
open Lean Lean.Elab.Command DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.LockFixed44
open Independent Independent.Article4 Z216.Fold.Print.T17 GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book Audit236
open R9 R10 R11 R12

example : b170 = (349999:ℝ)/500000 := rfl




def exactGoal : Prop :=
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854))

def bothData : Prop := T17Data ∧ F07Data

open R44
def mixed : Prop := Concrete23
run_cmd liftTermElabM do
  for (root,goal,ids) in #[
    (``FinalR44.target,``LockSeven.minimum,[(`p,``PapersR44.Trace),(`a,``PapersR44.LargeH),(`b,``PapersR44.LargeM),(`r,``PapersR44.PointM),(`u,``PapersR44.PointH),(`m,``PapersR44.Mean),(`g,``R7.GRH),(`k,``PapersR44.Gap)]),
    (``FinalR44.exact_target,``exactGoal,[(`p,``PapersR44.Trace),(`a,``PapersR44.LargeH),(`b,``PapersR44.LargeM),(`r,``PapersR44.PointM),(`u,``PapersR44.PointH),(`m,``PapersR44.Mean),(`g,``R7.GRH),(`k,``PapersR44.Gap)]),
    (``FinalR44.trace,``mixed,[(`p,``PapersR44.Trace),(`a,``PapersR44.LargeH),(`b,``PapersR44.LargeM),(`k,``PapersR44.Gap)]),
    (``FinalR44.data,``bothData,[(`p,``PapersR44.Trace),(`a,``PapersR44.LargeH),(`b,``PapersR44.LargeM),(`k,``PapersR44.Gap),(`w,``PapersR44.Trace)]),
    (``JournalR44.target,``LockSeven.minimum,[(`p,``JournalR44.T23),(`d,``JournalR44.DI),(`r,``JournalR44.First),(`u,``PapersR44.PointH),(`m,``JournalR44.BHM),(`k,``PapersR44.Gap),(`l,``SpectrumR44.Weyl),(`g,``R7.GRH)]),
    (``JournalR44.exact_target,``exactGoal,[(`p,``JournalR44.T23),(`d,``JournalR44.DI),(`r,``JournalR44.First),(`u,``PapersR44.PointH),(`m,``JournalR44.BHM),(`k,``PapersR44.Gap),(`l,``SpectrumR44.Weyl),(`g,``R7.GRH)]),
    (``JournalR44.trace,``mixed,[(`p,``JournalR44.T23),(`d,``JournalR44.DI),(`k,``PapersR44.Gap),(`l,``SpectrumR44.Weyl)]),
    (``JournalR44.data,``bothData,[(`p,``JournalR44.T23),(`d,``JournalR44.DI),(`k,``PapersR44.Gap),(`l,``SpectrumR44.Weyl),(`v,``JournalR44.T23)])] do
    let .thmInfo th ← getConstInfo root | throwError "theorem missing"
    let mut v := th.type
    let mut body := th.value
    for (n, decl) in ids do
      let .forallE k dom b bi := v | throwError "missing input {n}"
      unless k == n && bi == BinderInfo.default do throwError "binder {k}, expected {n}"
      let want := if decl == ``PapersR44.Trace || decl == ``JournalR44.T23 then mkApp (mkConst decl) (mkConst (if n == `p then ``Bool.true else ``Bool.false)) else mkConst decl
      unless dom.consumeMData == want do throwError "domain {dom}, expected {want}"
      IO.println s!"DOMAIN {root} {n} {dom}"
      let .lam _ _ rest _ := body.consumeMData | throwError "missing lambda {n}"
      unless rest.hasLooseBVar 0 do throwError "unused parameter {n}"
      IO.println s!"BINDER {root} {n} USED"
      body := rest
      v := b
    let .defnInfo spec ← getConstInfo goal | throwError "no goal"
    unless !v.hasLooseBVars do throwError "bad endpoint"
    unless ← Meta.isDefEq v spec.value do throwError "endpoint changed"
    IO.println s!"PASS {root} binders={ids.length} goal={goal}"
#print JournalR44.target
#print JournalR44.exact_target
#print JournalR44.data
#print JournalR44.trace
#print JournalR44.T23
#print JournalR44.DI
#print JournalR44.First
#print PapersR44.PointH
#print JournalR44.BHM
#print PapersR44.Gap
#print SpectrumR44.Weyl
#print R7.GRH
end GoldbachBelowTwo.Hydra051.LockFixed44
