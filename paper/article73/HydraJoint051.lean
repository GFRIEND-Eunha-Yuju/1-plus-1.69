import HydraCut051
import System236
import Projection236
import JournalDifferential207
/-! No shared spectral lists. The trace, the six quadratic estimates and
    the two Hecke bases may choose their eigenfunctions independently.
    This theorem is conditional on the displayed spectral assertions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open Finset MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051
open Audit217
variable {ν : ℕ → Measure ℍ} {z : ℕ} {D : Family} {H : HolData}

/-- No measure or transversal appears as a parameter in the endpoint. -/
def repsAt (z : ℕ) : Finset SL(2,ℤ) :=
  if hz : 1 ≤ z then (reps_exist hz).choose else ∅

theorem repsAt_ok (hz : 1 ≤ z) : Reps z (repsAt z) := by
  rw [repsAt,dif_pos hz]
  exact (reps_exist hz).choose_spec

def areaAt (z : ℕ) : Measure ℍ := tiles236 (repsAt z)

/-- An orthonormal system with the classical Hecke bounds. No expansions,
    finite cutoff assumption, or agreement with a reference basis. -/
def MaassExist : Prop := ∀ z : ℕ, 1 ≤ z → ∃ D : Family, PeterssonONB z D ∧
  MaassBounds (projected D.ev D.form) z

def HoloExist : Prop := ∀ z : ℕ, 1 ≤ z → ∃ H : HolData, Petersson (areaAt z) z H ∧ HoloBounds H z

def GapAll : Prop := ∀ z : ℕ, 1 ≤ z → 975/4096 ≤ firstValue z

def TraceAll : Prop := ∀ z : ℕ, 1 ≤ z → Finite23 (areaAt z) z

/-- Use one actual complete large-sieve witness as the reference model.
    A single dummy vector extracts it even at an edge. -/
theorem rebase (s : Independent ν) (hz : 1 ≤ z) (h : PeterssonONB z D) (H : HolData) :
    (table (projected D.ev D.form) H).BasisAt z := by
  obtain ⟨_,hl⟩ := s.ml 1 one_pos
  obtain ⟨_,g⟩ := (hl z hz).source
  let M := g.basis.canonical
  let B := table (projected D.ev D.form) H
  have d : B.Discrete := M.onb_discrete h
  have o : CrossOrthogonal z := fun R hr a b ha hb ne u v hu hv =>
    M.orthogonal_pair hr ha hb hu hv ne
  apply basis_of_onb B d _ o
  refine ⟨h.pos,?_,h.cusp,h.realization⟩
  intro i
  simp only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

theorem rebase_rows (s : Independent ν) (hz : 1 ≤ z) (h : PeterssonONB z D)
    (m : MaassBounds (projected D.ev D.form) z) (p : Petersson (ν z) z H) (k : HoloBounds H z) :
    Actual (table (projected D.ev D.form) H) z := by
  have hb := rebase s hz h H
  have w : TwoM (table (projected D.ev D.form) H) z := s.project hz hb H
  exact w.actual hz (fun i => (m i).imp fun _ ha => ha.1) p
    (fun l j => (k l j).imp fun _ ha => ha.1)

theorem joint_pages (hp : Page152) (bm : BM15) (ma : MaassExist) (ho : HoloExist)
    (gap : GapAll) (tr : TraceAll) (s : Independent areaAt) : PageSystems := by
  intro δ hd
  obtain ⟨C,G,pages⟩ := s.pages hd
  refine ⟨C,G,fun z hz => ?_⟩
  obtain ⟨D,h,m⟩ := ma z hz
  obtain ⟨H,p,k⟩ := ho z hz
  let A := projected D.ev D.form
  have u : Actual (table A H) z := rebase_rows s hz h m p k
  have g := (arch_first u.basis).mpr (gap z hz)
  have page := pages z hz A H p u g
  have tests : Tests17 u.basis.discrete z C G δ :=
    ⟨page.m27,page.m26L,page.m26R,page.h27,page.h26L,page.h26R⟩
  have ph := Finite23.physical hp bm hz u.both tests p (tr z hz)
  have ht := (physical_iff.mp ph).joint hz p
  have hc := row_coeff (row_bounds hz u p m k)
  exact ⟨from25 u.basis.discrete g,u.basis,u.wh,hc,joint_iff.mp ht,page⟩

theorem integer_joint (grh : StandardGRH) (hp : Page152) (bm : BM15) (he : P26Theorem12)
    (ma : MaassExist) (ho : HoloExist) (gap : GapAll) (tr : TraceAll) (s : Independent areaAt) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_pages grh hp (Audit234.jems15_direct bm) (joint_pages hp bm ma ho gap tr s) he

#check @integer_joint
#print axioms repsAt_ok
#print axioms rebase
#print axioms rebase_rows
#print axioms joint_pages
#print axioms integer_joint
end GoldbachBelowTwo.Hydra051
