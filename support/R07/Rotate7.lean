import Peer7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open WitnessMove Paper39

variable {q : ℕ} [NeZero q]

def Level.toPair (A : Level q) : Article4.Pair q :=
  ⟨A.S.F,A.H,A.S.base A.H,A.S.exp,
    B9.expansion_of_fourier (fun i => ⟨A.S.t i,A.S.eig i,A.S.right i⟩),
    B2.hol_of_area A.area⟩

/-- A single orthonormal-basis instance of Lemma 2.7 is sufficient.
Both finite index sets in the resulting statement can be arbitrary. -/
theorem single_of_point (r : Sources.Point) : Single := by
  intro d hd
  obtain ⟨C,D,bd⟩ := point_of_paper (Sources.to_point r) d hd
  refine ⟨C,D,?_⟩
  intro q hq A N hN n hn I hI K hK
  have ht : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have ei : I = mc17 (A.S.base A.H).discrete N := by
    ext i
    rw [hI,mc17_iff (A.S.base A.H).discrete ((A.S.base A.H).pos i) ht,A.branch]
    rfl
  have ek : K = hc17 (table A.S.F A.H) N := by
    ext i
    rw [hK,hc17_iff]
  subst I K
  simp only [A.branch,Function.comp_apply]
  exact bd q A.toPair N hN n hn

theorem upper_of_hol (h : Sources.Hol) : Upper := by
  intro ε he
  obtain ⟨C,F⟩ := h ε he
  refine ⟨C,?_⟩
  intro q hq A T hT m hm
  obtain ⟨H,b,g⟩ := F q (NeZero.pos q) T hT m hm
  rw [B5.exact215 A.H T hm, B5.invariant (NeZero.pos q)
    (B2.hol_of_area A.area) (B2.hol_of_area b) T hm]
  exact g

theorem lower_of_maass (s : Large) (m : Sources.Maass) : Lower := by
  intro ε he
  obtain ⟨C,w⟩ := B4.finite_of_printed (selected s) (Sources.to_maass m) ε he
  refine ⟨C,?_⟩
  intro q hq A T hT n hn I hI
  have cut : I = mc17 A.toPair.base.discrete T := by
    ext i
    rw [hI,mc17_iff A.toPair.base.discrete (A.toPair.base.pos i) hT,A.branch]
    rfl
  rw [cut, show (7/32:ℝ) = 2*(7/64) by norm_num]
  have bd := (B4.rotate (atI A.toPair) (B4.refAt (selected s) q) T hn).trans_le
    (w q T hT n hn)
  change B4.moment A.S.F.ev A.S.F.form (mc17 A.toPair.base.discrete T) n ≤ _ at bd
  simp only [B4.moment,fun i => A.S.sample A.H i hn] at bd
  simp only [A.branch,Function.comp_apply]
  exact bd

theorem same_prices (s : Large) :
    (Sources.Point ↔ Single) ∧ (Sources.Maass ↔ Lower) ∧ (Sources.Hol ↔ Upper) :=
  ⟨⟨single_of_point,get_point s⟩,⟨lower_of_maass s,get_maass s⟩,⟨upper_of_hol,get_hol s⟩⟩

#print axioms single_of_point
#print axioms lower_of_maass
#print axioms upper_of_hol
#print axioms same_prices
end R7
end GoldbachBelowTwo.Hydra051.Independent
