import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F02

open Paper39 WitnessMove P39

/-- BHM (2.15), lower line, on the single system fixed at each level by the sieve. -/
def Fixed (s : R7.Published.Sieve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
      (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
        (Complex.cosh (Real.pi * A.S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

variable {q : ℕ} [NeZero q] {T : ℝ} {m : ℕ}

/-- Either spectral branch selects precisely the closed window, including exceptional rows. -/
theorem mem_window (S : R6.Bare q) (H : HolData) (hT : 1 ≤ T) (i : ℕ) :
    i ∈ mc17 (S.base H).discrete T ↔ ‖S.t i‖ ≤ T := by
  rw [mc17_iff (S.base H).discrete ((S.base H).pos i) hT]
  change ‖spec (S.F.ev i)‖ ≤ T ↔ _
  rcases B9.branches (S.eig i) with e | e <;> simp [e]

/-- Transfer the exact full-window mass from any source witness to a prescribed level. -/
theorem mass_eq (A : R7.Level q) (S : R6.Bare q) (T : ℝ) (hm : 1 ≤ m) :
    (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * A.S.t i)).re) =
    (∑ i ∈ mc17 (S.base A.H).discrete T, (m : ℝ) * ‖S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * S.t i)).re) := by
  have atInf (D : R6.Bare q) : AtM (table D.F A.H) q 1 :=
    ⟨D.base A.H, fun i ↦ D.exp.read ((D.base A.H).pos i) A.H⟩
  have rot := B4.rotate (atInf A.S) (atInf S) T hm
  change B4.moment A.S.F.ev A.S.F.form (mc17 (A.S.base A.H).discrete T) m =
    B4.moment S.F.ev S.F.form (mc17 (S.base A.H).discrete T) m at rot
  simpa only [B4.moment, fun i ↦ A.S.sample A.H i hm, fun i ↦ S.sample A.H i hm,
    R6.Sources.cosh_param] using rot

/-- The source witness may depend on the test. Its bound transfers with the same constant. -/
theorem fixed_of_maass (s : R7.Published.Sieve) (h : R6.Sources.Maass) : Fixed s := by
  intro ε hε
  obtain ⟨C, bound⟩ := h ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
  obtain ⟨S, estimate⟩ := bound q T hT m hm
  exact (mass_eq A S T hm).trans_le (estimate _ (mem_window S A.H hT))

theorem fixed_iff (s : R7.Published.Sieve) : R6.Sources.Maass ↔ Fixed s := by
  refine ⟨fixed_of_maass s, ?_⟩
  intro h ε hε
  obtain ⟨C, bound⟩ := h ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
  refine ⟨A.S, ?_⟩
  intro I hI
  have cut : I = mc17 (A.S.base A.H).discrete T :=
    Finset.ext fun i ↦ (hI i).trans (mem_window A.S A.H hT i).symm
  rw [cut]
  exact bound q T hT m hm

#print axioms mem_window
#print axioms mass_eq
#print axioms fixed_of_maass
#print axioms fixed_iff
end F02
end R9
end GoldbachBelowTwo.Hydra051.Independent
