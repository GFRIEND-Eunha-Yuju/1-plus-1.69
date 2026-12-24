import Page151
import B4Maass
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

namespace B4
open GoldbachBelowTwo.Hydra051
open Article4
variable {q m : ℕ} {T : ℝ} {B : Book}

/-- Keep only the infinity expansion of the selected level. -/
def refBook (s : P39.Selected39) (q : ℕ) [NeZero q] : Book :=
  table (pick s q).F (pick s q).K

theorem refAt (s : P39.Selected39) (q : ℕ) [NeZero q] : AtM (refBook s q) q 1 :=
  ⟨(pick s q).base, fun i ↦ (pick s q).ei.read ((pick s q).base.pos i) _⟩

/-- Numeric statement on one fixed basis. No existential witnesses, spectral
identity, expansion hypothesis or infinite sum inside the estimate. -/
def Finite215 (s : P39.Selected39) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      moment (refBook s q).ev (refBook s q).form
        (mc17 (refAt s q).basis.discrete T) m ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

/-- Produce the finite closed window and its mass on a foreign genuine ONB.
The coefficient fields of gapBook are dummy values and are never read. -/
theorem transport [NeZero q] (s : P39.Selected39)
    {F : Review207.Budget.Fold.Journal.Family} (h : PeterssonONB q F)
    (hT : 1 ≤ T) (hm : 0 < m) :
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ T) ∧
      moment (refBook s q).ev (refBook s q).form (mc17 (refAt s q).basis.discrete T) m =
        moment F.ev F.form S m := by
  have a := refAt s q
  obtain ⟨low, cross⟩ := gap_support_of_basis a.basis
  have d := a.on_target (gapBook_basis h low cross) (pick s q).K
  refine ⟨mc17 d.basis.discrete T, fun i ↦ ?_, rotate a d T hm⟩
  exact mc17_iff d.basis.discrete (d.basis.pos i) hT

theorem finite_of_printed (s : P39.Selected39) (src : Printed215) : Finite215 s := by
  intro ε hε
  obtain ⟨C, hc⟩ := src ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  obtain ⟨F, h, bound⟩ := hc q (NeZero.pos q) T hT m hm
  obtain ⟨S, hs, e⟩ := transport s h hT hm
  exact e.trans_le (bound S hs)

/-- The subtype sum is genuinely finite, with positive denominators even
when t is imaginary. No convention about a divergent tsum is needed. -/
theorem window_eq (b : AtM B q 1) (hT : 1 ≤ T) (m : ℕ) :
    (∑' j : {i : ℕ // ‖spec (B.ev i)‖ ≤ T},
      (m : ℝ) * ‖rhoInfinity (B.ev j) (B.form j) m‖ ^ 2 /
        ‖Complex.cosh (Real.pi * spec (B.ev j))‖) =
      moment B.ev B.form (mc17 b.basis.discrete T) m := by
  let S := mc17 b.basis.discrete T
  let f := fun i ↦ (m : ℝ) * ‖rhoInfinity (B.ev i) (B.form i) m‖ ^ 2 /
    ‖Complex.cosh (Real.pi * spec (B.ev i))‖
  have e : {i : ℕ | ‖spec (B.ev i)‖ ≤ T} = (S : Set ℕ) :=
    Set.ext fun i ↦ (mc17_iff b.basis.discrete (b.basis.pos i) hT).symm
  change (∑' j : ↥{i : ℕ | ‖spec (B.ev i)‖ ≤ T}, f j) = _
  rw [e]
  refine (S.tsum_subtype f).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [(cosh_weight (b.basis.pos i)).1, (cosh_weight (b.basis.pos i)).2]

theorem ens215_of_finite (s : P39.Selected39) (src : Finite215 s) : MichelA13.ENS215 := by
  intro ε hε
  obtain ⟨C, hc⟩ := src ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A := refBook s q
  have b : AtM A q 1 := refAt s q
  refine ⟨A.fullList b.basis.discrete, fun i ↦ spec (A.ev i),
    fun i ↦ rhoInfinity (A.ev i) (A.form i) m,
    b.basis.canonical.full_onb b.basis.full, fun i ↦ spec_sq (A.ev i),
    fun i _ ↦ read704 b i hm, ?_⟩
  rw [show (7/32 : ℝ) = 2 * (7/64) by norm_num]
  exact (window_eq b hT m).trans_le (hc q T hT m hm)

theorem ens215_of_printed (s : P39.Selected39) (src : Printed215) : MichelA13.ENS215 :=
  ens215_of_finite s (finite_of_printed s src)

#print axioms transport
#print axioms window_eq
#print axioms ens215_of_finite
#print axioms ens215_of_printed
end B4
end GoldbachBelowTwo.Hydra051.Independent
