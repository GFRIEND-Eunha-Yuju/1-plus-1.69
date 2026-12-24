import Joined
import EKDiagonal051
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
open EKUnique FoldPairs FoldPairs.EKBlock

open Geo208.BookSieve (mWeight)
def disc (T : Maa) (b : Bool) (n i : ℕ) : ℂ :=
  (Real.sqrt n : ℂ) * (Real.sqrt (mWeight (T.ev i)) : ℂ) * T.rhoW i 1 (Review101.idx b n)

theorem disc_atom {T : Maa} (hp : ∀ i, 0 < T.ev i) (h j i : ℕ) :
    atom T h j i = conj (disc T false h i) * disc T true (j+1) i := by
  have e : (Real.sqrt (mWeight (T.ev i)) : ℂ)^2 = (mWeight (T.ev i) : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (weight_pos_of_pos (hp i)).le]
  unfold atom pair factor disc
  rw [div_eq_mul_inv,← spectral_weight,Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  simp only [map_mul,Complex.conj_ofReal,Review101.idx,Bool.false_eq_true,↓reduceIte]
  rw [← e]
  ring

def DiscEstimate (T : Maa) (b : Bool) (n : ℕ) : Prop :=
  EKUnique.diagonal Measure.count (fun i => spec (T.ev i)) (fun i (_ : Unit) => disc T b n i)

def ContEstimate {I : Type} [Fintype I] (L : ℝ → I → ℂ) : Prop :=
  EKUnique.diagonal plusMeasure Complex.ofReal L

def NegativeSeries (T : Maa) (q h : ℕ) (A : ℕ → ℝ → ℂ) : Prop :=
  ∀ j, AEStronglyMeasurable (A j) plusMeasure ∧
    ∀ u, test u → ∃ d : ℂ,
      HasSum (fun i => negK u (spec (T.ev i)) * atom T h j i) d ∧
      IntegrableOn (fun t : ℝ => negK u t * A j t) (Set.Ioi 0) ∧
      d + (1/(4*Real.pi):ℂ) * (∫ t : ℝ in Set.Ioi 0, negK u t * A j t) =
        kloostermanSide q 1 1 h (Review101.idx true (j+1)) u

def Diagonals (T : Maa) (h : ℕ) {I : Type} [Fintype I]
    (L : ℝ → I → ℂ) (R : ℕ → ℝ → I → ℂ) : Prop :=
  (∀ i, 0 < T.ev i) ∧ DiscEstimate T false h ∧ (∀ j, DiscEstimate T true (j+1)) ∧
  ContEstimate L ∧ ∀ j, ContEstimate (R j)

/-- Both window bounds are consequences of single-frequency squares.
No comparison across two articles is in the data. -/
theorem fromSquares {T : Maa} {q h : ℕ} {I : Type} [Fintype I] {L : ℝ → I → ℂ}
    {R : ℕ → ℝ → I → ℂ} {A : ℕ → ℝ → ℂ} (s : Diagonals T h L R)
    (e : ∀ j t, A j t = ∑ i, conj (L t i) * R j t i) (p : NegativeSeries T q h A) :
    Opp T q h A := by
  obtain ⟨pos,d₁,d₂,c₁,c₂⟩ := s
  refine ⟨pos,fun j => ?_⟩
  obtain ⟨meas,f⟩ := p j
  refine ⟨scalar_cross (l:=disc T false h) (r:=disc T true (j+1)) d₁ (d₂ j)
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (disc_atom pos h j)),
    diagonal.cross c₁ (c₂ j) meas (Eventually.of_forall (e j)),?_⟩
  intro u hu
  obtain ⟨d,ds,ci,eq⟩ := f u hu
  have k : Integrable (fun i => negK u (spec (T.ev i)) * atom T h j i) Measure.count :=
    integrable_count_iff.mpr ds.summable.norm
  refine ⟨⟨k,ci⟩,?_⟩
  unfold traceAt
  rw [asSum k,ds.tsum_eq]
  exact eq

def FDiagonal (F : Maa) (q h : ℕ) : Prop :=
  ∀ [Fintype (Review205.Seeds q)], Diagonals F h (col q 1 h)
    (fun j => col q 1 (Review101.idx true (j+1)))

theorem forumSquares {F : Maa} {q h : ℕ} [NeZero q]
    (s : FDiagonal F q h) (p : NegativeSeries F q h (infinityCol q h)) :
    Opp F q h (infinityCol q h) := by
  let : Finite (Review205.Seeds q) := Review200.PrintedRaw.finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  apply fromSquares s _ p
  intro j t
  exact tsum_fintype _

#print axioms disc_atom
#print axioms fromSquares
#print axioms forumSquares
end GoldbachBelowTwo.Hydra051.Independent
