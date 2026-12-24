import WholeAxis
import Mask
import SignedRow
import SignedCoeff
import SquareT
import Shell
import DiscShell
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

variable {m : ℕ}

theorem turn_agree {c d c' d' : Coeff m} (ec : c' =ᵐ[volume] c) (ed : d' =ᵐ[volume] d)
    (h l : ℤ) :
    ∀ᵐ t : ℝ, product (printed (foldCoeff c') h) (printed (foldCoeff d') l) t =
      product (printed c h) (printed d l) t + product (printed c h) (printed d l) (-t) := by
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [ec, ed, neg.ae ec, neg.ae ed] with t e1 e2 e3 e4
  change c' (-t) = c (-t) at e3
  change d' (-t) = d (-t) at e4
  unfold FoldPairs.product
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin m × Bool)), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, printed_foldCoeff, Bool.false_eq_true,
    ↓reduceIte]
  simp only [printed, e1, e2, e3, e4]
  exact add_comm _ _

theorem turn_square {c c' : Coeff m} (ec : c' =ᵐ[volume] c) (h : ℤ) :
    ∀ᵐ t : ℝ, squareCol (printed (foldCoeff c') h) t =
      squareCol (printed c h) t + squareCol (printed c h) (-t) := by
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [ec, neg.ae ec] with t e1 e2
  change c' (-t) = c (-t) at e2
  rw [squareCol_foldCoeff]
  simp only [squareCol, printed, e1, e2]

variable {I J : Type} [Fintype I] [Fintype J]

def SymmetricBound (L : ℝ → I → ℂ) : Prop :=
  ∃ C : ℝ, ∀ V : ℝ, 1 ≤ V → IntegrableOn (squareCol L) (Icc (-V) V) ∧
    (∫ t in Icc (-V) V, squareCol L t) ≤ C * V ^ 2

theorem cont_ae {L : ℝ → I → ℂ} {D : ℝ → J → ℂ}
    (h : SymmetricBound L)
    (e : ∀ᵐ t : ℝ, squareCol D t = squareCol L t + squareCol L (-t)) :
    ContEstimate D := by
  obtain ⟨C, h⟩ := h
  have hn : 0 ≤ C := by
    have a : 0 ≤ ∫ t in Icc (-1:ℝ) 1, squareCol L t :=
      integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    simpa using a.trans (h 1 le_rfl).2
  refine ⟨C,hn,?_⟩
  intro U hu
  obtain ⟨hi, he⟩ := shellWindow L h U hu
  unfold IntegrableOn at hi ⊢
  rw [shell_restrict] at hi he ⊢
  have ae : squareCol D =ᵐ[volume.restrict (Ioc 0 (U-1))]
      fun t => squareCol L t + squareCol L (-t) := ae_restrict_of_ae e
  exact ⟨hi.congr ae.symm, (integral_congr_ae ae).trans_le he⟩

/-- Specialize the continuous second moment to epsilon = 1/2 and V ≥ 1. -/
def SignedMoment (c : Coeff m) : Prop :=
  ∃ C : ℝ, ∀ (b : Bool) (n : ℕ), 1 ≤ n → ∀ V : ℝ, 1 ≤ V →
    IntegrableOn (squareCol (printed c (Review101.idx b n))) (Icc (-V) V) ∧
    (∫ t in Icc (-V) V, squareCol (printed c (Review101.idx b n)) t)
      ≤ C * V ^ 2 * (n : ℝ)^(1/2:ℝ)

theorem bound_signed {c : Coeff m} (s : SignedMoment c) (b : Bool) (n : ℕ) (hn : 1 ≤ n) :
    SymmetricBound (printed c (Review101.idx b n)) := by
  obtain ⟨C,h⟩ := s
  refine ⟨C * (n:ℝ)^(1/2:ℝ),fun V hV => ⟨(h b n hn V hV).1,?_⟩⟩
  exact (h b n hn V hV).2.trans_eq (by ring)

theorem square_mask {c c' : Coeff m} (ec : c' =ᵐ[volume] c) (s : SignedMoment c) :
    Square (foldCoeff c') := by
  apply squareT
  obtain ⟨C, h⟩ := s
  intro B hB
  refine ⟨C * (B:ℝ)^2,?_⟩
  intro k hk
  have hk' := h false k hk B (by exact_mod_cast hB)
  change IntegrableOn (squareCol (printed c k)) (Icc (-(B:ℝ)) B) ∧
      (∫ t in Icc (-(B:ℝ)) B, squareCol (printed c k) t) ≤ _ at hk'
  obtain ⟨_,_,hi,he⟩ := shell_fold (Nat.cast_nonneg B) hk'.1
  have ae : squareCol (printed (foldCoeff c') k) =ᵐ[volume.restrict (Ioc 0 (B:ℝ))]
      fun t => squareCol (printed c k) t + squareCol (printed c k) (-t) :=
    ae_restrict_of_ae (turn_square ec k)
  exact ⟨hi.congr ae.symm, (integral_congr_ae ae).trans_le (he.trans_le hk'.2)⟩

def DiscreteBound {T : Maa} {H : HolData} (dt : (table T H).Discrete) : Prop :=
  ∀ (b : Bool) (n : ℕ), 1 ≤ n → ∃ C : ℝ, ∀ V : ℝ, 1 ≤ V →
    (∑ i ∈ mc17 dt V, mWeight (T.ev i) * n *
      ‖T.rhoW i 1 (Review101.idx b n)‖ ^ 2) ≤ C * V ^ 2

theorem disk_bound {T : Maa} {H : HolData} {dt : (table T H).Discrete}
    (hp : ∀ i, 0 < T.ev i) (s : DiscreteBound dt) (b : Bool) (n : ℕ) (hn : 1 ≤ n) :
    DiscEstimate T b n := by
  obtain ⟨_,h⟩ := s b n hn
  exact discShell dt hp h

#print axioms square_mask
#print axioms turn_agree
#print axioms disk_bound
#print axioms cont_ae
end GoldbachBelowTwo.Hydra051.Independent
