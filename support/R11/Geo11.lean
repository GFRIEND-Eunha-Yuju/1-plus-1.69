import Scale11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open scoped BigOperators
open GoldbachBelowTwo.Spectral (ePhase)
namespace Selberg
variable {c p : ℕ} [NeZero c]

open H09 H10 PrimeStep
variable {q : ℕ} {f : ℝ → ℂ}
set_option maxHeartbeats 600000
theorem pointwise (hp : p.Prime) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : AdmC q) :
    geoTerm q b (p*h) n f d + part q p h b (h/p) n f d =
      geoTerm q b h (p*n) f d + part q p n b h (n/p) f d := by
  let : NeZero d.val := ⟨d.property.1.ne'⟩
  have t := twist_identity d.property.2 hp b h n
  rw [term,term,scaleArg]
  unfold part correction
  by_cases hd : p ∣ d.val
  · simp only [hd,ite_true] at t ⊢
    have H : p ∣ h → L q b (p*(h/p)) (p*n) f d.val = L q b h (p*n) f d.val :=
      fun e => by rw [Nat.mul_div_cancel' e]
    have N : p ∣ n → L q b (p*h) (p*(n/p)) f d.val = L q b h (p*n) f d.val :=
      fun e => by rw [Nat.mul_div_cancel' e,scaleArg]
    by_cases eh : p ∣ h <;> by_cases en : p ∣ n <;>
      simp only [eh,en,ite_true,ite_false] at t ⊢ <;>
      try rw [H eh]
    all_goals try rw [N en]
    all_goals linear_combination (L q b h (p*n) f d.val) * t
  · simp [hd] at t ⊢
    exact Or.inl (sub_eq_zero.mp t)


theorem from_sums {ι : Type} (F G A B : ι → ℂ) (x y a b : ℂ)
    (f : HasSum F x) (g : HasSum G y) (s : HasSum A a) (t : HasSum B b)
    (eq : ∀ i, F i + A i = G i + B i) : x + a = y + b := by
  have e : (fun i => F i + A i) = (fun i => G i + B i) := funext eq
  have l : HasSum (fun i => F i + A i) (x+a) := f.add s
  have r : HasSum (fun i => G i + B i) (y+b) := g.add t
  rw [e] at l
  exact l.unique r

theorem slot (q p m : ℕ) (g : ℕ → ℂ) :
    PrimeStep.lower q p m g = PrimeStep.lower q p m (fun _ => g (m/p)) := by
  unfold PrimeStep.lower
  rfl

theorem geometric (q : ℕ) (b : Bool) (hf : FoldPairs.test f) :
    PrimeStep.Recurs q (fun h n => Kuz.geo q b h n f) := by
  intro p h n hp _ _
  rw [slot q p h,slot q p n]
  exact from_sums _ _ _ _ _ _ _ _ (H10.geo_hasSum q b (p*h) n hf)
    (H10.geo_hasSum q b h (p*n) hf)
    (part_sum (q:=q) hp b h (h/p) n hf)
    (part_sum (q:=q) hp b n h (n/p) hf) (pointwise hp b h n f)

#print axioms pointwise
#print axioms geometric
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
