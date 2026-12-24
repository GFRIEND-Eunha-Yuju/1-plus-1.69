import HolAct12
import Final12
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Axis
open R11.PrimeStep R11.Sampling R11.Moves R10.Kuz
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

def value (q : ℕ) [NeZero q] (b : Bool) (f : ℝ → ℂ) (h n : ℕ) : ℂ :=
  (actualWaves q).axis b h n f

def Balance : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    Recurs q (value q b f)

theorem identify (u : Topa24) (J : Incident q) (b : Bool) (hf : FoldPairs.test f)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    Kuz.continuous J b h n (Kuz.transform b f) = value q b f h n := by
  rw [value,← J.axis_eq b hh hn,← Page.swap J b h n f (F06.waves u J b hh hn hf)]
  simp only [Kuz.continuous,Kuz.normalized,Page.continuous,← Finset.mul_sum]
  cases b <;> rfl

omit [NeZero q] in
theorem recurs_congr {F G : ℕ → ℕ → ℂ} (e : ∀ h n, 0 < h → 0 < n → F h n = G h n) :
    Recurs q F ↔ Recurs q G := by
  have l (p h n : ℕ) (hp : p.Prime) (hh : 0 < h) (hn : 0 < n) :
      F (p*h) n + PrimeStep.lower q p h (fun m => F m n) =
      G (p*h) n + PrimeStep.lower q p h (fun m => G m n) := by
    rw [e _ _ (Nat.mul_pos hp.pos hh) hn]
    unfold PrimeStep.lower
    split_ifs with _ d
    · rfl
    · dsimp only
      rw [e _ _ (Nat.div_pos (Nat.le_of_dvd hh d) hp.pos) hn]
    · rfl
  have r (p h n : ℕ) (hp : p.Prime) (hh : 0 < h) (hn : 0 < n) :
      F h (p*n) + PrimeStep.lower q p n (F h) =
      G h (p*n) + PrimeStep.lower q p n (G h) := by
    rw [e _ _ hh (Nat.mul_pos hp.pos hn)]
    unfold PrimeStep.lower
    split_ifs with _ d
    · rfl
    · rw [e _ _ hh (Nat.div_pos (Nat.le_of_dvd hn d) hp.pos)]
    · rfl
  constructor
  · intro a p h n hp hh hn
    rw [← l p h n hp hh hn,← r p h n hp hh hn]
    exact a p h n hp hh hn
  · intro a p h n hp hh hn
    rw [l p h n hp hh hn,r p h n hp hh hn]
    exact a p h n hp hh hn

theorem cont_iff (u : Topa24) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    Recurs q (fun h n => Kuz.continuous J b h n (Kuz.transform b f)) ↔
    Recurs q (value q b f) :=
  recurs_congr fun _ _ hh hn => identify u J b hf hh hn

theorem other_iff (u : Topa24) (s : Sieve) {H : HolData}
    (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    Recurs q (Remainder.other q H J b f) ↔ Recurs q (value q b f) := by
  have e : Remainder.other q H J b f = fun h n =>
      Kuz.hol q H b h n f + Kuz.continuous J b h n (Kuz.transform b f) := by
    funext h n
    exact add_comm _ _
  rw [e]
  exact (Remainder.cancel (Moves.hol s a b (Hol.coefficients a) hf)).trans (cont_iff u J b hf)

theorem tail (u : Topa24) (s : Sieve) (D : Original.Bases) :
    Remainder.Tail ↔ Balance := by
  constructor
  · intro e q hq b X f w
    obtain ⟨H,J,a,d⟩ := e q b X f w
    exact (other_iff u s a J b w.2.1).mp d
  · intro e q hq b X f w
    let A := D.atQ q
    exact ⟨A.H,A.J,A.area,(other_iff u s A.area A.J b w.2.1).mpr (e q b X f w)⟩

theorem all_rows (u : Topa24) (s : Sieve) (C : Spatial.CuspBasis q)
    {H : HolData} (a : B2.AreaHol q H) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → geo q b h n f = side C H J b f h n) ↔
      FirstRow C H J b f ∧ Recurs q (value q b f) := by
  rw [Remainder.all_rows u s C H J b hf, other_iff u s a J b hf]

theorem printed (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Initial ∧ Balance := by
  rw [Remainder.iff_initial u s]
  obtain ⟨D,ds⟩ := s
  rw [tail (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))) D]

#print axioms identify
#print axioms recurs_congr
#print axioms cont_iff
#print axioms other_iff
#print axioms tail
#print axioms all_rows
#print axioms printed
end Axis
end R12
end GoldbachBelowTwo.Hydra051.Independent
