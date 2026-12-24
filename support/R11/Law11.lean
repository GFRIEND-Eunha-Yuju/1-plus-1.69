import Geo11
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

namespace Moves
open PrimeStep R10.Kuz

variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

def side (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q) (b : Bool) (f : ℝ → ℂ)
    (h n : ℕ) : ℂ :=
  Fiber.maass C b h n (transform b f) +
    Kuz.continuous J b h n (transform b f) + Kuz.hol q H b h n f

def Window (X : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < X ∧ FoldPairs.test f ∧ tsupport f ⊆ Ioo X (8*X) ∧
    ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0

def FirstRow (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (b : Bool) (f : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → geo q b 1 n f = side C H J b f 1 n

def Local : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      FirstRow C H J b f ∧ Recurs q (side C H J b f)

theorem law (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → geo q b h n f = side C H J b f h n) ↔
      FirstRow C H J b f ∧ Recurs q (side C H J b f) := by
  have t := Selberg.geometric q b hf
  constructor
  · intro e
    refine ⟨fun n hn => e 1 n one_pos hn,?_⟩
    intro p h n hp hh hn
    have s := t p h n hp hh hn
    dsimp only at s
    rw [e _ _ (Nat.mul_pos hp.pos hh) hn,e _ _ hh (Nat.mul_pos hp.pos hn)] at s
    unfold PrimeStep.lower at s ⊢
    by_cases d : p ∣ q
    · simpa only [d,ite_true] using s
    · simp only [d,ite_false] at s ⊢
      have l : (if p ∣ h then geo q b (h/p) n f else 0) =
          (if p ∣ h then side C H J b f (h/p) n else 0) := by
        split
        · rename_i dh
          exact e _ _ (Nat.div_pos (Nat.le_of_dvd hh dh) hp.pos) hn
        · rfl
      have r : (if p ∣ n then geo q b h (n/p) f else 0) =
          (if p ∣ n then side C H J b f h (n/p) else 0) := by
        split
        · rename_i dn
          exact e _ _ hh (Nat.div_pos (Nat.le_of_dvd hn dn) hp.pos)
        · rfl
      rw [l,r] at s
      exact s
  · rintro ⟨f0,w⟩
    exact PrimeStep.first t w f0

theorem one (v : Local) : Fiber.OneTest := by
  intro q hq b h n hh hn X hx f hf hd hr
  obtain ⟨C,H,J,a,r,k⟩ := v q b X f ⟨hx,hf,hd,hr⟩
  exact ⟨C,H,J,a,(law C H J b hf).mpr ⟨r,k⟩ h n hh hn⟩

theorem scope (u : Topa24) (s : Sieve) : Fiber.OneTest ↔ Local := by
  refine ⟨fun v q _ b X f w => ?_,one⟩
  obtain ⟨C⟩ := Fiber.bases v q
  let A := C.rows.level
  exact ⟨C,A.H,A.J,A.area,(law C A.H A.J b w.2.1).mp
    (fun h n hh hn => Fiber.all u s v q b h n hh hn f w.2.1 C A.H A.J A.area)⟩

theorem printed (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Local := by
  rw [Fiber.printed_iff u s]
  obtain ⟨D,ds⟩ := s
  exact scope (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds)))

#print axioms law
#print axioms one
#print axioms scope
#print axioms printed
end Moves
end R11
end GoldbachBelowTwo.Hydra051.Independent
