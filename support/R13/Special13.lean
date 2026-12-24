import Full13
import Review12
import I14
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Special
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R11.Sampling R11.Moves R11.H10 R10.Kuz

/-- Weight zero, trivial character, cusps infinity and zero, h=1.
The real test selects exactly one modulus. Bases can depend on the test. -/
def First : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (c : AdmC q) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ Ioi 0 → (∀ x, 0 ≤ g x) →
    (∀ d : AdmC q, g (4 * Real.pi * Real.sqrt n / (d.val * Real.sqrt q)) =
        if d = c then 1 else 0) →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      kloosterman 1 (signed b n * (invMod q c.val : ℤ)) c.val /
         ((c.val * Real.sqrt q : ℝ) : ℂ) =
        Fiber.maass C b 1 n (Kuz.transform b (B17.liftReal g)) +
        Kuz.continuous J b 1 n (Kuz.transform b (B17.liftReal g)) +
        Kuz.hol q H b 1 n (B17.liftReal g)

theorem initial : First ↔ Sampling.Initial := by
  constructor
  · intro a q hq b n hn c f hf w e
    obtain ⟨g,hg,_,eg⟩ := J20.unit_real hf w e
    have nn (x : ℝ) : 0 ≤ g x := by
      change 0 ≤ (B17.liftReal g x).re
      rw [eg]
      exact (w x).1
    have v (d : AdmC q) : g (node q 1 n d) = if d = c then 1 else 0 := by
      change (H10.cutoff q 1 n (B17.liftReal g) d).re = _
      rw [eg,e d]
      split <;> rfl
    have p := a q b n hn c g hg.smooth hg.compact hg.supp nn (by simpa [node] using v)
    rw [eg] at p
    exact p
  · intro a q hq b n hn c g hg hc hs nn v
    have p : B17.Piece (Ioi 0) g := ⟨hg,hc,hs,nn⟩
    have hf := (p.testOn (Subset.refl _)).1
    have w : White (B17.liftReal g) := fun x => ⟨nn x,rfl⟩
    have e : UnitAt q 1 n c (B17.liftReal g) := by
      intro d
      simp [H10.cutoff,B17.liftReal,v]
      split <;> simp
    exact a q b n hn c _ hf w e

theorem printed (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ First := by
  rw [Axis.printed u s,initial]
  exact ⟨And.left,fun a => ⟨a,Absolute.balance⟩⟩

theorem axis (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    First ↔ Axis.First := (printed u s).symm.trans (Absolute.scalar u s)

#print axioms initial
#print axioms printed
#print axioms axis
end Special
end R13
end GoldbachBelowTwo.Hydra051.Independent
