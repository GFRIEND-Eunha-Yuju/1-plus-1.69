import Axis12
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

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
namespace Axis
open R11.Sampling R11.Moves R11.H10 R10.Kuz R11.PrimeStep

def First : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q 1 n c f →
    ∀ C : Spatial.CuspBasis q, geoWeight q b 1 n c =
      Fiber.maass C b 1 n (Kuz.transform b f) + value q b f 1 n +
        Kuz.hol q C.rows.level.H b 1 n f

theorem first_iff (u : Topa24) (s : Sieve) (D : Original.Bases) : Initial ↔ First := by
  constructor
  · intro a q hq b n hn c f hf w e C
    let A := C.rows.level
    rw [← identify u A.J b hf one_pos hn]
    exact (unit_geo b e).symm.trans
      (Sampling.point u s one_pos hn (a q b n hn) hf w C A.H A.J A.area)
  · intro a q hq b n hn c f hf w e
    let A := D.atQ q
    refine ⟨D q,A.H,A.J,A.area,?_⟩
    rw [side, identify u A.J b hf one_pos hn]
    exact a q b n hn c f hf w e (D q)

def AllBalance : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (f : ℝ → ℂ), FoldPairs.test f →
    Recurs q (value q b f)

theorem extend (u : Topa24) (s : Sieve) (D : Original.Bases) (a : Initial) (b : Balance) :
    AllBalance := by
  have r := (Remainder.split u s D).mpr ((tail u s D).mpr b)
  have v := Fiber.all u s (Moves.one (Sampling.initial u s a r))
  intro q hq d f hf
  let A := D.atQ q
  exact ((all_rows u s (D q) A.area A.J d hf).mp
    fun h n hh hn => v q d h n hh hn f hf (D q) A.H A.J A.area).2

theorem scalar (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ First ∧ Balance := by
  rw [printed u s]
  obtain ⟨D,ds⟩ := s
  rw [first_iff (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))) D]

#print axioms first_iff
#print axioms extend
#print axioms scalar
end Axis
end R12
end GoldbachBelowTwo.Hydra051.Independent
