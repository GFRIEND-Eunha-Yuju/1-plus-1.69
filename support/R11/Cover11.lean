import Atom11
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
namespace Sampling
open H10 Moves R10.Kuz
variable {q h n : ℕ} {f g : ℝ → ℂ}

variable [NeZero q] {b : Bool}
theorem point (u : Topa24) (s : Sieve) (hh : 0 < h) (hn : 0 < n) (w : Atom q b h n)
    (hf : FoldPairs.test f) (r : White f)
    (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q) (a : B2.AreaHol q H) :
    geo q b h n f = side C H J b f h n := by
  let D := (R7.fixed (classical_large (unpack s)) q).toPair
  exact (frame u s b hh hn hf C H J a D).mpr (recover u s hh hn w hf r D)

def Atoms : Prop := ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n → Atom q b h n

theorem basis (v : Atom q b h n) (hh : 0 < h) (hn : 0 < n) :
    Nonempty (Spatial.CuspBasis q) := by
  obtain ⟨c,g,tg,rg,eg⟩ := unit_exists (q:=q) hh hn
  obtain ⟨C,_⟩ := v c g tg rg eg
  exact ⟨C⟩

theorem one (u : Topa24) (s : Sieve) (v : Atoms) : Fiber.OneTest := by
  intro q hq b h n hh hn X _ f hf _ r
  obtain ⟨C⟩ := basis (v q b h n hh hn) hh hn
  let A := C.rows.level
  exact ⟨C,A.H,A.J,A.area,point u s hh hn (v q b h n hh hn) hf r C A.H A.J A.area⟩

theorem atom_iff (u : Topa24) (s : Sieve) : Fiber.OneTest ↔ Atoms := by
  refine ⟨?_,one u s⟩
  intro v q hq b h n hh hn c f hf _ e
  obtain ⟨C⟩ := Fiber.bases v q
  let A := C.rows.level
  exact ⟨C,A.H,A.J,A.area,(unit_geo b e).symm.trans
    (Fiber.all u s v q b h n hh hn f hf C A.H A.J A.area)⟩

theorem printed (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Atoms := by
  rw [Fiber.printed_iff u s]
  obtain ⟨D,ds⟩ := s
  exact atom_iff (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds)))

def Initial : Prop := ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n → Atom q b 1 n

def Recurrence : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      PrimeStep.Recurs q (side C H J b f)

theorem initial (u : Topa24) (s : Sieve) (v : Initial) (d : Recurrence) : Moves.Local := by
  intro q hq b X f w
  obtain ⟨C,H,J,a,r⟩ := d q b X f w
  exact ⟨C,H,J,a,fun n hn => point u s one_pos hn (v q b n hn) w.2.1 w.2.2.2 C H J a,r⟩

theorem iff_initial (u : Topa24) (s : Sieve) : Moves.Local ↔ Initial ∧ Recurrence := by
  refine ⟨fun v => ⟨fun q hq b n hn => (atom_iff u s).mp (Moves.one v) q b 1 n one_pos hn,?_⟩,
    fun e => initial u s e.1 e.2⟩
  intro q hq b X f w
  obtain ⟨C,H,J,a,_,d⟩ := v q b X f w
  exact ⟨C,H,J,a,d⟩

theorem exact_initial (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Initial ∧ Recurrence := by
  rw [Moves.printed u s]
  obtain ⟨D,ds⟩ := s
  exact iff_initial (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds)))

#print axioms point
#print axioms one
#print axioms atom_iff
#print axioms printed
#print axioms initial
#print axioms iff_initial
#print axioms exact_initial
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
