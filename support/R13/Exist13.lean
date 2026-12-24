import Publication13
import Single13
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

namespace Existence
open R10.Journal R11.Sampling

/-- Even a single selected modulus, sign and frequency at each level suffices
to extract the full sequence of orthonormal spatial cusp bases. -/
theorem bases (v : Special.First) : Nonempty Original.Bases := by
  apply Original.bases_iff.mpr
  intro q hq
  obtain ⟨c,f,hf,hw,he⟩ := unit_exists (q := q) (h:=1) (n:=1) one_pos one_pos
  obtain ⟨C,_⟩ := Special.initial.mp v q false 1 one_pos c f hf hw he
  exact ⟨C⟩

theorem concrete_iff (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Concrete23 ↔ Special.First := exact_residual.symm.trans (Special.printed u s)

theorem restricted (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Special.First) (D : Original.Bases) : Kuz.Restricted D := by
  have e := (Kuz.Fiber.printed_iff u s).mp ((Special.printed u s).mpr v)
  obtain ⟨A,a⟩ := s
  have w := Spatial.restore (Original.sieve A ((G17.diBound_iff A).mpr a))
  exact (Kuz.Fiber.fixed_iff D (kernels.mp u) w).mpr e

theorem legacy (u : Strip.Remaining)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : Special.First) (w : R8.GivenH) : T17Data ∧ F07Data := by
  have k := Strip.kernels_iff.mpr u
  have a := restricted k s v
  obtain ⟨D,d⟩ := s
  exact R10.Journal.old_data D k d (a D) w

#print axioms bases
#print axioms concrete_iff
#print axioms restricted
#print axioms legacy
end Existence
end R13
end GoldbachBelowTwo.Hydra051.Independent
