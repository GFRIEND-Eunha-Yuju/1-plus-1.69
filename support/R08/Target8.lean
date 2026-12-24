import Trace8
import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

/-- Independent of the pointwise, Fourier-coefficient, and gap inputs. -/
theorem printed (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) : Printed23 :=
  exact_residual.mpr (NoGap.concrete u v s g)

/-- The dependent estimates use the trace only where the framework requests it. -/
theorem aux_bounds (s : Sieve) (r : Sources.Point) (m : Sources.Maass) (h : Sources.Hol)
    (k : P26) (mix : Concrete23) :
    Projection.Lemma39 ∧ Projection.Lemma38 ∧ MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  let L := classical_large (unpack s)
  let sel := selected L
  exact ⟨P39.toLemma39 (P39.di15_of_frames (P39.frames_of_selected sel)) (P39.all_bases sel),
    Transfer38.lemma38_of_printed27 mix (Sources.to_point r),
    MichelA13.michelRaw72 mix (B4.ens215_of_printed sel (Sources.to_maass m)),
    BHM14.raw72_of_bhm (Sources.to_hol h),parameterBound_of_topa15 (gap L (specialize k))⟩

theorem target (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have z := NoGap.concrete u v s g
  obtain ⟨l39,l38,m28,h28,ks⟩ := aux_bounds s r m h k z
  exact Cut59.mixed23_b170 (estimate24 u) (exact_residual.mpr z) l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem target_exact (u : Topa24) (v : Page.One) (s : Sieve) (r : Sources.Point)
    (m : Sources.Maass) (h : Sources.Hol) (g : R7.GRH) (k : P26) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have z := NoGap.concrete u v s g
  obtain ⟨l39,l38,m28,h28,ks⟩ := aux_bounds s r m h k z
  exact Cut59.exact_mixed23 (estimate24 u) (exact_residual.mpr z) l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

#print axioms printed
#print axioms aux_bounds
#print axioms target
#print axioms target_exact
#check @target
#check @NoGap.concrete
#check @Cut59.journals_b170


end R8
end GoldbachBelowTwo.Hydra051.Independent
