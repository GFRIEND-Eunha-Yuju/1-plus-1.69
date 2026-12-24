import Numbers9
import F01
import F02
import F03
import F04
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Paper
def Gap (s : Sieve) : Prop := ∀ (q : ℕ) [NeZero q] (i : ℕ),
  (975 : ℝ) / 4096 ≤ (R7.fixed (classical_large (unpack s)) q).S.F.ev i

theorem four (s : Sieve) :
    (Sources.Point ∧ Sources.Maass ∧ Sources.Hol ∧ P26) ↔
    (F01.Fixed s ∧ F02.Fixed s ∧ F03.Fixed s ∧ Gap s) :=
  and_congr (F01.fixed_iff s) (and_congr (F02.fixed_iff s)
    (and_congr (F03.fixed_iff s) (F04.fixed_iff s)))

theorem five (u : Topa24) (s : Sieve) :
    (Page.One ∧ Sources.Point ∧ Sources.Maass ∧ Sources.Hol ∧ P26) ↔
    (Mixed s ∧ F01.Fixed s ∧ F02.Fixed s ∧ F03.Fixed s ∧ Gap s) :=
  and_congr (mixed_iff u s) (four s)

theorem concrete (u : Topa24) (s : Sieve) (v : Mixed s) : Concrete23 :=
  F06.concrete u (to_one u s v) s

theorem target (u : Topa24) (s : Sieve) (v : Mixed s) (r : F01.Fixed s) (m : F02.Fixed s)
    (h : F03.Fixed s) (g : R7.GRH) (k : Gap s) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := concrete u s v
  obtain ⟨r',m',h',k'⟩ := (four s).mpr ⟨r,m,h,k⟩
  obtain ⟨l39,l38,m28,h28,ks⟩ := R8.aux_bounds s r' m' h' k' mix
  exact Cut59.mixed23_b170 (estimate24 u) (exact_residual.mpr mix) l39 l38 m28 h28
    (d14_grh_iff.mpr g) ks

theorem exact_result (u : Topa24) (s : Sieve) (v : Mixed s) (r : F01.Fixed s) (m : F02.Fixed s)
    (h : F03.Fixed s) (g : R7.GRH) (k : Gap s) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have mix := concrete u s v
  obtain ⟨r',m',h',k'⟩ := (four s).mpr ⟨r,m,h,k⟩
  obtain ⟨l39,l38,m28,h28,ks⟩ := R8.aux_bounds s r' m' h' k' mix
  exact Cut59.exact_mixed23 (estimate24 u) (exact_residual.mpr mix) l39 l38 m28 h28
    (d14_grh_iff.mpr g) ks

#print axioms five
#print axioms concrete
#print axioms target
#print axioms exact_result
#check @target
#check @concrete
end Paper

end R9
end GoldbachBelowTwo.Hydra051.Independent
