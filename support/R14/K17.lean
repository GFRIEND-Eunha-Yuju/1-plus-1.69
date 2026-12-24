import Printed13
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K17
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {q : ℕ} [NeZero q]

/-- At a good prime the Maass action and its adjoint both use the identity chart. -/
theorem op (C : Spatial.CuspBasis q) (b : Bool) (p : ℕ) (hp : p.Prime) (d : ¬ p ∣ q)
    (a : ℝ) : ∃ A : H17.Block C a → H17.Block C a → ℂ,
    (∀ (i : H17.Block C a) (m : ℕ),
      H17.X C i (p*m) + H17.X C i (Moves.down q p m) = ∑' j, A i j * H17.X C j m) ∧
    (∀ (i : H17.Block C a) (m : ℕ),
      H17.coeff C 1 i (Kuz.signed b (p*m)) +
        H17.coeff C 1 i (Kuz.signed b (Moves.down q p m)) =
          ∑' j, conj (A j i) * H17.coeff C 1 j (Kuz.signed b m)) := by
  let F : H17.Block C a → ℍ → ℂ := fun i ↦ C.form i
  have hF (i : H17.Block C a) : IsMaassCuspForm q (spec a) (F i) := by
    have t := R12.I05.maass (C.eig i)
    have e : C.ev i = a := i.property
    rw [e] at t
    exact t
  have adj (i j : H17.Block C a) :
      (∫ z, Pull.branch q p hp.pos (F i) z * conj (F j z) ∂areaAt q) =
        ∫ z, F i z * conj (Pull.branch q p hp.pos (F j) z) ∂areaAt q := by
    simp_rw [R12.I01.branch_eq_heckeOp hp]
    exact R12.Good.self (NeZero.pos q) hp (hp.coprime_iff_not_dvd.mpr d) (hF i) (hF j)
  have expand (i : H17.Block C a) :=
    R12.I05.expansion C (R12.I11.eigen_of_maass (R12.Action.maass hp (hF i)))
  obtain ⟨A, left, right⟩ := R12.Dual.synthesis (areaAt q) F (Pull.branch q p hp.pos)
    id (fun _ ↦ rfl) adj expand expand
  have E : C.rows.level.S.F.form = C.form :=
    (at_level C.rows.catalogue.data).choose_spec.2
  have wave (i : H17.Block C a) : Pull.wave C 1 i = F i := by
    funext z
    rw [Pull.wave, E, one_smul]
  refine ⟨A, ?_, ?_⟩
  · intro i m
    exact Pull.from_wave C 1 (charts (NeZero.pos q)).1 hp.pos i (A i)
      (by simpa only [wave] using left i) false m
  · intro i m
    exact Pull.from_wave C 1 (charts (NeZero.pos q)).1 hp.pos i (fun j ↦ conj (A j i))
      (by simpa only [wave, Function.comp_id, id_eq] using right i) b m

#print axioms op
end K17
end R14
end GoldbachBelowTwo.Hydra051.Independent
