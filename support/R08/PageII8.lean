import Swap8
import Legacy8
import E19
import E20
import E12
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

attribute [local instance] Incident.fin
namespace SamePage
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def incoming (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, E19.waveII J b h n f j t

/-- Any incident catalogue, without a convention for its ordering or for t=0. -/
theorem incoming_eq [Fintype (Review205.Seeds q)] (u : Topa24) (g : R7.GRH) (J : Incident q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    incoming J b h n f =
      axisVal (FoldPairs.product (rawF q h) (rawF q (Review101.idx b n))) b f := by
  let e := (Fintype.equivFin (IndexB q)).symm
  obtain ⟨a,ha⟩ := E19.match_II J e
  have hi := (E19.continuous_II u g J e b hh hn hf).2.2.1
  have he : (fun t => ∑ j, E19.waveII J b h n f j t) =ᵐ[volume]
      fun t => FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
        Scalar208.kernel b f t := by
    filter_upwards [ha,E16.raw_pair_ae e h (Review101.idx b n)] with t hx hy
    rw [hy, FoldPairs.product, Finset.sum_mul]
    rw [← Equiv.sum_comp a]
    exact Finset.sum_congr rfl fun j _ => hx.2 t (by simp) j b h n hh hn f hf
  rw [incoming,← Finset.mul_sum, (join_waves hi he).2]
  rfl

/-- The two numerical lines of Theorem 2.3 at the identity scaling. -/
def values (A : R7.Level q) (J : Incident q) (h : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f, FoldPairs.test f →
    ((∑' γ : modulusSet q 1 1, kloostermanSum q 1 1 h (-(n:ℤ)) γ / (γ.val:ℂ) *
       f (4 * Real.pi * Real.sqrt ((h:ℝ)*n) / γ.val)) =
      (∑' i, E12.maass A.S.F A.S.t h n f i) + incoming J true h n f) ∧
    ((∑' a, E11.geoTerm q h n f a) =
      (∑' i, E11.maassTerm A.S.F A.S.t h n f i) + incoming J false h n f +
        ∑' k, E11.holTerm (E11.canonical A.H) h n f k)

theorem exact_at [Fintype (Review205.Seeds q)] (u : Topa24) (g : R7.GRH)
    (A : R7.Level q) (J : Incident q) (hh : 0 < h) :
    values A J h ↔ SameAt q A h := by
  unfold values SameAt
  refine forall_congr' fun n => forall_congr' fun hn =>
    forall_congr' fun f => forall_congr' fun hf => ?_
  rw [← E12.geometry_eq, E11.geometry, E12.maass_eq A.S.F A.S.t A.S.eig,
    E11.maass_eq A.S.eig h n hf, E11.hol_eq, incoming_eq u g J true hh hn hf,
    incoming_eq u g J false hh hn hf]
  constructor
  · rintro ⟨a,c⟩
    exact ⟨a.symm, c.trans (add_right_comm _ _ _)⟩
  · rintro ⟨a,c⟩
    exact ⟨a.symm, c.trans (add_right_comm _ _ _)⟩

def AboveOne : Prop := ∀ (q : ℕ) [NeZero q], 1 < q →
  ∃ (A : R7.Level q) (J : Incident q), ∀ h : ℕ, 0 < h → values A J h

theorem above_iff (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) :
    AboveOne ↔ Same := by
  rw [E20.same_iff u v s g]
  constructor
  · intro w q hq _ pos
    obtain ⟨A,J,p⟩ := w q pos
    exact ⟨A,fun h hh => (exact_at u g A J hh).mp (p h hh)⟩
  · intro w q hq pos
    let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
    let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
    obtain ⟨A,p⟩ := w q pos
    exact ⟨A,A.J,fun h hh => (exact_at u g A A.J hh).mpr (p h hh)⟩

theorem joint (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) (w : AboveOne) :
    Common23 := system23 u v s g ((above_iff u v s g).mp w)

#print axioms exact_at
#print axioms above_iff
#print axioms joint
end SamePage


end R8
end GoldbachBelowTwo.Hydra051.Independent
