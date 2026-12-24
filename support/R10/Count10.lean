import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Resolution
open Module
open scoped InnerProductSpace

variable {ι : Type} {e : ι → ℝ}
def Law (e : ι → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℝ => (Nat.card {i : ι // e i ≤ x} : ℝ) / x) atTop (𝓝 c)

theorem finite (w : Law e) (r : ℝ) : {i | e i ≤ r}.Finite := by
  obtain ⟨c,hc,t⟩ := w
  obtain ⟨x,hx,hr⟩ := ((t.eventually (lt_mem_nhds hc)).and (eventually_ge_atTop r)).exists
  have nz : Nat.card {i : ι // e i ≤ x} ≠ 0 := by
    intro h
    simp [h] at hx
  have hf : {i | e i ≤ x}.Finite := Nat.finite_of_card_ne_zero nz
  exact hf.subset (fun _ h => le_trans h hr)

theorem infinite (w : Law e) : Infinite ι := by
  obtain ⟨c,hc,t⟩ := w
  constructor
  intro hfin
  have z : Tendsto (fun x : ℝ => (Nat.card ι : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨x,⟨h1,h2⟩,hx⟩ := (((t.eventually (lt_mem_nhds (half_lt_self hc))).and
    (z.eventually (gt_mem_nhds (half_pos hc)))).and (eventually_gt_atTop (0:ℝ))).exists
  have small : Nat.card {i : ι // e i ≤ x} ≤ Nat.card ι :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact (lt_irrefl (c/2)) ((h1.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast small) hx.le)).trans h2)

theorem reindexed (w : Law e) (p : ℕ ≃ ι) : Spatial.Weyl (e ∘ p) := by
  let A (x : ℝ) := {n | e (p n) ≤ x}
  have F (x : ℝ) : (A x).Finite :=
    (finite w x).preimage p.injective.injOn
  obtain ⟨c,hc,t⟩ := w
  refine ⟨c,hc,fun x => (F x).toFinset,fun x i => Set.Finite.mem_toFinset _,?_⟩
  refine t.congr' (Eventually.of_forall fun x => ?_)
  have a : (F x).toFinset.card = Nat.card {i : ι // e i ≤ x} := by
    have b : (F x).toFinset.card = Nat.card (A x) := by
      let := (F x).fintype
      rw [Nat.card_eq_fintype_card, Set.toFinite_toFinset,Set.toFinset_card]
    rw [b]
    exact Nat.card_congr (p.subtypeEquiv (fun _ => Iff.rfl))
  dsimp only
  rw [a]
#print axioms finite
#print axioms infinite
#print axioms reindexed
end Resolution
end R10
end GoldbachBelowTwo.Hydra051.Independent
