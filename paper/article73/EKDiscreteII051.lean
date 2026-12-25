import EKBare051
/-! Mixed Maaß mass at a fixed left column and *another positive column at
infinity*. Transfer is blockwise, including all exceptional and central rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3800000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate
open Finset Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
variable {T F : Maa} {H K : HolData} {h l z : ℕ} {A B : ℕ → ℝ → ℂ}

def discII (U : Maa) (s : Finset ℕ) (h l : ℕ) (w : ℝ → ℂ) :=
  ∑ i ∈ s, pair U h 1 l i * w (U.ev i)

theorem discII_eq {s t : Finset ℕ} (hz : 0 < z) (cmp : Windows T F h A B)
    (hh : 0 < h) (hl : 0 < l) (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (P : ℝ → Prop) (hs : ∀ i, i ∈ s ↔ P (T.ev i)) (ht : ∀ i, i ∈ t ↔ P (F.ev i))
    (w : ℝ → ℂ) : discII T s h l w = discII F t h l w := by
  have bt := row_posPower et cmp.table_pos ct
  have bf := row_posPower (z:=z) ef base.pos (fun i => ⟨_,base.cusp i⟩)
  let D := s.image T.ev ∪ t.image F.ev
  have a : ∀ i ∈ s, T.ev i ∈ D := fun _ hi => mem_union_left _ (mem_image_of_mem _ hi)
  have d : ∀ i ∈ t, F.ev i ∈ D := fun _ hi => mem_union_right _ (mem_image_of_mem _ hi)
  unfold discII
  rw [← sum_fiberwise_of_maps_to a, ← sum_fiberwise_of_maps_to d]
  refine sum_congr rfl fun x hx => ?_
  have hp := holds_of_mem hs ht hx
  have hsx := full_mFibre hs hp
  have htx := full_mFibre ht hp
  have hx' := cmp.pos_of_mem hx
  have sep := separation_of_rows hz hx' hsx htx et ef (fun i _ => ct i)
    (fun i _ => ⟨_,base.cusp i⟩) (fun i _ => bt i) (fun i _ => bf i)
  have hpair := pair_of_expansion EKLimit.compact_approx cmp hh hx' hsx htx et ef sep et ef
    (show (l:ℤ) ≠ 0 by omega)
  have aux (U : Maa) (S : Finset ℕ) :
      (∑ i ∈ mFibre U S x, pair U h 1 l i * w (U.ev i)) =
        (∑ i ∈ mFibre U S x, pair U h 1 l i) * w x := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  exact (aux T s).trans ((congrArg (· * w x) hpair).trans (aux F t).symm)

theorem discII_cap (hz : 0 < z) (cmp : Windows T F h A B) (hh : 0 < h) (hl : 0 < l)
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete) (R : ℝ) (w : ℝ → ℂ) :
    discII T (mc17 dt R) h l w = discII F (mc17 base.discrete R) h l w :=
  discII_eq hz cmp hh hl et ef ct base (fun y => y ≤ 1/4 + R^2)
    (mem_mc17_table dt R) (mem_mc17_table base.discrete R) w

#print axioms discII_cap
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
