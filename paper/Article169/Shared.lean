import Article169.M69
import Article169.Removed

/-! The high points and the angular support use disjoint parts of
the one ordinary survivor set. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Shared
open Finset Angle
variable {N : ℕ}

theorem apart (N : ℕ) : Disjoint (live N) (Cut.dead N) := by
  refine disjoint_left.mpr fun p hp hh => ?_
  obtain ⟨r,q,hr,hq,hle,hm,_⟩ := (mem_filter.mp hh).2
  exact (mem_filter.mp hp).2.2 (Or.inr ⟨r,q,hr,hq,hle,hm⟩)

theorem union_le (hn : threshold ≤ N) :
    (live N).card + (Cut.dead N).card ≤ (V20.survivors N).card := by
  rw [← card_union_of_disjoint (apart N)]
  apply card_le_card
  refine union_subset ?_ ?_
  · rw [R55.survivors_eq hn]
    exact R55.live_subset hn
  intro p hp
  obtain ⟨hu,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu,Q13.high_rough N _ (tower_facts.2.1.trans hn) hh⟩

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Five.total N + 74.0377358 * (OffDiagonal.count N:ℝ) ≤ 12587 * H N := by
  have h : ((live N).card:ℝ) + (Cut.dead N).card ≤ (V20.survivors N).card := by
    exact_mod_cast union_le hn
  have h' : (OffDiagonal.count N:ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [h,h',R56.highB_le hn,M69.total_le_live N,Counts.survivors hn he,
    P13.hpos (above hn)]

theorem angle (hn : threshold ≤ N) (he : Even N) :
    0 ≤ Five.total N ∧ Five.total N ≤ 12587 * H N :=
  ⟨M69.total_nonneg N,by linarith only [joint hn he,Nat.cast_nonneg (α:=ℝ) (OffDiagonal.count N)]⟩

end Article169.Shared
