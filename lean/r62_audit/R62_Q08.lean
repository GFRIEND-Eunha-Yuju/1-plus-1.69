import Base61
import Route59.Window59

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.R62Q08
open Finset Anchor57 Base57 Base58 Base59 Base60 Single58 BQ19

variable {N p : ℕ}

def active34 (N : ℕ) : Finset ℕ :=
  Base59.active N 3 ∪ Base59.active N 4

theorem active34_disjoint (N : ℕ) :
    Disjoint (Base59.active N 3) (Base59.active N 4) := by
  refine disjoint_left.mpr ?_
  intro p hp3 hp4
  have h3 := (mem_filter.mp hp3).2
  have h4 := (mem_filter.mp hp4).2
  omega

theorem active34_subset_once {N p : ℕ} (hp : p ∈ active34 N) :
    p ∈ Single58.once N := by
  rcases mem_union.mp hp with hp | hp
  · exact (mem_filter.mp hp).1
  · exact (mem_filter.mp hp).1

theorem once_subset_single (N : ℕ) :
    Single58.once N ⊆ Base59.single N := by
  intro p hp
  have hremoved : p ∈ Base58.removed N := (mem_filter.mp hp).1
  have hhot : p ∈ Base58.hot N := (mem_filter.mp hremoved).1
  have hclean : p ∈ Base57.clean N := (mem_filter.mp hhot).1
  have hone : (start N p).card = 1 := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨hclean, hone⟩

theorem active34_subset_single (N : ℕ) :
    active34 N ⊆ Base59.single N :=
  fun _ hp => once_subset_single N (active34_subset_once hp)

theorem active34_card_le_single (N : ℕ) :
    ((active34 N).card : ℝ) ≤ ((Base59.single N).card : ℝ) := by
  exact_mod_cast card_le_card (active34_subset_single N)

theorem active34_card_upper
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((active34 N).card : ℝ) < 2.0692325365 * H N := by
  exact (active34_card_le_single N).trans_lt (Window59.upper hn he hb)

theorem active34_card_eq
    (N : ℕ) :
    ((active34 N).card : ℝ) =
      ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) := by
  unfold active34
  rw [card_union_of_disjoint (active34_disjoint N)]
  norm_num

theorem existing_chain
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) <
      2.0692325365 * H N := by
  rw [← active34_card_eq N]
  exact active34_card_upper hn he hb

theorem support_card_r62 (hn : threshold ≤ N) :
    ((BQ19.positive N).card : ℝ) =
      ((Band59.short N).card : ℝ) + ((active34 N).card : ℝ) := by
  have h := BQ19.support_card hn
  rw [active34_card_eq N]
  simpa [add_assoc] using h

theorem short_count_of_active_bound
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hactive : ((active34 N).card : ℝ) ≤ 0.58584621191 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (Band59.short N).card := by
  have hc := Pool60.candidates hn he hb
  have hs := support_card_r62 hn
  linarith only [hc, hs, hactive, P13.hpos (above hn)]

/-- The existing once/single chain gives only the 2.069... coefficient. -/
theorem numerical_gap :
    ¬ (∀ x h : ℝ, 0 ≤ h →
        x ≤ 2.0692325365 * h →
        x ≤ 0.58584621191 * h) := by
  intro h
  have hx := h 1 1 (by norm_num) (by norm_num)
  norm_num at hx

end Article169.R62Q08
