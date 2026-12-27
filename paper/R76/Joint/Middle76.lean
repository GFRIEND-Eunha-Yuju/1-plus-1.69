import Fusion76
import B76N03
import B76N05
import B76N08

/-! Remove the full left range through 0.216 and the top corner.
The remaining base and the ordered prime pairs must be priced jointly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Middle76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter

def region (N : ℕ) := (R70A01.panel N).filter fun z ↦
  ¬ V04.size N z.2 < 0.216 ∧ R70A01.level N z < 0.55249

def charge (N : ℕ) :=
  B76N08.outside N + (∑ z ∈ region N, Panel74.residue N z * BP03.orderedActual N z) -
    Rank75.credit N - 0.10597 * Next75A15.singlePairs N - Next75A01.missed N 0.1345 -
    A76N11.missed N true - B76N03.missed N - B76N08.missed N

def error : ℝ := 104/283 + 4111/4528 + 1227/566

theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ charge N + 0.463447185916951 * H N + error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost charge error
  linarith only [h,hx,Next75A01.joint_saved hn he,B76N03.combined_upper hn he,
    B76N08.joint_upper hn he,B76N05.corner hn he]

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.16531632485424810 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + error) * totalErr N - charge N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Fusion76.short hn he,reduce hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ b : ℝ, Band59.index ≤ b →
    0.16531632485424809 * H N - charge N < (D b N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he b hu
  have hp := P13.hpos (above hn)
  have h := count hn he hu
  unfold error at h
  linarith only [hp,h,Band55.small_error hn hb,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms eventual
end Article169.Middle76
