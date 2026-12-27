import Support77

/-! A lower bound after the high-rank terms have been paid.
The supports of the two remaining counts are disjoint. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Reduced77
open Finset Sift Charge55 Support77 Filter
variable {N : ℕ}

theorem off_nonneg (N : ℕ) : 0 ≤ A77N09.gain N := by
  unfold A77N09.gain
  exact le_max_of_le_left (by positivity)

def target (N : ℕ) := (primes N).filter fun p ↦ Fits b170 (N-p)
def other (N : ℕ) := target N \ Band59.short N

theorem disjoint (hn : threshold ≤ N) : Disjoint (target N) (left N) := by
  refine disjoint_left.mpr fun p hp hu ↦ ?_
  have h := (geometry hn hu).2.2.1
  rcases (mem_filter.mp hp).2 with hpr|⟨r,q,hr,hq,ho,he,_⟩
  · exact h (Or.inl hpr)
  exact h (Or.inr ⟨r,q,hr,hq,ho,he⟩)

open private Article169.Clip76.paid from Union76
theorem split (hn : threshold ≤ N) :
    (D b170 N:ℝ) = ((other N).card:ℝ) + (Band59.short N).card := by
  have hs : Band59.short N ⊆ target N := fun _ hp ↦ Article169.Clip76.paid hn hp
  have h : (target N).card = (other N).card + (Band59.short N).card := by
    rw [other,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]
  exact_mod_cast h

theorem without_first (hn : threshold ≤ N) (he : Even N) :
    5.30194265514479420 * H N + 5.33397277596680 * (H N / Real.log N) -
      12.849 * totalErr N - (500/89) * charge N - (OffDiagonal.count N:ℝ) <
        ((other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [split hn,Unified77.book hn,Surplus77.lower hn he,R71A10.explicit_sharp hn he,
    separate hn,cube_upper hn he,ht,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def cost (N : ℕ) := Short76.cost N + (500/89) * charge N

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.94498149744220254 * H N + 5.963748024437799 * (H N / Real.log N) -
      42.364 * totalErr N - cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold cost
  linarith only [h,separate hn,cube_upper hn he,ht,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.04850424645942489 * H N + 5.33397277596680 * (H N / Real.log N) -
      (500/89) * charge N + A77N09.gain N < ((other N).card:ℝ) ∧
    0.69154308875683323 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  have hp := P13.hpos (above hn)
  exact ⟨by linarith only [without_first hn he,hd he,Band55.small_error hn hb,hp],
    by linarith only [count hn he,hd he,Band55.small_error hn hb,hp]⟩

theorem support : ∀ᶠ N : ℕ in atTop, Even N →
    0.04850424645942489 * H N + A77N09.gain N <
      (((other N ∪ left N).card):ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,eventual] with N hn h he
  have hs : Disjoint (other N) (left N) := (disjoint hn).mono_left sdiff_subset
  rw [card_union_of_disjoint hs,Nat.cast_add]
  linarith only [(h he).1,charge_upper hn,div_nonneg (P13.hpos (above hn)).le
    (Real.log_natCast_nonneg N)]

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.04850080720142489 * H N + A77N09.gain N < (500/89) * charge N ∧
    0.69153964949883323 * H N + A77N09.gain N < cost N := by
  filter_upwards [eventually_ge_atTop threshold,eventual] with N hn h he hd
  have hr := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  exact ⟨by linarith only [(h he).1,hd,split hn,hr,Nat.cast_nonneg (α:=ℝ) (Band59.short N).card],
    by linarith only [(h he).2,hd,hr]⟩

#print axioms support
#print axioms obstruction
end Article169.Reduced77
