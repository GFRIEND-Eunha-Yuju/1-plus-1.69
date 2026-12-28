import A98N02
import A98N12
import A98N14
import Score98

/-! Uniform criteria at the exact exponent. The numerical cap includes the
requested count coefficient itself. The smaller threshold below suffices
only for positivity. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace Article169.Gap98
open Finset Real
open A98N12 (recovered cap)
variable {N : ℕ}

def rankFee (N : ℕ) :=
  (A98N03.excess N + 18 * (OffDiagonal.count N:ℝ) -
    14.885145401602220620 * H N - A98N03.earned N) / 18

def direct (N : ℕ) := (B b170 N:ℝ) - Score98.savedCredit N - 0.76685471492946981460272 * H N
def cut (N : ℕ) := ((A97N02.core N 0.18 0.4).card:ℝ) - A98N02.limit N
def deficit (N : ℕ) :=
  min (min (Gap97.deficit N) (A98N14.gap N)) (min (rankFee N) (min (direct N) (cut N)))

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨⟨sub_lt_comm.mp (Gap97.combined hn he),sub_lt_comm.mp (A98N14.margin hn he)⟩,?_,?_,?_⟩
  · unfold rankFee
    linarith only [A98N03.joint hn he]
  · have h := Score98.chen hn he
    rw [P01.split b170,Nat.cast_add] at h
    unfold direct
    linarith only [h]
  · unfold cut
    linarith only [A98N02.final_margin hn he]

theorem improves (N : ℕ) : deficit N ≤ Gap97.deficit N :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- Remove the two explicit counts of successful prime rows from the
credit test. The remaining expression still needs an analytic estimate. -/
def rest (N : ℕ) :=
  ((B95N17.bad N).card:ℝ) + A96N11.supplement N + A95N19.exclusions N +
    A97N12.clipped N + A97N11.gain N

theorem split (N : ℕ) :
    recovered N = rest N + (A93N10.hits N).card + (A95N18.supplement N).card := by
  unfold recovered A97N12.unspent rest
  ring

theorem rest_pos (hn : threshold ≤ N) (he : Even N) : 0 < rest N := by
  have h0 : 0 ≤ A96N17.clip N := by
    unfold A96N17.clip
    exact add_nonneg (A96N17.kept_nn _ _ _)
      (div_nonneg (add_nonneg (A96N17.kept_nn _ _ _) (A96N17.kept_nn _ _ _)) (by norm_num))
  have h1 := h0.trans (A97N12.clip_le N)
  have h2 := A96N11.supplement_nn N
  have h3 := A97N11.gain_pos hn he
  unfold rest A95N19.exclusions
  positivity

theorem measured (hn : threshold ≤ N) (he : Even N) :
    deficit N + recovered N < 0.000003439258000000000000006861417356 * H N :=
  (add_le_add (improves N) le_rfl).trans_lt (A98N12.joint_gap hn he).1

theorem near_zero (hn : threshold ≤ N) (he : Even N) :
    rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 6.861417356e-27 * H N := by
  rw [← split]
  linarith only [measured hn he,combined hn he]

theorem zero_cap (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    0 < rest N ∧ rest N < 6.861417356e-27 * H N := by
  have h := near_zero hn he
  rw [hz,Nat.cast_zero] at h
  refine ⟨rest_pos hn he, ?_⟩
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem positive_of_rest (hn : threshold ≤ N) (he : Even N)
    (h : 6.861417356e-27 * H N ≤ rest N) : 0 < D b170 N :=
  Nat.pos_of_ne_zero fun hz => (not_lt.mpr h) (zero_cap hn he hz).2

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

theorem article_of_rest
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      0.000003439258000000000000006861417356 * H N ≤ rest N) : Statement312 := by
  apply article
  intro N he hn
  have hm := measured hn he
  rw [split] at hm
  linarith only [h N he hn,hm,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms combined
#print axioms near_zero
#print axioms zero_cap
#print axioms article
#print axioms article_of_rest
end Article169.Gap98
