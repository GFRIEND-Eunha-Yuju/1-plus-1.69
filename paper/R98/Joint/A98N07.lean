import Gap97

/-! Exact cancellation of one-sided payments in the symmetric test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A98N07
open Finset Real
open A97N07 (charge price boundary cost room fringe reserve elsewhere missing)
open A96N07 (collisions rim)
open Narrow96 (paperCut paperVol)
open A95N02 (far)
variable {N : ℕ} {t w : ℝ}

def window (N : ℕ) (t w : ℝ) := charge N t + (fringe N t).card - price N t w
def oldFar (N : ℕ) := 2.086594208447980416829120357660792 * H N -
  ((far N).card + B95N09.refund N + Full96.savedCredit N)
def newFar (N : ℕ) := 2.086567759589232816427130357660792 * H N - Gap97.credit N
def loss (N : ℕ) (t : ℝ) := boundary N - (fringe N t).card +
  (0.0000000000005377845 * H N - ((rim N).card + ((B95N07.unused N).card:ℝ)))

theorem cancellation (hn : threshold ≤ N) (ht : t ≤ 0.41175) (w : ℝ) :
    2 * (cost N t - room N t w) = window N t w + oldFar N + loss N t := by
  have h := congrArg (Nat.cast (R:=ℝ)) (A97N07.nonreflection hn ht)
  push_cast at h
  unfold window oldFar loss room reserve
  linarith only [h,A97N07.symmetric_split hn ht]

theorem loss_pos (hn : threshold ≤ N) (he : Even N) (ht : t ≤ Refined95.cut) :
    0 < loss N t :=
  add_pos (sub_pos.mpr (A97N07.boundary_pos hn he ht))
    (sub_pos.mpr (A96N07.rim_cost hn he))

theorem dominated (hn : threshold ≤ N) (he : Even N) (ht : t ≤ Refined95.cut) (w : ℝ) :
    min (window N t w) (oldFar N) < cost N t - room N t w := by
  have h := cancellation hn (ht.trans (by norm_num [Refined95.cut])) w
  linarith only [h,loss_pos hn he ht,min_le_left (window N t w) (oldFar N),
    min_le_right (window N t w) (oldFar N)]

/-- Without the discarded average, the exact improvement is visible. -/
def best (N : ℕ) := min (min (Gap97.fee N) (window N paperCut paperVol))
  (min (oldFar N) (newFar N))

theorem best_eq (hn : threshold ≤ N) (he : Even N) :
    best N = min (Gap97.deficit N) (oldFar N) := by
  have h := dominated hn he (by norm_num [paperCut,Refined95.cut] :
    paperCut ≤ Refined95.cut) paperVol
  let f := Gap97.fee N
  let u := window N paperCut paperVol
  let s := cost N paperCut - room N paperCut paperVol
  let v := oldFar N
  let r := newFar N
  change min (min f u) (min v r) = min (min (min f (min u s)) r) v
  have hf : best N ≤ f := (min_le_left _ _).trans (min_le_left _ _)
  have hu : best N ≤ u := (min_le_left _ _).trans (min_le_right _ _)
  have hv : best N ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hr : best N ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hs : best N ≤ s := (le_min hu hv).trans h.le
  apply le_antisymm
  · exact le_min (le_min (le_min hf (le_min hu hs)) hr) hv
  exact le_min
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_min le_rfl (min_le_left _ _))))
    (le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _)))

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - best N < (D b170 N:ℝ) := by
  rw [best_eq hn he,sub_lt_comm,lt_min_iff]
  refine ⟨sub_lt_comm.mp (Gap97.combined hn he),?_⟩
  unfold oldFar
  linarith only [Full96.far_margin hn he]

#print axioms cancellation
#print axioms dominated
#print axioms best_eq
#print axioms margin

/-- A near-extremal deficit forces a large actual symmetric overlap.
Keep the imbalance of the two budgets, including all their individual credits. -/
def saved (N : ℕ) : ℝ := A97N01.credit N + A97N11.increment N + B95N09.refund N +
  Score97.savedCredit N + (collisions N).card + (B95N07.unused N).card

theorem overlap (hn : threshold ≤ N) (he : Even N) :
    Gap97.deficit N + (saved N + |Gap97.fee N - newFar N|)/2 <
      ((A96N07.front (B95N17.actual N)).card:ℝ) + 0.607177828532 * H N := by
  have hp := congrArg (Nat.cast (R:=ℝ)) (A96N07.partition hn)
  push_cast at hp
  have hf : Gap97.deficit N ≤ Gap97.fee N :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hg : Gap97.deficit N ≤ newFar N := min_le_right _ _
  have hh : 2 * Gap97.deficit N + |Gap97.fee N - newFar N| ≤
      Gap97.fee N + newFar N := by
    rw [abs_eq_max_neg,add_max,max_le_iff]
    constructor <;> linarith only [hf,hg]
  unfold Gap97.fee newFar Gap97.credit at hh ⊢
  unfold saved
  have hl := A97N01.limit_floor hn he
  unfold A97N01.budget at hl
  linarith only [hp,hh,hl,A96N07.rim_cost hn he,P13.hpos (above hn)]

#print axioms overlap
end Article169.A98N07
