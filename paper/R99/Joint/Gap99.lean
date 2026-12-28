import A99N03
import A99N13
import Power99

/-! Two analytic routes and the exact pointwise shortfall. They can be
used at different even numbers. None of the criteria is discharged here. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace Article169.Gap99
open Real Finset Sift Charge55 Angle Tables Pricing
open A99N13 (gain diagonal fees)
open Boundary99 (best)
open Gap98 (rest)
variable {N : ℕ}

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    65.495297844795855817 * H N + A98N14.returned N + gain N <
      18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  have hs := A99N03.signed_full hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold gain A98N14.returned diagonal A94N09.scale
  rw [P01.split b170,Nat.cast_add]
  linarith only [h,ht,fees hn he,hs,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def ranks (N : ℕ) := (Rows93.ranks N -
  (14.133632581815208456 * H N + A98N14.credit N + gain N)) / 18

theorem rank_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - ranks N < (D b170 N:ℝ) := by
  have h := pooled hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold ranks A98N14.credit
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (13.078370235976527824715195143899014414248 * H N + A98N14.credit N + gain N -
      A99N13.tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := rank_margin hn he
  rw [ranks,A99N13.rank_eq] at h
  linarith only [h]

def atCuts (N : ℕ) := (3439258/10^12 + 1.001e-220) * H N -
    (best N + A95N19.exclusions N + (A93N10.hits N).card + (A95N18.supplement N).card)

def atRest (N : ℕ) := (3439258/10^12 + 1e-98 + 1.101e-219) * H N -
    (rest N + (A93N10.hits N).card + (A95N18.supplement N).card)

def deficit (N : ℕ) :=
  min (Gap98.deficit N) (min (ranks N) (min (atCuts N) (atRest N)))

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨sub_lt_comm.mp (Gap98.combined hn he),sub_lt_comm.mp (rank_margin hn he),?_,?_⟩
  · unfold atCuts
    linarith only [Power99.boundary hn he]
  · unfold atRest
    linarith only [Power99.rest hn he]

theorem measured (hn : threshold ≤ N) (he : Even N) :
    deficit N + A98N12.recovered N ≤
      (3439258/10^12 + 1e-98 + 1.101e-219) * H N := by
  have h : deficit N ≤ atRest N :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [atRest,← Gap98.split] at h
  linarith only [h]

theorem positive_of_best (hn : threshold ≤ N) (he : Even N)
    (h : 1.001e-220 * H N ≤ best N) : 0 < D b170 N := by
  have hx : 0 ≤ A95N19.exclusions N := by unfold A95N19.exclusions; positivity
  exact Nat.cast_pos (α:=ℝ) |>.mp (by
    linarith only [Power99.boundary hn he,h,hx,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
      Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card])

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

theorem article_of_best
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      (3439258/10^12 + 1.001e-220) * H N ≤ best N) : Statement312 := by
  intro N he hn
  have hx : 0 ≤ A95N19.exclusions N := by unfold A95N19.exclusions; positivity
  linarith only [Power99.boundary hn he,h N he hn,hx,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms pooled
#print axioms rank3
#print axioms combined
#print axioms positive_of_best
#print axioms article
#print axioms article_of_best
end Article169.Gap99
