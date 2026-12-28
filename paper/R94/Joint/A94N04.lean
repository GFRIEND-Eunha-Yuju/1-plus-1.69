import A93N04
import Overlap93

/-! Transfer mixed pairs and incidences to the actual lift in Best93.credit.
The lift of rows outside the marked bands is kept separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A94N04
open Finset Real Charge55 Anchor57
open BQ16 (countAt)
open Base60 (b)
open A81N07 (u hits)
open Unified77 (free)
open A92N06.Extra (more)
open Union92 (liftAt liftSum)
open A88N02 (mixedPairs)
open B89N08 (lateMarks smallMarks)
open A92N04 (spare recovered)
open B90N04 (discount slack)
open Close86 (gap)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B89N08.first_le Article169.B89N08.last_le from B89N08
open private Article169.A90N04.one_value from A90N04
variable {N p : ℕ}

def book (N : ℕ) := Ledger90.receipts N + discount N + slack N

/-- Count only the six indicated bands, even if more are present. -/
def depth (N p : ℕ) := b N p + u N p + (lateMarks N p).card - 2
def volume (N : ℕ) := ∑ p ∈ free N, (depth N p : ℝ)

theorem lift_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    18 * (depth N p:ℝ) ≤ liftAt N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz : (start N p).card = 0 := (mem_filter.mp hf).2
  have hv : b N p + u N p + (lateMarks N p).card ≤ more N p := by
    have hl := Article169.B89N08.last_le hn p
    rw [Article169.BQ16.side_eq hs,u,more]
    norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
    omega
  rw [liftAt,A92N08.liftUnits,ite_eq_left hz]
  unfold depth
  exact_mod_cast Nat.mul_le_mul_left 18 (Nat.sub_le_sub_right hv 2)

theorem lift (hn : threshold ≤ N) : 18 * volume N ≤ liftSum N := by
  have hs : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  rw [volume,mul_sum]
  exact (sum_le_sum fun _ hp ↦ lift_row hn hp).trans
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _)

/-- A family of caps on the mixed second moment with two incidence terms. -/
def Valid (s t d r c : ℕ) : Prop :=
  ∀ k ∈ range 10, ∀ v ∈ range 8, ∀ l ∈ range 6,
    1050*k + 1345*v + 1667*l ≤ 10000 → ¬ (k = 1 ∧ v+l = 1) →
    s * (6*(k*v) + k*l) + 6*t*(if 1 ≤ v then k.choose 2 else 0) ≤
      6*d*(k+v+l-2) + 6*r*(if 1 ≤ v then k.choose 2 else 0) + 6*c*k.choose 3

private theorem hybrid : Valid 4 7 15 0 4 := by unfold Valid; decide +kernel
private theorem sharp : Valid 12 3 35 0 0 := by unfold Valid; decide +kernel
private theorem wide : Valid 0 1 4 0 0 := by unfold Valid; decide +kernel

private theorem upper : Valid 98 57 340 0 0 := by unfold Valid; decide +kernel
private theorem lower : Valid 3 0 7 1 0 := by unfold Valid; decide +kernel
private theorem edge : Valid 1 0 2 1 0 := by unfold Valid; decide +kernel

open private Article169.A93N04.basic from A93N04
open C86N03 (single)
variable {s t d r c : ℕ}

/-- The two exceptional configurations have no depth. Their two
incidences are paid from the *same* spare, before summing. -/
private theorem exceptional (hn : threshold ≤ N) (hf : p ∈ free N)
    (hk : b N p = 1) (hv : u N p + (lateMarks N p).card = 1) :
    0.05604 * hits N p + 0.00934 * B89N08.cross N p +
      0.0115 * (countAt N p 2).choose 3 ≤ spare N p := by
  have hh : A90N04.cheap N p = 0 := by
    refine ite_eq_right fun h => ?_
    have := (C86N03.single_shape h.1).2
    omega
  have hpay : (if p ∈ single N then A85N11.adjusted N p else 0) ≤
      C86N02.row N p + max (-C86N02.row N p) 0 := by
    split
    · next hp => rw [Article169.A90N04.one_value hn hp]; exact le_add_of_nonneg_right (le_max_right _ _)
    linarith only [le_max_left (-C86N02.row N p) 0]
  have hw : 0 ≤ if p ∈ single N then A90N04.Ordered.excess N p else 0 := by
    split
    · exact le_max_right _ _
    exact le_rfl
  have hx : B89N08.cross N p ≤ ((lateMarks N p).card:ℝ) := by
    have h := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    rw [hk] at h
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast h)
  have he : (u N p:ℝ) + (lateMarks N p).card = 1 := by exact_mod_cast hv
  rw [spare,hh,ite_eq_right (by omega : b N p ≠ 0)]
  simp only [C86N02.row,hits,A90N04.tariff,hk,Nat.cast_one,one_mul,
    Nat.choose_eq_zero_of_lt (by decide : 1 < 2),Nat.choose_eq_zero_of_lt (by decide : 1 < 3),
    Nat.cast_zero,mul_zero] at hpay ⊢
  linarith only [hpay,hw,hx,he,B89N08.late_floor hn hf,Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card]

private theorem residual (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.0115 * (countAt N p 2).choose 3 ≤ spare N p := by
  have h := A93N04.row Article169.A93N04.basic hn hf
  push_cast at h
  linarith only [h,show 0 ≤ B89N08.cross N p by unfold B89N08.cross; positivity]

theorem row (hc : Valid s t d r c) (hn : threshold ≤ N) (hf : p ∈ free N) :
    (s:ℝ) * (0.05604 * hits N p + 0.00934 * B89N08.cross N p +
      0.0115 * (countAt N p 2).choose 3) +
      0.05604 * t * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) ≤
    0.05604 * d * depth N p +
      0.05604 * r * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) +
      0.05604 * c * (b N p).choose 3 + (s:ℝ) * spare N p := by
  by_cases he : b N p = 1 ∧ u N p + (lateMarks N p).card = 1
  · have hz : (b N p).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz,Nat.cast_zero,ite_self,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (exceptional hn hf he.1 he.2)
      (Nat.cast_nonneg s)).trans (le_add_of_nonneg_left (by positivity))
  have hfz := B89N08.feasible hn hf
  have h := hc (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
    (lateMarks N p).card (mem_range.mpr (by omega)) hfz he
  have hi := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hi
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1))
    (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card)) (Nat.cast_nonneg (α:=ℝ) s)
  unfold hits B89N08.cross depth
  linarith only [hi,hx,mul_le_mul_of_nonneg_left (residual hn hf) (Nat.cast_nonneg (α:=ℝ) s)]

def cube (N : ℕ) := Fine66.cube N 2
def extCube (N : ℕ) := B89N19.cubes N (C86N19.outside N)

theorem aggregate (hc : Valid s t d r c) (hn : threshold ≤ N) (he : Even N) :
    (s:ℝ) * (0.05604 * (0.152809892999 * H N) + 0.00934 * (0.00694599 * H N) +
      0.0115 * cube N) + 0.05604 * t * mixedPairs N ≤
      0.05604 * d * volume N + 0.05604 * r * mixedPairs N +
      0.05604 * c * (∑ p ∈ free N, ((b N p).choose 3:ℝ)) + (s:ℝ) * (recovered N + 0.0115 * extCube N) := by
  have h := sum_le_sum (s:=free N) fun _ hp ↦ row hc hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at h
  have hs : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hcu : extCube N + (∑ p ∈ free N, ((countAt N p 2).choose 3:ℝ)) = cube N :=
    sum_sdiff (f:=fun p => ((countAt N p 2).choose 3:ℝ)) hs
  have hs' := Nat.cast_nonneg (α:=ℝ) s
  unfold mixedPairs volume recovered
  linarith only [h,congrArg (fun z : ℝ => (s:ℝ)*z) hcu,
    mul_le_mul_of_nonneg_left (B90N14.incidence hn he) hs',
    mul_le_mul_of_nonneg_left (B89N08.collected_lower hn he) hs']


/-- The observed part of the ledger that cannot be paid without extra
factors. Its sign is unrestricted. -/
def pressure (N : ℕ) :=
  (book N - 0.49297440408668288925 * H N + 0.0115 * cube N - 0.178 * gap N) * 25000 / 1401

theorem paid (hn : threshold ≤ N) (he : Even N) :
    0.05604 * pressure N + recovered N + 0.0115 * extCube N <
      0.05604 * (0.152809892999 * H N) + 0.00934 * (0.00694599 * H N) +
      0.0115 * cube N := by
  unfold pressure book extCube
  linarith only [A93N04.enhanced hn he]

/-- All four supporting lines of the finite incidence table; no sign
restriction on pressure or gap. -/
theorem envelope (hn : threshold ≤ N) (he : Even N) :
    mixedPairs N ≤ 4 * volume N ∧
    12 * pressure N + 3 * mixedPairs N < 35 * volume N ∧
    98 * pressure N + 57 * mixedPairs N < 340 * volume N ∧
    3 * pressure N < 7 * volume N + mixedPairs N ∧
    pressure N < 2 * volume N + mixedPairs N := by
  have h := paid hn he
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h₁ := aggregate wide hn he
    push_cast at h₁
    linarith only [h₁]
  · have h₁ := aggregate sharp hn he
    push_cast at h₁
    linarith only [h,h₁]
  · have h₁ := aggregate upper hn he
    push_cast at h₁
    linarith only [h,h₁]
  · have h₁ := aggregate lower hn he
    push_cast at h₁
    linarith only [h,h₁]
  · have h₁ := aggregate edge hn he
    push_cast at h₁
    linarith only [h,h₁]

theorem support (hn : threshold ≤ N) (he : Even N) : 3 * pressure N < 8 * volume N := by
  obtain ⟨_,hu,_,hl,_⟩ := envelope hn he
  linarith only [hu,hl]


/-- The contribution already in the earlier clean-row lower bound.
All other entries in the credit are nonnegative. -/
theorem credit (hn : threshold ≤ N) (he : Even N) :
    volume N / 2 + (2/3) * A78N17.plus00 N + B90N05.paid N A90N18.Y / 2 +
      (B90N16.spare N).card ≤ Best93.credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A93N20.wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ A93N20.tailGain N := A93N20.gain_nn _ _
  unfold Best93.credit Best93.reserve Best93.anchorCredit Best92.reserve
  linarith only [lift hn,hs,ht,A93N09.excess_nonneg hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,hx,hw,
    A92N05.credit_nn hn (E90N02.S N),A92N16.recovery_nn hn (B90N16.tailS N) (Tail90.tailT N)]

def other (N : ℕ) := (4/3) * A78N17.plus00 N + B90N05.paid N A90N18.Y +
  2 * (B90N16.spare N).card + 2 * (A93N10.hits N).card

/-- Both observed budgets exclude the contribution of the lift. -/
def euler (N : ℕ) := A90N09.Joint.mass N * (B90N09.box N).card -
  Overlap93.recovered N - other N - 1.53309853345504045393999999999999999998 * H N

def wave (N : ℕ) := (A90N09.Coupled.pairWave N 4 - 4 * B90N09.rank N 5 -
  A93N08.rebate N - Overlap93.rest N - 0.42554931644942322036 * H N) / 4 - other N

def room (N : ℕ) := min (euler N) (wave N)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    volume N < room N + 2 * gap N := by
  rw [room,min_add,lt_min_iff]
  constructor
  · unfold euler other Close86.gap
    linarith only [Overlap93.margin hn he,credit hn he]
  have h := Overlap93.wave hn he
  unfold Close93.fourth at h
  unfold wave other
  linarith only [h,credit hn he]

def cap (N : ℕ) (z : ℝ) := min (4*z)
  (min ((35*z - 12*pressure N)/3) ((340*z - 98*pressure N)/57))

def bottom (N : ℕ) (z : ℝ) := max (3*pressure N - 7*z) (pressure N - 2*z)

/-- The gap is retained here so the bounds hold for every even N in range. -/
theorem interval (hn : threshold ≤ N) (he : Even N) :
    bottom N (room N + 2 * gap N) < mixedPairs N ∧
    mixedPairs N < cap N (room N + 2 * gap N) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := envelope hn he
  have hz := combined hn he
  rw [bottom,cap,max_lt_iff,lt_min_iff,lt_min_iff]
  exact ⟨⟨by linarith only [hz,h₃],by linarith only [hz,h₄]⟩,
    by linarith only [hz,h₀],by linarith only [hz,h₁],by linarith only [hz,h₂]⟩

#print axioms interval


/-- The two small side multiplicities require actual spare. Larger
multiplicities are charged to the cubic moment at ratio 3/2. -/
private theorem cubic_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.05164 * (if 1 ≤ u N p then ((b N p).choose 2:ℝ) else 0) +
      0.0115 * (countAt N p 2).choose 3 ≤ spare N p + 0.07746 * (b N p).choose 3 := by
  have hr := residual hn hf
  have hc := Nat.cast_nonneg (α:=ℝ) ((b N p).choose 3)
  by_cases hu : 1 ≤ u N p
  · rw [ite_eq_left hu]
    have hfz := B89N08.feasible hn hf
    by_cases hk : 2 ≤ b N p ∧ b N p ≤ 3
    · have hs : p ∉ single N := fun h => by have := (C86N03.single_shape h).2; omega
      have hz : b N p ≠ 0 := by omega
      have hsmall : ((smallMarks N p).card:ℝ) ≤ 3 := by
        have := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
        exact_mod_cast (show (smallMarks N p).card ≤ 3 by omega)
      have hx : 0.037397 * B89N08.cross N p ≤ C86N02.latePay N p := by
        unfold B89N08.cross
        linarith only [B89N08.late_floor hn hf,mul_le_mul_of_nonneg_right hsmall
          (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card),Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card]
      have hy : -(0.178 * (1 - (u N p:ℝ) - ((b N p).choose 2:ℝ)) - C86N02.latePay N p -
          0.0115 * (countAt N p 2).choose 3) ≤ max (-C86N02.row N p) 0 :=
        le_max_left _ _
      have hv : 1 ≤ (u N p:ℝ) := by exact_mod_cast hu
      simp only [spare,A90N04.cheap,hs,false_and,ite_false,ite_eq_right hz,hits,A90N04.tariff]
      rcases (show b N p = 2 ∨ b N p = 3 by omega) with h|h <;>
        norm_num [h,Nat.choose] at hy ⊢ <;> linarith only [hy,hv,hx]
    have ht : ∀ k ∈ range 10, ¬ (2 ≤ k ∧ k ≤ 3) → 2 * k.choose 2 ≤ 3 * k.choose 3 := by
      decide +kernel
    have h := (Nat.cast_le (α:=ℝ)).mpr (ht (b N p) (mem_range.mpr (by omega)) hk)
    push_cast at h
    linarith only [hr,h]
  rw [ite_eq_right hu]
  linarith only [hr,hc]

theorem cubic (hn : threshold ≤ N) (he : Even N) :
    book N + 0.05164 * mixedPairs N + 0.0115 * cube N <
      0.50716585352294684925 * H N + 0.178 * gap N := by
  have h := sum_le_sum (s:=free N) fun _ hp ↦ cubic_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at h
  have hs : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hcu : B89N19.cubes N (C86N19.outside N) +
      (∑ p ∈ free N, ((countAt N p 2).choose 3:ℝ)) = cube N :=
    sum_sdiff (f:=fun p => ((countAt N p 2).choose 3:ℝ)) hs
  have hsub : (∑ p ∈ free N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _
  have he' := A93N04.enhanced hn he
  unfold recovered at he'
  unfold book mixedPairs
  linarith only [h,hcu,hsub,he',B90N14.cube hn he]

#print axioms cubic


/-- Mixed pairs have been eliminated. This inequality only uses the two
overlap observations and the original ledger, with the signed target gap. -/
theorem bridge (hn : threshold ≤ N) (he : Even N) :
    book N + 0.0115 * cube N <
      0.49297440408668288925 * H N + 0.14944 * room N + 0.47688 * gap N := by
  have h := support hn he
  unfold pressure at h
  linarith only [h,combined hn he]

/-- A different supporting plane charges the full third moment at most
once. This cuts the upper endpoint in the middle of the range. -/
theorem hybrid_cap (hn : threshold ≤ N) (he : Even N) :
    7 * mixedPairs N + 4 * pressure N <
      15 * (room N + 2 * gap N) + 0.2872764 * H N := by
  have h := aggregate hybrid hn he
  push_cast at h
  have hs : free N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (Support77.clean hn hp)).1
  have hsub : (∑ p ∈ free N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _
  linarith only [h,hsub,B90N14.cube hn he,paid hn he,combined hn he]

def lowerBound (N : ℕ) :=
  max (0.03049674 * H N + 0.05024 * cube N) (bottom N (room N))

def upperBound (N : ℕ) :=
  min (0.138765560088049 * H N - 0.22269558 * cube N)
    (min ((15 * room N + 0.2872764 * H N - 4 * pressure N)/7) (cap N (room N)))

/-- A failed target in the high branch must meet both caps on the
actual mixed set simultaneously, even if the overlap room is large. -/
theorem high_branch (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    book N < 0.5 * H N ∨
    (0.047012820619092 * H N + 0.07695396 * cube N < room N ∧
     lowerBound N < mixedPairs N ∧ mixedPairs N < upperBound N) := by
  rcases lt_or_ge 0 (gap N) with hg|hg
  · exact .inl (sub_pos.mp hg)
  right
  rcases lt_or_ge (book N) (0.5 * H N) with hb|hb
  · exact .inl hb
  right
  have hp := P13.hpos (above hn)
  have hc : 0 ≤ cube N := by
    unfold cube Fine66.cube
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hhi : 0.03049674 * H N + 0.05024 * cube N < mixedPairs N := by
    rcases A93N04.high_branch hn he with h|h|h
    · exact False.elim (hg.not_gt (sub_pos.mpr h))
    · exact False.elim (hb.not_gt h)
    exact h
  obtain ⟨hl,hu⟩ := interval hn he
  rw [bottom,max_lt_iff] at hl
  rw [cap,lt_min_iff,lt_min_iff] at hu
  rw [lowerBound,upperBound,bottom,cap,max_lt_iff,max_lt_iff,lt_min_iff,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨?_,⟨hhi,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · linarith only [bridge hn he,hb,hg,hp,hc]
  · linarith only [hl.1,hg]
  · linarith only [hl.2,hg]
  · linarith only [cubic hn he,hb,hg,hp,hc]
  · linarith only [hybrid_cap hn he,hg]
  · linarith only [hu.1,hg]
  · linarith only [hu.2.1,hg]
  · linarith only [hu.2.2,hg]

/-- Near the first surviving overlap budget, neither the old mixed
threshold nor the global cubic cap can be approached. -/
theorem narrow (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    book N < 0.5 * H N ∨ 0.0471 * H N < room N ∨
    (0.04640256495 * H N + 0.61563 * cube N < mixedPairs N ∧
     mixedPairs N + 0.82084 * cube N < 0.0480299134 * H N ∧
     cube N < 0.001132878 * H N) := by
  rcases lt_or_ge 0 (gap N) with hg|hg
  · exact .inl (sub_pos.mp hg)
  right
  rcases lt_or_ge (book N) (0.5 * H N) with hb|hb
  · exact .inl hb
  right
  rcases lt_or_ge (0.0471 * H N) (room N) with hz|hz
  · exact .inl hz
  right
  have hp := P13.hpos (above hn)
  have hc : 0 ≤ cube N := by
    unfold cube Fine66.cube
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  obtain ⟨_,h₁,_,h₂,_⟩ := envelope hn he
  unfold pressure at h₁ h₂
  refine ⟨?_,?_,?_⟩
  · linarith only [h₂,hb,hg,hz,hp,hc,combined hn he]
  · linarith only [h₁,hb,hg,hz,hp,hc,combined hn he]
  · linarith only [bridge hn he,hb,hg,hz,hp]

#print axioms hybrid_cap
#print axioms bridge
#print axioms high_branch
#print axioms narrow
end Article169.A94N04

