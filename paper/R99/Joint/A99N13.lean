import A98N14
import A94N02

/-! Keep the AP transfer and diagonal remainders separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A99N13
open Finset Real Sift Charge55 Angle Tables Pricing
open A94N13 (zone prices slack drift variation negative lastErr)
open private Article169.A94N13.early1 Article169.A94N13.early5
  Article169.A94N13.apart Article169.A94N13.last Article169.A94N13.transfer from A94N13
open C89N02 (term)
variable {N : ℕ}

def neg (N k : ℕ) := ∑ q ∈ zone N k, (|drift N q| - drift N q)
def ring15 (N : ℕ) := ∑ q ∈ zone N 5 \ zone N 1, |drift N q|
def gap19 (N : ℕ) :=
  ∑ q ∈ zone N 19 \ (zone N 5 ∪ V04.band N A93N13.lo A93N13.hi), |drift N q|
def localGain (N : ℕ) :=
  0.5660377 * (ring15 N + neg N 1) + 0.2264151 * neg N 5 + 0.7924528 * gap19 N

theorem local_nn (N : ℕ) : 0 ≤ localGain N := by
  have hn (k : ℕ) : 0 ≤ neg N k :=
    sum_nonneg fun _ _ ↦ sub_nonneg.mpr (le_abs_self _)
  have hr : 0 ≤ ring15 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg : 0 ≤ gap19 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have := hn 1
  have := hn 5
  unfold localGain
  positivity

theorem signed_partition (N : ℕ) :
    prices N (drift N) + 0.7924528 * (lastErr N + negative N) + localGain N =
      1.5849056 * variation N := by
  have h₁ := sum_sdiff (f:=fun q ↦ |drift N q|) (Article169.A94N13.early1 (N:=N))
  have h₂ := sum_sdiff (f:=fun q ↦ |drift N q|) (union_subset
    (Article169.A94N13.early5 (N:=N)) Article169.A94N13.last)
  rw [sum_union Article169.A94N13.apart] at h₂
  unfold localGain ring15 neg gap19 prices lastErr negative variation
  simp only [sum_sub_distrib]
  linarith only [h₁,h₂]

def budgetGain (N : ℕ) :=
  (0.104385650413886829 - prices N (term N)) * BE11.base N +
    1.5849056 * (5.04e-13 * H N - variation N)

theorem budget_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ budgetGain N := by
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr ?_) hb)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (A94N13.variation_le hn he)))
  unfold prices
  linarith only [A94N13.mass1 hn,A94N13.mass5 hn,A94N13.mass19 hn]

theorem fees (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + prices N (slack N) +
      0.7924528 * (lastErr N + negative N) + localGain N + budgetGain N <
      1.346819094204063 * H N := by
  rw [A94N13.fees_exact]
  have hx : prices N (S14.count N) + prices N (slack N) - prices N (drift N) =
      prices N (term N) * BE11.base N := by
    unfold prices
    linarith only [Article169.A94N13.transfer N 1,Article169.A94N13.transfer N 5,
      Article169.A94N13.transfer N 19]
  unfold budgetGain
  have h := Triples74.scale hn he
  unfold BE11.base at hx ⊢
  linarith only [hx,h,signed_partition N,P13.hpos (above hn)]

def diagonal (N : ℕ) := 9.7723229 * A80N17.wideErr N +
  11.6595771 * (A78N17.plus00 N + A93N09.excess N - 3.4317376904e-7 * A94N09.scale N)

theorem diagonal_pos (hn : threshold ≤ N) (he : Even N) : 0 < diagonal N := by
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold diagonal
  linarith only [hw,(A93N09.sandwich hn he).1,A97N09.positive_variation hn he]

def gain (N : ℕ) := localGain N + budgetGain N + diagonal N

theorem gain_pos (hn : threshold ≤ N) (he : Even N) : 0 < gain N :=
  add_pos_of_nonneg_of_pos (add_nonneg (local_nn _) (budget_nn hn he)) (diagonal_pos hn he)

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    65.495296342826135541 * H N + A98N14.returned N + gain N <
      18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  have hs := A97N03.signed_full hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold gain A98N14.returned diagonal A94N09.scale
  rw [P01.split b170,Nat.cast_add]
  linarith only [h,ht,fees hn he,hs,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms pooled
#print axioms gain_pos


/-- This signed correction does not assume the table bounds any actual charge. -/
def tailDebt (N : ℕ) : ℝ :=
  ∑ i ∈ Ico 4 8, (reduced N (charge N) i - Angle.p i * H N)

theorem rank_eq (N : ℕ) :
    Rows93.ranks N = reduced N (charge N) 3 + tailDebt N +
      1.055262345838680631284804856100985585752 * H N := by
  have hp : (∑ i ∈ Ico 4 8, Angle.p i) = 1.055262345838680631284804856100985585752 := by
    rw [show Ico 4 8 = ({4,5,6,7} : Finset ℕ) by decide]
    norm_num [sum_insert, Angle.p, Angle.numerators, Angle.common, List.getD]
  unfold Rows93.ranks tailDebt
  rw [show Ico 3 8 = insert 3 (Ico 4 8 : Finset ℕ) by decide,
      sum_insert (by decide : 3 ∉ (Ico 4 8 : Finset ℕ)), sum_sub_distrib, ← sum_mul, hp]
  ring

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (13.078368734006807548715195143899014414248 * H N + A98N14.credit N + gain N -
      tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := pooled hn he
  rw [P01.split b170,Nat.cast_add,rank_eq] at h
  unfold A98N14.credit
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms fees
#print axioms rank3

end Article169.A99N13
