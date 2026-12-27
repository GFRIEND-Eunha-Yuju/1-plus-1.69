import R71A06
import R70A11
import R70A16
import R66A18
import R74PairGrid
import Nero74

/-! The four extra cubic prices have disjoint multiplicity codes. On a
charged positive row, the fee envelope has room for another copy of the
residual and its actual refund. Both credits survive the rank cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.Side75A10
open Finset Filter Tables Sift Angle Pricing Charge55 R66A20 BQ16
open private Article169.R70A16.code Article169.R70A16.loss Article169.R70A16.tri12_local
  Article169.R70A16.tri10_local Article169.R70A16.tri20_local
  Article169.R70A16.side_explicit_local from R70A16
open private Article169.R66A20.diag_upper Article169.R66A20.cross_upper
  Article169.R66A20.subset_pool from R66A20
variable {N q : ℕ}

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    2.4905664 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    1.6981135 * (if k = 9 then x else 0) +
    3.3176100 * (if k = 1 then x else 0) +
    1.3584907 * (if k = 8 then x else 0) ≤ 3.3176100 * x := by
  split_ifs <;> first | omega | linarith only [hx]

theorem extra_bound (hn : threshold ≤ N) (he : Even N) :
    R70A10.extra N ≤ 0.5789239108416829438568 * H N + 9.95283 * totalErr N := by
  have h :
      2.4905664 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
      1.6981135 * Article169.R70A16.loss N (fun k ↦ k = 9) +
      3.3176100 * Article169.R70A16.loss N (fun k ↦ k = 1) +
      1.3584907 * Article169.R70A16.loss N (fun k ↦ k = 8) ≤ 9.95283 * totalErr N := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (BM17.error hn he)
      (by norm_num : (0:ℝ) ≤ 3.3176100)).trans_eq (by ring))
    simp only [Article169.R70A16.loss,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ ↦ price_point (Article169.R70A16.code N t) (BG17.err N t) (abs_nonneg _)
  unfold R70A10.extra
  linarith only [h,Article169.R70A16.side_explicit_local hn he,
    Article169.R70A16.tri10_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.R70A16.tri20_local hn he]

open private Article169.R74PairGrid.all_mass from R74PairGrid
open private Article169.R66A18.transpose Article169.R66A18.main_cube
  Article169.R66A18.middle_eq Article169.R66A18.numeric_middle from R66A18
open private Article169.BP12.sub from Route59.P12
open private Article169.BQ14.other_cover Article169.BQ14.integrated Article169.BQ14.value
  from Route60.Q14

/-- Retain the common density factor on both nested cubes. -/
private theorem middle_mass (hn : threshold ≤ N) (he : Even N) :
    BP12.third N (BP12.middle N) ≤ (0.99987571 * 0.00557049374129) *
      (T09.X N * Q11.density (small N ordinary)) + 3 * totalErr N := by
  rw [Article169.R66A18.transpose (Article169.BP12.sub N)]
  have hs : (BP12.middle N).powersetCard 3 ⊆ (Duo55.early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BP12.sub N),hc⟩
  refine (BM17.sieve hn he hs).trans (add_le_add
    (Article169.R66A18.main_cube hn he (Article169.BP12.sub N) (K := 0.00557049374129) ?_) le_rfl)
  rw [Article169.R66A18.middle_eq]
  have hc := Article169.BQ14.other_cover hn
  refine (Article169.BQ14.integrated hn hc hc).trans ?_
  have h := (Rat.cast_le (K := ℝ)).mpr Article169.R66A18.numeric_middle
  norm_num at h ⊢
  exact h

theorem tariff_bound (hn : threshold ≤ N) (he : Even N) :
    tariff R70A10.rates (10^7) N + R70A10.extra N ≤
    9.430305321612330425065 * H N + 230.7132048 * totalErr N := by
  have h33 := Article169.R66A20.diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := Article169.R66A20.diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := Article169.R66A20.diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := Article169.R66A20.cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := Article169.R66A20.diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  norm_num [tariff,R70A10.rates]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,Article169.R74PairGrid.all_mass hn he,
    middle_mass hn he,extra_bound hn he,Triples74.scale hn he,P13.hpos (above hn)]

def chargedGain (N : ℕ) : ℝ :=
  (∑ q ∈ R70A10.charged N, U20.residual N (N-q)) + R71A06.actual_refund N +
    0.1132078 * (((R70A10.charged N).filter fun q ↦ 0 < U20.residual N (N-q)).card : ℝ)

private theorem room (hq : q ∈ R70A10.charged N) :
    U20.residual N (N-q) + R71A06.refund_piece N q +
      (if 0 < U20.residual N (N-q) then 0.1132078 else 0) ≤
    (R70A10.price (word N q) : ℝ) / 10^7 -
      (U20.residual N (N-q) + pay (charge N) (N-q) + (R70A10.rebate (word N q) : ℝ) / 10^7) := by
  obtain ⟨hp,hc⟩ := mem_filter.mp hq
  split
  · rename_i hr
    obtain ⟨hs,hv⟩ := R70A10.charged_shape hp hc hr
    have h := R71A06.actual_prime hq
    rw [hs,show ([0,0,0,0,0,12,13] : List ℕ).count 0 = 5 by decide,
      show Nat.choose 5 3 = 10 by decide] at h
    rw [hs,show R70A10.price [0,0,0,0,0,12,13] = 1018867910 by decide +kernel,
      show R70A10.rebate [0,0,0,0,0,12,13] = 971320742 by decide +kernel]
    push_cast at h ⊢
    linarith only [h,hv]
  · rename_i hr
    have hz : U20.residual N (N-q) = 0 := le_antisymm (le_of_not_gt hr) (le_max_right _ _)
    have hf : R71A06.refund_piece N q = 0 := ite_eq_right hr
    linarith only [R70A10.point hp,hz,hf]

theorem chargedGain_nonneg (N : ℕ) : 0 ≤ chargedGain N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ le_max_right _ _)
    (R71A06.actual_refund_nonneg N)) (by positivity)

theorem seven (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 + R70A10.refunds N + chargedGain N ≤
      9.430305321612330425065 * H N + 230.7132048 * totalErr N := by
  let gap := fun q ↦ (R70A10.price (word N q) : ℝ) / 10^7 -
      (U20.residual N (N-q) + pay (charge N) (N-q) + (R70A10.rebate (word N q) : ℝ) / 10^7)
  have h : chargedGain N ≤ ∑ q ∈ R66A20.pool N, gap q := by
    have hs : R70A10.charged N ⊆ R66A20.pool N := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun q hq _ ↦ show 0 ≤ gap q from sub_nonneg.mpr (R70A10.point hq)))
    have ht := sum_le_sum (s := R70A10.charged N) fun q hq ↦ room hq
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at ht
    unfold chargedGain R71A06.actual_refund
    rw [mul_comm (0.1132078:ℝ)]
    exact ht
  refine le_trans ?_ (tariff_bound hn he)
  rw [← R70A10.transpose,← sum_sdiff (Article169.R66A20.subset_pool hn)]
  change (∑ q ∈ R66A20.pool N, U20.residual N (N-q)) + _ + _ ≤ _
  simp only [gap,sum_sub_distrib,sum_add_distrib] at h
  unfold R70A10.refunds
  linarith only [h]

def low (N : ℕ) := ∑ i ∈ Ico 3 7, reduced N (charge N) i

def credits (N : ℕ) := R70A10.refunds N + chargedGain N + R70A11.refund N

theorem credits_nonneg (N : ℕ) : 0 ≤ credits N :=
  add_nonneg (add_nonneg (R70A10.refunds_nonneg N) (chargedGain_nonneg N))
    (R70A11.refund_nonneg N)

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + credits N ≤
      10.777303788382330425065 * H N + 230.7132048 * totalErr N +
        1.5849056 * R70A11.localErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,sum_Ico_succ_top (by decide : 3 ≤ (7:ℕ))]
  unfold low credits
  linarith only [seven hn he,R70A11.all_fees_local hn he]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + credits N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
       J07a.credit N - V17.saving N + 10.777303788382330425065 * H N +
       235.4679216 * totalErr N := by
  unfold Sharp54.bill
  linarith only [high hn he,R70A11.localErr_le hn he]

/-- The only ranks left on the right are 3, 4, 5, 6. -/
theorem eventual_high : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N - low N + credits N < 10.777303788382330425066 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [high hn he,R70A11.localErr_le hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    54.268173708610159586304 * H N + credits N + J07a.credit N + V17.saving N -
      low N - 18 * (OffDiagonal.count N : ℝ) < 18 * (D b170 N : ℝ) := by
  filter_upwards [Sieve74.eventual_floor,eventual_high] with N h ha he
  have hh := (h he).2
  unfold Sharp54.bill at hh
  linarith only [hh,ha he]

/-- The gain has an exact count interpretation, even when the tariff varies. -/
theorem chargedGain_eq (N : ℕ) :
    chargedGain N = 2.0377359 *
      (((R70A10.charged N).filter fun q ↦ 0 < U20.residual N (N-q)).card : ℝ) := by
  have eq (q : ℕ) (hq : q ∈ R70A10.charged N) :
      U20.residual N (N-q) + R71A06.refund_piece N q =
        if 0 < U20.residual N (N-q) then 1.9245281 else 0 := by
    obtain ⟨hp,hc⟩ := mem_filter.mp hq
    unfold R71A06.refund_piece
    by_cases hr : 0 < U20.residual N (N-q)
    · rw [ite_eq_left hr,ite_eq_left hr]
      have hv := (R70A10.charged_shape hp hc hr).2
      rw [min_eq_left (by linarith only [hv,hr] :
        pay (charge N) (N-q) - 0.7924528 ≤ 1.9245281)]
      have hx := R70A10.charged_exact hp hc
      split at hx
      · rcases max_choice (2.7169809 - pay (charge N) (N-q)) 0 with h|h <;>
          linarith only [hx,h,hr]
      · linarith only [hx,hr]
    · rw [ite_eq_right hr,ite_eq_right hr,add_zero]
      exact le_antisymm (le_of_not_gt hr) (le_max_right _ _)
  have h := sum_congr (s₁ := R70A10.charged N) rfl eq
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [chargedGain,R71A06.actual_refund,h]
  ring

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N : ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    54.268111801966159586304 * H N + credits N + J07a.credit N + V17.saving N <
      low N + 18 * (OffDiagonal.count N : ℝ) := by
  filter_upwards [eventual_count] with N h he hd
  linarith only [h he,hd]

end Article169.Side75A10
