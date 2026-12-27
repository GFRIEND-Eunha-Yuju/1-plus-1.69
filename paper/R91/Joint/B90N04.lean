import Ledger90
import A90N10
import A90N16
import A90N01
import A90N03

/-! One common signed account and one common zero-sector price. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.B90N04
open Finset Real Charge55
open A86N11 (countPairs)
open A88N14 (unusedError)
open Close86 (gap)
open Cut87 (bill)
open A88N10 (target)
open A90N04 (gain)
variable {N : ℕ}

/-- The improved early fee and the signed side error are paid by the
same account; no subtraction of independently estimated losses. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.39022184865716597759 * H N + unusedError N + A90N14.credit N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap A90N14.credit B89N14.rebate
  linarith only [A90N12.early a hn he,A90N14.charged a hn he ha,hs,C86N02.net_identity hn,
    A88N17.sum_fee N,A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

/-- Reopen the zero-sector step of A90N04.left_pairs before pricing it. -/
theorem open_zero (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + B89N15.retained N + gain N + 0.178 * countPairs N ≤
      0.495278749461642831 * H N + bill N (target N) := by
  linarith only [A90N04.marked_pairs hn he,A90N04.account hn,A90N14.joint hn he]

theorem base_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N < 0.50247936280447685341 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts
  linarith only [direct hn he,A90N04.left_pairs hn he]

def paritySurplus (N : ℕ) :=
  0.000726414492 * H N + A90N10.saving N - Tight89.margin N

theorem parity_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ paritySurplus N := by
  unfold paritySurplus
  linarith only [A90N10.improvement hn he]

theorem first_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + paritySurplus N <
      0.50175266109647685341 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts Tight89.credit paritySurplus
  linarith only [direct hn he,open_zero hn he,A90N10.sharp hn he]

theorem first_ledger (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N < 0.50175266109647685341 * H N + 0.178 * gap N := by
  linarith only [first_bound hn he,parity_nn hn he]

#print axioms direct
#print axioms open_zero
#print axioms base_bound
#print axioms parity_nn
#print axioms first_bound
#print axioms first_ledger

section Zero
open A88N10 (box price ys ker volume bounds W_nn pointwise)
open V04 (size)
open B89N10 (pool osc rough threeThree)
open A86N09 (z)
open C86N05 (strip W)
open private Article169.B89N10.full_weighted from B89N10

/-- Use the improved volume for the original rough sieve, with its own rate. -/
theorem rough_cap (hn : threshold ≤ N) (he : Even N) :
    3 * ((z N:ℝ)+1) + H N / 10^90 + pool N (rough N) ≤
      0.39574795708149902667 * H N := by
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hi : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * ker (size N r) (size N s))) ≤ volume N := by
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s hs _
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hs
    obtain ⟨hf,_,hz,hx,hy⟩ := bounds ha hb hl hu
    exact mul_nonneg (W_nn _ _) (div_nonneg hf (mul_nonneg (mul_pos hx hy).le (by linarith)))
  have hm := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hw := Article169.B89N10.full_weighted hn he
  change pool N (rough N) ≤ _ at hw
  linarith only [hp,hm,hw,Product86.cutoff_small hn,
    mul_le_mul_of_nonneg_left (A90N16.blank_volume hn) hp.le]

theorem funded (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + A90N01.crossFee N ≤ 0.39566957506608981969 * H N := by
  have hp := P13.hpos (above hn)
  linarith only [A90N01.charge hn he,hp,mul_le_mul_of_nonneg_left (A90N16.blank_volume hn) hp.le]

/-- Distance from the old margin-adjusted price to the better of two prices.
The two switches have different cutoffs. Only their minimum is usable. -/
def discount (N : ℕ) := 0.39654584523246999584 * H N - Tight89.margin N -
  min (0.39566957506608981969 * H N - A90N01.crossFee N) (A90N10.signedPrice N)

theorem discount_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ discount N := by
  have hp := P13.hpos (above hn)
  rw [discount,Tight89.margin,A90N10.simplify_price hn he,sub_nonneg]
  rcases le_total (0.397422462 * H N)
      (0.1987505953082795175 * H N + pool N (osc N)/2 - 0.039 * (threeThree N).card) with h|h
  · rw [min_eq_left h]
    exact min_le_of_left_le (by linarith only [hp,A90N01.cross_nn hn])
  rw [min_eq_right h]
  apply min_le_of_right_le
  unfold A90N10.signedPrice
  linarith only [hp,rough_cap hn he,(A90N10.components hn).2,Nat.cast_nonneg (α:=ℝ) (z N)]

theorem zero (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) + Tight89.margin N + discount N ≤ 0.39654584523246999584 * H N := by
  have h : bill N (target N) ≤ min (0.39566957506608981969 * H N - A90N01.crossFee N)
      (A90N10.signedPrice N) :=
    le_min (le_sub_iff_add_le.mpr (funded hn he))
      (le_sub_iff_add_le.mpr (A90N10.signed_actual hn))
  unfold discount
  linarith only [h]
end Zero

open Unified77 (free)
open A81N07 (hits)

/-- Exact unused portions of the separate moment estimates. -/
def slack (N : ℕ) :=
  0.109 * (2.782744962855055 * H N - C86N08.singles N) +
  0.040 * (C86N08.stagePairs N - 0.184517233 * H N) +
  0.02934 * (0.072005 * H N - B76N18.cube N) +
  0.05296 * ((∑ p ∈ free N, hits N p) - 0.152623892813 * H N) +
  0.037397 * ((∑ p ∈ free N, B89N08.cross N p) - 0.00694599 * H N) +
  (0.135729706531665563 * H N - ∑ p ∈ A88N15.triples N, A90N04.Ordered.excess N p) +
  (0.007839021162782753 * H N - 400 / 1743 * A90N04.anchor N -
    ∑ p ∈ C86N04.four N, A90N04.Ordered.excess N p)

theorem slack_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ slack N := by
  unfold slack
  linarith only [B89N20.singles hn he,C86N08.stage_lower hn he,C86N03.cube_upper hn he,
    A86N11.incidence hn he,B89N08.collected_lower hn he,
    A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he]

theorem common (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + B89N15.retained N + gain N + 0.178 * countPairs N + slack N ≤
      0.495278749461642831 * H N + bill N (target N) := by
  have ht : C86N03.triple N = A88N15.triples N := by
    ext p
    simp only [C86N03.triple,C86N03.single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=A90N04.Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold slack gain
  linarith only [A90N04.projection hn,h,A90N04.account hn,A90N14.joint hn he]

theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + slack N <
      0.50160274603694684925 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts Tight89.credit
  linarith only [common hn he,zero hn he,direct hn he]

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N < 0.50160274603694684925 * H N + 0.178 * gap N := by
  linarith only [simultaneous hn he,discount_nn hn he,slack_nn hn he]

#print axioms rough_cap
#print axioms funded
#print axioms discount_nn
#print axioms zero
#print axioms slack_nn
#print axioms common
#print axioms simultaneous
#print axioms receipt_bound

/-- The balance and medium costs already present in the old receipts. -/
def errorPart (N : ℕ) :=
  unusedError N + A90N12.room N + 0.082 * A79N13.sideErr N + 0.178 * A79N13.anchorErr N

theorem errorPart_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ errorPart N := by
  unfold errorPart
  linarith only [A88N14.unused_nn N,A90N12.room_nn hn he,A79N13.sideErr_nonneg N,
    A79N13.anchorErr_nonneg N]

theorem medium (hn : threshold ≤ N) (he : Even N) :
    0.00001390064413106 * H N + errorPart N ≤ unusedError N + A90N14.credit N := by
  unfold errorPart A90N12.room B89N12.medium A90N14.credit A90N14.returned B89N14.rebate
  linarith only [A90N14.tilt_floor hn he]

theorem slope (hn : threshold ≤ N) (he : Even N) :
    0.37360872427689030359 * H N + errorPart N <
      Close87.left N + 0.134 * countPairs N + 0.178 * gap N := by
  have h := B89N17.fee_floor hn he
  rw [Balance78.spent_eq,← le_sub_iff_add_le,B89N17.feeFloor,max_le_iff,max_le_iff] at h
  have hq : 0.0845 * countPairs N - 0.006699449587 * H N ≤ B89N14.price N := by
    unfold B89N14.price
    unfold countPairs at h ⊢
    linarith only [h.2.2]
  have hd := direct hn he
  unfold A90N14.credit A90N14.returned B89N14.rebate at hd
  unfold errorPart A90N12.room B89N12.medium
  linarith only [hq,hd,A90N14.clipped_return hn he]

/-- The actual pair incidence determines a nonnegative part of the slack.
It is spent just once, even when both lower estimates are active. -/
theorem stage (hn : threshold ≤ N) (he : Even N) :
    0.040 * (countPairs N - 0.324320613 * H N) ≤ slack N := by
  unfold slack
  linarith only [B89N20.singles hn he,B89N17.stage_deficit hn he,C86N03.cube_upper hn he,
    A86N11.incidence hn he,B89N08.collected_lower hn he,
    A90N04.Ordered.triple_excess hn he,A90N04.four_excess hn he]

def pressure (N : ℕ) :=
  max 0 (max ((20/67) * (0.33014976213489030359 * H N + errorPart N - Close87.left N -
           0.178 * gap N))
    ((20/89) * ((0.39022184865716597759 - 0.178 * 0.324320613) * H N +
        unusedError N + A90N14.credit N - Close87.left N - 0.178 * gap N)))

theorem pressure_le (hn : threshold ≤ N) (he : Even N) : pressure N ≤ slack N := by
  unfold pressure
  exact max_le (slack_nn hn he) (max_le (by linarith only [stage hn he,slope hn he])
    (by linarith only [stage hn he,direct hn he]))

theorem eliminated (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N + discount N + pressure N <
      0.50160274603694684925 * H N + 0.178 * gap N := by
  linarith only [simultaneous hn he,pressure_le hn he]

/-- No quarter-panel hypothesis. The three conclusions describe the
only remaining obstruction on the high-receipts branch. -/
theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    Ledger90.receipts N < 0.5 * H N ∨
    (countPairs N < 0.36438926392367123125 * H N ∧
      0.32478056291111835860 * H N + errorPart N < Close87.left N ∧
      0.26268095892471835860 * H N + errorPart N < Close87.net N) := by
  rcases lt_or_ge 0 (gap N) with hg|hg
  · exact .inl (sub_pos.mp hg)
  right
  rcases lt_or_ge (Ledger90.receipts N) (0.5 * H N) with h|h
  · exact .inl h
  right
  have hp := P13.hpos (above hn)
  have hc : countPairs N < 0.36438926392367123125 * H N := by
    linarith only [simultaneous hn he,discount_nn hn he,stage hn he,h,hg]
  have hl : 0.32478056291111835860 * H N + errorPart N < Close87.left N := by
    linarith only [hc,hg,slope hn he,hp]
  exact ⟨hc,hl,by linarith only [hl,A90N14.fringe hn he,B89N17.Peak.peak_bill hn he]⟩

theorem quarter (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨ 0.25 * H N < Close87.net N ∨
    Ledger90.receipts N + discount N + (20/67) * errorPart N <
      0.49621463912694974371 * H N := by
  rcases lt_or_ge 0 (gap N) with hg|hg
  · exact .inl (sub_pos.mp hg)
  right
  rcases lt_or_ge (0.25 * H N) (Close87.net N) with h|h
  · exact .inl h
  right
  linarith only [simultaneous hn he,stage hn he,slope hn he,A90N14.fringe hn he,
    B89N17.Peak.peak_bill hn he,h,hg,P13.hpos (above hn)]

#print axioms errorPart_nn
#print axioms medium
#print axioms slope
#print axioms stage
#print axioms pressure_le
#print axioms eliminated
#print axioms dichotomy
#print axioms quarter

/-- Only one of the competing zero-sector prices is used. -/
def zeroExtra (N : ℕ) := max (A90N01.crossFee N)
    (0.39566957506608981969 * H N - A90N10.signedPrice N)

theorem zeroExtra_nn (hn : threshold ≤ N) : 0 ≤ zeroExtra N :=
  (A90N01.cross_nn hn).trans (le_max_left _ _)

theorem no_margin (hn : threshold ≤ N) (he : Even N) :
    B89N15.retained N + gain N + slack N + zeroExtra N + unusedError N + A90N14.credit N <
      0.50072647587056667310 * H N + 0.178 * gap N := by
  have h : zeroExtra N ≤ 0.39566957506608981969 * H N - bill N (target N) := by
    apply max_le
    · linarith only [funded hn he]
    exact sub_le_sub_left (le_sub_iff_add_le.mpr (A90N10.signed_actual hn)) _
  linarith only [h,common hn he,direct hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    B89N15.retained N + gain N + slack N + zeroExtra N + errorPart N <
      0.50071257522643561310 * H N + 0.178 * gap N := by
  linarith only [no_margin hn he,medium hn he]

#print axioms zeroExtra_nn
#print axioms no_margin
#print axioms residual

end Article169.B90N04
