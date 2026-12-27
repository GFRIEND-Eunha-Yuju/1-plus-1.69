import Tight89
import B89N17
import B89N20

/-! R90 task 12. Opposite inequalities on the same actual pair count.
The three cell prices and the clipped branch are alternatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A90N12
open Finset Real Charge55 Sift
open A86N11 (countPairs)
open A88N14 (unusedError)
open B89N12 (profile)
open B89N20 (pairReturn stageReturn recovered)
open Close86 (gap)
variable {N : ℕ}

/- Recover the quadratic deficit of the first-moment tangent.
Only a short central interval can avoid paying the square. -/
section Variance
open Base57 Tables
open V04 (size)
open Range52 (edge)
open BE15 (slope offset)
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BG10.block Article169.BG10.inside from Route57.G10
open private Article169.A78N17.bounded Article169.A78N17.net_band Article169.A78N17.center
  Article169.A78N17.span Article169.A78N17.height Article169.A78N17.fall
  Article169.A78N17.signs Article169.A78N17.endpoint Article169.A78N17.budget
  Article169.A78N17.per from A78N17
open private Article169.Net78.band Article169.Net78.ceiling from Net78
variable {i : ℕ}
private def W (i : ℕ) : ℚ := BL09.width i - 3/10^9
private def R (i : ℕ) : ℚ := Article169.A78N17.endpoint i * W i / 2
private def inc (i : ℕ) : ℚ := if 3 ≤ i then slope i * (R i ^ 2 * W i * 0.3328) else 0
private theorem table : ∀ i ∈ range 16, 3 ≤ i →
    0 ≤ W i ∧ 0.01 ≤ Article169.A78N17.endpoint i ∧
    Article169.A78N17.endpoint i ≤ Article169.A78N17.center i - R i := by decide +kernel

private def centralSet (N i : ℕ) (c r : ℝ) :=
  (J12a.band N i).filter fun p => c-r ≤ size N p ∧ size N p < c+r

private theorem inside_bound (hn : threshold ≤ N) {c a w x : ℝ}
    (ha : 0.01 ≤ a) (hw : 0 ≤ w) (hc : a ≤ c-a*w/2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ q ∈ centralSet N i c (a*w/2*x), 1/((q:ℝ)-1)) ≤ w*x + 1/10^12 := by
  let r := a*w/2*x
  have hp : 0 < a := by linarith only [ha]
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : a ≤ c-r := by
    unfold r
    linarith only [hc,mul_le_of_le_one_right (by positivity : 0 ≤ a*w/2) hx']
  have hd : 0 < c-r := hp.trans_le hl
  have hs : centralSet N i c r ⊆ Article169.BG10.block N (c-r) (c+r) := by
    intro q hq
    obtain ⟨hb,hu,hv⟩ := mem_filter.mp hq
    have hq' := (Prime55.facts hn (mem_filter.mp hb).1).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hq').mpr hv),hq'⟩,
      fun h => hu.not_gt ((Article169.BP11.cut_iff hn hq').mp (mem_range.mp (mem_filter.mp h).1))⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q hq _ =>
    div_nonneg zero_le_one (Article169.BG10.inside hn hq).1)).trans ?_
  refine (BL09.interval_sharp hn (ha.trans hl) (by linarith only [hr] : c-r ≤ c+r)).trans ?_
  refine add_le_add (le_trans (Real.log_le_sub_one_of_pos
    (div_pos (show 0 < c+r by linarith only [hd,hr]) hd)) ?_) le_rfl
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  have hv := mul_le_mul_of_nonneg_left hl (mul_nonneg hw hx)
  unfold r at hv ⊢
  linarith only [hv]

private def moment (N i : ℕ) (c r : ℝ) :=
  ∑ q ∈ J12a.band N i, min ((size N q - c)^2) (r^2) * (1/((q:ℝ)-1))

private theorem layer_step (hn : threshold ≤ N) (hi : i < 16) {c a w x y : ℝ}
    (ha : 0.01 ≤ a) (hw : 0 ≤ w) (hc : a ≤ c-a*w/2)
    (hw' : w = (BL09.width i:ℝ) - 3/10^9)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) :
    moment N i c (a*w/2*y) + ((a*w/2*x)^2 - (a*w/2*y)^2) * (w * (1-x)) ≤
      moment N i c (a*w/2*x) := by
  have hp : 0 < a := by linarith only [ha]
  have hx0 := hy.trans hxy
  let b := a*w/2*x
  let d := a*w/2*y
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : d ≤ b := mul_le_mul_of_nonneg_left hxy (by positivity)
  have h2 := pow_le_pow_left₀ hd hb 2
  have hbig : (BL09.width i:ℝ) - 2/10^9 ≤ ∑ q ∈ J12a.band N i, 1/((q:ℝ)-1) :=
    BD11.band_numeric hn hi
  have hsmall := inside_bound (i:=i) hn ha hw hc hx0 hx
  have hsub : centralSet N i c b ⊆ J12a.band N i := filter_subset _ _
  have ht : w*(1-x) ≤ ∑ q ∈ J12a.band N i \ centralSet N i c b, 1/((q:ℝ)-1) := by
    rw [sum_sdiff_eq_sub hsub]
    unfold b
    linarith only [hbig,hsmall,hw']
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h2))) ?_
  have eq : J12a.band N i \ centralSet N i c b =
      (J12a.band N i).filter (fun q => ¬ (c-b ≤ size N q ∧ size N q < c+b)) := by
    ext q
    simp only [centralSet,mem_sdiff,mem_filter]
    tauto
  rw [eq,mul_sum,sum_filter,moment,moment,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 ≤ 1/((q:ℝ)-1) :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le))
  split
  · rename_i h
    have hsq : b^2 ≤ (size N q - c)^2 := by
      push Not at h
      by_cases hh : c-b ≤ size N q
      · exact pow_le_pow_left₀ (hd.trans hb) (by linarith only [h hh]) 2
      have hu : b^2 ≤ (-(size N q-c))^2 :=
        pow_le_pow_left₀ (hd.trans hb) (by linarith only [hh]) 2
      linarith only [hu]
    rw [min_eq_right (h2.trans hsq),min_eq_right hsq]
    unfold b d
    exact le_of_eq (by ring)
  rw [add_zero]
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl h2) hq0

private def prim (t : ℝ) := t^2 - (2*t^3/3 + t^2/2000 - t/6000000)
private theorem integrate (hn : threshold ≤ N) (hi : i < 16) {c a w : ℝ}
    (ha : 0.01 ≤ a) (hw : 0 ≤ w) (hc : a ≤ c-a*w/2)
    (hw' : w = (BL09.width i:ℝ) - 3/10^9)
    (k : ℕ) (hk : k ≤ 1000) :
    (a*w/2)^2 * w * prim (k/1000) ≤ moment N i c (a*w/2*(k/1000)) := by
  induction k with
  | zero => simp [prim,moment,min_eq_right (sq_nonneg _)]
  | succ k ih =>
    have h := layer_step hn hi ha hw hc hw' (y:=k/1000) (x:=((k:ℝ)+1)/1000)
      (by positivity) (by linarith) ((div_le_one (by norm_num : (0:ℝ)<1000)).mpr
        (by exact_mod_cast hk : (k:ℝ)+1 ≤ 1000))
    push_cast
    refine le_trans (le_of_eq ?_) ((add_le_add (ih (by omega)) le_rfl).trans h)
    unfold prim
    ring

private theorem dispersion (hn : threshold ≤ N) (hi : i < 16) (hi' : 3 ≤ i) :
    (inc i:ℝ) ≤ ∑ q ∈ J12a.band N i, (slope i:ℝ) *
      (size N q - (Article169.A78N17.center i:ℝ))^2 / ((q:ℝ)-1) := by
  obtain ⟨hw,ha,hc⟩ := table i (mem_range.mpr hi) hi'
  have hs := (Rat.cast_le (K:=ℝ)).mpr (Article169.A78N17.signs i (mem_range.mpr hi)).1
  have hw1 := (Rat.cast_le (K:=ℝ)).mpr hw
  have ha1 := (Rat.cast_le (K:=ℝ)).mpr ha
  have hc1 := (Rat.cast_le (K:=ℝ)).mpr hc
  unfold R at hc1
  push_cast at hs hw1 ha1 hc1
  have h := integrate hn hi ha1 hw1 hc1 (by unfold W; push_cast; rfl) 1000 le_rfl
  norm_num [prim] at h
  rw [inc,ite_eq_left hi',Rat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h) hs) ?_
  · unfold R
    push_cast
    linarith only [mul_nonneg (sq_nonneg ((Article169.A78N17.endpoint i:ℝ) * W i / 2)) hw1]
  rw [moment,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc,mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
    (sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le))
open A78N17 (net)
variable {q : ℕ}
private theorem square_tangent (hn : threshold ≤ N) (hi : i < 16) (hne : i ≠ 0) (hq : q ∈ J12a.band N i) :
    net N q * BD19.multiplier N q + (slope i:ℝ) * (V04.size N q - (Article169.A78N17.center i:ℝ))^2 ≤
      (Article169.A78N17.height i:ℝ) - (Article169.A78N17.fall i:ℝ) * V04.size N q := by
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (Article169.A78N17.signs i (mem_range.mpr hi)).1
  have h := mul_le_mul_of_nonneg_left (BE15.factor hn hi hq)
    (Article169.A78N17.bounded hn (mem_filter.mp hq).1).1
  refine (add_le_add h le_rfl).trans ?_
  change net N q * ((offset i:ℝ) + (slope i:ℝ) * V04.size N q) + _ ≤ _
  rw [Article169.A78N17.net_band hn hne hq]
  unfold Article169.A78N17.height Article169.A78N17.fall
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (V04.size N q - (Article169.A78N17.center i:ℝ)))]

private theorem spread_band (hn : threshold ≤ N) (hi : i < 16) (hne : i ≠ 0) :
    (∑ q ∈ J12a.band N i, (net N q * BD19.multiplier N q + (slope i:ℝ) * (V04.size N q - (Article169.A78N17.center i:ℝ))^2) / ((q:ℝ)-1)) ≤
      (Article169.A78N17.budget i : ℝ) := by
  obtain ⟨ha,hab⟩ := BL09.endpoints hi
  obtain ⟨_,hc,hd,hend⟩ := Article169.A78N17.signs i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ Article169.A78N17.height i := by exact_mod_cast hc
  have hd' : (0:ℝ) ≤ Article169.A78N17.fall i := by exact_mod_cast hd
  have hend' : (Article169.A78N17.fall i:ℝ) * edge (i+1) ≤ (Article169.A78N17.height i:ℝ) := by
    change (Article169.A78N17.fall i:ℝ) * (Article169.A78N17.endpoint (i+1):ℝ) ≤ _
    exact_mod_cast hend
  let S := Article169.BG10.block N (edge i) (edge (i+1))
  have hsub : J12a.band N i ⊆ S := BL09.band_subset hn hi
  have h0 : (∑ q ∈ S, 1 / ((q:ℝ)-1)) ≤ (BL09.width i:ℝ) + 3/10^12 := by
    refine (BL09.interval_sharp hn ha hab).trans ?_
    linarith only [BD11.band_lower hn hi, BL09.band_numeric hn hi]
  have h1 : (Article169.A78N17.span i:ℝ) - 1/10^12 ≤ ∑ q ∈ S, V04.size N q / ((q:ℝ)-1) := by
    rw [Article169.A78N17.span, Rat.cast_sub]
    exact BG10.moment_lower hn ha hab
  let f (q : ℕ) := (Article169.A78N17.height i:ℝ) * (1/((q:ℝ)-1)) -
    (Article169.A78N17.fall i:ℝ) * (V04.size N q / ((q:ℝ)-1))
  have fe (q : ℕ) : f q =
      ((Article169.A78N17.height i:ℝ) - (Article169.A78N17.fall i:ℝ) * V04.size N q) / ((q:ℝ)-1) := by
    unfold f
    ring
  calc
    _ ≤ ∑ q ∈ J12a.band N i, f q := by
      refine sum_le_sum fun q hq => ?_
      rw [fe]
      exact div_le_div_of_nonneg_right (square_tangent hn hi hne hq) (Article169.BG10.inside hn (hsub hq)).1
    _ ≤ ∑ q ∈ S, f q := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      rw [fe]
      obtain ⟨hp,hx⟩ := Article169.BG10.inside hn hq
      exact div_nonneg (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left hx hd').trans hend')) hp
    _ ≤ (Article169.A78N17.budget i:ℝ) := by
      unfold f Article169.A78N17.budget
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      push_cast
      exact sub_le_sub (mul_le_mul_of_nonneg_left h0 hc') (mul_le_mul_of_nonneg_left h1 hd')



private def ceiling (i : ℕ) := Article169.Net78.ceiling i - inc i
private theorem band_bill (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, Net78.rate N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      (ceiling i : ℝ) := by
  rw [ceiling,Rat.cast_sub]
  by_cases h : 3 ≤ i
  · have ha := spread_band hn hi (by omega)
    simp only [add_div,sum_add_distrib] at ha
    have hr : (∑ q ∈ J12a.band N i, Net78.rate N q * BD19.multiplier N q / ((q:ℝ)-1)) =
        ∑ q ∈ J12a.band N i, net N q * BD19.multiplier N q / ((q:ℝ)-1) := by
      refine sum_congr rfl fun q hq => ?_
      rw [Net78.rate,(mem_filter.mp hq).2,ite_eq_right (by omega)]
    rw [hr,Article169.Net78.ceiling,ite_eq_right (by omega),Article169.A78N17.per,ite_eq_right (by omega)]
    linarith only [ha,dispersion hn hi h]
  rw [inc,ite_eq_right h,Rat.cast_zero,sub_zero]
  exact Article169.Net78.band hn hi

open A78N17 (netCost singleCost)
theorem mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, Net78.rate N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      0.109278542 := by
  have h : (∑ i ∈ range 16, ceiling i) ≤ 0.109278542 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have hlev (q : ℕ) (hq : q ∈ G19.late N) : level N q < 16 :=
    (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
      (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  refine le_trans ?_ ((sum_le_sum fun i hi => band_bill hn (mem_range.mp hi)).trans hr)
  simp only [J12a.band,sum_filter]
  rw [sum_comm (s := range 16)]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by simp [hlev q hq])

theorem price (hn : threshold ≤ N) (he : Even N) :
    netCost N - Gap78.gross N ≤ 0.109278542 *
      (T09.X N * Q11.density (small N ordinary)) + 0.178 * singleCost N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right (mass hn) hm
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [Net78.cancel hn,A78N17.singleCost,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have ⟨hl,hu⟩ : 0 ≤ Net78.rate N q ∧ Net78.rate N q ≤ 0.178 := by
    unfold Net78.rate
    split
    · norm_num
    exact Article169.A78N17.bounded hn hq
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N)) hl).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  unfold Charge55.scalar BD19.multiplier
  ring


#print axioms price
end Variance


/- Feed the same improved linear cost into both early partitions before
taking their maximum. The full corrected account is unchanged. -/
section Accounts
open A85N12 (full fee hard root hard_le joint_coarse joint_fine)
open Base57 BQ16 Anchor57
open A79N04.Estimate (newFee signedPick)
open A81N04 (earlyRebate retainedRebate rebate)
open A78N17 (plus00)
open private Article169.A79N13.pure00 Article169.A79N13.price00 Article169.A79N13.side_le from A79N13
open private Article169.Next75A17.fee from Next75A17
open private Article169.A77N04.tailFee Article169.A77N04.early_pairs from A77N04
open private Article169.A81N13.net Article169.A81N13.current from A81N13

theorem coarse (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.0009349485 * H N + 0.9900791898361499766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N +
      earlyRebate N + retainedRebate N -
      0.17800000000000178 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint_coarse a hn he,B81N20.signed_rows hn he,B81N20.gain_rows hn he,root a hn he,
    hard_le a hn,R71A08.base_tight hn he,Band55.total_nonneg N]

theorem fine (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.0009349485 * H N + 0.9902181740600399766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A80N04.newFee N +
      earlyRebate N + rebate N -
      0.17800000000000178 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤ Exact78.total N + A80N04.signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint_fine a hn he,B81N20.Fine.signed_rows hn he,B81N20.gain_rows hn he,root a hn he,
    hard_le a hn,R71A08.base_tight hn he,Band55.total_nonneg N]

theorem joint_balance (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.0009349485 * H N + 0.9568625335572738966 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + B81N20.recovered N) -
      0.17800000000000178 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) +
      0.178 * hard a - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold B81N20.recovered
  rcases max_choice (B81N20.margin N + (500/89) * retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * rebate N) with h|h
  · rw [h]
    unfold B81N20.margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [coarse a hn he,A79N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned B81N20.delta
  linarith only [fine a hn he,A80N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]


end Accounts

open private Article169.A79N13.side_le from A79N13
open B89N14 (balanceReturn rebate error_upper)
theorem early (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.9848853476354292796 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + B81N20.recovered N) -
      0.17800000000000178 * (A85N12.full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) +
      0.178 * A85N12.hard a - 0.178 * Base58.triples N +
      0.0115 * Fine66.cube N 2 + balanceReturn N ≤
      Exact78.total N + A79N04.refund N + 0.0845 * A79N13.sideErr N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold B81N20.recovered balanceReturn
  rcases max_choice (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N) with h|h
  · rw [h]
    unfold B81N20.margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [coarse a hn he,A79N04.reserve_identity hn,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned B81N20.delta
  linarith only [fine a hn he,A80N04.reserve_identity hn,hh,hp]

theorem clipped (hn : threshold ≤ N) (he : Even N) :
    0.388320136215294163 * H N + unusedError N + rebate N <
      Close87.left N + 0.178 * A86N11.countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  have hd := (Article169.A79N13.side_le N).trans (A86N14.debit_upper a hn he)
  unfold A86N14.pad at hd
  have h2 : A85N12.net a 2 ≤ Bias79.error N (Sift.modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hx := early a hn he
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap rebate
  linarith only [hx,hd,h2,ha,hs,C86N02.net_identity hn,A88N17.sum_fee N,
    A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,error_upper hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.44604563631487078 * H N + Balance87.credit N <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N +
        0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  unfold Balance87.credit Balance87.productSlack C86N18.retained B81N20.margin gap
  linarith only [A88N12.tight_account a hn he ha,joint_balance a hn he,
    A79N04.book hn,Balance78.separate hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]


#print axioms joint_balance
#print axioms clipped
#print axioms direct
/-- Keep the slack on the blank class in addition to the moment profile. -/
def entire (N : ℕ) := profile N +
  (0.4625138978 * H N - Cut87.bill N (C86N01.blank N)) +
  0.178 * (C86N08.stagePairs N + 0.13980338 * H N - countPairs N)

theorem entire_ge (hn : threshold ≤ N) (he : Even N) : profile N ≤ entire N := by
  unfold entire
  linarith only [A88N11.bare hn he,B89N17.stage_deficit hn he]

theorem upper (hn : threshold ≤ N) :
    Close87.left N + entire N + 0.356 * countPairs N ≤
      0.98781661809045895 * H N + unusedError N := by
  have h := B89N12.side_joint hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  unfold entire profile C86N08.singles B89N12.triples C86N08.stagePairs
  linarith only [h]

/-- Lower intercepts for the same pair refund, including the high-count
region where the 11 cell is the last marginal cell. -/
theorem fees (hn : threshold ≤ N) (he : Even N) :
    0.05576964887331728 * H N ≤ pairReturn N + 0.1225 * countPairs N ∧
    0.05041641589731728 * H N ≤ pairReturn N + 0.108 * countPairs N ∧
    0.04400733928631728 * H N ≤ pairReturn N + 0.0935 * countPairs N := by
  have h := B89N17.fee_floor hn he
  rw [B89N17.feeFloor,← le_sub_iff_add_le,max_le_iff,max_le_iff] at h
  unfold pairReturn B89N20.pairFee
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h.1,h.2.1,h.2.2,A79N13.sideErr_nonneg N,P13.hpos (above hn)]

/-- The upper bound has slope .356 after the stage deficit is accounted
for. Elimination does not require a sign for the target gap. -/
theorem cross {m z : ℝ} (hn : threshold ≤ N) (hm : 0 ≤ m)
    (h : z + unusedError N < Close87.left N + m * countPairs N + 0.178 * gap N) :
    0.356 * z + m * (entire N - 0.98781661809045895 * H N) <
      (0.356 - m) * (Close87.left N - unusedError N) + 0.063368 * gap N := by
  linarith only [h,mul_le_mul_of_nonneg_left (upper hn) hm]

section Medium
open GoldbachBelowTwo.Sieve
open A81N07 (right stage)
open private Article169.A88N14.panel Article169.A88N14.vertex
  Article169.A88N14.edge Article169.A88N14.weighted from A88N14
open private Article169.A86N11.split_interval from A86N11
open private Article169.A77N01.log_down from A77N01
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.scale from A78N02
open private Article169.A81N07.X from A81N07
open private Article169.B89N20.response from B89N20
local notation "window" => Article169.Next75A19.strip
local notation "weightQ" => Article169.A88N14.weighted
attribute [local irreducible] Mertens52.eps
private def band (N : ℕ) (a b : ℝ) := ∑ q ∈ window N a b, weightQ N q
private theorem join (hn : threshold ≤ N) {a b c r t z : ℝ}
    (ha : a ≤ b) (hb : b ≤ c) (h1 : band N a b ≤ r)
    (h2 : band N b c ≤ t) (hs : r+t ≤ z) : band N a c ≤ z := by
  have h := Article169.A86N11.split_interval hn ha hb
  unfold band
  rw [h.1,sum_union h.2]
  exact (add_le_add h1 h2).trans hs

private theorem node66 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.044990026:ℚ):ℝ)) ≤ A + B * ((3.48993951:ℚ):ℝ)) :
    ((3.48993951:ℚ):ℝ) * buchstabF cBuchstab ((3.48993951:ℚ):ℝ) ≤ A + B * ((3.48993951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 66 (by decide) (a:=0.044990026) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node65 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.043398944:ℚ):ℝ)) ≤ A + B * ((3.47993951:ℚ):ℝ)) :
    ((3.47993951:ℚ):ℝ) * buchstabF cBuchstab ((3.47993951:ℚ):ℝ) ≤ A + B * ((3.47993951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 65 (by decide) (a:=0.043398944) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node64 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.043222037:ℚ):ℝ)) ≤ A + B * ((3.47881951:ℚ):ℝ)) :
    ((3.47881951:ℚ):ℝ) * buchstabF cBuchstab ((3.47881951:ℚ):ℝ) ≤ A + B * ((3.47881951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 64 (by decide) (a:=0.043222037) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node63 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.041654188:ℚ):ℝ)) ≤ A + B * ((3.46881951:ℚ):ℝ)) :
    ((3.46881951:ℚ):ℝ) * buchstabF cBuchstab ((3.46881951:ℚ):ℝ) ≤ A + B * ((3.46881951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 63 (by decide) (a:=0.041654188) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node62 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.040672715:ℚ):ℝ)) ≤ A + B * ((3.46248951:ℚ):ℝ)) :
    ((3.46248951:ℚ):ℝ) * buchstabF cBuchstab ((3.46248951:ℚ):ℝ) ≤ A + B * ((3.46248951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 62 (by decide) (a:=0.040672715) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node61 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.039139786:ℚ):ℝ)) ≤ A + B * ((3.45248951:ℚ):ℝ)) :
    ((3.45248951:ℚ):ℝ) * buchstabF cBuchstab ((3.45248951:ℚ):ℝ) ≤ A + B * ((3.45248951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 61 (by decide) (a:=0.039139786) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node60 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.037628724:ℚ):ℝ)) ≤ A + B * ((3.44248951:ℚ):ℝ)) :
    ((3.44248951:ℚ):ℝ) * buchstabF cBuchstab ((3.44248951:ℚ):ℝ) ≤ A + B * ((3.44248951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 60 (by decide) (a:=0.037628724) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node59 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.036139904:ℚ):ℝ)) ≤ A + B * ((3.43248951:ℚ):ℝ)) :
    ((3.43248951:ℚ):ℝ) * buchstabF cBuchstab ((3.43248951:ℚ):ℝ) ≤ A + B * ((3.43248951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 59 (by decide) (a:=0.036139904) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node58 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.034673708:ℚ):ℝ)) ≤ A + B * ((3.42248951:ℚ):ℝ)) :
    ((3.42248951:ℚ):ℝ) * buchstabF cBuchstab ((3.42248951:ℚ):ℝ) ≤ A + B * ((3.42248951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 58 (by decide) (a:=0.034673708) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node57 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.034510921:ℚ):ℝ)) ≤ A + B * ((3.42136951:ℚ):ℝ)) :
    ((3.42136951:ℚ):ℝ) * buchstabF cBuchstab ((3.42136951:ℚ):ℝ) ≤ A + B * ((3.42136951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 57 (by decide) (a:=0.034510921) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node56 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.033070342:ℚ):ℝ)) ≤ A + B * ((3.41136951:ℚ):ℝ)) :
    ((3.41136951:ℚ):ℝ) * buchstabF cBuchstab ((3.41136951:ℚ):ℝ) ≤ A + B * ((3.41136951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 56 (by decide) (a:=0.033070342) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node55 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.032857696:ℚ):ℝ)) ≤ A + B * ((3.40987951:ℚ):ℝ)) :
    ((3.40987951:ℚ):ℝ) * buchstabF cBuchstab ((3.40987951:ℚ):ℝ) ≤ A + B * ((3.40987951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 55 (by decide) (a:=0.032857696) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node54 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.031444105:ℚ):ℝ)) ≤ A + B * ((3.39987951:ℚ):ℝ)) :
    ((3.39987951:ℚ):ℝ) * buchstabF cBuchstab ((3.39987951:ℚ):ℝ) ≤ A + B * ((3.39987951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 54 (by decide) (a:=0.031444105) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node53 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.030179211:ℚ):ℝ)) ≤ A + B * ((3.39078451:ℚ):ℝ)) :
    ((3.39078451:ℚ):ℝ) * buchstabF cBuchstab ((3.39078451:ℚ):ℝ) ≤ A + B * ((3.39078451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 53 (by decide) (a:=0.030179211) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node52 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.028811667:ℚ):ℝ)) ≤ A + B * ((3.38078451:ℚ):ℝ)) :
    ((3.38078451:ℚ):ℝ) * buchstabF cBuchstab ((3.38078451:ℚ):ℝ) ≤ A + B * ((3.38078451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 52 (by decide) (a:=0.028811667) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node51 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.027468851:ℚ):ℝ)) ≤ A + B * ((3.37078451:ℚ):ℝ)) :
    ((3.37078451:ℚ):ℝ) * buchstabF cBuchstab ((3.37078451:ℚ):ℝ) ≤ A + B * ((3.37078451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 51 (by decide) (a:=0.027468851) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node50 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.026561552:ℚ):ℝ)) ≤ A + B * ((3.36391951:ℚ):ℝ)) :
    ((3.36391951:ℚ):ℝ) * buchstabF cBuchstab ((3.36391951:ℚ):ℝ) ≤ A + B * ((3.36391951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 50 (by decide) (a:=0.026561552) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node49 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.025261423:ℚ):ℝ)) ≤ A + B * ((3.35391951:ℚ):ℝ)) :
    ((3.35391951:ℚ):ℝ) * buchstabF cBuchstab ((3.35391951:ℚ):ℝ) ≤ A + B * ((3.35391951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 49 (by decide) (a:=0.025261423) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node48 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.025069913:ℚ):ℝ)) ≤ A + B * ((3.35242951:ℚ):ℝ)) :
    ((3.35242951:ℚ):ℝ) * buchstabF cBuchstab ((3.35242951:ℚ):ℝ) ≤ A + B * ((3.35242951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 48 (by decide) (a:=0.025069913) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node47 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.023799592:ℚ):ℝ)) ≤ A + B * ((3.34242951:ℚ):ℝ)) :
    ((3.34242951:ℚ):ℝ) * buchstabF cBuchstab ((3.34242951:ℚ):ℝ) ≤ A + B * ((3.34242951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 47 (by decide) (a:=0.023799592) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node46 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.023612568:ℚ):ℝ)) ≤ A + B * ((3.34093951:ℚ):ℝ)) :
    ((3.34093951:ℚ):ℝ) * buchstabF cBuchstab ((3.34093951:ℚ):ℝ) ≤ A + B * ((3.34093951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 46 (by decide) (a:=0.023612568) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node45 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.02237266:ℚ):ℝ)) ≤ A + B * ((3.33093951:ℚ):ℝ)) :
    ((3.33093951:ℚ):ℝ) * buchstabF cBuchstab ((3.33093951:ℚ):ℝ) ≤ A + B * ((3.33093951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 45 (by decide) (a:=0.02237266) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node44 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.021447747:ℚ):ℝ)) ≤ A + B * ((3.32333451:ℚ):ℝ)) :
    ((3.32333451:ℚ):ℝ) * buchstabF cBuchstab ((3.32333451:ℚ):ℝ) ≤ A + B * ((3.32333451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 44 (by decide) (a:=0.021447747) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node43 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.020255644:ℚ):ℝ)) ≤ A + B * ((3.31333451:ℚ):ℝ)) :
    ((3.31333451:ℚ):ℝ) * buchstabF cBuchstab ((3.31333451:ℚ):ℝ) ≤ A + B * ((3.31333451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 43 (by decide) (a:=0.020255644) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node42 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.020123854:ℚ):ℝ)) ≤ A + B * ((3.31221451:ℚ):ℝ)) :
    ((3.31221451:ℚ):ℝ) * buchstabF cBuchstab ((3.31221451:ℚ):ℝ) ≤ A + B * ((3.31221451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 42 (by decide) (a:=0.020123854) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node41 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.018962719:ℚ):ℝ)) ≤ A + B * ((3.30221451:ℚ):ℝ)) :
    ((3.30221451:ℚ):ℝ) * buchstabF cBuchstab ((3.30221451:ℚ):ℝ) ≤ A + B * ((3.30221451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 41 (by decide) (a:=0.018962719) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node40 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.018140307:ℚ):ℝ)) ≤ A + B * ((3.29497951:ℚ):ℝ)) :
    ((3.29497951:ℚ):ℝ) * buchstabF cBuchstab ((3.29497951:ℚ):ℝ) ≤ A + B * ((3.29497951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 40 (by decide) (a:=0.018140307) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node39 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.017028391:ℚ):ℝ)) ≤ A + B * ((3.28497951:ℚ):ℝ)) :
    ((3.28497951:ℚ):ℝ) * buchstabF cBuchstab ((3.28497951:ℚ):ℝ) ≤ A + B * ((3.28497951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 39 (by decide) (a:=0.017028391) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node38 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.01686521:ℚ):ℝ)) ≤ A + B * ((3.28348951:ℚ):ℝ)) :
    ((3.28348951:ℚ):ℝ) * buchstabF cBuchstab ((3.28348951:ℚ):ℝ) ≤ A + B * ((3.28348951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 38 (by decide) (a:=0.01686521) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node37 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.015786954:ℚ):ℝ)) ≤ A + B * ((3.27348951:ℚ):ℝ)) :
    ((3.27348951:ℚ):ℝ) * buchstabF cBuchstab ((3.27348951:ℚ):ℝ) ≤ A + B * ((3.27348951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 37 (by decide) (a:=0.015786954) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node36 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.01498691:ℚ):ℝ)) ≤ A + B * ((3.26588451:ℚ):ℝ)) :
    ((3.26588451:ℚ):ℝ) * buchstabF cBuchstab ((3.26588451:ℚ):ℝ) ≤ A + B * ((3.26588451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 36 (by decide) (a:=0.01498691) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node35 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.013961587:ℚ):ℝ)) ≤ A + B * ((3.25588451:ℚ):ℝ)) :
    ((3.25588451:ℚ):ℝ) * buchstabF cBuchstab ((3.25588451:ℚ):ℝ) ≤ A + B * ((3.25588451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 35 (by decide) (a:=0.013961587) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node34 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.013848662:ℚ):ℝ)) ≤ A + B * ((3.25476451:ℚ):ℝ)) :
    ((3.25476451:ℚ):ℝ) * buchstabF cBuchstab ((3.25476451:ℚ):ℝ) ≤ A + B * ((3.25476451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 34 (by decide) (a:=0.013848662) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node33 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.012857646:ℚ):ℝ)) ≤ A + B * ((3.24476451:ℚ):ℝ)) :
    ((3.24476451:ℚ):ℝ) * buchstabF cBuchstab ((3.24476451:ℚ):ℝ) ≤ A + B * ((3.24476451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 33 (by decide) (a:=0.012857646) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node32 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.012712665:ℚ):ℝ)) ≤ A + B * ((3.24327451:ℚ):ℝ)) :
    ((3.24327451:ℚ):ℝ) * buchstabF cBuchstab ((3.24327451:ℚ):ℝ) ≤ A + B * ((3.24327451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 32 (by decide) (a:=0.012712665) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node31 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.011757827:ℚ):ℝ)) ≤ A + B * ((3.23327451:ℚ):ℝ)) :
    ((3.23327451:ℚ):ℝ) * buchstabF cBuchstab ((3.23327451:ℚ):ℝ) ≤ A + B * ((3.23327451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 31 (by decide) (a:=0.011757827) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node30 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.011086992:ℚ):ℝ)) ≤ A + B * ((3.22603951:ℚ):ℝ)) :
    ((3.22603951:ℚ):ℝ) * buchstabF cBuchstab ((3.22603951:ℚ):ℝ) ≤ A + B * ((3.22603951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 30 (by decide) (a:=0.011086992) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node29 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.010187851:ℚ):ℝ)) ≤ A + B * ((3.21603951:ℚ):ℝ)) :
    ((3.21603951:ℚ):ℝ) * buchstabF cBuchstab ((3.21603951:ℚ):ℝ) ≤ A + B * ((3.21603951:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 29 (by decide) (a:=0.010187851) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node28 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.009526206:ℚ):ℝ)) ≤ A + B * ((3.20843451:ℚ):ℝ)) :
    ((3.20843451:ℚ):ℝ) * buchstabF cBuchstab ((3.20843451:ℚ):ℝ) ≤ A + B * ((3.20843451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 28 (by decide) (a:=0.009526206) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node27 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.008685792:ℚ):ℝ)) ≤ A + B * ((3.19843451:ℚ):ℝ)) :
    ((3.19843451:ℚ):ℝ) * buchstabF cBuchstab ((3.19843451:ℚ):ℝ) ≤ A + B * ((3.19843451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 27 (by decide) (a:=0.008685792) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node26 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.008593787:ℚ):ℝ)) ≤ A + B * ((3.19731451:ℚ):ℝ)) :
    ((3.19731451:ℚ):ℝ) * buchstabF cBuchstab ((3.19731451:ℚ):ℝ) ≤ A + B * ((3.19731451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 26 (by decide) (a:=0.008593787) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node25 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.007791455:ℚ):ℝ)) ≤ A + B * ((3.18731451:ℚ):ℝ)) :
    ((3.18731451:ℚ):ℝ) * buchstabF cBuchstab ((3.18731451:ℚ):ℝ) ≤ A + B * ((3.18731451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 25 (by decide) (a:=0.007791455) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node24 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.007674884:ℚ):ℝ)) ≤ A + B * ((3.18582451:ℚ):ℝ)) :
    ((3.18582451:ℚ):ℝ) * buchstabF cBuchstab ((3.18582451:ℚ):ℝ) ≤ A + B * ((3.18582451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 24 (by decide) (a:=0.007674884) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node23 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.006912727:ℚ):ℝ)) ≤ A + B * ((3.17582451:ℚ):ℝ)) :
    ((3.17582451:ℚ):ℝ) * buchstabF cBuchstab ((3.17582451:ℚ):ℝ) ≤ A + B * ((3.17582451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 23 (by decide) (a:=0.006912727) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node22 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.006802206:ℚ):ℝ)) ≤ A + B * ((3.17433451:ℚ):ℝ)) :
    ((3.17433451:ℚ):ℝ) * buchstabF cBuchstab ((3.17433451:ℚ):ℝ) ≤ A + B * ((3.17433451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 22 (by decide) (a:=0.006802206) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem node21 {A B : ℝ}
    (h : 3.5621452 * (1 + ((0.006081087:ℚ):ℝ)) ≤ A + B * ((3.16433451:ℚ):ℝ)) :
    ((3.16433451:ℚ):ℝ) * buchstabF cBuchstab ((3.16433451:ℚ):ℝ) ≤ A + B * ((3.16433451:ℚ):ℝ) :=
  Article169.A88N14.vertex A B 21 (by decide) (a:=0.006081087) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) h

private theorem seg0 (hn : threshold ≤ N) : band N 0.1345 0.13450535145 ≤ 0.00000076501014701 := by
  refine (Article169.A88N14.panel hn (a:=0.1345) (b:=0.13450535145) (l:=((3.47993951:ℚ):ℝ)) (u:=((3.48993951:ℚ):ℝ))
    1.74442536579189 0.56676651091064 1.09274056297064 0.12774889400682 0.00003978694083
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node65 (by norm_num)) (node66 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg1 (hn : threshold ≤ N) : band N 0.13450535145 0.13462295145 ≤ 0.00001686237975814 := by
  refine (Article169.A88N14.panel hn (a:=0.13450535145) (b:=0.13462295145) (l:=((3.47881951:ℚ):ℝ)) (u:=((3.47993951:ℚ):ℝ))
    1.75874926699065 0.56265037580036 1.09312182473056 0.12780017575383 0.00087393266496
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node64 (by norm_num)) (node65 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg2 (hn : threshold ≤ N) : band N 0.13462295145 0.13567295145 ≤ 0.00015486754510876 := by
  refine (Article169.A88N14.panel hn (a:=0.13462295145) (b:=0.13567295145) (l:=((3.46881951:ℚ):ℝ)) (u:=((3.47881951:ℚ):ℝ))
    1.77322044937051 0.55849057896748 1.09504133062332 0.12805858530244 0.00776930223809
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node63 (by norm_num)) (node64 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg3 (hn : threshold ≤ N) : band N 0.13567295145 0.13633760145 ≤ 0.00010200765419311 := by
  refine (Article169.A88N14.panel hn (a:=0.13567295145) (b:=0.13633760145) (l:=((3.46248951:ℚ):ℝ)) (u:=((3.46881951:ℚ):ℝ))
    1.79464494670149 0.55231427107103 1.09790885144639 0.12844763031585 0.00488695247808
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node62 (by norm_num)) (node63 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg4 (hn : threshold ≤ N) : band N 0.13633760145 0.13738760145 ≤ 0.00016737034549990 := by
  refine (Article169.A88N14.panel hn (a:=0.13633760145) (b:=0.13738760145) (l:=((3.45248951:ℚ):ℝ)) (u:=((3.46248951:ℚ):ℝ))
    1.81632949063473 0.54605156792908 1.10085032197320 0.12884866335222 0.00767196545321
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node61 (by norm_num)) (node62 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg5 (hn : threshold ≤ N) : band N 0.13738760145 0.13843760145 ≤ 0.00017491130631236 := by
  refine (Article169.A88N14.panel hn (a:=0.13738760145) (b:=0.13843760145) (l:=((3.44248951:ℚ):ℝ)) (u:=((3.45248951:ℚ):ℝ))
    1.84322211531729 0.53826222502024 1.10454630967518 0.12935644623758 0.00761355424376
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node60 (by norm_num)) (node61 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg6 (hn : threshold ≤ N) : band N 0.13843760145 0.13948760145 ≤ 0.00018236806170998 := by
  refine (Article169.A88N14.panel hn (a:=0.13843760145) (b:=0.13948760145) (l:=((3.43248951:ℚ):ℝ)) (u:=((3.44248951:ℚ):ℝ))
    1.87049669585142 0.53033930166640 1.10835119927542 0.12988318602762 0.00755602575601
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node59 (by norm_num)) (node60 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg7 (hn : threshold ≤ N) : band N 0.13948760145 0.14053760145 ≤ 0.00018974337552171 := by
  refine (Article169.A88N14.panel hn (a:=0.13948760145) (b:=0.14053760145) (l:=((3.42248951:ℚ):ℝ)) (u:=((3.43248951:ℚ):ℝ))
    1.89815911954644 0.52228030436592 1.11226799155153 0.13042952998759 0.00749936013013
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node58 (by norm_num)) (node59 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg8 (hn : threshold ≤ N) : band N 0.14053760145 0.14065520145 ≤ 0.00002170676526054 := by
  refine (Article169.A88N14.panel hn (a:=0.14053760145) (b:=0.14065520145) (l:=((3.42136951:ℚ):ℝ)) (u:=((3.42248951:ℚ):ℝ))
    1.91369175271460 0.51774190238608 1.11449070392921 0.13074190465386 0.00083643681945
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node57 (by norm_num)) (node58 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg9 (hn : threshold ≤ N) : band N 0.14065520145 0.14170520145 ≤ 0.00019785238376161 := by
  refine (Article169.A88N14.panel hn (a:=0.14065520145) (b:=0.14170520145) (l:=((3.41136951:ℚ):ℝ)) (u:=((3.42136951:ℚ):ℝ))
    1.92938470350445 0.51315515700708 1.11675867658883 0.13106090680519 0.00743733773706
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node56 (by norm_num)) (node57 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg10 (hn : threshold ≤ N) : band N 0.14170520145 0.14186165145 ≤ 0.00003009878100480 := by
  refine (Article169.A88N14.panel hn (a:=0.14170520145) (b:=0.14186165145) (l:=((3.40987951:ℚ):ℝ)) (u:=((3.41136951:ℚ):ℝ))
    1.94569804591182 0.50837310617396 1.11913132898413 0.13139712399083 0.00110344360967
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node55 (by norm_num)) (node56 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg11 (hn : threshold ≤ N) : band N 0.14186165145 0.14291165145 ≤ 0.00020613279620219 := by
  refine (Article169.A88N14.panel hn (a:=0.14186165145) (b:=0.14291165145) (l:=((3.39987951:ℚ):ℝ)) (u:=((3.40987951:ℚ):ℝ))
    1.96217276498571 0.50354163954132 1.12155286093509 0.13174064651243 0.00737432018806
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node54 (by norm_num)) (node55 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg12 (hn : threshold ≤ N) : band N 0.14291165145 0.14386662645 ≤ 0.00019366897345181 := by
  refine (Article169.A88N14.panel hn (a:=0.14291165145) (b:=0.14386662645) (l:=((3.39078451:ℚ):ℝ)) (u:=((3.39987951:ℚ):ℝ))
    1.98982603581624 0.49540803635062 1.12565834806889 0.13232736845873 0.00666004787332
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node53 (by norm_num)) (node54 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg13 (hn : threshold ≤ N) : band N 0.14386662645 0.14491662645 ≤ 0.00021968307913116 := by
  refine (Article169.A88N14.panel hn (a:=0.14386662645) (b:=0.14491662645) (l:=((3.38078451:ℚ):ℝ)) (u:=((3.39078451:ℚ):ℝ))
    2.01786445602658 0.48713902953888 1.12988000386951 0.13293472383680 0.00727192187584
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node52 (by norm_num)) (node53 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg14 (hn : threshold ≤ N) : band N 0.14491662645 0.14596662645 ≤ 0.00022667927305233 := by
  refine (Article169.A88N14.panel hn (a:=0.14491662645) (b:=0.14596662645) (l:=((3.37078451:ℚ):ℝ)) (u:=((3.38078451:ℚ):ℝ))
    2.04764400392035 0.47833055688832 1.13442695164697 0.13359365216935 0.00721942256924
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node51 (by norm_num)) (node52 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg15 (hn : threshold ≤ N) : band N 0.14596662645 0.14668745145 ≤ 0.00015963018760026 := by
  refine (Article169.A88N14.panel hn (a:=0.14596662645) (b:=0.14668745145) (l:=((3.36391951:ℚ):ℝ)) (u:=((3.37078451:ℚ):ℝ))
    2.07308249965024 0.47078379866203 1.13836127741154 0.13416793242856 0.00492613301579
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node50 (by norm_num)) (node51 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg16 (hn : threshold ≤ N) : band N 0.14668745145 0.14773745145 ≤ 0.00023833105089005 := by
  refine (Article169.A88N14.panel hn (a:=0.14668745145) (b:=0.14773745145) (l:=((3.35391951:ℚ):ℝ)) (u:=((3.36391951:ℚ):ℝ))
    2.09884666158649 0.46312482767308 1.14239752051952 0.13475999864351 0.00713257907942
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node49 (by norm_num)) (node50 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg17 (hn : threshold ≤ N) : band N 0.14773745145 0.14789390145 ≤ 0.00003609660805048 := by
  refine (Article169.A88N14.panel hn (a:=0.14773745145) (b:=0.14789390145) (l:=((3.35242951:ℚ):ℝ)) (u:=((3.35391951:ℚ):ℝ))
    2.11656068231032 0.45784323976645 1.14519667937995 0.13517353923975 0.00105841287177
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node48 (by norm_num)) (node49 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg18 (hn : threshold ≤ N) : band N 0.14789390145 0.14894390145 ≤ 0.00024616837244083 := by
  refine (Article169.A88N14.panel hn (a:=0.14789390145) (b:=0.14894390145) (l:=((3.34242951:ℚ):ℝ)) (u:=((3.35242951:ℚ):ℝ))
    2.13445076987343 0.45250678526092 1.14805286515822 0.13559595169776 0.00707460012916
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node47 (by norm_num)) (node48 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg19 (hn : threshold ≤ N) : band N 0.14894390145 0.14910035145 ≤ 0.00003725848696160 := by
  refine (Article169.A88N14.panel hn (a:=0.14894390145) (b:=0.14910035145) (l:=((3.34093951:ℚ):ℝ)) (u:=((3.34242951:ℚ):ℝ))
    2.15246055658018 0.44711855294282 1.15094569225305 0.13602682065149 0.00104984419492
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node46 (by norm_num)) (node47 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg20 (hn : threshold ≤ N) : band N 0.14910035145 0.15015035145 ≤ 0.00025392798519596 := by
  refine (Article169.A88N14.panel hn (a:=0.14910035145) (b:=0.15015035145) (l:=((3.33093951:ℚ):ℝ)) (u:=((3.34093951:ℚ):ℝ))
    2.17065304090739 0.44167323306416 1.15389743826887 0.13646692701984 0.00701755617516
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node45 (by norm_num)) (node46 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg21 (hn : threshold ≤ N) : band N 0.15015035145 0.15094887645 ≤ 0.00019759449665027 := by
  refine (Article169.A88N14.panel hn (a:=0.15015035145) (b:=0.15094887645) (l:=((3.32333451:ℚ):ℝ)) (u:=((3.33093951:ℚ):ℝ))
    2.19879434827404 0.43322477361836 1.15850441237798 0.13715866580144 0.00530407784609
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node44 (by norm_num)) (node45 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg22 (hn : threshold ≤ N) : band N 0.15094887645 0.15199887645 ≤ 0.00026567446016449 := by
  refine (Article169.A88N14.panel hn (a:=0.15094887645) (b:=0.15199887645) (l:=((3.31333451:ℚ):ℝ)) (u:=((3.32333451:ℚ):ℝ))
    2.22730980688945 0.42464439793556 1.16323361805835 0.13787253408539 0.00693191611060
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node43 (by norm_num)) (node44 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg23 (hn : threshold ≤ N) : band N 0.15199887645 0.15211647645 ≤ 0.00003016706576737 := by
  refine (Article169.A88N14.panel hn (a:=0.15199887645) (b:=0.15211647645) (l:=((3.31221451:ℚ):ℝ)) (u:=((3.31333451:ℚ):ℝ))
    2.24549353394569 0.41915635348929 1.16627529355255 0.13833486534304 0.00077339078570
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node42 (by norm_num)) (node43 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg24 (hn : threshold ≤ N) : band N 0.15211647645 0.15316647645 ≤ 0.00027300973343657 := by
  refine (Article169.A88N14.panel hn (a:=0.15211647645) (b:=0.15316647645) (l:=((3.30221451:ℚ):ℝ)) (u:=((3.31221451:ℚ):ℝ))
    2.26385382397069 0.41361314668020 1.16937735598767 0.13880674015040 0.00687889140515
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node41 (by norm_num)) (node42 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg25 (hn : threshold ≤ N) : band N 0.15316647645 0.15392615145 ≤ 0.00020160401753588 := by
  refine (Article169.A88N14.panel hn (a:=0.15316647645) (b:=0.15392615145) (l:=((3.29497951:ℚ):ℝ)) (u:=((3.30221451:ℚ):ℝ))
    2.29258110842658 0.40491374681720 1.17427159164625 0.13955637298114 0.00494754012699
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node40 (by norm_num)) (node41 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg26 (hn : threshold ≤ N) : band N 0.15392615145 0.15497615145 ≤ 0.00028425808684765 := by
  refine (Article169.A88N14.panel hn (a:=0.15392615145) (b:=0.15497615145) (l:=((3.28497951:ℚ):ℝ)) (u:=((3.29497951:ℚ):ℝ))
    2.32168606639262 0.39608062422032 1.17929344574474 0.14032936765566 0.00679829210793
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node39 (by norm_num)) (node40 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg27 (hn : threshold ≤ N) : band N 0.15497615145 0.15513260145 ≤ 0.00004290826467402 := by
  refine (Article169.A88N14.panel hn (a:=0.15497615145) (b:=0.15513260145) (l:=((3.28348951:ℚ):ℝ)) (u:=((3.28497951:ℚ):ℝ))
    2.34127626042078 0.39011705763839 1.18270240672368 0.14085767530862 0.00100900095086
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node38 (by norm_num)) (node39 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg28 (hn : threshold ≤ N) : band N 0.15513260145 0.15618260145 ≤ 0.00029168023745080 := by
  refine (Article169.A88N14.panel hn (a:=0.15513260145) (b:=0.15618260145) (l:=((3.27348951:ℚ):ℝ)) (u:=((3.28348951:ℚ):ℝ))
    2.36106458480013 0.38409044347712 1.18618017597560 0.14139719069991 0.00674560041873
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node37 (by norm_num)) (node38 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg29 (hn : threshold ≤ N) : band N 0.15618260145 0.15698112645 ≤ 0.00022611671779076 := by
  refine (Article169.A88N14.panel hn (a:=0.15618260145) (b:=0.15698112645) (l:=((3.26588451:ℚ):ℝ)) (u:=((3.27348951:ℚ):ℝ))
    2.39168384074178 0.37473673824968 1.19160809790799 0.14224493766778 0.00509973958976
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node36 (by norm_num)) (node37 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg30 (hn : threshold ≤ N) : band N 0.15698112645 0.15803112645 ≤ 0.00030294177059944 := by
  refine (Article169.A88N14.panel hn (a:=0.15698112645) (b:=0.15803112645) (l:=((3.25588451:ℚ):ℝ)) (u:=((3.26588451:ℚ):ℝ))
    2.42271561551558 0.36523494028996 1.19717933653565 0.14311951698327 0.00666643204475
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node35 (by norm_num)) (node36 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg31 (hn : threshold ≤ N) : band N 0.15803112645 0.15814872645 ≤ 0.00003432463766118 := by
  refine (Article169.A88N14.panel hn (a:=0.15803112645) (b:=0.15814872645) (l:=((3.25476451:ℚ):ℝ)) (u:=((3.25588451:ℚ):ℝ))
    2.44250641187596 0.35915647027679 1.20076247576521 0.14368576451195 0.00074388044870
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node34 (by norm_num)) (node35 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg32 (hn : threshold ≤ N) : band N 0.15814872645 0.15919872645 ≤ 0.00030999044111056 := by
  refine (Article169.A88N14.panel hn (a:=0.15814872645) (b:=0.15919872645) (l:=((3.24476451:ℚ):ℝ)) (u:=((3.25476451:ℚ):ℝ))
    2.46249776631578 0.35301428875232 1.20441648662864 0.14426364167643 0.00661737677109
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node33 (by norm_num)) (node34 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg33 (hn : threshold ≤ N) : band N 0.15919872645 0.15935517645 ≤ 0.00004672808685056 := by
  refine (Article169.A88N14.panel hn (a:=0.15919872645) (b:=0.15935517645) (l:=((3.24327451:ℚ):ℝ)) (u:=((3.24476451:ℚ):ℝ))
    2.48329021076224 0.34660629076591 1.20823916663633 0.14487220746528 0.00098225142529
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node32 (by norm_num)) (node33 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg34 (hn : threshold ≤ N) : band N 0.15935517645 0.16040517645 ≤ 0.00031722474892144 := by
  refine (Article169.A88N14.panel hn (a:=0.15935517645) (b:=0.16040517645) (l:=((3.23327451:ℚ):ℝ)) (u:=((3.24327451:ℚ):ℝ))
    2.50430381091603 0.34012715984776 1.21213904427019 0.14549367315376 0.00656744192619
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node31 (by norm_num)) (node32 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg35 (hn : threshold ≤ N) : band N 0.16040517645 0.16116485145 ≤ 0.00023341446608648 := by
  refine (Article169.A88N14.panel hn (a:=0.16040517645) (b:=0.16116485145) (l:=((3.22603951:ℚ):ℝ)) (u:=((3.23327451:ℚ):ℝ))
    2.53612634943503 0.33028495856835 1.21809551064260 0.14644912119325 0.00472479613967
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node30 (by norm_num)) (node31 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg36 (hn : threshold ≤ N) : band N 0.16116485145 0.16221485145 ≤ 0.00032798975097564 := by
  refine (Article169.A88N14.panel hn (a:=0.16116485145) (b:=0.16221485145) (l:=((3.21603951:ℚ):ℝ)) (u:=((3.22603951:ℚ):ℝ))
    2.56837990159239 0.32028707972732 1.22420684312806 0.14743405318543 0.00649393688325
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node29 (by norm_num)) (node30 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg37 (hn : threshold ≤ N) : band N 0.16221485145 0.16301337645 ≤ 0.00025358831086475 := by
  refine (Article169.A88N14.panel hn (a:=0.16221485145) (b:=0.16301337645) (l:=((3.20843451:ℚ):ℝ)) (u:=((3.21603951:ℚ):ℝ))
    2.60174876655505 0.30991131635162 1.23059930964472 0.14847100619183 0.00491056148333
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node28 (by norm_num)) (node29 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg38 (hn : threshold ≤ N) : band N 0.16301337645 0.16406337645 ≤ 0.00033888831542787 := by
  refine (Article169.A88N14.panel hn (a:=0.16301337645) (b:=0.16406337645) (l:=((3.19843451:ℚ):ℝ)) (u:=((3.20843451:ℚ):ℝ))
    2.63557736661801 0.29936766961128 1.23716027595489 0.14954053146282 0.00642053339298
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node27 (by norm_num)) (node28 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg39 (hn : threshold ≤ N) : band N 0.16406337645 0.16418097645 ≤ 0.00003833854581171 := by
  refine (Article169.A88N14.panel hn (a:=0.16406337645) (b:=0.16418097645) (l:=((3.19731451:ℚ):ℝ)) (u:=((3.19843451:ℚ):ℝ))
    2.65715714953698 0.29262068671965 1.24138009520841 0.15023284925756 0.00071653939507
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node26 (by norm_num)) (node27 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg40 (hn : threshold ≤ N) : band N 0.16418097645 0.16523097645 ≤ 0.00034572637702067 := by
  refine (Article169.A88N14.panel hn (a:=0.16418097645) (b:=0.16523097645) (l:=((3.18731451:ℚ):ℝ)) (u:=((3.19731451:ℚ):ℝ))
    2.67895764991864 0.28580230826064 1.24568297933277 0.15093930097465 0.00637501794836
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node25 (by norm_num)) (node26 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg41 (hn : threshold ≤ N) : band N 0.16523097645 0.16538742645 ≤ 0.00005203721929304 := by
  refine (Article169.A88N14.panel hn (a:=0.16523097645) (b:=0.16538742645) (l:=((3.18582451:ℚ):ℝ)) (u:=((3.18731451:ℚ):ℝ))
    2.70163809053537 0.27868646181826 1.25018483688948 0.15168314729459 0.00094640836871
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node24 (by norm_num)) (node25 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg42 (hn : threshold ≤ N) : band N 0.16538742645 0.16643742645 ≤ 0.00035275810211712 := by
  refine (Article169.A88N14.panel hn (a:=0.16538742645) (b:=0.16643742645) (l:=((3.17582451:ℚ):ℝ)) (u:=((3.18582451:ℚ):ℝ))
    2.72456032694121 0.27149138991964 1.25477717288803 0.15244266192678 0.00632866101117
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node23 (by norm_num)) (node24 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg43 (hn : threshold ≤ N) : band N 0.16643742645 0.16659387645 ≤ 0.00005308251742316 := by
  refine (Article169.A88N14.panel hn (a:=0.16643742645) (b:=0.16659387645) (l:=((3.17433451:ℚ):ℝ)) (u:=((3.17582451:ℚ):ℝ))
    2.74764435374279 0.26422271788537 1.25942876982475 0.15321686174981 0.00093955138839
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node22 (by norm_num)) (node23 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem seg44 (hn : threshold ≤ N) : band N 0.16659387645 0.16675 ≤ 0.00005310660809297 := by
  refine (Article169.A88N14.panel hn (a:=0.16659387645) (b:=0.16675) (l:=((3.16433451:ℚ):ℝ)) (u:=((3.17433451:ℚ):ℝ))
    2.77097463133196 0.25687305844788 1.26147108565151 0.15355709906033 0.00093671174091
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.A88N14.edge]) (by norm_num [Article169.A88N14.edge])
    (by norm_num) (by norm_num) (by norm_num)
    (node21 (by norm_num)) (node22 (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])).trans (by norm_num)

private theorem part0 (hn : threshold ≤ N) : band N 0.1345 0.13462295145 ≤ 0.00001762738990515 :=
  join hn (by norm_num) (by norm_num) (seg0 hn) (seg1 hn) (by norm_num)

private theorem part1 (hn : threshold ≤ N) : band N 0.13462295145 0.13633760145 ≤ 0.00025687519930187 :=
  join hn (by norm_num) (by norm_num) (seg2 hn) (seg3 hn) (by norm_num)

private theorem part2 (hn : threshold ≤ N) : band N 0.13633760145 0.13843760145 ≤ 0.00034228165181226 :=
  join hn (by norm_num) (by norm_num) (seg4 hn) (seg5 hn) (by norm_num)

private theorem part3 (hn : threshold ≤ N) : band N 0.13843760145 0.14053760145 ≤ 0.00037211143723169 :=
  join hn (by norm_num) (by norm_num) (seg6 hn) (seg7 hn) (by norm_num)

private theorem part4 (hn : threshold ≤ N) : band N 0.14053760145 0.14170520145 ≤ 0.00021955914902215 :=
  join hn (by norm_num) (by norm_num) (seg8 hn) (seg9 hn) (by norm_num)

private theorem part5 (hn : threshold ≤ N) : band N 0.14170520145 0.14291165145 ≤ 0.00023623157720699 :=
  join hn (by norm_num) (by norm_num) (seg10 hn) (seg11 hn) (by norm_num)

private theorem part6 (hn : threshold ≤ N) : band N 0.14291165145 0.14491662645 ≤ 0.00041335205258297 :=
  join hn (by norm_num) (by norm_num) (seg12 hn) (seg13 hn) (by norm_num)

private theorem part7 (hn : threshold ≤ N) : band N 0.14491662645 0.14668745145 ≤ 0.00038630946065259 :=
  join hn (by norm_num) (by norm_num) (seg14 hn) (seg15 hn) (by norm_num)

private theorem part8 (hn : threshold ≤ N) : band N 0.14668745145 0.14789390145 ≤ 0.00027442765894053 :=
  join hn (by norm_num) (by norm_num) (seg16 hn) (seg17 hn) (by norm_num)

private theorem part9 (hn : threshold ≤ N) : band N 0.14789390145 0.14910035145 ≤ 0.00028342685940243 :=
  join hn (by norm_num) (by norm_num) (seg18 hn) (seg19 hn) (by norm_num)

private theorem part10 (hn : threshold ≤ N) : band N 0.14910035145 0.15094887645 ≤ 0.00045152248184623 :=
  join hn (by norm_num) (by norm_num) (seg20 hn) (seg21 hn) (by norm_num)

private theorem part11 (hn : threshold ≤ N) : band N 0.15094887645 0.15211647645 ≤ 0.00029584152593186 :=
  join hn (by norm_num) (by norm_num) (seg22 hn) (seg23 hn) (by norm_num)

private theorem part12 (hn : threshold ≤ N) : band N 0.15211647645 0.15392615145 ≤ 0.00047461375097245 :=
  join hn (by norm_num) (by norm_num) (seg24 hn) (seg25 hn) (by norm_num)

private theorem part13 (hn : threshold ≤ N) : band N 0.15392615145 0.15513260145 ≤ 0.00032716635152167 :=
  join hn (by norm_num) (by norm_num) (seg26 hn) (seg27 hn) (by norm_num)

private theorem part14 (hn : threshold ≤ N) : band N 0.15513260145 0.15698112645 ≤ 0.00051779695524156 :=
  join hn (by norm_num) (by norm_num) (seg28 hn) (seg29 hn) (by norm_num)

private theorem part15 (hn : threshold ≤ N) : band N 0.15698112645 0.15814872645 ≤ 0.00033726640826062 :=
  join hn (by norm_num) (by norm_num) (seg30 hn) (seg31 hn) (by norm_num)

private theorem part16 (hn : threshold ≤ N) : band N 0.15814872645 0.15935517645 ≤ 0.00035671852796112 :=
  join hn (by norm_num) (by norm_num) (seg32 hn) (seg33 hn) (by norm_num)

private theorem part17 (hn : threshold ≤ N) : band N 0.15935517645 0.16116485145 ≤ 0.00055063921500792 :=
  join hn (by norm_num) (by norm_num) (seg34 hn) (seg35 hn) (by norm_num)

private theorem part18 (hn : threshold ≤ N) : band N 0.16116485145 0.16301337645 ≤ 0.00058157806184039 :=
  join hn (by norm_num) (by norm_num) (seg36 hn) (seg37 hn) (by norm_num)

private theorem part19 (hn : threshold ≤ N) : band N 0.16301337645 0.16418097645 ≤ 0.00037722686123958 :=
  join hn (by norm_num) (by norm_num) (seg38 hn) (seg39 hn) (by norm_num)

private theorem part20 (hn : threshold ≤ N) : band N 0.16418097645 0.16538742645 ≤ 0.00039776359631371 :=
  join hn (by norm_num) (by norm_num) (seg40 hn) (seg41 hn) (by norm_num)

private theorem part21 (hn : threshold ≤ N) : band N 0.16538742645 0.16659387645 ≤ 0.00040584061954028 :=
  join hn (by norm_num) (by norm_num) (seg42 hn) (seg43 hn) (by norm_num)

private theorem part22 (hn : threshold ≤ N) : band N 0.1345 0.13633760145 ≤ 0.00027450258920702 :=
  join hn (by norm_num) (by norm_num) (part0 hn) (part1 hn) (by norm_num)

private theorem part23 (hn : threshold ≤ N) : band N 0.13633760145 0.14053760145 ≤ 0.00071439308904395 :=
  join hn (by norm_num) (by norm_num) (part2 hn) (part3 hn) (by norm_num)

private theorem part24 (hn : threshold ≤ N) : band N 0.14053760145 0.14291165145 ≤ 0.00045579072622914 :=
  join hn (by norm_num) (by norm_num) (part4 hn) (part5 hn) (by norm_num)

private theorem part25 (hn : threshold ≤ N) : band N 0.14291165145 0.14668745145 ≤ 0.00079966151323556 :=
  join hn (by norm_num) (by norm_num) (part6 hn) (part7 hn) (by norm_num)

private theorem part26 (hn : threshold ≤ N) : band N 0.14668745145 0.14910035145 ≤ 0.00055785451834296 :=
  join hn (by norm_num) (by norm_num) (part8 hn) (part9 hn) (by norm_num)

private theorem part27 (hn : threshold ≤ N) : band N 0.14910035145 0.15211647645 ≤ 0.00074736400777809 :=
  join hn (by norm_num) (by norm_num) (part10 hn) (part11 hn) (by norm_num)

private theorem part28 (hn : threshold ≤ N) : band N 0.15211647645 0.15513260145 ≤ 0.00080178010249412 :=
  join hn (by norm_num) (by norm_num) (part12 hn) (part13 hn) (by norm_num)

private theorem part29 (hn : threshold ≤ N) : band N 0.15513260145 0.15814872645 ≤ 0.00085506336350218 :=
  join hn (by norm_num) (by norm_num) (part14 hn) (part15 hn) (by norm_num)

private theorem part30 (hn : threshold ≤ N) : band N 0.15814872645 0.16116485145 ≤ 0.00090735774296904 :=
  join hn (by norm_num) (by norm_num) (part16 hn) (part17 hn) (by norm_num)

private theorem part31 (hn : threshold ≤ N) : band N 0.16116485145 0.16418097645 ≤ 0.00095880492307997 :=
  join hn (by norm_num) (by norm_num) (part18 hn) (part19 hn) (by norm_num)

private theorem part32 (hn : threshold ≤ N) : band N 0.16418097645 0.16659387645 ≤ 0.00080360421585399 :=
  join hn (by norm_num) (by norm_num) (part20 hn) (part21 hn) (by norm_num)

private theorem part33 (hn : threshold ≤ N) : band N 0.1345 0.14053760145 ≤ 0.00098889567825097 :=
  join hn (by norm_num) (by norm_num) (part22 hn) (part23 hn) (by norm_num)

private theorem part34 (hn : threshold ≤ N) : band N 0.14053760145 0.14668745145 ≤ 0.00125545223946470 :=
  join hn (by norm_num) (by norm_num) (part24 hn) (part25 hn) (by norm_num)

private theorem part35 (hn : threshold ≤ N) : band N 0.14668745145 0.15211647645 ≤ 0.00130521852612105 :=
  join hn (by norm_num) (by norm_num) (part26 hn) (part27 hn) (by norm_num)

private theorem part36 (hn : threshold ≤ N) : band N 0.15211647645 0.15814872645 ≤ 0.00165684346599630 :=
  join hn (by norm_num) (by norm_num) (part28 hn) (part29 hn) (by norm_num)

private theorem part37 (hn : threshold ≤ N) : band N 0.15814872645 0.16418097645 ≤ 0.00186616266604901 :=
  join hn (by norm_num) (by norm_num) (part30 hn) (part31 hn) (by norm_num)

private theorem part38 (hn : threshold ≤ N) : band N 0.16418097645 0.16675 ≤ 0.00085671082394696 :=
  join hn (by norm_num) (by norm_num) (part32 hn) (seg44 hn) (by norm_num)

private theorem part39 (hn : threshold ≤ N) : band N 0.1345 0.14668745145 ≤ 0.00224434791771567 :=
  join hn (by norm_num) (by norm_num) (part33 hn) (part34 hn) (by norm_num)

private theorem part40 (hn : threshold ≤ N) : band N 0.14668745145 0.15814872645 ≤ 0.00296206199211735 :=
  join hn (by norm_num) (by norm_num) (part35 hn) (part36 hn) (by norm_num)

private theorem part41 (hn : threshold ≤ N) : band N 0.15814872645 0.16675 ≤ 0.00272287348999597 :=
  join hn (by norm_num) (by norm_num) (part37 hn) (part38 hn) (by norm_num)

private theorem part42 (hn : threshold ≤ N) : band N 0.1345 0.15814872645 ≤ 0.00520640990983302 :=
  join hn (by norm_num) (by norm_num) (part39 hn) (part40 hn) (by norm_num)

private theorem part43 (hn : threshold ≤ N) : band N 0.1345 0.16675 ≤ 0.00792928339982899 :=
  join hn (by norm_num) (by norm_num) (part42 hn) (part41 hn) (by norm_num)


theorem envelope (hn : threshold ≤ N) :
    (∑ q ∈ right N, weightQ N q) ≤ 0.00792928339982899 := part43 hn

theorem medium_price (hn : threshold ≤ N) (he : Even N) :
    B89N12.medium N ≤ 0.08479946502986894 * H N := by
  have hx : 0 ≤ Article169.A81N07.X N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have h := mul_le_mul_of_nonneg_left (envelope hn) hx
  have ht := Article169.B89N20.response hn he
  unfold Article169.A81N07.X at h ht
  unfold B89N12.medium
  linarith only [ht,h,Article169.A78N02.scale hn he,P13.hpos (above hn)]

#print axioms medium_price
end Medium
theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.310534873138096396 * H N + unusedError N + recovered N <
      Close87.left N + 0.178 * gap N := by
  unfold recovered stageReturn pairReturn
  linarith only [B89N20.cancel hn,direct hn he,B89N20.pads hn he,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.31052548176 * H N + unusedError N + Tight89.extra N <
      Close87.left N + 0.178 * gap N := by
  have h := improved hn he
  unfold Tight89.extra
  rw [add_max,add_max,max_lt_iff,max_lt_iff]
  refine ⟨by linarith only [h,B89N20.recovered_nn hn he,P13.hpos (above hn)],?_,?_⟩
  · unfold recovered at h
    linarith only [h,B89N20.stage_nn hn he,(fees hn he).2.1,A79N13.anchorErr_nonneg N,P13.hpos (above hn)]
  linarith only [clipped hn he]

#print axioms lower
#print axioms improved

/-- The actual medium payment is common to both alternatives. -/
def room (N : ℕ) := 0.08479946502986894 * H N - B89N12.medium N

def bonus (N : ℕ) := room N + max
    (pairReturn N + 0.178 * A79N13.anchorErr N)
    (0.077794654450961752 * H N + balanceReturn N - 0.178 * countPairs N)

theorem room_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ room N :=
  sub_nonneg.mpr (medium_price hn he)

theorem bonus_ge (_hn : threshold ≤ N) : room N + pairReturn N ≤ bonus N := by
  unfold bonus
  exact add_le_add le_rfl ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (A79N13.anchorErr_nonneg N))).trans (le_max_left _ _))

theorem bonus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N :=
  (add_nonneg (room_nn hn he) (B89N20.pair_nn hn he)).trans (bonus_ge hn)

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    0.310539382408463471 * H N + unusedError N + bonus N <
      Close87.left N + 0.178 * gap N := by
  unfold bonus
  rw [add_max,add_max,max_lt_iff]
  constructor
  · have h := improved hn he
    unfold recovered stageReturn at h
    unfold room B89N12.medium
    linarith only [h]
  have h := clipped hn he
  unfold B89N14.rebate at h
  unfold room B89N12.medium
  linarith only [h]

theorem flat (hn : threshold ≤ N) (he : Even N) :
    0.310539382408463471 * H N + unusedError N <
      Close87.left N + 0.178 * gap N := by
  linarith only [sharp hn he,bonus_nn hn he]

theorem profile_cross (hn : threshold ≤ N) (he : Even N) :
    0.0935 * (entire N - 0.50971988 * H N) + 0.356 * room N <
      0.2625 * (Close87.left N - unusedError N - 0.310539382408463471 * H N) +
      0.063368 * gap N := by
  linarith only [sharp hn he,bonus_ge hn,upper hn,(fees hn he).2.2,P13.hpos (above hn)]

theorem clipped_cross (hn : threshold ≤ N) (he : Even N) :
    entire N + 2 * B89N14.rebate N + unusedError N <
      Close87.left N + 0.211176345659870624 * H N + 0.356 * gap N := by
  linarith only [upper hn,clipped hn he]

theorem forcing (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hl : Close87.left N ≤ 0.311 * H N + unusedError N) :
    0.46574 * H N < countPairs N ∧ 0.325936 * H N < C86N08.stagePairs N ∧
    entire N + 2 * B89N14.rebate N < 0.522177 * H N ∧
    entire N + 3.807 * room N < 0.511014 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp := P13.hpos (above hn)
  have hc : 0.46574 * H N < countPairs N := by
    linarith only [sharp hn he,bonus_ge hn,(fees hn he).2.2,room_nn hn he,hp,hg,hl]
  refine ⟨hc,?_,?_,?_⟩
  · linarith only [hc,B89N17.stage_deficit hn he,hp]
  · linarith only [clipped_cross hn he,hl,hg,hp]
  linarith only [profile_cross hn he,hl,hg,hp,room_nn hn he]

#print axioms sharp
#print axioms flat
#print axioms bonus_nn
#print axioms profile_cross
#print axioms clipped_cross
#print axioms forcing


section Consequences
open Cut87 (bill)
open C86N04 (peak)
open B89N17 (fringe fringe_bill)

theorem split_peak (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + bill N (peak N) + 0.0620016039864 * H N := by
  have hs : fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) + bill N (fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ fringe N = Panel87.middle N by
      ext p; simp [fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [fringe_bill hn he,h2,hx,hi,hr,hp',B89N05.Triangle.central hn he]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.248439778422063471 * H N + unusedError N + bonus N <
      Close87.net N + 0.178 * gap N := by
  linarith only [sharp hn he,split_peak hn he,B89N17.Peak.peak_bill hn he]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.174346283422063471 * H N + bonus N <
      Bill88.net N (A88N04.three N) + 0.178 * gap N := by
  have h := split_peak hn he
  unfold Close87.net at h
  unfold Bill88.net Bill88.reserve
  linarith only [sharp hn he,h,B89N17.separate hn,A88N04.quartic hn he]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.097057414637361255 * H N + bonus N <
      Bill88.net N (Reduce88.survivor N) + 0.178 * gap N := by
  have h := triples hn he
  unfold Bill88.net at h ⊢
  linarith only [h,Reduce88.remove_prefix hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.548339897520589735 * H N + (500/89) * bonus N < ((Reduce88.survivor N).card:ℝ) + gap N ∧
    0.982547025524534769 * H N + (500/89) * bonus N < ((A88N04.three N).card:ℝ) + gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := triples hn he
  have h' := survivor hn he
  unfold Bill88.net at h h'
  have hw := B89N05.paid_composites hn
  have hp := Nat.cast_nonneg (α:=ℝ) (B89N05.composites N).card
  constructor
  · linarith only [h',B89N05.reserve_floor hn he,hw,hp,A78N17.plus_nonneg N,
      Reduce88.subset_price hn ht,P13.hpos (above hn)]
  · linarith only [h,B89N05.reserve_floor hn he,hw,hp,A78N17.plus_nonneg N,
      Reduce88.subset_price hn hs,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Close87.left N ≤ 0.310539382408463471 * H N + unusedError N + bonus N ∨
      Close87.left N ≤ 0.31052548176 * H N + unusedError N + Tight89.extra N ∨
      Bill88.net N (Reduce88.survivor N) ≤ 0.097057414637361255 * H N + bonus N ∨
      (Close87.left N ≤ 0.311 * H N + unusedError N ∧
       (countPairs N ≤ 0.46574 * H N ∨ C86N08.stagePairs N ≤ 0.325936 * H N ∨
        0.511014 * H N ≤ profile N + 3.807 * room N))) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  rcases h with h|h|h|⟨hl,h⟩
  · linarith only [sharp hn he,h,hg]
  · linarith only [lower hn he,h,hg]
  · linarith only [survivor hn he,h,hg]
  obtain ⟨hc,hs,_,ht⟩ := forcing hn he hd hl
  rcases h with h|h|h
  · exact hc.not_ge h
  · exact hs.not_ge h
  linarith only [h,ht,entire_ge hn he]

#print axioms panel
#print axioms triples
#print axioms survivor
#print axioms density
#print axioms point
end Consequences
end Article169.A90N12
