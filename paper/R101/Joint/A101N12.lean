import Joint100
import A99N16
import A100N11

/-! Shell charge after refunds, and the price of discarding negative rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A101N12
open Real Finset
open A93N11 (strip outer mid shell)
open A94N19 (negativeSaved tight screened back live)
open A100N12 (packed debt)
open Joint100 (sideBound)
open B90N03.Lower (mass lw retained)
open A90N09.Joint (payment z)
open A88N05 (region PrimeBand)
open Annulus94 (support)
open A96N11 (adjusted)
open A100N07 (paid)
open Cover94 (primeShell)
open C86N05 (rem)
variable {N : ℕ}

/-- Effective cost with exactly the two shell refunds in Joint100. -/
def bill (N : ℕ) := (((tight N).card:ℝ) - negativeSaved N - debt N) / 2

theorem paired_cap (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 6.737513802802622038297308348243814309 * (CN N / log N) := by
  rw [B90N03.Lower.mass_eq hn]
  refine (BL05.lower_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666)
    (A90N09.Joint.radius N)).2.trans ?_
  rw [← mul_div_assoc]
  refine (le_div_iff₀ (A95N10.logpos hn)).mpr ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    A94N11.buchstab_lower (Sift.positive_density he 0.16666666666666666666).le)
      (log_natCast_nonneg N)
  linarith only [h,A93N08.paired_density hn he,Sector.cn N]

theorem scale_upper (hn : threshold ≤ N) :
    CN N / log N * (shell N).card ≤ 0.000115714927967549575858108813478816442 * H N := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine (mul_le_mul_of_nonneg_left (A99N16.volumes hn).2
    (div_nonneg hp (log_natCast_nonneg N))).trans_eq ?_
  unfold H
  ring

theorem price_cap (hn : threshold ≤ N) (he : Even N) :
    A100N12.unitPrice N ≤ 6.737513802802622038297308348243814309 * (CN N / log N) := by
  have h : 0 ≤ CN N := by linarith only [Sector.cn N]
  unfold A100N12.unitPrice A96N11.extra
  linarith only [paired_cap hn he,show 0 ≤ 1/10^45 * CN N / log N from
    div_nonneg (by positivity) (log_natCast_nonneg _)]

theorem bill_packed (hn : threshold ≤ N) (he : Even N) :
    bill N + packed N / 2 ∈ Set.Ioo
      (0.00032082990427761660463721914575869863876 * H N)
      (0.000389815462185838213404997488486912213 * H N) := by
  have hl := mul_le_mul_of_nonneg_right (A100N12.unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  have hu := mul_le_mul_of_nonneg_right (price_cap hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  unfold bill
  constructor
  · linarith only [hl,A100N12.scale hn,A100N12.identity hn,P13.hpos (above hn)]
  · linarith only [hu,scale_upper hn,A100N12.identity hn,P13.hpos (above hn)]

theorem bill_upper (hn : threshold ≤ N) (he : Even N) :
    bill N < 0.000389815462185838213404997488486912213 * H N := by
  have hp : 0 ≤ packed N := add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _)
    (sum_nonneg fun _ _ ↦ le_max_left _ _)
  linarith only [hp,(bill_packed hn he).2]

lemma paid_transfer (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, paid N x) ≤ (∑ x ∈ region S T N, adjusted N x) +
      2e-45 * (CN N / log N) * (region S T N).card + H N / 10^241 := by
  have h := (abs_le.mp (Centered100.transfer hn he hs ht hb)).2
  have hexc := (abs_le.mp (A94N11.exceptional_cost S T hn he)).2
  unfold Centered100.base at h
  unfold paid adjusted A95N11.net A96N11.extra
  rw [mul_div_assoc] at hexc
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_div_assoc]
  linarith only [h,hexc]

theorem paid_shell (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ shell N, paid N x) ≤ (∑ x ∈ shell N, adjusted N x) +
      2e-45 * (CN N / log N) * (shell N).card + 2 * (H N / 10^241) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have hc := A94N19.shell_sum hn (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  rw [A94N19.shell_sum hn,A94N19.shell_sum hn (adjusted N),hc]
  linarith only [paid_transfer hn he hs ho (A88N05.band_above hn (by norm_num)),
    paid_transfer hn he hm hs (A93N11.band_strip hn)]

theorem raw_capture (hn : threshold ≤ N) (he : Even N) :
    ((primeShell N).card:ℝ) + debt N <
      packed N + 2.314298559350991517162176269576329e-49 * H N := by
  have ht : (shell N).filter (fun x ↦ rem N x ≤ z N + 1) ⊆ Product85.tiny N (z N + 1) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have ho := (mem_sdiff.mp hx).1
    rw [A93N11.base_eq hn] at ho
    exact mem_filter.mpr ⟨ho,hz⟩
  have hl := sum_le_sum (s:=shell N) (fun x hx ↦ A100N07.paid_lower hn (mem_sdiff.mp hx).1)
  rw [sum_add_distrib,sum_boole] at hl
  have hp : packed N = (∑ x ∈ shell N, adjusted N x) + debt N := by
    rw [packed,A100N12.clipped_eq,A100N12.clipped_eq,add_add_add_comm,A94N19.shell_sum hn,debt]
  linarith only [A100N07.prime_live N,hl,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht),
    (A100N07.endpoints hn).1,paid_shell hn he,scale_upper hn,hp,P13.hpos (above hn)]

#print axioms paired_cap
#print axioms bill_upper
#print axioms raw_capture

lemma debt_nn (N : ℕ) : 0 ≤ debt N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (sum_nonneg fun _ _ ↦ le_max_left _ _)

theorem debt_cap (hn : threshold ≤ N) (he : Even N) :
    debt N < 2.31429855935099151716217626957633e-49 * H N := by
  linarith only [raw_capture hn he,A100N12.shell_transfer hn he,A99N12.shell_small hn,
    A100N12.four hn,P13.hpos (above hn)]

theorem capture (hn : threshold ≤ N) (he : Even N) :
    sideBound N - packed N / 2 ∈ Set.Ico (-(H N / 10^241) - 2)
      (1.157149279675495758581088134788165e-49 * H N - debt N / 2) := by
  have hl : packed N / 2 - H N / 10^241 - 2 ≤ sideBound N :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  constructor
  · linarith only [hl]
  · linarith only [raw_capture hn he,Joint100.side_cap hn he,P13.hpos (above hn)]

theorem bill_window (hn : threshold ≤ N) (he : Even N) :
    bill N + sideBound N ∈ Set.Ioo
      (0.00032082990427761660463721914575869863876 * H N)
      (0.000389815462185838213404997488486912214 * H N - debt N / 2) := by
  constructor
  · unfold bill
    linarith only [Joint100.side_floor hn he]
  · linarith only [(bill_packed hn he).2,(capture hn he).2,P13.hpos (above hn)]

/-- Even if one charges every negative row and omits the clipping refund. -/
theorem net_charge (hn : threshold ≤ N) (he : Even N) :
    (((tight N).card:ℝ) - negativeSaved N) / 2 + sideBound N <
      0.000389815462185838213404997488486912214 * H N := by
  have h := (bill_window hn he).2
  unfold bill at h
  linarith only [h]

lemma cn_ratio (hn : threshold ≤ N) : CN N / log N ≤ 1e-118 := by
  have hl := A95N10.logpos hn
  have hs : (10:ℝ)^120 ≤ √(log N) := by
    rw [Real.le_sqrt (by positivity) hl.le]
    linarith only [K15.huge hn]
  refine (div_le_iff₀ hl).mpr ((K03.cn_sqrt hn).trans ?_)
  have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (log N))
  rw [Real.mul_self_sqrt hl.le] at h
  linarith only [h]

lemma tiny_unit (hn : threshold ≤ N) (he : Even N) :
    A100N12.unitPrice N ≤ 6.738e-118 := by
  linarith only [price_cap hn he,cn_ratio hn]

/-- On screened sites the lower payment equals one. The entire negative
part therefore has the same weight, independent of the factors. -/
theorem exact_loss (hn : threshold ≤ N) (he : Even N) :
    A100N12.loss N + debt N = (1 - A100N12.unitPrice N) * (tight N).card := by
  rw [A100N12.charge_split hn he]
  have hu : 0 ≤ 1 - A100N12.unitPrice N := by linarith only [tiny_unit hn he]
  have h (x) (hx : x ∈ tight N) :
      max 0 (1 - A100N12.unitPrice N - back N x) = 1 - A100N12.unitPrice N := by
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    rw [A100N11.no_back hn (mem_sdiff.mp hm).1 hs,sub_zero,max_eq_right hu]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]

theorem loss_window (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) - A100N12.loss N ∈ Set.Ico (debt N) (debt N + 6.24e-121 * H N) := by
  have ht : ((tight N).card:ℝ) < 0.000925723264897430489674 * H N :=
    (Nat.cast_le.mpr (card_le_card (A94N19.tight_sub hn))).trans_lt (Shell93.interval hn he).2
  have hu : 0 ≤ A100N12.unitPrice N :=
    (mul_nonneg (by norm_num) (div_nonneg (by linarith only [Sector.cn N])
      (log_natCast_nonneg _))).trans (A100N12.unit_floor hn he)
  have hc := Nat.cast_nonneg (α:=ℝ) (tight N).card
  constructor
  · linarith only [exact_loss hn he,mul_nonneg hu hc]
  · linarith only [exact_loss hn he,mul_le_mul_of_nonneg_right (tiny_unit hn he) hc,
      ht,P13.hpos (above hn)]

theorem free_floor (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855523320927443829151739727752 * H N + negativeSaved N <
      ∑ x ∈ shell N, A100N12.free N x := by
  have hu := mul_le_mul_of_nonneg_right (A100N12.unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  rw [← A100N12.balance hn]
  linarith only [A100N12.identity hn,A100N12.scale hn,hu,(loss_window hn he).2,
    P13.hpos (above hn)]

#print axioms debt_cap
#print axioms capture
#print axioms bill_window
#print axioms net_charge
#print axioms exact_loss
#print axioms loss_window
#print axioms free_floor

open A95N19 (shellPay shellRefund waste excluded)

/-- Upper-sieve budget using the narrow angular volume before rounding. -/
theorem gross_cap (hn : threshold ≤ N) (he : Even N) :
    shellPay N < 0.000925719423740396606901899284780147401897 * H N := by
  have hu := A94N20.mass_bound hn he
  rw [mul_div_assoc] at hu
  unfold A94N20.massCap at hu
  have h := (abs_le.mp (A95N19.shell_transfer hn he)).2
  unfold Annulus94.epsilon at h
  rw [mul_div_assoc] at h
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (shell N).card),
    h,scale_upper hn,P13.hpos (above hn)]

theorem excluded_eq (hn : threshold ≤ N) :
    excluded N = ∑ x ∈ shell N, paid N x := by
  have h (x) (hx : x ∈ shell N) :
      paid N x = B90N03.test N x - (if screened N x then 1 else 0) := by
    rw [paid,Centered100.corrected_pay hn (mem_sdiff.mp hx).1]
    unfold Centered100.clean B90N03.test GoldbachBelowTwo.Lower170.siftInd
    split_ifs <;> rfl
  have hs := A95N19.shell_split N
  unfold shellRefund shellPay waste tight at hs
  rw [sum_sub_distrib] at hs
  rw [sum_congr rfl h,sum_sub_distrib,sum_boole]
  linarith only [hs]

theorem excluded_window (hn : threshold ≤ N) :
    |excluded N - ((primeShell N).card:ℝ)| ≤ H N / 10^300 := by
  have ht : (shell N).filter (fun x ↦ rem N x ≤ z N + 1) ⊆ Product85.tiny N (z N + 1) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have ho := (mem_sdiff.mp hx).1
    rw [A93N11.base_eq hn] at ho
    exact mem_filter.mpr ⟨ho,hz⟩
  have hl := sum_le_sum (s:=shell N) (fun x hx ↦ A100N07.paid_lower hn (mem_sdiff.mp hx).1)
  rw [sum_add_distrib,sum_boole] at hl
  have hu : (∑ x ∈ shell N, paid N x) ≤ (∑ x ∈ shell N, live N x) :=
    sum_le_sum fun _ hx ↦ A94N19.pointwise hn (mem_sdiff.mp hx).1
  rw [excluded_eq hn,abs_le]
  constructor
  · linarith only [hl,A100N07.prime_live N,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht),
      (A100N07.endpoints hn).1]
  · linarith only [hu,A99N12.shell_small hn,A100N12.four hn]

theorem tight_cap (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) + waste N + ((primeShell N).card:ℝ) <
      0.000925719423740396606901899284780147401898 * H N := by
  have h := A95N19.shell_split N
  unfold shellRefund at h
  linarith only [h,gross_cap hn he,(abs_le.mp (excluded_window hn)).1,P13.hpos (above hn)]

/-- The upper overpayment and the two lower refunds share one budget. -/
theorem refund_cap (hn : threshold ≤ N) (he : Even N) :
    waste N + negativeSaved N + debt N <
      0.000284059615185163397627460993262750124378 * H N := by
  linarith only [tight_cap hn he,Joint100.side_floor hn he,Joint100.side_cap hn he]

theorem bill_prime (hn : threshold ≤ N) (he : Even N) :
    bill N + ((primeShell N).card:ℝ) / 2 ∈ Set.Ioo
      (0.00032082990427761660463721914575869863876 * H N)
      (0.000389815462185838213404997488486912214 * H N - debt N / 2) := by
  constructor
  · linarith only [(bill_window hn he).1,Joint100.side_cap hn he]
  · linarith only [(bill_packed hn he).2,raw_capture hn he,P13.hpos (above hn)]

#print axioms gross_cap
#print axioms excluded_eq
#print axioms excluded_window
#print axioms tight_cap
#print axioms refund_cap
#print axioms bill_prime

open Annulus94 (small tall)
open Composite94 (wide saved)
open Cover94 (primeBox)

/-- Both regions use the very same lower sieve mass. Compare their
observed counts directly, with the two geometric endpoints kept separate. -/
def broadCharge (N : ℕ) := ((wide N).card:ℝ) - saved N + (primeBox N).card

lemma kept_le (hn : threshold ≤ N) :
    ((Centered100.kept N (small N) (tall N)).card:ℝ) ≤
      ∑ x ∈ Extent94.box N, paid N x := by
  let K := Centered100.kept N (small N) (tall N)
  have hK : K ⊆ Extent94.box N := (filter_subset _ _).trans (filter_subset _ _)
  have hp (x) (hx : x ∈ Extent94.box N) : 0 ≤ paid N x := by
    unfold paid back
    by_cases h : screened N x
    · rw [ite_eq_left h,A100N07.rough_one hn hx h.2.2]
      norm_num
    rw [ite_eq_right h,sub_zero]
    linarith only [le_max_right (0:ℝ) (-payment N (lw N) x)]
  have hk (x) (hx : x ∈ K) : paid N x = 1 := by
    obtain ⟨hc,hu⟩ := mem_filter.mp hx
    obtain ⟨hr,ht⟩ := mem_filter.mp hc
    have h : ¬screened N x := fun he ↦ he.2.1 hu
    rw [paid,back,Centered100.clean_pay hn hr ht,ite_eq_right h]
    norm_num
  have h := sum_le_sum_of_subset_of_nonneg (f:=paid N) hK (fun x hx _ ↦ hp x hx)
  rw [sum_congr rfl hk,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem broad_capture (hn : threshold ≤ N) (he : Even N) :
    broadCharge N - A100N12.unitPrice N * (Extent94.box N).card ∈
      Set.Ioo (-(1.001e-241 * H N)) (2.506e-45 * H N) := by
  have hs : CN N / log N * (Extent94.box N).card ≤
      1.252702253884378214645309667221051967856 * H N := by
    have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
    refine (mul_le_mul_of_nonneg_left (A99N16.volumes hn).1
      (div_nonneg hp (log_natCast_nonneg N))).trans_eq ?_
    unfold H
    ring
  have ha : (∑ x ∈ Extent94.box N, adjusted N x) =
      A100N12.unitPrice N * (Extent94.box N).card + saved N - (wide N).card := by
    simp only [A100N12.pointwise,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      sum_boole,saved,wide]
    ring
  have hl := A96N11.transfer hn he (Box100.hs N) (Box100.ht hn) (Box100.hb hn)
  have hu := paid_transfer hn he (Box100.hs N) (Box100.ht hn) (Box100.hb hn)
  unfold broadCharge
  unfold Extent94.box at ha hs ⊢
  have hw := Composite94.wide_live hn
  have hk := kept_le hn
  unfold Extent94.box at hw hk
  constructor
  · linarith only [ha,hl,hw,A100N12.four hn,P13.hpos (above hn)]
  · linarith only [ha,hu,hs,hk,Box100.above_cut hn,P13.hpos (above hn)]

theorem geometry (hn : threshold ≤ N) :
    0.000046186125876576342666595557609833101339 * (Extent94.box N).card ≤
      ((shell N).card:ℝ) / 2 ∧ ((shell N).card:ℝ) / 2 ≤
    0.000046186125876576342666595557609833202326 * (Extent94.box N).card := by
  have hs : 0 ≤ (N:ℝ) / log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  constructor
  · linarith only [(A99N16.volumes hn).1,A97N12.Lower.shell_volume hn,hs]
  · linarith only [(A99N16.volumes hn).2,A97N12.Lower.volume hn,hs]

theorem cross (hn : threshold ≤ N) (he : Even N) :
    bill N + sideBound N ∈ Set.Ioo
      (0.000046186125876576342666595557609833101339 * broadCharge N - 1.158e-49 * H N)
      (0.000046186125876576342666595557609833202326 * broadCharge N + 1.158e-49 * H N -
        debt N / 2) := by
  have hu : 0 ≤ A100N12.unitPrice N :=
    (mul_nonneg (by norm_num) (div_nonneg (by linarith only [Sector.cn N])
      (log_natCast_nonneg _))).trans (A100N12.unit_floor hn he)
  have hlo := mul_le_mul_of_nonneg_left (geometry hn).1 hu
  have hhi := mul_le_mul_of_nonneg_left (geometry hn).2 hu
  unfold bill
  constructor
  · linarith only [hlo,A100N12.identity hn,(capture hn he).1,(broad_capture hn he).2,
      A100N12.four hn,P13.hpos (above hn)]
  · linarith only [hhi,A100N12.identity hn,(capture hn he).2,(broad_capture hn he).1,
      P13.hpos (above hn)]

#print axioms kept_le
#print axioms broad_capture
#print axioms geometry
#print axioms cross

/-- Compare only composite counts and their refunds. No prime-remainder
count occurs in either input to this difference. -/
def contrast (N : ℕ) (r : ℝ) :=
  bill N - r * (((wide N).card:ℝ) - saved N)

def lo : ℝ := 0.000046186125876576342666595557609833101339
def hi : ℝ := 0.000046186125876576342666595557609833202326

theorem side_lower (hn : threshold ≤ N) (he : Even N) :
    -contrast N lo - 1.158e-49 * H N < sideBound N := by
  have h := (cross hn he).1
  unfold broadCharge at h
  unfold contrast lo
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (primeBox N).card]

theorem reverse (hn : threshold ≤ N) (he : Even N) :
    contrast N hi + debt N / 2 - 1.159e-49 * H N < hi * (D b170 N:ℝ) := by
  have hs : -(H N / 10^300) ≤ sideBound N := by
    have h : 0 ≤ A99N12.Fine.shellCash N := le_max_left _ _
    refine le_trans ?_ (le_max_left _ _)
    linarith only [h]
  have h := (cross hn he).2
  unfold broadCharge at h
  unfold contrast hi
  linarith only [h,hs,Nat.cast_le (α:=ℝ) |>.mpr (Box100.box_le hn),P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    -(3439258/10^12 + 1.159e-49) * H N < contrast N lo ∧
    contrast N hi + debt N / 2 < 1.588460029100221991268301042740797197655e-10 * H N := by
  have hc := Power99.count hn
  have ho := Joint100.other_nn N
  unfold Joint100.other at ho
  have hr := reverse hn he
  unfold hi at hr ⊢
  constructor
  · linarith only [hd,hc,ho,side_lower hn he,Joint100.side_cap hn he,
      Nat.cast_nonneg (α:=ℝ) (primeBox N).card,P13.hpos (above hn)]
  · linarith only [hr,hd,P13.hpos (above hn)]

/-- Opposite directions use different angular endpoints. The more sensitive
direction is paid by the wide count. The hypothesis is still open. -/
theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    contrast N lo ≤ -(3439258/10^12 + 1.159e-49) * H N ∨
    1.588460029100221991268301042740797197655e-10 * H N ≤ contrast N hi + debt N / 2) :
    Statement312 := by
  intro N he hn
  apply lt_of_not_ge
  intro hd
  obtain ⟨hl,hu⟩ := forced hn he hd
  exact (h N he hn).elim (not_le.mpr hl) (not_le.mpr hu)

#print axioms price_cap
#print axioms scale_upper
#print axioms bill_packed
#print axioms paid_transfer
#print axioms paid_shell
#print axioms debt_nn
#print axioms cn_ratio
#print axioms tiny_unit
#print axioms side_lower
#print axioms reverse
#print axioms forced
#print axioms article

/-- An actual two-sided interval for the composite charge after both
refunds, at any failure of the printed coefficient. -/
theorem forced_bill (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    bill N ∈ Set.Ioo
      (0.00031739064627761660463721914575869863875 * H N +
        (primeBox N).card + Joint100.other N)
      (0.000389815462185838213404997488486912213 * H N - packed N / 2) := by
  have h := (bill_prime hn he).1
  constructor
  · unfold Joint100.other
    linarith only [h,Power99.count hn,hd,P13.hpos (above hn)]
  exact lt_sub_iff_add_lt.mpr (bill_packed hn he).2

#print axioms forced_bill
end Article169.A101N12
