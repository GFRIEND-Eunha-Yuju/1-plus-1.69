import Local99

/-! Pointwise shell gains and the exact loss from selecting whole rows.
The free choice of individual sites is used only for the diagnostic bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A100N12
open Real Finset
open A88N05 (region PrimeBand)
open Annulus94 (support)
open A93N11 (shell strip outer mid)
open A94N19 (live back screened tight row opt negativeSaved)
open A96N11 (adjusted extra)
open A95N11 (net rate)
variable {N : ℕ}

def unitPrice (N : ℕ) := rate * (CN N / log N) + extra N
def clear (N : ℕ) := (shell N).filter fun x ↦ ¬screened N x

theorem density_cap (hn : threshold ≤ N) (he : Even N) :
    12.902338932367021202 * (CN N / log N) ≤ 1 := by
  rw [← mul_div_assoc]
  refine (D89N01.Density.density hn he).trans ?_
  unfold Q11.density
  have hp (p : ℕ) (h : p ∈ Sift.small N Sift.ordinary) : (1:ℝ) ≤ p - 1 := by
    have hpr : p.Prime := (mem_filter.mp (mem_filter.mp h).1).2
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    linarith
  exact prod_le_one₀ (fun p h ↦ sub_nonneg.mpr (div_le_self zero_le_one (hp p h)))
    (fun p h ↦ sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (hp p h))))

theorem unit_floor (hn : threshold ≤ N) (he : Even N) :
    5.545177444479562475204999999999999999999999999 * (CN N / log N) ≤
      unitPrice N := by
  unfold unitPrice rate
  linarith only [A96N11.extra_floor hn he]

theorem pointwise (N : ℕ) (x : ℕ × ℕ) :
    adjusted N x = unitPrice N + back N x - (if screened N x then 1 else 0) := by
  unfold adjusted net unitPrice
  ring

theorem scale (hn : threshold ≤ N) :
    0.000115714927967549575858108813478816189 * H N ≤
      CN N / log N * (shell N).card := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (A97N12.Lower.shell_volume hn) (div_nonneg hp (log_natCast_nonneg _)))
  unfold H
  ring

theorem clear_lower (hn : threshold ≤ N) (he : Even N) :
    0.00024380173063249860945276669838621167833 * H N +
      (∑ x ∈ clear N, back N x) < ∑ x ∈ clear N, adjusted N x := by
  have ht : ((tight N).card:ℝ) < 0.000925723264897430489674 * H N :=
    (Nat.cast_le.mpr (card_le_card (A94N19.tight_sub hn))).trans_lt (Shell93.interval hn he).2
  have hc : (tight N).card + (clear N).card = (shell N).card :=
    card_filter_add_card_filter_not (screened N)
  have hm := mul_le_mul_of_nonneg_right (density_cap hn he)
    (Nat.cast_nonneg (α:=ℝ) (tight N).card)
  have hs := scale hn
  rw [← hc,Nat.cast_add,mul_add] at hs
  have hu := mul_le_mul_of_nonneg_right (unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (clear N).card)
  have heq (x) (hx : x ∈ clear N) : adjusted N x = unitPrice N + back N x := by
    rw [pointwise,ite_eq_right (mem_filter.mp hx).2,sub_zero]
  rw [sum_congr rfl heq,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [ht,hm,hs,hu,P13.hpos (above hn)]

def packed (N : ℕ) :=
  opt N (strip N) (outer N) (adjusted N) + opt N (mid N) (strip N) (adjusted N)

def dropped (N : ℕ) (S T : Finset ℕ) :=
  ∑ r ∈ S, max 0 (-row N T (adjusted N) r)

def debt (N : ℕ) := dropped N (strip N) (outer N) + dropped N (mid N) (strip N)

lemma clipped_eq (N : ℕ) (S T : Finset ℕ) :
    opt N S T (adjusted N) = (∑ x ∈ region S T N, adjusted N x) + dropped N S T := by
  rw [← A94N19.rows,opt,dropped,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases le_total 0 (row N T (adjusted N) r) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]

theorem identity (hn : threshold ≤ N) :
    packed N + (tight N).card =
    unitPrice N * (shell N).card + negativeSaved N + debt N := by
  have hs := A94N19.shell_sum hn (adjusted N)
  rw [packed,clipped_eq,clipped_eq,add_add_add_comm,← hs]
  simp only [pointwise,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold tight negativeSaved debt
  ring

lemma transfer (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    opt N S T (adjusted N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^241 :=
  A94N19.opt_bound _ _ _ _ _ _ (fun _ hr ↦ A96N11.transfer hn he (hr.trans hs) ht hb)
    (fun x _ ↦ (A97N11.live_unit N x).1)

theorem shell_transfer (hn : threshold ≤ N) (he : Even N) :
    packed N ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^241) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  rw [packed,A94N19.shell_sum hn]
  linarith only [transfer hn he hs ho (A88N05.band_above hn (by norm_num)),
    transfer hn he hm hs (A93N11.band_strip hn)]

def free (N : ℕ) (x : ℕ × ℕ) := max 0 (adjusted N x)
def charge (N : ℕ) (x : ℕ × ℕ) := max 0 (-adjusted N x)
def mismatch (N : ℕ) (S T : Finset ℕ) :=
  ∑ r ∈ S, min (row N T (free N) r) (row N T (charge N) r)
def loss (N : ℕ) :=
  mismatch N (strip N) (outer N) + mismatch N (mid N) (strip N)

theorem charged_iff (hn : threshold ≤ N) (he : Even N) (x : ℕ × ℕ) :
    0 < charge N x ↔ screened N x ∧ unitPrice N + back N x < 1 := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 ≤ unitPrice N :=
    (mul_nonneg (by norm_num) (div_nonneg hc.le (log_natCast_nonneg _))).trans (unit_floor hn he)
  have hb : 0 ≤ back N x := le_max_left _ _
  rw [charge,lt_max_iff,pointwise]
  by_cases h : screened N x
  · simp [h]
  simp [h]
  exact (neg_nonpos.mpr hb).trans hu

lemma row_balance (N : ℕ) (S T : Finset ℕ) :
    opt N S T (adjusted N) + mismatch N S T = ∑ x ∈ region S T N, free N x := by
  rw [← A94N19.rows,opt,mismatch,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have eq : row N T (adjusted N) r = row N T (free N) r - row N T (charge N) r := by
    rw [A94N19.row,A94N19.row,A94N19.row,← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold free charge
    rcases le_total 0 (adjusted N x) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [eq]
  rcases le_total (row N T (free N) r) (row N T (charge N) r) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),zero_add]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),sub_add_cancel]

theorem balance (hn : threshold ≤ N) :
    packed N + loss N = ∑ x ∈ shell N, free N x := by
  rw [packed,loss,add_add_add_comm,row_balance,row_balance,A94N19.shell_sum hn]

theorem point_gain (hn : threshold ≤ N) (he : Even N) :
    0.00024380173063249860945276669838621167833 * H N +
      (∑ x ∈ clear N, back N x) < packed N + loss N := by
  rw [balance hn]
  exact (clear_lower hn he).trans_le ((sum_le_sum (fun x _ ↦
    (show adjusted N x ≤ free N x from le_max_right _ _))).trans
      (sum_le_sum_of_subset_of_nonneg (show clear N ⊆ shell N from filter_subset _ _)
        (fun _ _ _ ↦ le_max_left _ _)))

lemma four (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hq : (4:ℝ) * 10^200 ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ N by have := above hn; omega))
  have h := (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  linarith only [hq,h]

open A95N19 (exclusions)
open Cover94 (primeBox primeShell)

theorem count (hn : threshold ≤ N) (he : Even N) :
    packed N / 2 + (primeBox N).card + exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + H N / 10^241 + 3 * (H N / 10^300) := by
  linarith only [shell_transfer hn he, A99N12.shell_small hn, Power99.count hn, four hn,
    P13.hpos (above hn)]

def side (N : ℕ) : ℝ := ((primeBox N).card:ℝ) + exclusions N +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    0.00023692321463249860945276669838621167832 * H N +
      (∑ x ∈ clear N, back N x) + 2 * side N < loss N := by
  unfold side
  linarith only [point_gain hn he, count hn he, hd, P13.hpos (above hn)]

theorem screened_floor (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    0.00063478129255523320927443829151739727752 * H N +
      negativeSaved N + debt N + 2 * side N < ((tight N).card:ℝ) := by
  have hu := mul_le_mul_of_nonneg_right (unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  unfold side
  linarith only [scale hn, hu, identity hn, count hn he, hd, P13.hpos (above hn)]

theorem article
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      loss N ≤ 0.00023692321463249860945276669838621167832 * H N +
      (∑ x ∈ clear N, back N x) + 2 * side N) : Statement312 := by
  intro N he hn
  exact lt_of_not_ge fun hd ↦ (not_lt.mpr (h N he hn)) (obstruction hn he hd)


/-- Exact minimum cancellation over the two independently selected row sets.
Each selected set is allowed to depend on all the weights. -/
def chosen (N : ℕ) (R U : Finset ℕ) :=
  (∑ x ∈ region R (outer N) N, adjusted N x) +
    ∑ x ∈ region U (strip N) N, adjusted N x

theorem sharp (hn : threshold ≤ N) :
    IsLeast {e : ℝ | ∃ R ⊆ strip N, ∃ U ⊆ mid N,
      e = (∑ x ∈ shell N, free N x) - chosen N R U} (loss N) := by
  rw [← balance hn]
  constructor
  · obtain ⟨R,hR,h₁⟩ := A94N19.choice N (strip N) (outer N) (adjusted N)
    obtain ⟨U,hU,h₂⟩ := A94N19.choice N (mid N) (strip N) (adjusted N)
    refine ⟨R,hR,U,hU,?_⟩
    rw [packed,h₁,h₂,chosen]
    ring
  · rintro e ⟨R,hR,U,hU,rfl⟩
    unfold packed chosen
    linarith only [A94N19.optimal hR N (outer N) (adjusted N),
      A94N19.optimal hU N (strip N) (adjusted N)]

open A96N11 (Block cell)
open A97N11 (cuts)
open A99N08 (demand survivors)
variable {b : Block}

theorem local_count (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b - (survivors N b).card + packed N / 2 +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + H N / 10^219 + 2 * (H N / 10^241) + 4 * (H N / 10^300) := by
  have hw : (∑ x ∈ cell N b, live N x) ≤ (primeBox N).card + (2:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (A97N11.cell_sub hb)
      (fun x _ _ ↦ (A97N11.live_unit N x).1)).trans (Composite94.wide_live hn)
  have hc := Boundary99.cut_bound hn he hb
  unfold A99N12.Fine.fee at hc
  linarith only [hw,hc,Local99.raw N b,A99N08.remove hn hb, (Power99.small hn).2.2,
    shell_transfer hn he, A99N12.shell_small hn, Power99.count hn, four hn]

def localSide (N : ℕ) (b : Block) :=
  demand N b - (survivors N b).card + (A93N10.hits N).card + (A95N18.supplement N).card

theorem forced_local (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    0.00023692321463249860945276669838621167832 * H N +
      (∑ x ∈ clear N, back N x) + 2 * localSide N b < loss N := by
  unfold localSide
  linarith only [point_gain hn he, local_count hn he hb, hd, P13.hpos (above hn)]

theorem local_article
    (h : ∀ N : ℕ, Even N → threshold ≤ N → ∃ b ∈ cuts N,
      loss N ≤ 0.00023692321463249860945276669838621167832 * H N +
      (∑ x ∈ clear N, back N x) + 2 * localSide N b) : Statement312 := by
  intro N he hn
  obtain ⟨b,hb,hb'⟩ := h N he hn
  exact lt_of_not_ge fun hd ↦ (not_lt.mpr hb') (forced_local hn he hb hd)


/-- The original, unadjusted net already has a positive part of order H.
This estimate concerns individual sites and does not sum the clipped rows. -/
theorem net_positive (hn : threshold ≤ N) (he : Even N) :
    0.0002438017306324986094527 * H N + (∑ x ∈ clear N, back N x) <
      ∑ x ∈ shell N, max 0 (net N x) := by
  have ht : ((tight N).card:ℝ) < 0.000925723264897430489674 * H N :=
    (Nat.cast_le.mpr (card_le_card (A94N19.tight_sub hn))).trans_lt (Shell93.interval hn he).2
  have hc : (tight N).card + (clear N).card = (shell N).card :=
    card_filter_add_card_filter_not (screened N)
  have hm := mul_le_mul_of_nonneg_right (density_cap hn he)
    (Nat.cast_nonneg (α:=ℝ) (tight N).card)
  have hs := scale hn
  rw [← hc,Nat.cast_add,mul_add] at hs
  have hl : (∑ x ∈ clear N, net N x) ≤ ∑ x ∈ shell N, max 0 (net N x) :=
    (sum_le_sum (fun _ _ ↦ le_max_right 0 _)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ le_max_left _ _)
  have h (x) (hx : x ∈ clear N) :
      net N x = rate * (CN N / log N) + back N x := by
    rw [net,ite_eq_right (mem_filter.mp hx).2,sub_zero]
  rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,rate] at hl
  linarith only [hl,ht,hm,hs,P13.hpos (above hn)]

lemma dominated (N : ℕ) (S T : Finset ℕ) :
    opt N S T (adjusted N) ≤ (∑ x ∈ region S T N, net N x) +
      A96N11.score N (S,T) := by
  refine le_trans ?_ (add_le_add (le_refl _) (le_max_left _ _))
  change _ ≤ _ + A96N11.offer N S T
  rw [← A94N19.rows,A96N11.offer,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  rw [A96N11.bid,add_sub_cancel]
  exact max_le ((show 0 ≤ Clip94.choose N T r from le_max_left _ _).trans (le_max_right _ _))
    (le_max_left _ _)

theorem shell_lower (hn : threshold ≤ N) :
    packed N ≤ A99N08.shellNet N := by
  have h := add_le_add (dominated N (strip N) (outer N)) (dominated N (mid N) (strip N))
  rw [add_add_add_comm,← A94N19.shell_sum hn] at h
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  have hb : A97N11.shellOffer N ≤ A97N11.shellBest N := le_max_left _ _
  unfold A97N11.shellOffer negativeSaved at hb
  unfold packed A99N08.shellNet tight
  linarith only [h,hb]

theorem screened_local (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    0.00063478129255523320927443829151739727752 * H N +
      negativeSaved N + debt N + 2 * localSide N b < ((tight N).card:ℝ) := by
  have hu := mul_le_mul_of_nonneg_right (unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  unfold localSide
  linarith only [scale hn, hu, identity hn, local_count hn he hb, hd, P13.hpos (above hn)]

theorem shell_after_loss (hn : threshold ≤ N) (he : Even N) :
    0.00024380173063249860945276669838621167833 * H N +
      (∑ x ∈ clear N, back N x) - loss N < A99N08.shellNet N := by
  exact (sub_lt_iff_lt_add.mpr (point_gain hn he)).trans_le (shell_lower hn)


theorem charge_eq (hn : threshold ≤ N) (he : Even N) (x : ℕ × ℕ) :
    charge N x = if screened N x then max 0 (1 - unitPrice N - back N x) else 0 := by
  by_cases h : screened N x
  · rw [ite_eq_left h,charge,pointwise,ite_eq_left h]
    congr 1
    ring
  rw [ite_eq_right h]
  exact le_antisymm (le_of_not_gt fun k ↦ h ((charged_iff hn he x).mp k).1)
    (le_max_left _ _)

/-- The screened penalty splits exactly into cancellation within a row
and the unused deficit of rows discarded by the optimizer. -/
theorem charge_split (hn : threshold ≤ N) (he : Even N) :
    loss N + debt N = ∑ x ∈ tight N, max 0 (1 - unitPrice N - back N x) := by
  have ha : (∑ x ∈ shell N, free N x) = (∑ x ∈ shell N, adjusted N x) +
      (∑ x ∈ shell N, charge N x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold free charge
    rcases le_total 0 (adjusted N x) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
  have hb : packed N = (∑ x ∈ shell N, adjusted N x) + debt N := by
    rw [packed,clipped_eq,clipped_eq,add_add_add_comm,A94N19.shell_sum hn,debt]
  have hc : loss N + debt N = ∑ x ∈ shell N, charge N x := by
    linarith only [ha,hb,balance hn]
  rw [hc,tight,sum_filter]
  exact sum_congr rfl fun x _ ↦ charge_eq hn he x

end Article169.A100N12
