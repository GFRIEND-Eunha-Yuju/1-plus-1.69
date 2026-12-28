import Pair95
import A95N19
import B95N19
import B95N08

/-! Two orientations of the actual two-factor rows. The positive and negative
parts are taken after summing all permitted partners of a fixed prime.
The upper transfer is used once on a chosen subset, so no factor counting
the number of rows enters the error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7200000
open scoped Classical
namespace Article169.A96N19
open Finset Real Annulus94
open A88N05 (region PrimeBand)
open Square94 (part)
open A94N19 (screened row opt rows choice back tight)
open A95N11 (rate net rebate)
open A95N19 (priceMax keptWide keptShell)
open Extent94 (box)
open C86N05 (rem)
open B95N08 (two)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ} {S T R : Finset ℕ} {t : ℝ}

def hit (N : ℕ) (x : ℕ × ℕ) : ℝ := if two N x then 1 else 0
def lowPrice (N : ℕ) := rate * (CN N / log N)
def tariff (N : ℕ) (t : ℝ) := (1-t) * priceMax N + t * lowPrice N
def excess (N : ℕ) (t : ℝ) (x : ℕ × ℕ) := hit N x - tariff N t
def shortfall (N : ℕ) (t : ℝ) (x : ℕ × ℕ) := tariff N t - hit N x

def wideCredit (N : ℕ) := Composite94.saved N + A95N11.gain N
def cells (N : ℕ) := (box N).filter (two N)
def both (N : ℕ) (f : ℕ × ℕ → ℝ) :=
  max (opt N (small N) (tall N) f) (opt N (tall N) (small N) f)
def spend (N : ℕ) (t : ℝ) := both N (excess N t)
def holes (N : ℕ) (t : ℝ) := both N (shortfall N t)

theorem hit_swap (N : ℕ) (x : ℕ × ℕ) : hit N x.swap = hit N x := by
  have h : two N x.swap ↔ two N x := by
    simp only [two,screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  unfold hit
  by_cases hx : two N x
  · rw [ite_eq_left (h.mpr hx),ite_eq_left hx]
  rw [ite_eq_right (mt h.mp hx),ite_eq_right hx]

theorem wideCredit_nn (N : ℕ) : 0 ≤ wideCredit N :=
  add_nonneg (Composite94.saved_nn N) (A95N11.gain_nn N)

theorem both_nn (N : ℕ) (f : ℕ × ℕ → ℝ) : 0 ≤ both N f :=
  le_trans (sum_nonneg fun _ _ ↦ le_max_left _ _) (le_max_left _ _)

theorem pass (hn : threshold ≤ N) (he : Even N)
    (hs : R ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region R T N, hit N x) ≤ priceMax N * (region R T N).card + H N / 10^241 := by
  have h : (∑ x ∈ region R T N, hit N x) ≤ ∑ x ∈ region R T N, pay N true x := by
    refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
    unfold hit
    split
    · rename_i h
      exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact h.1.2.2)
    exact B90N03.test_nn N x
  have ha := (abs_le.mp (upper_approx hn he hs ht hb)).2
  have hp := mul_le_mul_of_nonneg_right (A95N19.upper_price hn he)
    (Nat.cast_nonneg (α:=ℝ) (region R T N).card)
  unfold priceMax
  linarith only [ha,h,hp]

theorem local_low (N : ℕ) (R T : Finset ℕ) :
    (∑ x ∈ region R T N, hit N x) + Clip94.kept N R T ≤
      lowPrice N * (region R T N).card + (∑ x ∈ region R T N, back N x) + rebate N R T := by
  have h := sum_le_sum (s:=R) fun r _ ↦
    le_max_right 0 (Clip94.choose N T r - row N T (net N) r)
  rw [sum_sub_distrib,rows] at h
  change Clip94.kept N R T - (∑ x ∈ region R T N, net N x) ≤ rebate N R T at h
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show (region R T N).filter (two N) ⊆ (region R T N).filter (screened N) from
      fun _ hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩))
  unfold hit lowPrice
  rw [sum_boole]
  linarith only [hc,h]

theorem clipped (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    opt N S T (excess N t) ≤
      t * ((∑ x ∈ region S T N, back N x) + rebate N S T) + (1-t) * (H N / 10^241) := by
  obtain ⟨R,hr,eq⟩ := choice N S T (excess N t)
  have h₁ := pass hn he (hr.trans hs) ht hb
  have h₂ := local_low N R T
  have h₃ : (∑ x ∈ region R T N, back N x) ≤ ∑ x ∈ region S T N, back N x :=
    sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (product_subset_product hr (Subset.refl T))) fun _ _ _ ↦ le_max_left _ _
  have h₄ : rebate N R T ≤ rebate N S T :=
    sum_le_sum_of_subset_of_nonneg hr fun _ _ _ ↦ le_max_left _ _
  have h₅ : 0 ≤ Clip94.kept N R T := sum_nonneg fun _ _ ↦ le_max_left _ _
  have hlow : (∑ x ∈ region R T N, hit N x) ≤
      lowPrice N * (region R T N).card + ((∑ x ∈ region S T N, back N x) + rebate N S T) :=
    by linarith only [h₂,h₃,h₄,h₅]
  rw [eq]
  unfold excess tariff
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht1),mul_le_mul_of_nonneg_left hlow ht0]

theorem spend_le (hn : threshold ≤ N) (he : Even N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    spend N t ≤ t * wideCredit N + (1-t) * (H N / 10^241) := by
  have hs : small N ⊆ support N := filter_subset _ _
  have ht := (Cover94.tall_sub hn).trans (outer_sub hn)
  have h₁ := clipped hn he hs ht (A88N05.band_above hn (by norm_num)) ht0 ht1
  have h₂ := clipped hn he ht hs (A95N11.small_band hn) ht0 ht1
  have hswap (x : ℕ × ℕ) : back N x.swap = back N x := by
    simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  rw [A94N19.swapped N _ _ _ hswap] at h₂
  unfold spend both wideCredit Composite94.saved Extent94.box A95N11.gain
  exact max_le
    (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) ht0) le_rfl))
    (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_right _ _)) ht0) le_rfl))

#print axioms spend_le

theorem row_identity (N : ℕ) (t : ℝ) (S T : Finset ℕ) :
    opt N S T (shortfall N t) + (∑ x ∈ region S T N, excess N t x) =
      opt N S T (excess N t) := by
  rw [← rows]
  unfold opt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : row N T (shortfall N t) r = -row N T (excess N t) r := by
    unfold row excess shortfall
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
  rw [e,← max_add_add_right,zero_add,neg_add_cancel,max_comm]

/-- Both row orderings have the same signed total. Take the larger shortfall
without adding two credits for any one pair. -/
theorem balance (N : ℕ) (t : ℝ) :
    ((cells N).card:ℝ) + holes N t = tariff N t * (box N).card + spend N t := by
  have h := row_identity N t (small N) (tall N)
  have g := row_identity N t (tall N) (small N)
  have es : ∀ x, excess N t x.swap = excess N t x := by
    intro x
    simp only [excess,hit_swap]
  rw [A94N19.swapped N _ _ _ es] at g
  have e : holes N t + (∑ x ∈ box N, excess N t x) = spend N t := by
    unfold holes spend both Extent94.box
    rw [← max_add_add_right,h,g]
  unfold excess hit at e
  rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul] at e
  unfold cells
  linarith only [e]

def shellCount (N : ℕ) := (keptShell N).image (rem N)
def unused (N : ℕ) : ℝ :=
  ((cells N).card:ℝ) + ((tight N).card:ℝ)/2 - ((part N 2).card:ℝ)

theorem cover (hn : threshold ≤ N) :
    part N 2 ⊆ (cells N).image (rem N) ∪ shellCount N := by
  intro m hm
  have hr : m ∈ Square94.rest N := (mem_filter.mp hm).1
  rw [A95N19.exact_cover hn] at hr
  rcases mem_union.mp hr with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hs⟩ := mem_filter.mp (A95N19.keptWide_sub N hx)
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hb,hs,hm⟩,rfl⟩)
  exact mem_union_right _ h

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N := by
  have h := (card_le_card (cover hn)).trans (card_union_le _ _)
  have hw : ((cells N).image (rem N)).card ≤ (cells N).card := card_image_le
  have ht := card_le_card (A95N19.keptShell_sub N)
  rw [A95N19.orientations N] at ht
  unfold shellCount at h
  have hh : 2 * (part N 2).card ≤ 2 * (cells N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hc
  unfold unused
  linarith only [hc]

def narrow (N : ℕ) := unused N +
  (A95N19.waste N + A95N19.excluded N + A95N19.shellSaving N)/2

theorem narrow_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ narrow N := by
  obtain ⟨hw,hx⟩ := A95N19.separate_nn hn
  unfold narrow
  linarith only [hw,hx,unused_nn hn,A95N19.shellSaving_nn hn he]

def coeff (t : ℝ) := (1-t) * 8.000000000000000000320000000000000041 + t * rate
def bound (t : ℝ) := coeff t * 1.252702253884378214648 + 0.000925719423740396606901908777/2

theorem price_area (hn : threshold ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tariff N t * (box N).card ≤ coeff t * 1.252702253884378214648 * H N := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have ht := sub_nonneg.mpr ht1
  have hc : 0 ≤ tariff N t := by unfold tariff priceMax lowPrice rate; positivity
  refine (mul_le_mul_of_nonneg_left (Ceiling94.volume hn) hc).trans_eq ?_
  unfold tariff priceMax lowPrice coeff H
  ring

theorem full (hn : threshold ≤ N) (he : Even N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((part N 2).card:ℝ) + holes N t + narrow N < bound t * H N + spend N t := by
  unfold narrow unused bound
  linarith only [balance N t,price_area hn ht0 ht1,A95N19.tight_charged hn he]

#print axioms balance
#print axioms unused_nn
#print axioms narrow_nn
#print axioms full

theorem retained_wide (hn : threshold ≤ N) (he : Even N) :
    wideCredit N ≤ Pair95.retained N := by
  have h := B95N11.bonus_nn N
  have g := B95N20.credit_nn hn he
  unfold wideCredit Pair95.retained
  linarith only [h,g,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + holes N 0 + narrow N <
      10.022080890786895915888315675632 * H N := by
  have h := full hn he (t:=0) le_rfl (by norm_num)
  have g := spend_le hn he (t:=0) le_rfl (by norm_num)
  unfold bound coeff at h
  linarith only [h,g,P13.hpos (above hn)]

/-- This inequality is for the full second part. Only a 1/1477 share
of the wide rebate occurs on the right. The shell rebate is untouched. -/
theorem clipped_upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + holes N (1/1477) + narrow N <
      10.01999885845907827116 * H N + wideCredit N / 1477 := by
  have h := full hn he (t:=1/1477) (by norm_num) (by norm_num)
  have g := spend_le hn he (t:=1/1477) (by norm_num) (by norm_num)
  unfold bound coeff rate at h
  linarith only [h,g,P13.hpos (above hn)]

theorem clipped_actual (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) + (B95N17.bad N).card + holes N (1/1477) + narrow N <
      10.01999885845907827116 * H N + wideCredit N / 1477 := by
  have h := clipped_upper hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  exact h

/-- Necessary simultaneous constraints if the bare 10.02 cap fails. -/
theorem saturation (hn : threshold ≤ N) (he : Even N)
    (hb : 10.02 * H N ≤ ((part N 2).card:ℝ)) :
    holes N 0 + narrow N < 0.002080890786895915888315675632 * H N ∧
    3.07308085739976534829 * H N + holes N 1 + narrow N < wideCredit N ∧
    9.804326500147599801696 * H N + B95N19.extra N < ((B95N19.core N).card:ℝ) ∧
    0.21359260906527 * H N < ((B95N19.removed N).card:ℝ) := by
  have h := full hn he (t:=1) (by norm_num) le_rfl
  have g := spend_le hn he (t:=1) (by norm_num) le_rfl
  unfold bound coeff rate at h
  have e : (B95N19.removed N).card + (B95N19.core N).card = (part N 2).card :=
    card_sdiff_add_card_eq_card (show B95N19.core N ⊆ part N 2 from inter_subset_left)
  have hc := congrArg (Nat.cast (R:=ℝ)) e
  rw [Nat.cast_add] at hc
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [raw hn he,hb]
  · linarith only [h,g,hb,P13.hpos (above hn)]
  · linarith only [B95N19.removed_upper hn he,hc,hb]
  · linarith only [B95N19.core_upper hn he,hc,hb]

/-- Recover a bare bound from arbitrary missing partner rows, with either
coordinate fixed. No average over primes or over N is used. -/
theorem rows_missing (hn : threshold ≤ N) (he : Even N)
    (h : (S ⊆ small N ∧ T = tall N) ∨ (S ⊆ tall N ∧ T = small N)) :
    ((part N 2).card:ℝ) + narrow N +
      (priceMax N * (region S T N).card - ((region S T N).filter (two N)).card) <
      10.022080890786895915888315675632 * H N := by
  have hh : (∑ x ∈ region S T N, shortfall N 0 x) ≤ holes N 0 := by
    rcases h with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
    · exact (A94N19.optimal hs N _ _).trans (le_max_left _ _)
    exact (A94N19.optimal hs N _ _).trans (le_max_right _ _)
  unfold shortfall tariff hit at hh
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole] at hh
  linarith only [hh,raw hn he]

theorem angular_upper (hn : threshold ≤ N) (he : Even N)
    (h : (S ⊆ small N ∧ T = tall N) ∨ (S ⊆ tall N ∧ T = small N)) :
    ((B95N17.actual N).card:ℝ) + (B95N17.bad N).card + narrow N +
      (priceMax N * (region S T N).card - ((region S T N).filter (two N)).card) <
      10.022080890786895915888315675632 * H N := by
  have hh := rows_missing hn he h
  rw [B95N17.exact_count hn,Nat.cast_add] at hh
  exact hh

#print axioms raw
#print axioms clipped_upper
#print axioms clipped_actual
#print axioms saturation
#print axioms angular_upper

open A93N11 (strip outer mid shell)
open B95N19 (slice core removed)

/-- Use the negative lower weights only where the row actually exceeds
the lower tariff. Keep the same convention on the two ordered shell boxes. -/
def shellDebit (N : ℕ) :=
  max 0 (((tight N).card:ℝ) - lowPrice N * (shell N).card)
def shellIdle (N : ℕ) :=
  max 0 (lowPrice N * (shell N).card - ((tight N).card:ℝ))

theorem shell_debit_le (hn : threshold ≤ N) :
    shellDebit N ≤ B95N11.bonus N := by
  have hb (S T : Finset ℕ) :
      0 ≤ (∑ x ∈ region S T N, net N x) + rebate N S T := by
    rw [← rows]
    unfold rebate
    rw [← sum_add_distrib]
    refine sum_nonneg fun r _ ↦ ?_
    have h : 0 ≤ Clip94.choose N T r := le_max_left _ _
    linarith only [h,le_max_right 0 (Clip94.choose N T r - row N T (net N) r)]
  have h : 0 ≤ (∑ x ∈ shell N, net N x) +
      (rebate N (strip N) (outer N) + rebate N (mid N) (strip N)) := by
    rw [A94N19.shell_sum hn]
    linarith only [hb (strip N) (outer N),hb (mid N) (strip N)]
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  refine le_trans (max_le (B95N11.shellGain_nn N) ?_) (le_max_left _ _)
  unfold lowPrice tight B95N11.shellGain A94N19.negativeSaved
  linarith only [h]

theorem shell_bill (hn : threshold ≤ N) :
    ((tight N).card:ℝ) + shellIdle N ≤
      rate * 0.00011571492796754957585811 * H N + shellDebit N := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (Shell93.volume hn).2
    (show 0 ≤ lowPrice N by unfold lowPrice rate; positivity)
  rw [show lowPrice N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      rate * 0.00011571492796754957585811 * H N by unfold lowPrice H; ring] at h
  unfold shellIdle shellDebit
  rcases le_total ((tight N).card:ℝ) (lowPrice N * (shell N).card) with hc|hc
  · rw [max_eq_right (sub_nonneg.mpr hc),max_eq_left (sub_nonpos.mpr hc)]
    linarith only [h]
  rw [max_eq_left (sub_nonpos.mpr hc),max_eq_right (sub_nonneg.mpr hc)]
  linarith only [h]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + holes N 1 + unused N + shellIdle N/2 <
      6.946777112792642070003 * H N + wideCredit N + B95N11.bonus N/2 := by
  have hb := balance N 1
  have hp := price_area hn (t:=1) (by norm_num) le_rfl
  have hs := spend_le hn he (t:=1) (by norm_num) le_rfl
  have ht := shell_bill hn
  unfold coeff rate at hp
  unfold rate at ht
  unfold unused
  linarith only [hb,hp,hs,ht,shell_debit_le hn,P13.hpos (above hn)]

/-- On the outer part of the wide rectangle the taller coordinate must
still be in tall, even though the volume comparison may use outer. -/
def wing (N : ℕ) := region (slice N) (tall N) N
def fringe (N : ℕ) := (wing N).filter (two N)
def debit (N : ℕ) := opt N (slice N) (tall N) (excess N 1) + shellDebit N/2
def idle (N : ℕ) := opt N (slice N) (tall N) (shortfall N 1) + shellIdle N/2

theorem fringe_cover (hn : threshold ≤ N) :
    removed N ⊆ (fringe N).image (rem N) ∪ shellCount N := by
  intro m hm
  obtain ⟨hm,hnot⟩ := mem_sdiff.mp hm
  have hr : m ∈ Square94.rest N := (mem_filter.mp hm).1
  rw [A95N19.exact_cover hn] at hr
  rcases mem_union.mp hr with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hz : 0.40525 < A76N09.z N x.1 := lt_of_not_ge fun hh ↦
      hnot (mem_inter.mpr ⟨hm,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hh⟩,rfl⟩⟩)
    obtain ⟨hb,hs⟩ := mem_filter.mp (A95N19.keptWide_sub N hx)
    obtain ⟨hprod,hN⟩ := mem_filter.mp hb
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,hq⟩,hN⟩,hs,hm⟩,rfl⟩)
  exact mem_union_right _ h

theorem wing_price (hn : threshold ≤ N) :
    lowPrice N * (wing N).card ≤ rate * 0.026901330017565 * H N := by
  have hs : wing N ⊆ B95N19.rect N (slice N) :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) (Cover94.tall_sub hn))
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans
    (B95N19.volume hn (v:=0.026901330017565) (filter_subset _ _)
      (B95N19.weighted hn) (by norm_num) (by norm_num))
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (mul_le_mul_of_nonneg_left h (by unfold lowPrice rate; positivity)).trans_eq ?_
  unfold lowPrice H
  ring

theorem removed_upper (hn : threshold ≤ N) :
    ((removed N).card:ℝ) + idle N < 0.149493478344180046819 * H N + debit N := by
  have h := (card_le_card (fringe_cover hn)).trans (card_union_le _ _)
  have hw : ((fringe N).image (rem N)).card ≤ (fringe N).card := card_image_le
  have ht := card_le_card (A95N19.keptShell_sub N)
  rw [A95N19.orientations N] at ht
  unfold shellCount at h
  have hh : 2 * (removed N).card ≤ 2 * (fringe N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hc
  have hr := row_identity N 1 (slice N) (tall N)
  have e : tariff N 1 = lowPrice N := by simp [tariff]
  have hd : (∑ x ∈ wing N, excess N 1 x) =
      ((fringe N).card:ℝ) - (wing N).card * lowPrice N := by
    unfold excess hit fringe
    rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,e]
  change opt N (slice N) (tall N) (shortfall N 1) + (∑ x ∈ wing N, excess N 1 x) = _ at hr
  rw [hd] at hr
  have h₁ := wing_price hn
  have h₂ := shell_bill hn
  unfold rate at h₁ h₂
  unfold idle debit
  linarith only [hc,hr,h₁,h₂,P13.hpos (above hn)]

#print axioms net_upper
#print axioms removed_upper

theorem idle_nn (N : ℕ) : 0 ≤ idle N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _)
    (div_nonneg (le_max_left _ _) (by norm_num))

theorem debit_nn (N : ℕ) : 0 ≤ debit N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _)
    (div_nonneg (le_max_left _ _) (by norm_num))

/-- The angular debit is confined to the outer rows and the shell.
All lower returns on the complementary rows remain available. -/
def untouched (N : ℕ) := (∑ x ∈ box N \ wing N, back N x) +
  rebate N (small N \ slice N) (tall N)

theorem untouched_nn (N : ℕ) : 0 ≤ untouched N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (A95N11.rebate_nn _ _ _)

theorem debit_le (hn : threshold ≤ N) (he : Even N) :
    debit N + untouched N ≤ wideCredit N + B95N11.bonus N/2 := by
  have hs : slice N ⊆ small N := filter_subset _ _
  have hw : wing N ⊆ box N :=
    filter_subset_filter _ (product_subset_product hs (Subset.refl _))
  have h := clipped hn he (hs.trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num))
    (t:=1) (by norm_num) le_rfl
  have hb := sum_sdiff (f:=back N) hw
  have hr : rebate N (small N \ slice N) (tall N) + rebate N (slice N) (tall N) =
      rebate N (small N) (tall N) := sum_sdiff hs
  have hg : rebate N (small N) (tall N) ≤ A95N11.gain N := le_max_left _ _
  unfold debit untouched wideCredit Composite94.saved
  unfold wing at hb ⊢
  linarith only [h,hb,hr,hg,shell_debit_le hn]

def remaining (N : ℕ) := Pair95.retained N - debit N + idle N

theorem remaining_floor (hn : threshold ≤ N) (he : Even N) :
    untouched N + idle N + B95N20.credit N + (A93N10.hits N).card +
      (A95N18.supplement N).card ≤ remaining N := by
  have h := debit_le hn he
  unfold remaining Pair95.retained
  unfold wideCredit at h
  linarith only [h]

theorem remaining_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ remaining N := by
  refine le_trans ?_ (remaining_floor hn he)
  have h := untouched_nn N
  have g := idle_nn N
  have t := B95N20.credit_nn hn he
  positivity

theorem split (N : ℕ) :
    ((removed N).card:ℝ) + (core N).card = (part N 2).card := by
  exact_mod_cast (show (removed N).card + (core N).card = (part N 2).card from
    card_sdiff_add_card_eq_card (show core N ⊆ part N 2 from inter_subset_left))

theorem core_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.722318074433506676610 * H N + remaining N <
      (D b170 N:ℝ) + ((core N).card:ℝ) := by
  have h := Pair95.margin hn he
  unfold Pair95.limit at h
  unfold remaining
  linarith only [h,removed_upper hn,split N,P13.hpos (above hn)]

theorem core_point (hn : threshold ≤ N) (he : Even N)
    (h : ((core N).card:ℝ) ≤ 0.722318074433506676610 * H N + remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [core_margin hn he,h]

theorem localized_upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + idle N < 9.955900869278910046819 * H N + debit N := by
  linarith only [B95N19.core_upper hn he,removed_upper hn,split N]

theorem localized_actual (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) + (B95N17.bad N).card + idle N <
      9.955900869278910046819 * H N + debit N := by
  have h := localized_upper hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  exact h

theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) < 10.02 * H N ∨
    (0.064099130721089953181 * H N + idle N < debit N ∧
      3.07308085739976534829 * H N + holes N 1 + narrow N < wideCredit N ∧
      holes N 0 + narrow N < 0.002080890786895915888315675632 * H N) := by
  rcases lt_or_ge ((part N 2).card:ℝ) (10.02 * H N) with h|h
  · exact Or.inl h
  have hh := saturation hn he h
  exact Or.inr ⟨by linarith only [localized_upper hn he,h],hh.2.1,hh.1⟩

#print axioms debit_le
#print axioms remaining_floor
#print axioms remaining_nn
#print axioms core_margin
#print axioms core_point
#print axioms localized_upper
#print axioms localized_actual
#print axioms dichotomy

/-- Restrict the ordered four-prime witnesses themselves. Either the smaller
or the larger partner can be tested against an arbitrary set of primes. -/
def witnesses (N : ℕ) (S T : Finset ℕ) := (B95N17.actual N).filter fun x ↦
  x.2 ∈ region S T N ∨ x.2.swap ∈ region S T N

def oriented (N : ℕ) (S T : Finset ℕ) :=
  (S ⊆ small N ∧ T = tall N) ∨ (S ⊆ tall N ∧ T = small N)

theorem inj (hn : threshold ≤ N) (h : oriented N S T) :
    Set.InjOn (rem N) (region S T N : Set (ℕ × ℕ)) := by
  rcases h with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
  · exact (Composite94.residue_injective hn).mono
      (show region S (tall N) N ⊆ box N from
        filter_subset_filter _ (product_subset_product hs (Subset.refl _)))
  have hm {x : ℕ × ℕ} (hx : x ∈ region S (small N) N) : x.swap ∈ box N := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,hs ha⟩,(Nat.mul_comm _ _).trans_le h₂⟩
  intro x hx y hy heq
  have e := Composite94.residue_injective hn (hm hx) (hm hy)
    ((A94N10.rem_flip _ _).trans (heq.trans (A94N10.rem_flip _ _).symm))
  simpa using congrArg Prod.swap e

theorem restrict_count (hn : threshold ≤ N) (h : oriented N S T) :
    ((region S T N).filter (two N)).card ≤
      (B95N17.bad N).card + (witnesses N S T).card := by
  have hs : S ⊆ support N ∧ T ⊆ support N := by
    have ht := (Cover94.tall_sub hn).trans (outer_sub hn)
    rcases h with ⟨hi,rfl⟩|⟨hi,rfl⟩
    · exact ⟨hi.trans (filter_subset _ _),ht⟩
    exact ⟨hi.trans ht,filter_subset _ _⟩
  have sub : ((region S T N).filter (two N)).image (rem N) ⊆
      B95N17.bad N ∪ (witnesses N S T).image B95N17.left := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,_,hp⟩ := mem_filter.mp hx
    by_cases hb : rem N x ∈ B95N17.bad N
    · exact mem_union_left _ hb
    have hc : (rem N x).Coprime N := by
      have hg : (rem N x).gcd N ≤ 1 := le_of_not_gt fun h ↦ hb (mem_filter.mpr ⟨hp,h⟩)
      have hl := (Switch95.data (k:=1) hn hp).1
      have hz := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans hl)
      rw [Nat.coprime_iff_gcd_eq_one]
      omega
    have hm : rem N x ∈ B95N17.good N := mem_filter.mpr ⟨hp,hc⟩
    rw [← B95N17.image hn] at hm
    obtain ⟨⟨⟨a,b⟩,r,q⟩,hz,he⟩ := mem_image.mp hm
    have hf : B95N17.Four N a b r q := (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨_,_,pr,pq,_,_,_,heq,_⟩ := hf
    obtain ⟨hu,hv⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hu
    change a*b = N-x.1*x.2 at he
    have ee : x.1*x.2 = r*q := by omega
    have pe := A92N01.same_product (mem_filter.mp (hs.1 hr)).2.1
      (mem_filter.mp (hs.2 hq)).2.1 pr pq ee
    refine mem_union_right _ (mem_image.mpr ⟨((a,b),(r,q)),mem_filter.mpr ⟨hz,?_⟩,he⟩)
    rcases pe with ⟨e,f⟩|⟨e,f⟩
    · exact Or.inl (show (r,q) ∈ region S T N by rw [← e,← f]; exact hx)
    exact Or.inr (show (q,r) ∈ region S T N by rw [← e,← f]; exact hx)
  have i := (inj hn h).mono (show (region S T N).filter (two N) ⊆ region S T N from filter_subset _ _)
  rw [← card_image_of_injOn i]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)

theorem restricted (hn : threshold ≤ N) (he : Even N) (h : oriented N S T) :
    ((B95N17.actual N).card:ℝ) + narrow N + priceMax N * (region S T N).card <
      10.022080890786895915888315675632 * H N + (witnesses N S T).card := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (restrict_count hn h)
  rw [Nat.cast_add] at hc
  linarith only [angular_upper hn he h,hc]

theorem clipped_outside (hn : threshold ≤ N) (he : Even N) (h : oriented N S T)
    (hv : (box N).card ≤ 4816 * (region S T N).card) :
    ((B95N17.actual N \ witnesses N S T).card:ℝ) + narrow N <
      10.01999999003294 * H N := by
  have h₁ := restricted hn he h
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast at hc
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  have hu := mul_le_mul_of_nonneg_left hc hp
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show witnesses N S T ⊆ B95N17.actual N from filter_subset _ _))
  rw [Nat.cast_add] at hh
  unfold priceMax at h₁
  linarith only [h₁,hu,hh,B95N11.scale hn,P13.hpos (above hn)]

#print axioms restricted
#print axioms clipped_outside

/-- Missing prime factors in the exact ordered four-prime set. Measure
such primes by the number of *permitted partners*, not by their number. -/
def missing (N : ℕ) (S : Finset ℕ) := S.filter fun p ↦
  ∀ x ∈ B95N17.actual N, x.2.1 ≠ p ∧ x.2.2 ≠ p

def vacant (N : ℕ) := max
  (region (missing N (small N)) (tall N) N).card
  (region (missing N (tall N)) (small N) N).card

theorem missing_empty (N : ℕ) (S T : Finset ℕ) : witnesses N (missing N S) T = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  rcases h with h|h
  · exact ((mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2 x hx).1 rfl
  exact ((mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2 x hx).2 rfl

theorem actual_geometry (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.actual N).card:ℝ) + narrow N + priceMax N * vacant N <
      10.022080890786895915888315675632 * H N := by
  have h₁ := restricted hn he (S:=missing N (small N)) (T:=tall N)
    (Or.inl ⟨filter_subset _ _,rfl⟩)
  have h₂ := restricted hn he (S:=missing N (tall N)) (T:=small N)
    (Or.inr ⟨filter_subset _ _,rfl⟩)
  rw [missing_empty,card_empty,Nat.cast_zero,add_zero] at h₁ h₂
  unfold vacant
  rcases le_total (region (missing N (small N)) (tall N) N).card
      (region (missing N (tall N)) (small N) N).card with h|h
  · rw [max_eq_right h]; exact h₂
  rw [max_eq_left h]; exact h₁

theorem full_geometry (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) + narrow N + priceMax N * vacant N <
      10.022080890786895915888315675632 * H N + H N/10^150 := by
  rw [B95N17.exact_count hn,Nat.cast_add]
  linarith only [actual_geometry hn he,B95N17.bad_tiny hn]

theorem partner_cut (hn : threshold ≤ N) (he : Even N)
    (hv : (box N).card ≤ 4816 * vacant N) :
    ((part N 2).card:ℝ) + narrow N < 10.01999999003294 * H N := by
  have h := full_geometry hn he
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast at hc
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  have hu := mul_le_mul_of_nonneg_left hc hp
  unfold priceMax at h
  linarith only [h,hu,B95N11.scale hn,P13.hpos (above hn)]

/-- At the old cutoff, each orientation must use primes whose rows
cover more than 4815/4816 of the wide rectangle by partner count. -/
theorem forced_coverage (hn : threshold ≤ N) (he : Even N)
    (hb : 10.02 * H N ≤ ((part N 2).card:ℝ)) :
    4816 * vacant N < (box N).card := by
  by_contra! h
  linarith only [partner_cut hn he h,hb,narrow_nn hn he,P13.hpos (above hn)]

#print axioms actual_geometry
#print axioms full_geometry
#print axioms partner_cut
#print axioms forced_coverage
end Article169.A96N19
