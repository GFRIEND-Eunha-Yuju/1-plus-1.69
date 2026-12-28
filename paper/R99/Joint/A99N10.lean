import A97N10
import A98N10
import A97N12
import A97N11

/-! Bound the clipped rows by actual prime outputs. The alternate shell
price loses the small density difference on the actual shell area. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A99N10
open Finset Real
open A97N12 (score primary secondary clipped)
open A93N11 (shell strip mid outer)
open Annulus94 (small tall support)
open A94N19 (live row screened back tight)
open A95N11 (net rate)
open A96N11 (adjusted extra)
open A88N05 (region PrimeBand)
open Cover94 (primeBox primeShell)
open B90N03.Lower (lw mass)
open A90N09.Joint (payment cutPrimes)
open C86N05 (rem)
variable {N : ℕ} {S T : Finset ℕ}

theorem shell_scale (hn : threshold ≤ N) :
    CN N / log N * (shell N).card ≤ 0.00011571492796755 * H N := by
  have h := A97N12.area_le hn
  unfold A95N19.area A97N12.exactVol at h
  have hl := A95N10.logpos hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hh : ((shell N).card:ℝ) ≤ 0.00011571492796755 * ((N:ℝ)/log N) := by
    linarith only [h,A97N12.Lower.volume hn,div_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ CN N/log N)).trans_eq ?_
  unfold H
  ring

theorem alternate (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N/log N) * (shell N).card - (tight N).card +
      (A94N19.gain N - 0.0000000000000001157149279125 * H N) ≤
        (∑ x ∈ shell N, live N x) - 5e-26 * H N := by
  have hm := A95N11.lower_mass hn he
  rw [mul_div_assoc] at hm
  have hb := A94N19.best_eq N
  unfold A94N19.lowPrice at hb
  rw [mul_div_assoc] at hb
  unfold rate
  linarith only [hb,A94N19.shell_live hn he,shell_scale hn,
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (shell N).card),P13.hpos (above hn)]

theorem secondary_le (hn : threshold ≤ N) (he : Even N) :
    secondary N ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^98) := by
  have h := A97N12.secondary_eq hn
  rw [B95N11.bonus] at h
  rcases le_total (B95N11.shellGain N)
    (A94N19.gain N - 0.0000000000000001157149279125 * H N) with ha|ha
  · rw [max_eq_right ha] at h
    linarith only [h,alternate hn he,P13.hpos (above hn)]
  rw [max_eq_left ha] at h
  linarith only [h,B95N11.shell_live hn he]

theorem primary_le (hn : threshold ≤ N) (he : Even N) :
    primary N ≤ (∑ x ∈ Extent94.box N, live N x) + H N / 10^98 := by
  have h := A95N11.wide_live hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  have k := A97N12.primary_eq N
  unfold Composite94.saved Composite94.wide at k
  linarith only [h,k]

theorem clipped_bound (hn : threshold ≤ N) (he : Even N) :
    clipped N + (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + 22 * (H N / 10^99) := by
  unfold clipped
  linarith only [primary_le hn he,secondary_le hn he,Composite94.wide_live hn,
    Composite94.live_cap hn,A97N11.prime_images hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem zero_cap (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    clipped N ≤ 22 * (H N / 10^99) := by
  have h := clipped_bound hn he
  rw [hz,Nat.cast_zero] at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms alternate
#print axioms zero_cap

/- The two AP scores use deliberately discounted prices.  On unseen
rows the whole cost is charged. Recenter before applying the absolute
distribution estimate, including for subsets selected from the data. -/
open Annulus94 (pay price cost reject epsilon eligible range_sub)
open Product86 (exceptionSet)
open A90N09.Joint (moduli weight)
open Clip94 (choose)
open A88N05 (survivors)

def unseen (N : ℕ) (S T : Finset ℕ) : Prop :=
  ∀ x ∈ region S T N, ¬ (rem N x).Prime

def discount (N : ℕ) (b : Bool) := if b then epsilon N else 1/10^12 * CN N / log N
def tolerance (N : ℕ) (b : Bool) := if b then A97N10.fee N else 1/10^45 * CN N / log N

theorem exceptional_abs (S T : Finset ℕ) (hn : threshold ≤ N) (he : Even N) :
    |A90N09.Joint.Flex.retained S T N| ≤ A97N10.fee N * (region S T N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [A90N09.Joint.Flex.retained,h,inter_empty,sum_empty,abs_zero,A97N10.fee]
    positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [A90N09.Joint.Flex.retained,Product86.single hn ht,
    inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton,abs_mul]
  exact mul_le_mul (A97N10.exceptional hn he (Page81.large hn ht)) (A88N05.proj_le S T N p)
    (abs_nonneg _) (by unfold A97N10.fee; positivity)

theorem upper_approx (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, pay N true x) - A90N09.Joint.mass N * (region S T N).card| ≤
      A97N10.fee N * (region S T N).card + H N / 10^241 := by
  have hc : A90N09.Joint.Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).1 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).1 _ h⟩
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (A90N09.Joint.Flex.distribution S T hn hb (range_sub hn hs) hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [A90N09.Joint.Flex.collect] at h
  obtain ⟨ha,hd⟩ := abs_le.mp h
  obtain ⟨ha',hd'⟩ := abs_le.mp (exceptional_abs S T hn he)
  simp only [pay,ite_true]
  rw [abs_le]
  constructor <;> linarith only [ha,hd,ha',hd']

theorem lower_approx (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, pay N false x) - B90N03.Lower.mass N * (region S T N).card| ≤
      (1/10^45 * CN N / log N) * (region S T N).card + H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).2 _ h⟩
  have h : |(∑ x ∈ region S T N, payment N (B90N03.Lower.lw N) x) -
      ∑ q ∈ moduli N, B90N03.Lower.lw N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (B90N03.Lower.distribution S T hn hb (range_sub hn hs) hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * B90N03.Lower.lw N q - _| ≤ _
    rw [mul_comm _ (B90N03.Lower.lw N q),← mul_sub,abs_mul]
  rw [B90N03.Lower.collect] at h
  obtain ⟨ha,hd⟩ := abs_le.mp h
  obtain ⟨ha',hd'⟩ := abs_le.mp (A94N11.exceptional_cost S T hn he)
  simp only [pay,Bool.false_eq_true,ite_false]
  rw [abs_le]
  constructor <;> linarith only [ha,hd,ha',hd']


theorem unseen_rect (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N)
    (hu : unseen N S T) (b : Bool) :
    |(∑ r ∈ S, Clip94.score N T b r) + discount N b * (region S T N).card| ≤
      tolerance N b * (region S T N).card + H N / 10^241 := by
  have hx : reject N (region S T N) = region S T N := filter_true_of_mem hu
  rw [Clip94.sum_score,cost,hx,sub_add_eq_add_sub,← add_mul,abs_sub_comm]
  cases b
  · simpa only [price,discount,tolerance,Bool.false_eq_true,ite_false,sub_add_cancel]
      using lower_approx hn he hs ht hb
  simpa only [price,discount,tolerance,ite_true,sub_add_cancel] using upper_approx hn he hs ht hb

theorem zero_unseen (hn : threshold ≤ N) (hz : D b170 N = 0) :
    unseen N (small N) (tall N) := by
  intro x hx hp
  obtain ⟨hs,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hs
  have hf := (Cover94.fits hn hr hq).2.2
  have hpos := Nat.mul_pos (Wide94.facts hn hr).1.pos (mem_filter.mp hq).2.1.pos
  have hm : rem N x ∈ A93N10.fitsRows N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by unfold rem; omega),hp⟩,by
      unfold rem; rw [Nat.sub_sub_self hu]; exact hf⟩
  have h : 0 < D b170 N := card_pos.mpr (show (A93N10.fitsRows N).Nonempty from ⟨_,hm⟩)
  omega

def sliceMass (N : ℕ) (T : Finset ℕ) (r : ℕ) : ℝ := (region {r} T N).card

def drift (N : ℕ) (T : Finset ℕ) (b : Bool) (r : ℕ) :=
  Clip94.score N T b r + discount N b * sliceMass N T r

theorem mass_eq (N : ℕ) (S T : Finset ℕ) :
    ∑ r ∈ S, sliceMass N T r = ((region S T N).card:ℝ) := by
  simpa [sliceMass] using Clip94.fibers N S T (fun _ ↦ True) (fun _ ↦ (1:ℝ))

theorem unseen_l1 (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N)
    (hu : unseen N S T) (b : Bool) :
    (∑ r ∈ S, |drift N T b r|) ≤
      tolerance N b * (region S T N).card + 2 * (H N / 10^241) := by
  have any (U : Finset ℕ) (hU : U ⊆ S) :
      |∑ r ∈ U, drift N T b r| ≤
        tolerance N b * (∑ r ∈ U, sliceMass N T r) + H N / 10^241 := by
    unfold drift
    rw [sum_add_distrib,← mul_sum,mass_eq]
    exact unseen_rect hn he (hU.trans hs) ht hb
      (fun x hx ↦ hu x (filter_subset_filter _ (product_subset_product hU (Subset.refl _)) hx)) b
  let P := fun r ↦ 0 ≤ drift N T b r
  have h1 := (abs_le.mp (any _ (filter_subset P S))).2
  have h2 := (abs_le.mp (any _ (filter_subset (fun r ↦ ¬P r) S))).1
  have h3 : (∑ r ∈ S, |drift N T b r|) =
      (∑ r ∈ S.filter P, drift N T b r) - ∑ r ∈ S.filter (fun r ↦ ¬P r), drift N T b r := by
    rw [← sum_filter_add_sum_filter_not S P, sub_eq_add_neg,← sum_neg_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun r hr ↦ abs_of_nonneg (mem_filter.mp hr).2)
      (sum_congr rfl fun r hr ↦ abs_of_neg (lt_of_not_ge (mem_filter.mp hr).2))
  rw [h3,← mass_eq,← sum_filter_add_sum_filter_not S P]
  linarith only [h1,h2]

#print axioms unseen_l1
#print axioms zero_unseen

/-- Weakly negative rows, including all nonnegative ones. The test
retains a substantial part of each of the two price discounts. -/
def slope (b : Bool) : ℝ := if b then 6.99e-40 else 9e-13
def badRows (N : ℕ) (S T : Finset ℕ) (b : Bool) :=
  S.filter fun r ↦ -(slope b * (CN N/log N)) * sliceMass N T r ≤ Clip94.score N T b r

theorem price_gap (hn : threshold ≤ N) (b : Bool) :
    (slope b + 1e-40) * (CN N/log N) + tolerance N b ≤ discount N b := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  cases b <;> norm_num [slope,tolerance,discount,A97N10.fee,epsilon,mul_div_assoc] <;>
    linarith only [div_pos hc hl]

theorem thin (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N)
    (hu : unseen N S T) (b : Bool) :
    ((region (badRows N S T b) T N).card:ℝ) ≤ 1e-201 * ((N:ℝ)/log N) := by
  let U := badRows N S T b
  have hU : U ⊆ S := filter_subset _ _
  have hh := (abs_le.mp (unseen_rect hn he (hU.trans hs) ht hb
    (fun x hx ↦ hu x (filter_subset_filter _ (product_subset_product hU (Subset.refl _)) hx)) b)).2
  have hq : -(slope b * (CN N/log N)) * ((region U T N).card:ℝ) ≤
      ∑ r ∈ U, Clip94.score N T b r := by
    rw [← mass_eq,mul_sum]
    exact sum_le_sum fun _ hr ↦ (mem_filter.mp hr).2
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have hr : (CN N/log N) * (1e-201 * ((N:ℝ)/log N)) = 1e-201 * H N := by
    unfold H
    ring
  apply (mul_le_mul_iff_right₀ (div_pos hc hl)).mp
  rw [hr]
  change CN N/log N * ((region U T N).card:ℝ) ≤ _
  linarith only [hh,hq,mul_le_mul_of_nonneg_right (price_gap hn b)
    (Nat.cast_nonneg (α:=ℝ) (region U T N).card)]

theorem wide_zero (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) (b : Bool) :
    ((region (badRows N (small N) (tall N) b) (tall N) N).card:ℝ) ≤
      1e-201 * ((N:ℝ)/log N) :=
  thin hn he (filter_subset _ _) ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
    (A88N05.band_above hn (by norm_num)) (zero_unseen hn hz) b

theorem pos_of_rows (hn : threshold ≤ N) (he : Even N) (b : Bool)
    (h : 1e-201 * ((N:ℝ)/log N) <
      ((region (badRows N (small N) (tall N) b) (tall N) N).card:ℝ)) : 0 < D b170 N :=
  Nat.pos_of_ne_zero fun hz ↦ h.not_ge (wide_zero hn he hz b)

/-- The same phenomenon on the third option in the maximum. Here the
transfer retains the actual prime count rather than assuming it zero. -/
def netRows (N : ℕ) := (small N).filter fun r ↦
  -(5e-22 * (CN N/log N)) * sliceMass N (tall N) r ≤ row N (tall N) (net N) r

theorem charged (hn : threshold ≤ N) (he : Even N) :
    4.99e-22 * (CN N/log N) * ((region (netRows N) (tall N) N).card:ℝ) ≤
      (D b170 N:ℝ) + H N / 10^99 := by
  let U := netRows N
  have hU : U ⊆ small N := filter_subset _ _
  have hs : region U (tall N) N ⊆ Extent94.box N :=
    filter_subset_filter _ (product_subset_product hU (Subset.refl _))
  have hn' : -(5e-22 * (CN N/log N)) * ((region U (tall N) N).card:ℝ) ≤
      ∑ x ∈ region U (tall N) N, net N x := by
    rw [← mass_eq,mul_sum,← A94N19.rows]
    exact sum_le_sum fun _ hr ↦ (mem_filter.mp hr).2
  have hv := A96N11.transfer hn he (hU.trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)) (A88N05.band_above hn (by norm_num))
  unfold adjusted at hv
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hv
  have hc := sum_le_sum_of_subset_of_nonneg (f:=live N) hs
    (fun x _ _ ↦ (A97N11.live_unit N x).1)
  have hp : ((primeBox N).card:ℝ) ≤ (D b170 N:ℝ) + H N / 10^150 := by
    linarith only [A97N11.prime_images hn,Nat.cast_nonneg (α:=ℝ) (primeShell N).card,
      Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hx := mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (region U (tall N) N).card)
  have h0 := mul_nonneg (div_pos hcn (A95N10.logpos hn)).le
    (Nat.cast_nonneg (α:=ℝ) (region U (tall N) N).card)
  change 4.99e-22 * (CN N/log N) * ((region U (tall N) N).card:ℝ) ≤ _
  linarith only [hn',hv,hc,Composite94.wide_live hn,hp,hx,h0,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms thin
#print axioms wide_zero
#print axioms pos_of_rows
#print axioms charged
