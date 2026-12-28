import A101N12
import A101N10
import A101N15
import A101N18

/-! Signed upper and lower payments on exactly the same two shell rectangles. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A102N12
open Real Finset
open A93N11 (strip outer mid shell)
open A88N05 (region)
open A94N19 (negativeSaved tight)
open A95N19 (shellPay shellCorrection waste excluded)
open A90N09.Joint (mass payment weight)
open B90N03.Lower (lw retained)
open Cover94 (primeShell)
open Joint100 (sideBound)
variable {N : ℕ}

def vLo : ℝ := 0.00011571492796754957585810881347881621049321143511894734392752245
def vHi : ℝ := 0.00011571492796754957585810881347881621049321143511894734392752246

theorem angle (hn : threshold ≤ N) :
    ((shell N).card:ℝ) ∈ Set.Icc (vLo * ((N:ℝ)/log N)) (vHi * ((N:ℝ)/log N)) := by
  have hs := A93N11.nested hn
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show region (mid N) (mid N) N ⊆ region (outer N) (outer N) N from
      filter_subset_filter _ (product_subset_product hs hs)))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-0.41176401384)/0.41176401384
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]
  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y]) 8
  rw [show (1+z)/(1-z) = x/y by unfold z; field_simp; ring,
    log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y] at hz
  have ht : 210 / log N ≤ 210 / 10^240 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (K15.huge hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : vLo ≤ (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold vLo x y; linarith only [hl,hu,ht]
  have h₂ : (2*log x + 90/log N) - (2*log y - 120/log N) ≤ vHi := by
    unfold vHi x y; linarith only [hl,hu,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have ho := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  have hi := A86N05.band_lower hn (a:=0.41176401384) (by norm_num) (by norm_num)
  rw [← C89N05.region_eq_band hn le_rfl] at ho
  rw [← C89N05.region_eq_band hn (by norm_num : (0.41175:ℝ) ≤ 0.41176401384)] at hi
  simp only [shell,outer,mid,Set.mem_Icc] at hc ⊢
  dsimp only [x,y] at h₁ h₂
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,ho,
      C89N05.region_card hn (a:=0.41176401384) (by norm_num) (by norm_num)]
  · linarith only [mul_le_mul_of_nonneg_right h₂ nn,hc,hi,
      C89N05.region_card hn (a:=0.41175) le_rfl (by norm_num)]

def volume (N : ℕ) := CN N / log N * (shell N).card

theorem scale (hn : threshold ≤ N) :
    volume N ∈ Set.Icc (vLo * H N) (vHi * H N) := by
  have hp := div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  unfold volume H
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (angle hn).1 hp)
  · exact (mul_le_mul_of_nonneg_left (angle hn).2 hp).trans_eq (by ring)

def upperRate : ℝ := 8.000000000000000000320000000000000014013602
def lowerRate : ℝ := 5.545177444479562475204999999999999999999999999
def upperLimit : ℝ := 0.00092571942374039660690189928478014554984186924726070861012236
def lowerLimit : ℝ := 0.00064165980855523320927443829151739739671063893376614411027810

def upperCredit (N : ℕ) := upperRate * vHi * H N -
  (mass N * (shell N).card + shellCorrection N)

theorem upperCredit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ upperCredit N := by
  have h := mul_le_mul_of_nonneg_right (A101N10.rate_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  have hv := mul_le_mul_of_nonneg_left (scale hn).2 (by unfold upperRate; norm_num : 0 ≤ upperRate)
  unfold upperCredit upperRate
  unfold volume upperRate at hv
  unfold A101N10.rate at h
  linarith only [h,hv,A95N19.shell_correction_le hn he]

theorem tight_cap (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) + waste N + (primeShell N).card + upperCredit N < upperLimit * H N := by
  have h := A95N19.shell_split N
  unfold A95N19.shellRefund at h
  unfold upperCredit upperLimit upperRate vHi
  linarith only [h,(abs_le.mp (A95N19.shell_signed hn he)).2,
    (abs_le.mp (A101N12.excluded_window hn)).1,P13.hpos (above hn)]

#print axioms angle
#print axioms scale
#print axioms upperCredit_nn
#print axioms tight_cap

open A94N08 (tickets)
open B95N08 (returns)
open A101N10 (excess)
open Annulus94 (support)
open A88N05 (PrimeBand)

def vouchers (N : ℕ) (F : Finset (ℕ × ℕ)) := ∑ x ∈ F, ((returns N x).card:ℝ)

theorem actual (hn : threshold ≤ N) :
    waste N = excess N (shell N) ∧ negativeSaved N = vouchers N (shell N) := by
  constructor
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [A101N10.exact_site hn (mem_sdiff.mp hx).1,add_sub_cancel_left]
  · exact sum_congr rfl fun x hx ↦ (B95N08.returns_exact hn (mem_sdiff.mp hx).1).symm

def upperFloor : ℝ := 0.0007796309243716764267602481634241416737605

theorem mass_ge (hn : threshold ≤ N) (he : Even N) :
    6.7375138028026220378674 * (CN N / log N) ≤ mass N := by
  rw [← mul_div_assoc,A90N09.Joint.mass_eq hn]
  exact (A95N11.density hn he).trans (BL05.upper_density hn he
    (by norm_num : (0:ℝ) < 0.16666666666666666666) (A90N09.Joint.radius N)).1

theorem gross_floor (hn : threshold ≤ N) (he : Even N) :
    upperFloor * H N < ((tight N).card:ℝ) + waste N + (primeShell N).card := by
  have hm := mul_le_mul_of_nonneg_right (mass_ge hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  have h := (abs_le.mp (A95N19.shell_transfer hn he)).1
  unfold Annulus94.epsilon at h
  rw [mul_div_assoc] at h
  have heq := A95N19.shell_split N
  unfold A95N19.shellRefund at heq
  have hv := (scale hn).1
  unfold vLo volume at hv
  unfold upperFloor
  linarith only [h,hm,heq,hv,(abs_le.mp (A101N12.excluded_window hn)).2,P13.hpos (above hn)]

def lowCost (N : ℕ) :=
  Centered100.base N (strip N) (outer N) + Centered100.base N (mid N) (strip N)
def lowerCredit (N : ℕ) := lowCost N - lowerRate * vLo * H N

lemma base_bound (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    lowerRate * (CN N / log N) * (region S T N).card ≤ Centered100.base N S T := by
  have hm := A95N11.lower_mass hn he
  have hc := (abs_le.mp (A94N11.exceptional_cost S T hn he)).1
  rw [mul_div_assoc] at hm hc
  unfold Centered100.base lowerRate
  linarith only [hc,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (region S T N).card)]

theorem lowerCredit_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ lowerCredit N := by
  have hv := mul_le_mul_of_nonneg_left (scale hn).1 (by unfold lowerRate; norm_num : 0 ≤ lowerRate)
  obtain ⟨hu,hd⟩ := A93N11.split_shell hn
  rw [volume,hu,card_union_of_disjoint hd,Nat.cast_add] at hv
  unfold lowerCredit lowCost
  linarith only [hv,base_bound hn he (strip N) (outer N),base_bound hn he (mid N) (strip N)]

theorem low_transfer (hn : threshold ≤ N) (he : Even N) :
    |((tight N).card:ℝ) + excluded N - negativeSaved N - lowCost N| ≤ 2 * (H N / 10^241) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  obtain ⟨h₁,h₂⟩ := abs_le.mp (Centered100.transfer hn he hs ho
    (A88N05.band_above hn (by norm_num)))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (Centered100.transfer hn he hm hs (A93N11.band_strip hn))
  have hx := A101N12.excluded_eq hn
  unfold A100N07.paid at hx
  rw [sum_sub_distrib,sum_add_distrib,sum_boole] at hx
  rw [A94N19.shell_sum hn (payment N (lw N))] at hx
  unfold A94N19.tight negativeSaved lowCost
  rw [abs_le]
  constructor <;> linarith only [hx,h₁,h₂,h₃,h₄]

theorem net_floor (hn : threshold ≤ N) (he : Even N) :
    lowerLimit * H N + vouchers N (shell N) + lowerCredit N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  rw [← (actual hn).2]
  unfold lowerLimit lowerCredit lowerRate vLo
  linarith only [(abs_le.mp (low_transfer hn he)).1,(abs_le.mp
    (A101N12.excluded_window hn)).2,P13.hpos (above hn)]

theorem signed_cap (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) + excess N (shell N) + (primeShell N).card + upperCredit N <
      upperLimit * H N := by
  rw [← (actual hn).1]
  exact tight_cap hn he

theorem joint_refunds (hn : threshold ≤ N) (he : Even N) :
    excess N (shell N) + vouchers N (shell N) + upperCredit N + lowerCredit N <
      (upperLimit - lowerLimit) * H N := by
  linarith only [net_floor hn he,signed_cap hn he]

#print axioms actual
#print axioms mass_ge
#print axioms gross_floor
#print axioms base_bound
#print axioms lowerCredit_nn
#print axioms low_transfer
#print axioms net_floor
#print axioms signed_cap
#print axioms joint_refunds

section Local
open A90N09.Joint (moduli Q weights unit)
open A90N09.Joint.Flex (fee high ordinary_cost discrepancy Compatible)
open Product85 (U w)
open A80N05 (atMod)
open Product86 (exceptionSet)
open A100N07 (paid)
open A94N19 (screened)
open C86N05 (rem)
variable {S T R V : Finset ℕ}

/-- Keep the available logarithmic margin when transferring the upper weights. -/
theorem upper_distribution (S T : Finset ℕ) (hn : threshold ≤ N) (hb : PrimeBand T N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S T N) (he : Even N) :
    ∑ q ∈ moduli N, |weight N q| *
      |((A88N05.onAP S T N q).card:ℝ) - A88N05.corrected S T N (exceptionSet N) q| ≤
        H N / 10^500 := by
  have hf : ∀ p, 0 ≤ A90N09.Joint.Flex.fee S T N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S T _ _ _)
  have hL := A101N18.log_floor hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, A90N09.Joint.Flex.fee S T N p)
    ?_).trans ((weights hn he _ hf).trans (le_trans ?_ (A101N18.scale hn)))
  · intro q hq
    by_cases hw : weight N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S T hn hc hw hq)
  simp only [A90N09.Joint.Flex.fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S T hn hb hr)
    (ordinary_cost S T hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem upper_transfer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, Annulus94.pay N true x) -
      (mass N * (region S T N).card + A90N09.Joint.Flex.retained S T N)| ≤ H N / 10^500 := by
  have hc : Compatible S T N := fun _ hq ↦
    ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).1 _ hq,
     fun _ hm ↦ (Annulus94.eligible hn (ht hm)).1 _ hq⟩
  rw [← A90N09.Joint.Flex.collect]
  simp only [Annulus94.pay,ite_true,payment]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (upper_distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
  rw [mul_comm _ (weight N q),← mul_sub,abs_mul]

def price (N : ℕ) (up : Bool) := if up then mass N else B90N03.Lower.mass N
def correction (N : ℕ) (up : Bool) (S T : Finset ℕ) :=
  if up then A90N09.Joint.Flex.retained S T N else retained S T N

/-- All costs are computed from the screened composites and the actual
finite stops. The upper and lower options use opposite signs. -/
def raw (N : ℕ) (up : Bool) (F : Finset (ℕ × ℕ)) : ℝ :=
  ((F.filter (screened N)).card:ℝ) + if up then excess N F else -vouchers N F

def charge (N : ℕ) (up : Bool) (S T : Finset ℕ) :=
  raw N up (region S T N) - correction N up S T

theorem exact_rect (hn : threshold ≤ N) (up : Bool) (S T : Finset ℕ) :
    raw N up (region S T N) + (∑ x ∈ region S T N, paid N x) =
      ∑ x ∈ region S T N, Annulus94.pay N up x := by
  have h (x) (hx : x ∈ region S T N) :
      payment N (lw N) x + A94N19.back N x = B90N03.test N x := by
    rw [Centered100.corrected_pay hn hx]
    unfold Centered100.clean B90N03.test GoldbachBelowTwo.Lower170.siftInd
    split_ifs <;> rfl
  unfold paid raw
  rw [sum_sub_distrib,sum_add_distrib,sum_boole]
  cases up
  · have hv : vouchers N (region S T N) = ∑ x ∈ region S T N, A94N19.back N x :=
      sum_congr rfl fun _ hx ↦ B95N08.returns_exact hn hx
    simp only [Bool.false_eq_true,ite_false,Annulus94.pay,hv]
    ring
  · have hu := sum_congr (s₁:=region S T N) rfl fun x hx ↦ A101N10.exact_site hn hx
    have hl := sum_congr (s₁:=region S T N) rfl h
    rw [sum_add_distrib] at hu hl
    rw [ite_eq_left rfl,excess]
    linarith only [hu,hl]

theorem rect (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |charge N up S T + (∑ x ∈ region S T N, paid N x) -
      price N up * (region S T N).card| ≤ H N / 10^500 := by
  rw [charge,sub_add_eq_add_sub,exact_rect hn,sub_sub,add_comm (correction N up S T)]
  cases up
  · exact A101N18.centered hn he hs ht hb
  · exact upper_transfer hn he hs ht hb

#print axioms upper_distribution
#print axioms upper_transfer
#print axioms exact_rect
#print axioms rect

/-- Select rows independently in the two disjoint parts of the shell.
The selected sets may depend on the actual composites and both sets of stops. -/
def part (N : ℕ) (R V : Finset ℕ) :=
  region R (outer N) N ∪ region V (strip N) N

def due (N : ℕ) (up : Bool) (R V : Finset ℕ) :=
  charge N up R (outer N) + charge N up V (strip N)

def full (N : ℕ) (up : Bool) := due N up (strip N) (mid N)

def delta (N : ℕ) (up : Bool) (R V : Finset ℕ) (a : ℝ) :=
  due N up R V - a * full N up

theorem sub (hn : threshold ≤ N) (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    part N R V ⊆ shell N := by
  rw [(A93N11.split_shell hn).1]
  exact union_subset_union (filter_subset_filter _ (product_subset_product hr (Subset.refl _)))
    (filter_subset_filter _ (product_subset_product hv (Subset.refl _)))

theorem selected (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    |due N up R V + (∑ x ∈ part N R V, paid N x) -
      price N up * (part N R V).card| ≤ 2 * (H N / 10^500) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have hd : Disjoint (region R (outer N) N) (region V (strip N) N) :=
    Disjoint.mono (filter_subset_filter _ (product_subset_product hr (Subset.refl _)))
      (filter_subset_filter _ (product_subset_product hv (Subset.refl _)))
        (A93N11.split_shell hn).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp (rect hn he up (hr.trans hs) ho
    (A88N05.band_above hn (by norm_num)))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (rect hn he up (hv.trans hm) hs (A93N11.band_strip hn))
  rw [part,due,sum_union hd,card_union_of_disjoint hd,Nat.cast_add,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem paid_nn (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ shell N) :
    0 ≤ paid N x := by
  unfold paid A94N19.back
  by_cases h : screened N x
  · rw [ite_eq_left h,A100N07.rough_one hn (mem_sdiff.mp hx).1 h.2.2]
    norm_num
  rw [ite_eq_right h,sub_zero]
  linarith only [le_max_right (0:ℝ) (-payment N (lw N) x)]

theorem paid_cap (hn : threshold ≤ N) :
    (∑ x ∈ shell N, paid N x) ≤ ((primeShell N).card:ℝ) + H N / 10^500 := by
  have h : (∑ x ∈ shell N, paid N x) ≤ ∑ x ∈ shell N, A94N19.live N x :=
    sum_le_sum fun _ hx ↦ A94N19.pointwise hn (mem_sdiff.mp hx).1
  linarith only [h,A99N12.shell_small hn,A101N18.four_le hn]

/-- The common sieve density cancels. A positive excess on a chosen
fraction forces prime remainders elsewhere; a deficit works in reverse. -/
theorem dispersion (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hsize : ((part N R V).card:ℝ) = a * (shell N).card) :
    delta N up R V a ∈ Set.Icc
      (-((1-a) * (primeShell N).card) - 5 * (H N / 10^500))
      (a * (primeShell N).card + 5 * (H N / 10^500)) := by
  have h := selected hn he up (R:=strip N) (V:=mid N) (Subset.refl _) (Subset.refl _)
  rw [show part N (strip N) (mid N) = shell N from (A93N11.split_shell hn).1.symm] at h
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 ha.1
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 ha.1
  have ht := selected hn he up hr hv
  rw [hsize] at ht
  obtain ⟨h₃,h₄⟩ := abs_le.mp ht
  have hb := mul_le_mul_of_nonneg_left (paid_cap hn) ha.1
  have hc := mul_le_mul_of_nonneg_left (paid_cap hn) (sub_nonneg.mpr ha.2)
  have hsub : (∑ x ∈ part N R V, paid N x) ≤ ∑ x ∈ shell N, paid N x :=
    sum_le_sum_of_subset_of_nonneg (sub hn hr hv) fun _ hx _ ↦ paid_nn hn hx
  have hn0 : 0 ≤ ∑ x ∈ part N R V, paid N x :=
    sum_nonneg fun _ hx ↦ paid_nn hn (sub hn hr hv hx)
  have hu := mul_le_mul_of_nonneg_right ha.2 (div_nonneg (P13.hpos (above hn)).le
    (by positivity : (0:ℝ) ≤ 10^500))
  have hl := mul_nonneg ha.1 (div_nonneg (P13.hpos (above hn)).le
    (by positivity : (0:ℝ) ≤ 10^500))
  unfold delta full
  constructor
  · linarith only [h₂,h₃,hc,hsub,hu,hl]
  · linarith only [h₁,h₄,hb,hn0,hu]

#print axioms sub
#print axioms selected
#print axioms paid_nn
#print axioms paid_cap
#print axioms dispersion

/-- Fraction of actual sites, rather than fraction of row indices. -/
def share (N : ℕ) (R V : Finset ℕ) :=
  ((part N R V).card:ℝ) / (shell N).card

lemma share_spec (hn : threshold ≤ N) (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    share N R V ∈ Set.Icc (0:ℝ) 1 ∧
    ((part N R V).card:ℝ) = share N R V * (shell N).card := by
  have hc : (part N R V).card ≤ (shell N).card := card_le_card (sub hn hr hv)
  by_cases hz : (shell N).card = 0
  · have h₀ : (part N R V).card = 0 := by omega
    simp [share,h₀,hz]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero hz)
  unfold share
  exact ⟨⟨by positivity,(div_le_one hp).mpr (Nat.cast_le.mpr hc)⟩,
    (div_mul_cancel₀ _ hp.ne').symm⟩

/-- The divisions at the two endpoints are total in Lean and give zero. -/
def gain (N : ℕ) (up : Bool) (R V : Finset ℕ) :=
  let a := share N R V
  let d := delta N up R V a
  let e := 5 * (H N / 10^500)
  max 0 (max ((d - e) / a) ((-d - e) / (1-a)))

lemma quotient {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ≤ y*z) :
    x / y ≤ z := by
  rcases hy.eq_or_lt with e|p
  · rw [← e,div_zero]
    exact hz
  exact (div_le_iff₀ p).mpr (h.trans_eq (mul_comm _ _))

theorem gain_le (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    gain N up R V ≤ ((primeShell N).card:ℝ) := by
  obtain ⟨ha,hsize⟩ := share_spec hn hr hv
  obtain ⟨hl,hu⟩ := dispersion hn he up hr hv ha hsize
  have hp := Nat.cast_nonneg (α:=ℝ) (primeShell N).card
  exact max_le hp (max_le (quotient ha.1 hp (by linarith only [hu]))
    (quotient (sub_nonneg.mpr ha.2) hp (by linarith only [hl])))

/-- Both options are evaluated on composite charges and finite sieve stops.
Either test may be chosen after seeing the rows, with no multiplicity loss. -/
def best (N : ℕ) (R V : Finset ℕ) := max (gain N true R V) (gain N false R V)

theorem best_le (hn : threshold ≤ N) (he : Even N)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    best N R V ≤ ((primeShell N).card:ℝ) :=
  max_le (gain_le hn he true hr hv) (gain_le hn he false hr hv)

theorem discounted (hn : threshold ≤ N) (he : Even N)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    ((tight N).card:ℝ) + excess N (shell N) + upperCredit N <
      upperLimit * H N - best N R V := by
  linarith only [signed_cap hn he,best_le hn he hr hv]

theorem side_lower (hn : threshold ≤ N) (he : Even N)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    best N R V / 2 - (2e-241 + 1.5e-300) * H N ≤ sideBound N := by
  have h : A99N12.Fine.shellCash N / 2 - H N / 10^300 ≤ sideBound N := le_max_left _ _
  linarith only [h,(A100N07.shellCash_bounds hn he).1,best_le hn he hr hv]

theorem side_positive (hn : threshold ≤ N) (he : Even N)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N)
    (h : (4e-241 + 3e-300) * H N < best N R V) : 0 < sideBound N := by
  linarith only [h,side_lower hn he hr hv]

def rest (N : ℕ) : ℝ := (Cover94.primeBox N).card +
  ((A101N18.diagonal N).card:ℝ) / 2 + Joint100.other N

theorem count (hn : threshold ≤ N) (he : Even N)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    best N R V / 2 + rest N ≤ (D b170 N:ℝ) + 2 * (H N / 10^500) := by
  unfold rest Joint100.other
  linarith only [A101N18.actual hn,best_le hn he hr hv]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ∃ R ⊆ strip N, ∃ V ⊆ mid N,
      (3439258/10^12 + 2e-500) * H N < best N R V / 2 + rest N) : Statement312 := by
  intro N he hn
  obtain ⟨R,hr,V,hv,hc⟩ := h N he hn
  linarith only [hc,count hn he hr hv]

#print axioms share_spec
#print axioms quotient
#print axioms gain_le
#print axioms best_le
#print axioms discounted
#print axioms side_lower
#print axioms side_positive
#print axioms count
#print axioms article

/-- Eliminate even the conductor response for a test using only counts.
The looser coefficient is used only for the upper weights. -/
def tolerance (up : Bool) : ℝ := if up then 8.001e-40 else 1e-45

lemma correction_bound (hn : threshold ≤ N) (he : Even N) (up : Bool) (S T : Finset ℕ) :
    |correction N up S T| ≤ tolerance up * (CN N / log N) * (region S T N).card := by
  cases up
  · have h := A94N11.exceptional_cost S T hn he
    rw [mul_div_assoc] at h
    simp only [correction,tolerance,Bool.false_eq_true,ite_false]
    linarith only [h]
  · have h := A93N19.small_cost S T hn he
    rw [mul_div_assoc] at h
    simp only [correction,tolerance,ite_true]
    have hp : 0 ≤ CN N / log N :=
      div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
    linarith only [h,mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) (region S T N).card)]

lemma raw_union (N : ℕ) (up : Bool) {F G : Finset (ℕ × ℕ)} (hd : Disjoint F G) :
    raw N up (F ∪ G) = raw N up F + raw N up G := by
  have hd' : Disjoint (F.filter (screened N)) (G.filter (screened N)) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd
  unfold raw vouchers excess
  rw [filter_union,card_union_of_disjoint hd',Nat.cast_add,sum_union hd,sum_union hd]
  split <;> ring

lemma raw_due (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    |raw N up (part N R V) - due N up R V| ≤
      tolerance up * (CN N / log N) * (part N R V).card := by
  have hd : Disjoint (region R (outer N) N) (region V (strip N) N) :=
    Disjoint.mono (filter_subset_filter _ (product_subset_product hr (Subset.refl _)))
      (filter_subset_filter _ (product_subset_product hv (Subset.refl _)))
        (A93N11.split_shell hn).2
  unfold part due charge
  rw [raw_union N up hd,card_union_of_disjoint hd,Nat.cast_add,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (correction_bound hn he up R (outer N))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (correction_bound hn he up V (strip N))
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def observed (N : ℕ) (up : Bool) (R V : Finset ℕ) :=
  raw N up (part N R V) - share N R V * raw N up (shell N)

theorem observed_bound (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    observed N up R V ≤ share N R V * (((primeShell N).card:ℝ) +
      2 * tolerance up * vHi * H N) + 5 * (H N / 10^500) := by
  obtain ⟨ha,hs⟩ := share_spec hn hr hv
  have hg := (dispersion hn he up hr hv ha hs).2
  have ht := (abs_le.mp (raw_due hn he up hr hv)).2
  rw [hs] at ht
  have hu := (abs_le.mp (raw_due hn he up (R:=strip N) (V:=mid N)
    (Subset.refl _) (Subset.refl _))).1
  rw [show part N (strip N) (mid N) = shell N from (A93N11.split_shell hn).1.symm] at hu
  have ht0 : 0 ≤ tolerance up := by unfold tolerance; split <;> norm_num
  have hc := mul_le_mul_of_nonneg_left (scale hn).2 (mul_nonneg ha.1 ht0)
  unfold volume at hc
  unfold delta full at hg
  unfold observed
  linarith only [hg,ht,mul_le_mul_of_nonneg_left hu ha.1,hc]

theorem observed_side (hn : threshold ≤ N) (he : Even N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    observed N up R V ≤ share N R V * (2 * sideBound N +
      (2 * tolerance up * vHi + 4e-241 + 3e-300) * H N) + 5 * (H N / 10^500) := by
  have h : A99N12.Fine.shellCash N / 2 - H N / 10^300 ≤ sideBound N := le_max_left _ _
  refine (observed_bound hn he up hr hv).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (share_spec hn hr hv).1.1) le_rfl)
  linarith only [h,(A100N07.shellCash_bounds hn he).1]

def noise (up : Bool) : ℝ := if up then 1.852e-43 else 2.315e-49

theorem noise_bound (up : Bool) : 2 * tolerance up * vHi + 4e-500 ≤ noise up := by
  cases up <;> norm_num [tolerance,vHi,noise]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) (up : Bool)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    observed N up R V ≤ share N R V * ((2 * (3439258/10^12) + noise up) * H N) +
      5 * (H N / 10^500) := by
  have hc := A101N18.actual hn
  have ho := Joint100.other_nn N
  unfold Joint100.other at ho
  refine (observed_bound hn he up hr hv).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (share_spec hn hr hv).1.1) le_rfl)
  linarith only [hc,ho,hd,mul_le_mul_of_nonneg_right (noise_bound up) (P13.hpos (above hn)).le,
    Nat.cast_nonneg (α:=ℝ) (Cover94.primeBox N).card,
    Nat.cast_nonneg (α:=ℝ) (A101N18.diagonal N).card]

theorem article_counts (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ∃ up : Bool, ∃ R ⊆ strip N, ∃ V ⊆ mid N,
      share N R V * ((2 * (3439258/10^12) + noise up) * H N) +
      5 * (H N / 10^500) < observed N up R V) : Statement312 := by
  intro N he hn
  obtain ⟨up,R,hr,V,hv,hc⟩ := h N he hn
  exact lt_of_not_ge fun hd ↦ (not_le.mpr hc) (forced hn he hd up hr hv)

#print axioms correction_bound
#print axioms raw_union
#print axioms raw_due
#print axioms observed_bound
#print axioms observed_side
#print axioms noise_bound
#print axioms forced
#print axioms article_counts

/-- Center the actual site charge at the shell mean plus the given allowance. -/
def site (N : ℕ) (up : Bool) (b : ℝ) (x : ℕ × ℕ) :=
  ((if screened N x then (1:ℝ) else 0) +
    (if up then ((tickets N x).card:ℝ) else -((returns N x).card:ℝ))) -
    (raw N up (shell N) + b) / (shell N).card

def clipped (N : ℕ) (up : Bool) (b : ℝ) :=
  A94N19.opt N (strip N) (outer N) (site N up b) +
    A94N19.opt N (mid N) (strip N) (site N up b)

theorem site_sum (hn : threshold ≤ N) (up : Bool) (b : ℝ)
    (hr : R ⊆ strip N) (hv : V ⊆ mid N) :
    observed N up R V - share N R V * b =
      (∑ x ∈ region R (outer N) N, site N up b x) +
        ∑ x ∈ region V (strip N) N, site N up b x := by
  have hd : Disjoint (region R (outer N) N) (region V (strip N) N) :=
    Disjoint.mono (filter_subset_filter _ (product_subset_product hr (Subset.refl _)))
      (filter_subset_filter _ (product_subset_product hv (Subset.refl _)))
        (A93N11.split_shell hn).2
  rw [← sum_union hd]
  change _ = ∑ x ∈ part N R V, site N up b x
  unfold observed share site
  rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul]
  cases up <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,excess,vouchers,
    sum_neg_distrib] <;> ring

theorem optimum (hn : threshold ≤ N) (up : Bool) (b : ℝ) :
    IsGreatest {y : ℝ | ∃ R ⊆ strip N, ∃ V ⊆ mid N,
      y = observed N up R V - share N R V * b} (clipped N up b) := by
  constructor
  · obtain ⟨R,hr,he⟩ := A94N19.choice N (strip N) (outer N) (site N up b)
    obtain ⟨V,hv,hf⟩ := A94N19.choice N (mid N) (strip N) (site N up b)
    exact ⟨R,hr,V,hv,by rw [clipped,he,hf,site_sum hn up b hr hv]⟩
  · rintro y ⟨R,hr,V,hv,rfl⟩
    rw [site_sum hn up b hr hv]
    exact add_le_add (A94N19.optimal hr N _ _) (A94N19.optimal hv N _ _)

def capture (N : ℕ) (up : Bool) :=
  clipped N up (2 * tolerance up * vHi * H N)

theorem capture_bound (hn : threshold ≤ N) (he : Even N) (up : Bool) :
    capture N up ≤ ((primeShell N).card:ℝ) + 5 * (H N / 10^500) := by
  obtain ⟨R,hr,V,hv,h⟩ := (optimum hn up (2 * tolerance up * vHi * H N)).1
  have hc := mul_le_mul_of_nonneg_right (share_spec hn hr hv).1.2
    (Nat.cast_nonneg (α:=ℝ) (primeShell N).card)
  unfold capture
  linarith only [h,observed_bound hn he up hr hv,hc]

def recovery (N : ℕ) := max (capture N true) (capture N false)

theorem recovery_bound (hn : threshold ≤ N) (he : Even N) :
    recovery N ≤ ((primeShell N).card:ℝ) + 5 * (H N / 10^500) :=
  max_le (capture_bound hn he true) (capture_bound hn he false)

theorem tight_recovered (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) + excess N (shell N) + upperCredit N + recovery N < upperLimit * H N := by
  have h := A95N19.shell_split N
  unfold A95N19.shellRefund at h
  rw [← (actual hn).1]
  unfold upperCredit upperLimit upperRate vHi
  linarith only [h,(abs_le.mp (A95N19.shell_signed hn he)).2,
    (abs_le.mp (A101N12.excluded_window hn)).1,recovery_bound hn he,P13.hpos (above hn)]

theorem recovered_side (hn : threshold ≤ N) (he : Even N) :
    recovery N / 2 - (2e-241 + 1.501e-300) * H N < sideBound N := by
  have h : A99N12.Fine.shellCash N / 2 - H N / 10^300 ≤ sideBound N := le_max_left _ _
  linarith only [h,(A100N07.shellCash_bounds hn he).1,recovery_bound hn he,P13.hpos (above hn)]

theorem recovered_count (hn : threshold ≤ N) (he : Even N) :
    recovery N / 2 + rest N ≤ (D b170 N:ℝ) + 4.5e-500 * H N := by
  unfold rest Joint100.other
  linarith only [A101N18.actual hn,recovery_bound hn he]

#print axioms site_sum
#print axioms optimum
#print axioms capture_bound
#print axioms recovery_bound
#print axioms tight_recovered
#print axioms recovered_side
#print axioms recovered_count
end Local
end Article169.A102N12
