import A95N14
import A95N19
import A95N10
import High95

/-! Remove the outer angular slice of rank two by reusing the saving
from a logarithmic integral on rank three. No old credit pays for the slice. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000
open scoped Classical
namespace Article169.B95N19
open Real Finset
open Square94 (part)
open A88N05 (region)
open C86N05 (rem)
variable {N : ℕ}

namespace Three
open A95N10 (d top P pairs S prod logpos reciprocal term weighted charge row cells used)
open V04 (size)
open C86N05 (strip W)
open private Article169.A94N20.li Article169.A94N20.partialLog
  Article169.A94N20.partial_upper Article169.A94N20.li_deriv
  Article169.A94N20.fall Article169.A94N20.eps from A94N20
local notation "L" => Article169.A94N20.li
local notation "PLog" => Article169.A94N20.partialLog
def C : ℝ := 1.609438
def kernel (x : ℝ) := (log ((1-d-x)/d) + 1/10^36) / x
def prim (x : ℝ) := C * log x - L 20 (x/(1-d))
def slope (x : ℝ) := (C - PLog 20 (x/(1-d))) / x

theorem range_k {x : ℝ} (ha : d ≤ x) (hb : x ≤ top) :
    0 < x ∧ 0 < x/(1-d) ∧ x/(1-d) < 1 ∧ d ≤ 1-d-x := by
  unfold top d at *
  have hx : 0 < x := by linarith only [ha]
  refine ⟨hx,div_pos hx (by norm_num),?_,by linarith only [hb]⟩
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [hb]

theorem log_five : log ((1-d)/d) + 1/10^36 ≤ C := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*d) (by norm_num [d]) 26
  rw [show (1+(1-2*d))/(1-(1-2*d)) = (1-d)/d by norm_num [d]] at h
  norm_num [sum_range_succ,d,C] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem slope_bound {x : ℝ} (ha : d ≤ x) (hb : x ≤ top) : kernel x ≤ slope x := by
  obtain ⟨hx,hp,hu,_⟩ := range_k ha hb
  have h := Article169.A94N20.partial_upper 20 hp hu
  have he : log ((1-d-x)/d) = log ((1-d)/d) + log (1-x/(1-d)) := by
    rw [← log_mul (by norm_num [d] : (1-d)/d ≠ 0) (sub_pos.mpr hu).ne']
    congr 1
    unfold d
    field_simp
  unfold kernel slope
  exact div_le_div_of_nonneg_right (by linarith only [he,h,log_five]) hx.le

theorem deriv {x : ℝ} (ha : d ≤ x) (hb : x ≤ top) : HasDerivAt prim (slope x) x := by
  obtain ⟨hx,hp,_,_⟩ := range_k ha hb
  have hd : 0 < 1-d := by norm_num [d]
  have h := ((Real.hasDerivAt_log hx.ne').const_mul C).sub
    ((Article169.A94N20.li_deriv 20 hp).comp x ((hasDerivAt_id' x).div_const (1-d)))
  convert h using 1
  · rfl
  unfold slope
  field_simp


theorem nonneg {x : ℝ} (ha : d ≤ x) (hb : x ≤ top) : 0 ≤ kernel x := by
  obtain ⟨hx,_,_,hy⟩ := range_k ha hb
  have hl := log_nonneg ((one_le_div (by norm_num [d] : 0 < d)).mpr hy)
  unfold kernel
  positivity

theorem anti {x y : ℝ} (ha : d ≤ x) (hb : x ≤ y) (hc : y ≤ top) : kernel y ≤ kernel x := by
  obtain ⟨hx,_,_,hy⟩ := range_k ha (hb.trans hc)
  have hd : 0 < d := by norm_num [d]
  have he := (range_k (ha.trans hb) hc).2.2.2
  have hl := log_nonneg ((one_le_div hd).mpr hy)
  have h := log_le_log (div_pos (hd.trans_le he) hd)
    (div_le_div_of_nonneg_right (show 1-d-y ≤ 1-d-x by linarith only [hb]) hd.le)
  exact (div_le_div_of_nonneg_right (add_le_add h le_rfl) (hx.trans_le hb).le).trans
    (div_le_div_of_nonneg_left (by positivity) hx hb)

theorem inc (u v : ℝ) (ha : d ≤ u) (hab : u ≤ v) (hb : v ≤ top) :
    kernel v ≤ kernel u ∧ (v-u)*kernel v ≤ prim v - prim u := by
  refine ⟨anti ha hab hb,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope prim slope h
    (fun t ht ↦ (deriv (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((anti (ha.trans ht.1.le) ht.2.le hb).trans
    ((slope_bound (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

theorem endpoint : prim top - prim d + Article169.A94N20.eps * kernel d ≤ 1.36745 := by
  have hl : log top - log d ≤ 1.386295 := by
    rw [← log_div (by norm_num [top,d]) (by norm_num [d])]
    have h := Real.sum_range_sub_log_div_le (x:=(top-d)/(top+d)) (by norm_num [top,d]) 17
    norm_num [sum_range_succ,top,d] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hk : kernel d ≤ 12 := by
    unfold kernel
    rw [show 1-d-d = top by unfold top; ring]
    rw [log_div (by norm_num [top,d]) (by norm_num [d]),div_le_iff₀ (by norm_num [d])]
    unfold d at *
    linarith only [hl]
  have hi : 0.86371 ≤ L 20 (top/(1-d)) - L 20 (d/(1-d)) := by
    norm_num [Article169.A94N20.li,sum_range_succ,top,d]
  unfold prim C Article169.A94N20.eps
  linarith only [hl,hi,hk]


open A95N10 (refund lower refund_nn)

theorem double_sum (hn : threshold ≤ N) :
    (∑ x ∈ pairs N, (1:ℝ)/prod x) ≤ 1.36745 := by
  have hd : 0 < d := by norm_num [d]
  have ht : d ≤ top := by norm_num [top,d]
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht kernel prim
    (nonneg ht le_rfl) inc
  refine le_trans ?_ (hf.trans endpoint)
  · unfold pairs
    rw [sum_filter,sum_product]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    have hv : d ≤ 1-d-size N p := by unfold top at hb; linarith
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
    have hsz := hd.trans_le ha
    let R := (A95N10.P N).filter fun q ↦ p ≠ q ∧ size N p + size N q ≤ 1-d
    have hr : R ⊆ strip N d (1-d-size N p) := by
      intro q hq
      obtain ⟨hq,_,hu⟩ := mem_filter.mp hq
      obtain ⟨hq,hl,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hl,by linarith⟩
    have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (1:ℝ)/q) hr
      (fun _ _ _ ↦ by positivity)).trans (reciprocal hn hv)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
    · rw [mul_sum]
      unfold R
      rw [sum_filter]
      refine sum_le_sum fun q _ ↦ ?_
      simp only [prod,Nat.cast_mul,one_div,mul_inv]
      exact le_rfl
    · unfold W kernel
      field_simp

theorem half (hn : threshold ≤ N) : (∑ s ∈ S N, (1:ℝ)/s) ≤ 0.683725 := by
  have h : 2 * (∑ s ∈ S N, (1:ℝ)/s) ≤ ∑ x ∈ pairs N, (1:ℝ)/prod x := by
    rw [mul_sum,← sum_fiberwise_of_maps_to (g:=prod) (t:=S N)
      (fun x hx ↦ mem_image_of_mem prod hx) (fun x ↦ (1:ℝ)/prod x)]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hy,hd,hu⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    change a ≠ b at hd
    change size N a + size N b ≤ _ at hu
    have hy' : (b,a) ∈ pairs N := mem_filter.mpr
      ⟨mem_product.mpr ⟨hb,ha⟩,Ne.symm hd,by change size N b + size N a ≤ _; rwa [add_comm]⟩
    have hsub : {(a,b),(b,a)} ⊆ (pairs N).filter (fun x ↦ prod x = prod (a,b)) := by
      intro x he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact mem_filter.mpr ⟨hx,rfl⟩
      exact mem_filter.mpr ⟨hy',Nat.mul_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
    rw [sum_insert (by simp [hd]),sum_singleton,show prod (b,a) = prod (a,b) from Nat.mul_comm _ _,two_mul]
  linarith only [h,double_sum hn]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (S N) (A95N10.P N) N, term N x) ≤ 5.46980000000000002 * H N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=S N) fun _ hs ↦ row hn hs
  rw [← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (half hn) (by positivity))) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (1.00000000000000000000000000000000001 * (N:ℝ) /
      log N * 0.683725) = 8.000000000000000016 * 1.00000000000000000000000000000000001 *
        0.683725 * H N by unfold A90N09.rate H; ring] at hh
  linarith only [hh,weighted hn he,P13.hpos (above hn)]

#print axioms cost

theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ part N 3, size N m) + refund N ≤ 5.46980000000000002 * H N := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : used N ⊆ region (S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := sum_le_sum (s:=part N 3) fun _ hm ↦ charge hn hm
  rw [← sum_biUnion hd] at h
  refine le_trans (add_le_add h le_rfl) (le_trans (le_of_eq ?_) (cost hn he))
  rw [add_comm]
  exact sum_sdiff hs

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + refund N < 5.469800000000000021 * H N := by
  linarith only [lower hn,collect hn he,refund_nn hn,P13.hpos (above hn)]

#print axioms upper
end Three

open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A93N11 (outer)
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
local notation "ω" => Article169.BE13.w
def slice (N : ℕ) := (small N).filter fun r ↦ 0.40525 < z N r
def low (N : ℕ) := (small N).filter fun r ↦ z N r ≤ 0.40525

open A95N14 (partners partners_bound)
def rect (N : ℕ) (s : Finset ℕ) := region s (outer N) N

theorem area (N : ℕ) (s : Finset ℕ) :
    ((rect N s).card:ℝ) = ∑ r ∈ s, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ s, ((region {r} (outer N) N).card:ℝ) = ((rect N s).card:ℝ) := by
    simpa [rect] using Clip94.fibers N (s) (outer N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (outer N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem endpoint : primitive 0.41175 - primitive 0.40525 ≤ 0.026901330017563 := by
  have h := Real.sum_range_sub_log_div_le (x:=((2379*1647:ℝ)-1621*2353)/(2379*1647+1621*2353))
    (by norm_num) 6
  norm_num [sum_range_succ] at h
  have heq : primitive 0.41175 - primitive 0.40525 = log ((2379*1647:ℝ)/(1621*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (0.40525:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem weighted (hn : threshold ≤ N) :
    (∑ p ∈ slice N, ω N p * kernel (z N p)) ≤ 0.026901330017564 := by
  have h := Article169.Ceiling94.abel hn (filter_subset _ _ : slice N ⊆ small N) (by norm_num : (1:ℝ)/6 ≤ 0.40525) (by norm_num : (0.40525:ℝ) ≤ 0.41175)
    (by norm_num) (fun _ h ↦ (mem_filter.mp h).2) (fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.2)
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn (filter_subset _ _ : slice N ⊆ small N) (by norm_num : (1:ℝ)/6 ≤ 0.40525)
    (by norm_num : (0.40525:ℝ) ≤ 0.41175) (fun _ h ↦ (mem_filter.mp h).2)
    (fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.2))) (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 10/log N * kernel 0.40525 ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  unfold slice
  linarith only [h,he,hd,endpoint]

theorem endpoint_lower : primitive 0.41175 - primitive 0.40525 ≥ 0.02690133001755 := by
  have h := Real.sum_range_sub_log_div_le (x:=((2379*1647:ℝ)-1621*2353)/(2379*1647+1621*2353))
    (by norm_num) 6
  norm_num [sum_range_succ] at h
  have heq : primitive 0.41175 - primitive 0.40525 = log ((2379*1647:ℝ)/(1621*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (0.40525:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]


theorem low_weighted (hn : threshold ≤ N) :
    (∑ p ∈ low N, ω N p * kernel (z N p)) ≤ 1.22580092386683 := by
  have hs : low N ⊆ small N := filter_subset _ _
  have hl : ∀ p ∈ low N, 1/6 < z N p := fun _ h ↦ (Wide94.facts hn (hs h)).2.1
  have hu : ∀ p ∈ low N, z N p ≤ 0.40525 := fun _ h ↦ (mem_filter.mp h).2
  have h := Article169.Ceiling94.abel hn hs le_rfl (by norm_num) (by norm_num) hl hu
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn hs le_rfl
    (by norm_num) hl hu)) (by norm_num [kernel] : 0 ≤ kernel 0.40525)
  have hd : 10/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,he,hd,Ceiling94.endpoint,endpoint_lower]

theorem volume (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ small N)
    {c v : ℝ} (hw : (∑ p ∈ s, ω N p * kernel (z N p)) ≤ c)
    (hc : 0 ≤ c) (hc' : (1 + 5/10^40) * c ≤ v) :
    ((rect N s).card:ℝ) ≤ v * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := sum_le_sum (s:=s) fun r hr ↦
    partners_bound hn (hs hr) ((Wide94.facts hn (hs hr)).2.2.trans (by norm_num))
  rw [← mul_sum,← area,mul_right_comm] at h
  have hl := log_natCast_nonneg N
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hv) hc).trans hc'

open A94N19 (tight)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire


def bill (N : ℕ) (s : Finset ℕ) := ∑ x ∈ rect N s, pay N true x
def screened (N : ℕ) (s : Finset ℕ) := (rect N s).filter (A94N19.screened N)
def selected (N : ℕ) := screened N (slice N)
def gross (N : ℕ) := bill N (slice N)
def refund (N : ℕ) := gross N - ((selected N).card:ℝ)

theorem billed (hn : threshold ≤ N) (s : Finset ℕ) :
    ((screened N s).card:ℝ) ≤ bill N s := by
  unfold screened bill
  rw [← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
  by_cases hs : A94N19.screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x


theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := sub_nonneg.mpr (billed hn _)

theorem price (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ} (hs : s ⊆ small N)
    {v : ℝ} (hv : ((rect N s).card:ℝ) ≤ v * ((N:ℝ)/log N)) :
    bill N s ≤ 8.000000000000000016 * v * H N + H N / 10^241 := by
  have hm := A90N09.Joint.mass_bound hn he
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos hc hl
  have h : (A90N09.Joint.mass N + epsilon N) ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (rect N s).card)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) * (v * ((N:ℝ)/log N))
    = 8.000000000000000016 * v * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=s) (T:=outer N) hn he (hs.trans (filter_subset _ _))
    (outer_sub hn) (A88N05.band_above hn (by norm_num)))).2
  unfold bill rect
  unfold rect at hf

  linarith only [hf,ha]

theorem gross_le (hn : threshold ≤ N) (he : Even N) :
    gross N < 0.21521064014053 * H N := by
  have h := price (s:=slice N) hn he (filter_subset _ _ : slice N ⊆ small N)
    (volume hn (v:=0.026901330017565) (filter_subset _ _) (weighted hn) (by norm_num) (by norm_num))
  unfold gross
  linarith only [h,P13.hpos (above hn)]

#print axioms gross_le

/-- Retain only rank two with a small prime on the opposite side. -/
def core (N : ℕ) := part N 2 ∩
  ((A95N19.keptWide N).filter fun x ↦ z N x.1 ≤ 0.40525).image (rem N)

def removed (N : ℕ) := part N 2 \ core N

theorem core_factor (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ core N) :
    m ∈ part N 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ N-m ∧ 1/6 < z N p ∧ z N p ≤ 0.40525 := by
  obtain ⟨h,h'⟩ := mem_inter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  obtain ⟨hprod,hN⟩ := mem_filter.mp (mem_filter.mp (A95N19.keptWide_sub N hx)).1
  have hp := Wide94.facts hn (mem_product.mp hprod).1
  refine ⟨h,x.1,hp.1,?_,hp.2.1,hz⟩
  unfold rem
  rw [Nat.sub_sub_self hN]
  exact dvd_mul_right _ _

theorem cover (hn : threshold ≤ N) :
    removed N ⊆ (selected N).image (rem N) ∪ (A95N19.keptShell N).image (rem N) := by
  intro m hm
  obtain ⟨hm,hnot⟩ := mem_sdiff.mp hm
  have hr : m ∈ Square94.rest N := (mem_filter.mp hm).1
  rw [A95N19.exact_cover hn] at hr
  rcases mem_union.mp hr with hw|ht
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have hz : 0.40525 < z N x.1 := lt_of_not_ge fun he ↦
      hnot (mem_inter.mpr ⟨hm,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩⟩)
    obtain ⟨hb,hscr⟩ := mem_filter.mp (A95N19.keptWide_sub N hx)
    obtain ⟨hprod,hN⟩ := mem_filter.mp hb
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,Cover94.tall_sub hn hq⟩,hN⟩,hscr⟩,rfl⟩)
  exact mem_union_right _ ht

def unused (N : ℕ) : ℝ :=
  ((selected N).card:ℝ) + ((tight N).card:ℝ)/2 - ((removed N).card:ℝ)

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N := by
  have h := (card_le_card (cover hn)).trans (card_union_le _ _)
  have hw : ((selected N).image (rem N)).card ≤ (selected N).card := card_image_le
  have ht := card_le_card (A95N19.keptShell_sub N)
  rw [A95N19.orientations N] at ht
  have hh : 2 * (removed N).card ≤ 2 * (selected N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hc
  unfold unused
  linarith only [hc]

def extra (N : ℕ) := unused N + refund N +
  (A95N19.waste N + A95N19.excluded N + A95N19.shellSaving N)/2

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  unfold extra
  obtain ⟨h,h'⟩ := A95N19.separate_nn hn
  linarith only [h,h',A95N19.shellSaving_nn hn he,unused_nn hn,refund_nn hn]

theorem removed_upper (hn : threshold ≤ N) (he : Even N) :
    ((removed N).card:ℝ) + extra N < 0.215673499852400198304 * H N := by
  unfold extra unused refund
  linarith only [gross_le hn he,A95N19.tight_charged hn he,P13.hpos (above hn)]

theorem part2_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.73677674576062118534 * H N +
      Composite94.credit N/2 + A95N10.refund N < (D b170 N:ℝ) + ((part N 2).card:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton] at h
  unfold Square94.limit at h
  linarith only [h,Three.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.52110324590822098703 * H N +
      Composite94.credit N/2 + A95N10.refund N + extra N <
    (D b170 N:ℝ) + ((core N).card:ℝ) := by
  have h : (removed N).card + (core N).card = (part N 2).card :=
    card_sdiff_add_card_eq_card (show core N ⊆ part N 2 from inter_subset_left)
  have hc := congrArg (fun n : ℕ ↦ (n:ℝ)) h
  simp only [Nat.cast_add] at hc
  linarith only [hc,part2_margin hn he,removed_upper hn he,P13.hpos (above hn)]

#print axioms core_factor
#print axioms extra_nn
#print axioms removed_upper
#print axioms part2_margin
#print axioms margin

theorem core_le (hn : threshold ≤ N) :
    ((core N).card:ℝ) ≤ bill N (low N) := by
  have hs : core N ⊆ (screened N (low N)).image (rem N) := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_inter.mp hm).2
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hb,hscr⟩ := mem_filter.mp (A95N19.keptWide_sub N hx)
    obtain ⟨hprod,hN⟩ := mem_filter.mp hb
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,Cover94.tall_sub hn hq⟩,hN⟩,hscr⟩,rfl⟩
  exact le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)) (billed hn _)

theorem core_upper (hn : threshold ≤ N) (he : Even N) :
    ((core N).card:ℝ) < 9.80640739093473 * H N := by
  have h := price (s:=low N) hn he (filter_subset _ _ : low N ⊆ small N)
    (volume hn (v:=1.22580092386684) (filter_subset _ _) (low_weighted hn) (by norm_num) (by norm_num))
  linarith only [core_le hn,h,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hc : ((core N).card:ℝ) ≤ 0.52110324590822098703 * H N +
      Composite94.credit N/2 + A95N10.refund N + extra N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [hc,margin hn he]

#print axioms core_upper
#print axioms point
end Article169.B95N19
