import A95N10
import High95

/-! Bound the ordered reciprocal sum on the triangular support without
a quadratic envelope. Truncating the dilogarithm gives an upper primitive.
The switched triples, rows and refund are the ones from A95N10. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.B95N10
open Finset Real
open V04 (size)
open C86N05 (strip W)
open Square94 (part)
open A88N05 (region)
open A95N10 (d top pairs prod reciprocal u term used refund)
open private Article169.A94N20.fall Article169.A94N20.eps
  Article169.A94N20.li Article169.A94N20.partialLog Article169.A94N20.li_deriv
  Article169.A94N20.partial_upper from A94N20
local notation "Li" => Article169.A94N20.li
local notation "series" => Article169.A94N20.partialLog
local notation "ε" => Article169.A94N20.eps

variable {N : ℕ} {x y : ℝ}

theorem two : log 2 ≤ 0.693147180559945309418 := by
  have h := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 24
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

theorem quarter : log (5/4) ≤ 0.223143551314209755767 := by
  have h := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/9) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem width : log top - log d ≤ 1.38629436111989061890 := by
  have h := log_le_sub_one_of_pos (show 0 < top/d/4 by norm_num [top,d])
  rw [log_div (by norm_num [top,d]) (by norm_num),
    log_div (by norm_num [top,d]) (by norm_num [d]),
    show log 4 = log 2 + log 2 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num] at h
  linarith only [h,two,show top/d/4 ≤ 1.000000000000000000061 by norm_num [top,d]]

def c : ℝ := 1.60943791243410037466

theorem height : log ((1-d)/d) + 1/10^36 ≤ c := by
  have h := log_le_sub_one_of_pos (show 0 < (1-d)/d/5 by norm_num [d])
  have h5 : log 5 = log (5/4) + (log 2 + log 2) := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [log_div (by norm_num [d]) (by norm_num),h5] at h
  unfold c
  linarith only [h,two,quarter,show (1-d)/d/5 ≤ 1.000000000000000000049 by norm_num [d]]

def kernel (x : ℝ) := (log ((1-d-x)/d) + 1/10^36)/x
def primitive (n : ℕ) (x : ℝ) := c * log x - Li n (x/(1-d))
def slope (n : ℕ) (x : ℝ) := (c - series n (x/(1-d))) / x

theorem nonneg (hx : d ≤ x) (hu : x ≤ top) : 0 ≤ kernel x := by
  have hd : 0 < d := by norm_num [d]
  have h : 1 ≤ (1-d-x)/d := by
    rw [le_div_iff₀ hd]
    unfold top at hu
    linarith only [hu]
  exact div_nonneg (add_nonneg (log_nonneg h) (by norm_num)) (hd.le.trans hx)

theorem anti (hx : d ≤ x) (hxy : x ≤ y) (hy : y ≤ top) : kernel y ≤ kernel x := by
  have hd : 0 < d := by norm_num [d]
  have hp := hd.trans_le hx
  have hv : 0 < (1-d-y)/d := div_pos (by unfold top at hy; linarith only [hy,hd]) hd
  have hl := log_le_log hv (div_le_div_of_nonneg_right (sub_le_sub_left hxy _) hd.le)
  unfold kernel
  have hn : 0 ≤ log ((1-d-y)/d) + 1/10^36 := by
    have h := nonneg (hx.trans hxy) hy
    unfold kernel at h
    rw [le_div_iff₀ (hp.trans_le hxy),zero_mul] at h
    exact h
  exact (div_le_div_of_nonneg_left hn hp hxy).trans
    (div_le_div_of_nonneg_right (add_le_add hl le_rfl) hp.le)

theorem major (n : ℕ) (hx : d ≤ x) (hu : x ≤ top) : kernel x ≤ slope n x := by
  have hp := lt_of_lt_of_le (by norm_num [d] : 0 < d) hx
  have ha : 0 < 1-d := by norm_num [d]
  have ht : x/(1-d) < 1 := by
    rw [div_lt_iff₀ ha]
    unfold top d at hu
    unfold d
    linarith only [hu]
  have e : (1-d-x)/d = (1-d)/d * (1-x/(1-d)) := by
    have hd : 0 < d := by norm_num [d]
    field_simp
  unfold kernel slope
  rw [e,log_mul (by norm_num [d]) (sub_pos.mpr ht).ne']
  have h := Article169.A94N20.partial_upper n (div_pos hp ha) ht
  exact div_le_div_of_nonneg_right (by linarith only [height,h]) hp.le

theorem deriv (n : ℕ) (hx : d ≤ x) :
    HasDerivAt (primitive n) (slope n x) x := by
  have hp := lt_of_lt_of_le (by norm_num [d] : 0 < d) hx
  have ha : 0 < 1-d := by norm_num [d]
  have hh := (Article169.A94N20.li_deriv n (div_pos hp ha)).comp x
    ((hasDerivAt_id' x).div_const (1-d))
  convert (((hasDerivAt_id' x).log hp.ne').const_mul c).sub hh using 1
  · rfl
  unfold slope
  field_simp

theorem increment (n : ℕ) (hx : d ≤ x) (hxy : x ≤ y) (hy : y ≤ top) :
    kernel y ≤ kernel x ∧ (y-x)*kernel y ≤ primitive n y - primitive n x := by
  refine ⟨anti hx hxy hy,?_⟩
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (primitive n) (slope n) h
    (fun t ht ↦ (deriv n (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv n (hx.trans ht.1.le))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((anti (hx.trans ht.1.le) ht.2.le hy).trans
    ((major n (hx.trans ht.1.le) (ht.2.le.trans hy)).trans hd.le))

#print axioms increment

theorem li_mono (n : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : Li n x ≤ Li n y := by
  unfold Article169.A94N20.li
  exact sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (sq_nonneg _)

/-- The first 160 coefficients give a lower estimate for the difference.
    Both arguments move outwards when d decreases below 1/6. -/
theorem numeric : 0.86379082456854358673 ≤ Li 160 (4/5) - Li 160 (1/5) := by
  norm_num [Article169.A94N20.li,sum_range_succ]

theorem integral :
    primitive 160 top - primitive 160 d + ε * kernel d ≤ 1.36736387801141805418 := by
  have h₁ := li_mono 160 (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num [top,d] : 4/5 ≤ top/(1-d))
  have h₂ := li_mono 160 (by norm_num [d] : 0 ≤ d/(1-d))
    (by norm_num [d] : d/(1-d) ≤ 1/5)
  have hk : kernel d ≤ 10 := by
    have h := log_le_log (by norm_num [d] : 0 < (1-d-d)/d)
      (by norm_num [d] : (1-d-d)/d ≤ (1-d)/d)
    have hh := height
    unfold c at hh
    rw [kernel,div_le_iff₀ (by norm_num [d] : 0 < d)]
    have ha : 1.61 ≤ 10*d := by norm_num [d]
    linarith only [hh,h,ha]
  have he := mul_le_mul_of_nonneg_left hk (by norm_num [Article169.A94N20.eps] : 0 ≤ ε)
  unfold Article169.A94N20.eps at he ⊢
  unfold primitive c
  linarith only [numeric,h₁,h₂,width,he]

theorem triangular (hn : threshold ≤ N) :
    (∑ x ∈ pairs N, (1:ℝ)/prod x) ≤ 1.36736387801141805418 := by
  have hd : 0 < d := by norm_num [d]
  have ht : d ≤ top := by norm_num [top,d]
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht
    kernel (primitive 160) (nonneg ht le_rfl) (fun _ _ ↦ increment 160)
  refine le_trans ?_ (hf.trans integral)
  unfold pairs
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

#print axioms integral
#print axioms triangular

/- Reuse the orientation argument and the exact switched sum of A95N10. -/
theorem half (hn : threshold ≤ N) : (∑ s ∈ A95N10.S N, (1:ℝ)/s) ≤ 0.68368193900570902709 := by
  have h : 2 * (∑ s ∈ A95N10.S N, (1:ℝ)/s) ≤ ∑ x ∈ pairs N, (1:ℝ)/prod x := by
    rw [mul_sum,← sum_fiberwise_of_maps_to (g:=prod) (t:=A95N10.S N)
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
  linarith only [h,triangular hn]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) ≤ 5.4694555120456722278 * H N := by
  have hl := A95N10.logpos hn
  have h := sum_le_sum (s:=A95N10.S N) fun _ hs ↦ A95N10.row hn hs
  rw [← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (half hn) (by positivity))) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (1.00000000000000000000000000000000001 * (N:ℝ) /
      log N * 0.68368193900570902709) = 8.000000000000000016 * 1.00000000000000000000000000000000001 *
        0.68368193900570902709 * H N by unfold A90N09.rate H; ring] at hh
  linarith only [hh,A95N10.weighted hn he,P13.hpos (above hn)]

theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ part N 3, size N m) + refund N ≤ 5.4694555120456722278 * H N := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (A95N10.cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : used N ⊆ region (A95N10.S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := sum_le_sum (s:=part N 3) fun _ hm ↦ A95N10.charge hn hm
  rw [← sum_biUnion hd] at h
  refine le_trans (add_le_add h le_rfl) (le_trans (le_of_eq ?_) (cost hn he))
  rw [add_comm]
  exact sum_sdiff hs

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + refund N < 5.469455512045672228 * H N := by
  linarith only [A95N10.lower hn,collect hn he,A95N10.refund_nn hn,P13.hpos (above hn)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((Square94.part N 3).card:ℝ) < 5.469455512045672228 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  linarith only [upper hn he,A95N10.refund_nn hn]

#print axioms half
#print axioms cost
#print axioms collect
#print axioms upper
#print axioms explicit

/-- Combined charge at the same even N, keeping the original unused payment. -/
theorem higher (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 3 6, ((part N k).card:ℝ)) + refund N <
      6.20965243981968990781 * H N := by
  rw [show Icc (3:ℕ) 6 = {3,4,5,6} by decide]
  norm_num only [sum_insert (by decide : (3:ℕ) ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : (5:ℕ) ∉ ({6} : Finset ℕ)),sum_singleton]
  linarith only [upper hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

/-- Direct residual for the original b170 count. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.7371212337149489783398 * H N +
      Composite94.credit N / 2 + refund N <
    (D b170 N:ℝ) + (part N 2).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
      sum_insert (by decide : (2:ℕ) ∉ Icc 3 6)] at h
  unfold Square94.limit at h
  linarith only [h,higher hn he]

#print axioms higher
#print axioms margin
end Article169.B95N10
