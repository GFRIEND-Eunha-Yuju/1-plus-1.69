import A96N10
import Risk96

/-! Uniform saving in the mean bill for three factors.  Retain the
true ratio d/(1-d) at the endpoint of the triangular prime sum.
A short initial segment suffices to bound the dilogarithm difference.
The rate in the saved area is the actual sieve density, so we split
off the matching fraction of the density saving as well. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.A97N10
open Finset Real
open V04 (size)
open C86N05 (strip W)
open Square94 (part)
open A95N10 (d prod u count logpos refund)
open B95N20 (V room rate saving returned credit M F kernel ordered dp
  dm ratio step reciprocal cover outside excess)
open A94N20 (densitySave coeff)
open A96N10 (gain extra bad3 bad4 rebate)
open private Article169.A94N20.li Article169.A94N20.eps Article169.A94N20.fall from A94N20
open private Article169.B95N20.log2 Article169.B95N20.log5 from B95N20
local notation "Li" => Article169.A94N20.li
local notation "eps" => Article169.A94N20.eps
variable {N : ℕ}

/-- Every further term in this difference has the same sign. -/
theorem segment {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) {k n : ℕ} (hk : k ≤ n) :
    Li k y - Li k x ≤ Li n y - Li n x := by
  unfold Article169.A94N20.li
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ ↦
    sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h _) (sq_nonneg _))

private theorem delta :
    0.000000000000000000010710887 ≤ Li 72 (1/5) - Li 72 (d/B95N20.B) := by
  refine le_trans ?_ (segment (by norm_num [B95N20.B,d]) (by norm_num [B95N20.B,d]) (by decide : 8 ≤ 72))
  norm_num [Article169.A94N20.li,sum_range_succ,B95N20.B,d]

private theorem endpoint : F 72 M - F 72 d + eps * kernel d ≤
    0.683681939005709027031605301 := by
  have hli : Li 72 (1/5) - Li 72 (1/2) ≤ -0.37123675102530773329147118 :=
    by norm_num [Article169.A94N20.li,sum_range_succ]
  have hk : kernel d ≤ 30 := by
    have hh := log_le_sub_one_of_pos (by norm_num [B95N20.B,d] : 0 < (B95N20.B-d)/d)
    rw [kernel,div_le_iff₀ dp]
    exact (add_le_add hh le_rfl).trans (by norm_num [B95N20.B,d])
  have hb : 0 ≤ log (B95N20.B/d) := log_nonneg (by norm_num [B95N20.B,d])
  have h5 := Article169.B95N20.log5
  have h2 := Article169.B95N20.log2
  have hs := pow_le_pow_left₀ hb h5 2
  have ht := pow_le_pow_left₀ (by norm_num) h2.1 2
  unfold B95N20.F
  rw [show M/B95N20.B = (1:ℝ)/2 by norm_num [M,B95N20.B,d],
    show log (1/2) = -log 2 by rw [one_div,log_inv],
    show log (d/B95N20.B) = -log (B95N20.B/d) by rw [← log_inv,inv_div]]
  unfold Article169.A94N20.eps
  linarith only [delta,hli,hk,hs,ht,h2.1,h5]
theorem triangle (hn : threshold ≤ N) :
    (∑ s ∈ A95N10.S N, (1:ℝ)/s) ≤ 0.683681939005709027031605301 := by
  have h0 : 0 ≤ kernel M := div_nonneg
    (add_nonneg (log_nonneg (ratio dm le_rfl)) (by norm_num)) (dp.trans_le dm).le
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) dm kernel (F 72)
    h0 (fun _ _ h₁ h₂ h₃ => step 72 h₁ h₂ h₃)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (cover N) (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  refine le_trans ?_ (hf.trans endpoint)
  unfold ordered
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
  have hx := dp.trans_le ha
  have hu : size N p ≤ B95N20.B-size N p := by unfold M at hb; linarith
  let T := (A95N10.P N).filter fun q => size N p ≤ size N q ∧ size N p + size N q ≤ B95N20.B ∧ p ≠ q
  have hsub : T ⊆ strip N (size N p) (B95N20.B-size N p) := by
    intro q hq
    obtain ⟨hm,h₁,h₂,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,h₁,by linarith only [h₂]⟩
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) hsub
    (fun _ _ _ => by positivity)).trans (reciprocal hn ha hu)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q _ => ?_
    simp only [prod,Nat.cast_mul,one_div,mul_inv]
    exact le_rfl
  · unfold W kernel
    field_simp

#print axioms triangle

def volume : ℝ := 0.683681939005709027031605302
def area (N : ℕ) := volume * ((N:ℝ)/log N) - ∑ s ∈ A95N10.S N, u N s * count N s

theorem area_nn (hn : threshold ≤ N) : 0 ≤ area N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=A95N10.S N) fun _ hs ↦ A95N10.row hn hs
  rw [← mul_sum] at h
  refine sub_nonneg.mpr (h.trans ((mul_le_mul_of_nonneg_left (triangle hn)
    (by positivity)).trans ?_))
  rw [mul_div_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [volume]) (by positivity)

def residual (N : ℕ) := volume * densitySave N + rate N * area N + returned N

theorem saving_eq (N : ℕ) :
    saving N = (V-volume) * coeff * H N + residual N := by
  have h : densitySave N + rate N * ((N:ℝ)/log N) = coeff * H N := by
    unfold densitySave rate Annulus94.epsilon coeff A94N20.excCap H
    ring
  unfold saving room residual area
  rw [mul_assoc (V-volume),← h]
  ring

theorem residual_ge (hn : threshold ≤ N) (he : Even N) :
    volume * densitySave N + returned N ≤ residual N := by
  unfold residual
  linarith only [mul_nonneg (B95N20.rate_nn hn he) (area_nn hn)]

theorem returned_nn (hn : threshold ≤ N) : 0 ≤ returned N :=
  sum_nonneg fun _ hs ↦ mul_nonneg (dp.le.trans (A95N10.info hn hs).2.2.1) (le_max_left _ _)

theorem residual_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N :=
  (add_nonneg (mul_nonneg (by norm_num [volume] : 0 ≤ volume) (A94N20.densitySave_nn hn he))
    (returned_nn hn)).trans (residual_ge hn he)

theorem saving_lower (hn : threshold ≤ N) :
    8.5701584e-20 * H N + residual N ≤ saving N := by
  rw [saving_eq]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num [V,volume,coeff,A94N20.massCap,A94N20.excCap]) (P13.hpos (above hn)).le) le_rfl
#print axioms saving_lower

/- The threshold for an exceptional conductor is 10^100. The square
bound gives a sharper uniform estimate for its response. -/
open A90N09.Joint (response mass weight payment moduli)
open Product86 (exceptionSet)
open A90N09.Joint.Flex (retained)
open A88N05 (region)
open A95N10 (bill pinfo info pband)
open B95N20 (discrepancy)
open Annulus94 (epsilon)

def fee (N : ℕ) := 8.000000000000000015 * (2 / 10^50) * CN N / log N
def shift (N : ℕ) := epsilon N - fee N
def revised (N s : ℕ) := bill N s - (mass N + fee N) * count N s

theorem exceptional (hn : threshold ≤ N) (he : Even N) {q : ℕ} (hq : 10^100 ≤ q) :
    |response N q| ≤ fee N := by
  rw [fee,mul_div_assoc]
  refine A90N09.Joint.response_of_ratio hn he (by norm_num) fun h ↦ ?_
  have h1 : (10:ℝ)^100 ≤ q := by exact_mod_cast hq
  have h2 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
    (A90N09.Joint.ratio_sq he h)
  nlinarith only [h2,abs_nonneg (A90N09.Joint.ratio q.primeFactors)]

theorem exceptional_cost (S T : Finset ℕ) (hn : threshold ≤ N) (he : Even N) :
    retained S T N ≤ fee N * (region S T N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := logpos hn
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty,fee]
    positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (exceptional hn he (Page81.large hn ht)) (A88N05.proj_le S T N p)
    (abs_nonneg _) (by unfold fee; positivity)

/- Apply the distribution theorem to precisely the positive revised
rows. The original negative part is kept separately. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ} (hs : T ⊆ A95N10.S N) :
    (∑ s ∈ T, revised N s) ≤ H N / 10^241 := by
  have hr : T ⊆ Ioc (Product85.w N) N := fun _ h ↦ (info hn (hs h)).1
  have hc : A90N09.Joint.Flex.Compatible T (A95N10.P N) N := fun q hq ↦
    ⟨fun _ h ↦ (info hn (hs h)).2.1 q hq,fun _ h ↦ (pinfo hn h).2.2 q hq⟩
  have h₁ : ∑ s ∈ T, bill N s = ∑ x ∈ region T (A95N10.P N) N, payment N (weight N) x := by
    simpa [bill] using Clip94.fibers N T (A95N10.P N) (fun _ ↦ True) (payment N (weight N))
  have h₂ : ∑ s ∈ T, count N s = ((region T (A95N10.P N) N).card:ℝ) := by
    simpa [count] using Clip94.fibers N T (A95N10.P N) (fun _ ↦ True) (fun _ ↦ 1)
  unfold revised
  rw [sum_sub_distrib,← mul_sum,h₁,h₂]
  have h : (∑ x ∈ region T (A95N10.P N) N, payment N (weight N) x) ≤
      (∑ q ∈ moduli N, weight N q * A88N05.corrected T (A95N10.P N) N (exceptionSet N) q) +
        H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (A90N09.Joint.Flex.distribution T (A95N10.P N) hn (pband hn) hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP T (A95N10.P N) N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP T (A95N10.P N) N q).card:ℝ) -
      A88N05.corrected T (A95N10.P N) N (exceptionSet N) q))]
  rw [A90N09.Joint.Flex.collect] at h
  linarith only [h,exceptional_cost T (A95N10.P N) hn he]

def total (N : ℕ) := ∑ s ∈ A95N10.S N, u N s * count N s

theorem negative (hn : threshold ≤ N) (he : Even N) :
    shift N * total N ≤ returned N + H N / 10^241 := by
  let T := (A95N10.S N).filter fun s ↦ 0 ≤ revised N s
  have ht : T ⊆ A95N10.S N := filter_subset _ _
  refine le_trans ?_ (add_le_add le_rfl (transfer hn he ht))
  unfold total T returned
  rw [mul_sum,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  have hu := dp.le.trans (info hn hs).2.2.1
  have hh : shift N * (u N s * count N s) = u N s * (-discrepancy N s) +
      u N s * revised N s := by
    unfold shift revised discrepancy rate
    ring
  rw [hh]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu) ?_
  split
  · rename_i hp
    exact mul_le_of_le_one_left hp (info hn hs).2.2.2
  rename_i hp
  exact mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge hp)

theorem shift_nn (hn : threshold ≤ N) : 0 ≤ shift N := by
  rw [shift,epsilon,fee,← sub_div,← sub_mul]
  exact div_nonneg (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (logpos hn).le

theorem shift_value (N : ℕ) :
    shift N * ((N:ℝ)/log N) = (8.000000000000000015 * (1/10^40-2/10^50)) * H N := by
  unfold shift epsilon fee H
  ring

theorem residual_lower (hn : threshold ≤ N) (he : Even N) :
    volume * densitySave N + 5.4694555109e-40 * H N ≤ residual N := by
  have h1 : shift N ≤ rate N := by
    have hc : 0 < CN N := lt_trans (by norm_num) (Sector.cn N)
    have hl := logpos hn
    have hf : 0 ≤ fee N := by unfold fee; positivity
    unfold shift rate
    linarith only [hf,A90N09.Joint.mass_pos hn he]
  have h2 := mul_le_mul_of_nonneg_right h1 (area_nn hn)
  have h3 : shift N * area N = volume * (shift N * ((N:ℝ)/log N)) - shift N * total N := by
    unfold area total
    ring
  rw [shift_value] at h3
  unfold volume at h3
  unfold residual
  linarith only [h2,h3,negative hn he,P13.hpos (above hn)]
#print axioms negative
#print axioms residual_lower

/- A lower estimate independent of the measured discrepancy. Use two
disjoint prime strips, so every product occurs once in the rectangle. -/
section Rectangle
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
local notation "cuts" => Article169.BE13.cut
variable {a b : ℝ} {p q s : ℕ}

def band (N : ℕ) (a b : ℝ) := cuts N b \ cuts N a
def lo (N : ℕ) := band N (1/6) 0.27
def hi (N : ℕ) := band N 0.27 0.54
def rect (N : ℕ) := lo N ×ˢ hi N

theorem properties (hn : threshold ≤ N) (hp : p ∈ band N a b) :
    p.Prime ∧ a < size N p ∧ size N p ≤ b := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  have pr := Nat.prime_of_mem_primesLE h1
  exact ⟨pr,(lt_div_iff₀ (logpos hn)).mpr
    (lt_of_not_ge (mt (Article169.BE13.cut_mem pr).mpr h2)),
    (div_le_iff₀ (logpos hn)).mpr ((Article169.BE13.cut_mem pr).mp h1)⟩

theorem mass_lower (hn : threshold ≤ N) (ha : 0 ≤ a) (hab : a ≤ b) :
    b-a-0.00001 ≤ b * ∑ p ∈ band N a b, (1:ℝ)/p := by
  have hl := logpos hn
  have h0 := mul_nonneg ha hl.le
  have h1 := mul_le_mul_of_nonneg_right hab hl.le
  have hs : cuts N a ⊆ cuts N b := Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ band N a b, log p / (p:ℝ) / log N) ?_ (sum_le_sum ?_)
  · rw [band,sum_sdiff_eq_sub hs]
    simp only [← sum_div,← sub_div]
    change _ ≤ (M50.F (b*log N) - M50.F (a*log N)) / log N
    rw [le_div_iff₀ hl]
    linarith only [(M59.F_bounds_five h0).2,(M59.F_bounds_five (h0.trans h1)).1,Grid80.tall hn]
  intro r hr
  rw [div_right_comm,mul_one_div]
  exact div_le_div_of_nonneg_right (properties hn hr).2.2 (Nat.cast_nonneg _)

theorem rectangle_mass (hn : threshold ≤ N) :
    0.19 ≤ ∑ x ∈ rect N, (1:ℝ) / prod x := by
  have h1 : 0.382 ≤ ∑ p ∈ lo N, (1:ℝ)/p := by
    unfold lo
    linarith only [mass_lower hn (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num : (1:ℝ)/6 ≤ 0.27)]
  have h2 : 0.499 ≤ ∑ p ∈ hi N, (1:ℝ)/p := by
    unfold hi
    linarith only [mass_lower hn (by norm_num : (0:ℝ) ≤ 0.27) (by norm_num : (0.27:ℝ) ≤ 0.54)]
  have h := mul_le_mul h1 h2 (by norm_num) (by positivity)
  refine (le_trans (by norm_num : (0.19:ℝ) ≤ 0.382*0.499) h).trans_eq ?_
  rw [rect,sum_product,sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun q _ ↦ by simp [prod,one_div,mul_comm]

theorem rect_member (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ rect N) :
    prod x ∈ A95N10.S N ∧ 1 < prod x ∧ 2*d ≤ size N (prod x) ∧ size N (prod x) ≤ 0.81 := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨pp,pa,pb⟩ := properties hn (show x.1 ∈ band N (1/6) 0.27 from hp)
  obtain ⟨pq,qa,qb⟩ := properties hn (show x.2 ∈ band N 0.27 0.54 from hq)
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have mem {r : ℕ} (pr : r.Prime) (ha : d ≤ size N r) (hb : size N r ≤ 0.54) :
      r ∈ A95N10.P N := by
    have hr : r < N := by
      have h := (div_le_iff₀ (logpos hn)).mp hb
      exact Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (Nat.cast_pos.mpr pr.pos) hN).mp
        (by linarith only [h,logpos hn]))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr,pr⟩,ha,
      hb.trans (by norm_num [A95N10.top,d])⟩
  have hp' := mem pp ((by norm_num [d] : d ≤ 1/6).trans pa.le) (pb.trans (by norm_num))
  have hq' := mem pq ((by norm_num [d] : d ≤ 0.27).trans qa.le) qb
  have he : size N (prod x) = size N x.1 + size N x.2 := by
    unfold prod size
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pp.ne_zero) (by exact_mod_cast pq.ne_zero),add_div]
  have hne : x.1 ≠ x.2 := fun h ↦ (pb.trans_lt qa).ne (congrArg (size N) h)
  rw [he]
  refine ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨hp',hq'⟩,hne,?_⟩,rfl⟩,
    pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ pq.pos),?_,?_⟩
  · unfold d
    linarith only [pb,qb]
  · unfold d
    linarith only [pa,qa]
  linarith only [pb,qb]

theorem rect_inj (hn : threshold ≤ N) : Set.InjOn prod ↑(rect N) := by
  rintro ⟨p,q⟩ hpq ⟨r,s⟩ hrs h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  obtain ⟨pp,_,pb⟩ := properties hn (show p ∈ band N (1/6) 0.27 from hp)
  have pr := (properties hn (show r ∈ band N (1/6) 0.27 from hr)).1
  obtain ⟨ps,sa,_⟩ := properties hn (show s ∈ band N 0.27 0.54 from hs)
  change p*q = r*s at h
  have hd : p ∣ r*s := by rw [← h]; exact dvd_mul_right _ _
  rcases pp.dvd_mul.mp hd with hpr|hps
  · have he := (Nat.prime_dvd_prime_iff_eq pp pr).mp hpr
    subst r
    exact Prod.ext rfl (mul_left_cancel₀ pp.ne_zero h)
  exact False.elim ((pb.trans_lt sa).ne (congrArg (size N)
    ((Nat.prime_dvd_prime_iff_eq pp ps).mp hps)))

#print axioms rectangle_mass
#print axioms rect_member
#print axioms rect_inj

/-- On the rectangle the moving endpoint N/s is at least N^0.19.
The contribution of all primes at most N^d is negligible. -/
theorem row_lower (hn : threshold ≤ N) (hs : 1 < s)
    (hlo : 2*d ≤ size N s) (hhi : size N s ≤ 0.81) :
    (0.99 * ((N:ℝ)/log N)) * (1/s:ℝ) ≤ u N s * count N s := by
  have hL := logpos hn
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs)
  let x := (N:ℝ) / s
  have hx : 0 < x := div_pos hN hs0
  have hlog : log x = log N - log s := log_div hN.ne' hs0.ne'
  have hxl : 0.19 * log N ≤ log x := by
    linarith only [hlog,(div_le_iff₀ hL).mp hhi]
  have hxu : log x ≤ A95N10.top * log N := by
    unfold A95N10.top
    linarith only [hlog,(le_div_iff₀ hL).mp hlo]
  have hy : 10^38 ≤ log x := by linarith only [K15.huge hn,hxl]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hc : 1.5 * (N:ℝ)^d ≤ x/1000 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_rpow hN,log_div hx.ne' (by norm_num)]
    unfold d
    linarith only [hxl,Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.5),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]
  let P := Nat.primesLE ⌊x⌋₊
  have hf (q : ℕ) (hq : q ∈ P) : (q:ℝ) ≤ x :=
    (Nat.le_floor_iff hx.le).mp (Nat.mem_primesLE.mp hq).1
  let Q := P.filter fun q : ℕ ↦ (N:ℝ)^d < (q:ℝ)
  have hsQ : Q.card ≤ (region {s} (A95N10.P N) N).card := by
    refine card_le_card_of_injOn (fun q ↦ (s,q)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.snd h)
    intro q hq
    obtain ⟨hh,hgt⟩ := mem_filter.mp hq
    have hq' := Nat.prime_of_mem_primesLE hh
    have hu := hf q hh
    have hqs : s*q ≤ N := by
      have h' := (le_div_iff₀ hs0).mp hu
      rw [mul_comm] at h'
      exact_mod_cast h'
    have hqn : q < N := (show q < s*q from by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hs hq'.pos).trans_le hqs
    have ha := log_lt_log (rpow_pos_of_pos hN _) hgt
    rw [log_rpow hN] at ha
    have hqP : q ∈ A95N10.P N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hq'⟩,(le_div_iff₀ hL).mpr ha.le,
       (div_le_iff₀ hL).mpr ((log_le_log (Nat.cast_pos.mpr hq'.pos) hu).trans hxu)⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,hqP⟩,hqs⟩
  have ht : (∑ q ∈ Q, log q) ≤ count N s * log x := by
    refine le_trans (sum_le_sum (g:=fun _ ↦ log x) (fun q hq ↦ log_le_log
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)
      (hf q (mem_filter.mp hq).1))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsQ) (by linarith only [hy])
  have htheta : Chebyshev.theta x ≤ count N s * log x + 1.5 * (N:ℝ)^d := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    rw [← sum_filter_add_sum_filter_not P (fun (q : ℕ) => (N:ℝ)^d < (q:ℝ))]
    exact add_le_add ht ((Article169.A86N05.logs_le (fun _ h =>
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,not_lt.mp (mem_filter.mp h).2⟩)).trans
        (Article169.A86N05.theta_short _ (by positivity)))
  have he : 2 * x / log x ^ 14 ≤ x / 1000 := by
    have hh : 2000 ≤ log x ^ 14 := le_trans (by norm_num : (2000:ℝ) ≤ 10^38)
      (hy.trans (le_self_pow₀ (by linarith only [hy]) (by decide)))
    rw [div_le_div_iff₀ (by linarith only [hh]) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hh hx.le]
  have h0 : 0.99 * x ≤ count N s * log x := by
    linarith only [(abs_le.mp (A81N11.theta_fourteen h2 hy)).1,he,hc,htheta,hx]
  have hE : log x = u N s * log N := by
    rw [hlog,u,size,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne']
  rw [hE] at h0
  rw [show 0.99 * ((N:ℝ)/log N) * (1/s:ℝ) = (0.99*x)/log N by unfold x; ring,
      div_le_iff₀ hL]
  linarith only [h0]

theorem total_lower (hn : threshold ≤ N) :
    0.188 * ((N:ℝ) / log N) ≤ total N := by
  have hl := logpos hn
  have hs : (rect N).image prod ⊆ A95N10.S N := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (rect_member hn hx).1
  have hp := mul_le_mul_of_nonneg_left (rectangle_mass hn)
    (by positivity : 0 ≤ 0.99 * ((N:ℝ)/log N))
  rw [mul_sum] at hp
  refine le_trans (by linarith only [div_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le] :
    0.188 * ((N:ℝ) / log N) ≤ 0.99 * ((N:ℝ) / log N) * 0.19) (hp.trans ?_)
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun s h _ ↦
    mul_nonneg (dp.le.trans (info hn h).2.2.1) (Nat.cast_nonneg _)))
  rw [sum_image (rect_inj hn)]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨_,hs,ha,hb⟩ := rect_member hn hx
  exact row_lower hn hs ha hb
end Rectangle

theorem returned_lower (hn : threshold ≤ N) (he : Even N) :
    1.5039999996e-40 * H N ≤ returned N := by
  have ht := (mul_le_mul_of_nonneg_left (total_lower hn) (shift_nn hn)).trans (negative hn he)
  rw [mul_left_comm,shift_value] at ht
  linarith only [ht,P13.hpos (above hn)]

#print axioms total_lower
#print axioms returned_lower

/- Four distinct cut primes. The old bad4 covers the case in which
all three tests involving the minimum fail. Retain the other two
positive payment values as well. -/
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (radius)
open A96N10 (rejected pay lost tariff)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {m : ℕ}

-- The finite expansion follows A93N08.four_sum. Leave the three
-- tests undecided, cancelling the abc and abcd contributions.
theorem four_exact {a b c d : ℕ} {D : ℝ} (hdc : d < c) (hcb : c < b) (hba : b < a)
    (ha : (a:ℝ)^3 < D) :
    (∑ T ∈ ({a,b,c,d} : Finset ℕ).powerset with DPlus D T, (-1:ℝ)^T.card) =
      (if (a:ℝ)*b*d^3 < D then 0 else 1) + (if (a:ℝ)*c*d^3 < D then 0 else 1) +
      (if (b:ℝ)*c*d^3 < D then 0 else 1) := by
  have hca := hcb.trans hba
  have hdb := hdc.trans hcb
  have hda := hdc.trans hca
  have hb : (b:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) ha
  have hc : (c:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) hb
  have he : (d:ℝ)^3 < D := lt_of_le_of_lt (by gcongr) hc
  have sm (u : ℕ) : descPrimes {u} = [u] := sort_singleton _ _
  have se : descPrimes ∅ = [] := sort_empty _
  have nab : a ∉ ({b} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sab : descPrimes {a,b} = [a,b] := by
    have h : ∀ v ∈ ({b} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nab]
    exact congrArg (List.cons a) (sm b)
  have nac : a ∉ ({c} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sac : descPrimes {a,c} = [a,c] := by
    have h : ∀ v ∈ ({c} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nac]
    exact congrArg (List.cons a) (sm c)
  have nad : a ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sad : descPrimes {a,d} = [a,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), a ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nad]
    exact congrArg (List.cons a) (sm d)
  have nbc : b ∉ ({c} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sbc : descPrimes {b,c} = [b,c] := by
    have h : ∀ v ∈ ({c} : Finset ℕ), b ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbc]
    exact congrArg (List.cons b) (sm c)
  have nbd : b ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have sbd : descPrimes {b,d} = [b,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), b ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbd]
    exact congrArg (List.cons b) (sm d)
  have ncd : c ∉ ({d} : Finset ℕ) := by simp only [mem_singleton]; omega
  have scd : descPrimes {c,d} = [c,d] := by
    have h : ∀ v ∈ ({d} : Finset ℕ), c ≥ v := by
      simp only [mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h ncd]
    exact congrArg (List.cons c) (sm d)
  have nabc : a ∉ ({b,c} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabc : descPrimes {a,b,c} = [a,b,c] := by
    have h : ∀ v ∈ ({b,c} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabc]
    exact congrArg (List.cons a) (sbc)
  have nabd : a ∉ ({b,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabd : descPrimes {a,b,d} = [a,b,d] := by
    have h : ∀ v ∈ ({b,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabd]
    exact congrArg (List.cons a) (sbd)
  have nacd : a ∉ ({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sacd : descPrimes {a,c,d} = [a,c,d] := by
    have h : ∀ v ∈ ({c,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nacd]
    exact congrArg (List.cons a) (scd)
  have nbcd : b ∉ ({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sbcd : descPrimes {b,c,d} = [b,c,d] := by
    have h : ∀ v ∈ ({c,d} : Finset ℕ), b ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nbcd]
    exact congrArg (List.cons b) (scd)
  have nabcd : a ∉ ({b,c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have sabcd : descPrimes {a,b,c,d} = [a,b,c,d] := by
    have h : ∀ v ∈ ({b,c,d} : Finset ℕ), a ≥ v := by
      simp only [mem_insert,mem_singleton]
      intro v hv
      omega
    rw [descPrimes,sort_insert _ h nabcd]
    exact congrArg (List.cons a) (sbcd)

  have single (f : Finset ℕ → ℝ) : ∑ T ∈ ({d} : Finset ℕ).powerset, f T = f ∅ + f {d} := by
    simpa using sum_powerset_insert (notMem_empty d) f
  rw [sum_filter,sum_powerset_insert nabcd,sum_powerset_insert nbcd,sum_powerset_insert nbcd,
    sum_powerset_insert ncd,sum_powerset_insert ncd,sum_powerset_insert ncd,sum_powerset_insert ncd]
  simp only [single,insert_empty_eq,DPlus,sm,se,riCond,one_mul,ha,hb,hc,he,
    card_singleton,card_empty,
    sab,card_insert_of_notMem nab,sac,card_insert_of_notMem nac,
    sad,card_insert_of_notMem nad,sbc,card_insert_of_notMem nbc,
    sbd,card_insert_of_notMem nbd,scd,card_insert_of_notMem ncd,
    sabc,card_insert_of_notMem nabc,sabd,card_insert_of_notMem nabd,
    sacd,card_insert_of_notMem nacd,sbcd,card_insert_of_notMem nbcd,
    sabcd,card_insert_of_notMem nabcd]
  norm_num
  split_ifs <;> norm_num


def first (N : ℕ) := (rejected N).filter fun m ↦
  ∃ a b c t : ℕ, A96N10.support N m = {a,b,c,t} ∧ t < c ∧ c < b ∧ b < a ∧ Mertens52.start ≤ t ∧
    (a:ℝ)^3 < radius N ∧ (a:ℝ)*c*t^3 < radius N ∧ radius N ≤ (a:ℝ)*b*t^3

def second (N : ℕ) := (rejected N).filter fun m ↦
  ∃ a b c t : ℕ, A96N10.support N m = {a,b,c,t} ∧ t < c ∧ c < b ∧ b < a ∧ Mertens52.start ≤ t ∧
    (a:ℝ)^3 < radius N ∧ (b:ℝ)*c*t^3 < radius N ∧ radius N ≤ (a:ℝ)*c*t^3

theorem four_pay (hn : threshold ≤ N) {a b c t : ℕ}
    (hf : A96N10.support N m = {a,b,c,t}) (htc : t < c) (hcb : c < b) (hba : b < a)
    (hw : Mertens52.start ≤ t) (ha : (a:ℝ)^3 < radius N) :
    pay N m = (if (a:ℝ)*b*t^3 < radius N then 0 else 1) +
      (if (a:ℝ)*c*t^3 < radius N then 0 else 1) +
      (if (b:ℝ)*c*t^3 < radius N then 0 else 1) := by
  have hp : ∀ p ∈ A96N10.support N m, Mertens52.start ≤ p := by
    rw [hf]
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl) <;> omega
  rw [A96N10.expand hn hp,hf]
  exact four_exact htc hcb hba ha

theorem first_pay (hn : threshold ≤ N) (hm : m ∈ first N) : pay N m = 1 := by
  obtain ⟨_,a,b,c,t,hf,htc,hcb,hba,hw,ha,hl,hu⟩ := mem_filter.mp hm
  have hv : (b:ℝ)*c*t^3 < radius N := lt_of_le_of_lt (by gcongr) hl
  rw [four_pay hn hf htc hcb hba hw ha,ite_eq_right hu.not_gt,ite_eq_left hl,ite_eq_left hv]
  norm_num

theorem second_pay (hn : threshold ≤ N) (hm : m ∈ second N) : pay N m = 2 := by
  obtain ⟨_,a,b,c,t,hf,htc,hcb,hba,hw,ha,hl,hu⟩ := mem_filter.mp hm
  have hv : radius N ≤ (a:ℝ)*b*t^3 := hu.trans (by gcongr)
  rw [four_pay hn hf htc hcb hba hw ha,ite_eq_right hv.not_gt,ite_eq_right hu.not_gt,ite_eq_left hl]
  norm_num

theorem separate (N : ℕ) : Disjoint (first N) (bad3 N) := by
  refine disjoint_left.mpr fun m hm hh ↦ ?_
  obtain ⟨_,a,b,c,t,hf,htc,hcb,hba,_⟩ := mem_filter.mp hm
  obtain ⟨_,x,y,z,hg,hzy,hyx,_⟩ := mem_filter.mp hh
  have h4 : (A96N10.support N m).card = 4 := by
    rw [hf,card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),card_singleton]
  have h3 : (A96N10.support N m).card = 3 := by
    rw [hg,card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
      card_singleton]
  omega

#print axioms four_exact
#print axioms first_pay
#print axioms second_pay
#print axioms separate

def combined (N : ℕ) : ℝ :=
  rebate N + (first N).card + 2 * ((second N).card:ℝ)

theorem combined_le (hn : threshold ≤ N) : combined N ≤ lost N := by
  let U := first N ∪ bad3 N
  have hs : U ⊆ rejected N := union_subset (filter_subset _ _) (filter_subset _ _)
  have ht : second N ⊆ rejected N := filter_subset _ _
  have hq : bad4 N ⊆ rejected N := filter_subset _ _
  have ho {x : ℕ} (h : x ∈ U) : pay N x = 1 :=
    (mem_union.mp h).elim (first_pay hn) (A96N10.triple_pay hn)
  have he : combined N = (U.card:ℝ) + 2 * ((second N).card:ℝ) + 3 * ((bad4 N).card:ℝ) := by
    unfold combined rebate U
    rw [card_union_of_disjoint (separate N),Nat.cast_add]
    ring
  rw [he,lost]
  have r := sum_boole (R:=ℝ) (fun x ↦ x ∈ U) (rejected N)
  have t := sum_boole (R:=ℝ) (fun x ↦ x ∈ second N) (rejected N)
  have q := sum_boole (R:=ℝ) (fun x ↦ x ∈ bad4 N) (rejected N)
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs] at r
  rw [filter_mem_eq_inter,inter_eq_right.mpr ht] at t
  rw [filter_mem_eq_inter,inter_eq_right.mpr hq] at q
  rw [← r,← t,← q,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (A96N10.tariff_ge hn (mem_sdiff.mp hx).1)
  by_cases h : x ∈ U
  · have h2 : x ∉ second N := fun k ↦ by linarith only [ho h,second_pay hn k]
    have h3 : x ∉ bad4 N := fun k ↦ by linarith only [ho h,A96N10.quad_pay hn k]
    rw [ite_eq_left h,ite_eq_right h2,ite_eq_right h3,ho h]
    norm_num
  rw [ite_eq_right h]
  by_cases k : x ∈ second N
  · have h3 : x ∉ bad4 N := fun e ↦ by linarith only [second_pay hn k,A96N10.quad_pay hn e]
    rw [ite_eq_left k,ite_eq_right h3,second_pay hn k]
    norm_num
  rw [ite_eq_right k]
  by_cases l : x ∈ bad4 N
  · rw [ite_eq_left l,A96N10.quad_pay hn l]
    norm_num
  rw [ite_eq_right l,mul_zero,mul_zero,add_zero,add_zero]
  exact A96N10.pay_nn hn (mem_sdiff.mp hx).1

theorem combined_nonneg (N : ℕ) : 0 ≤ combined N := by
  unfold combined rebate
  positivity

/-- The constant combines the lower mean-volume correction with the
negative discrepancy reserve. The rejected sets remain additive. -/
def deltaH : ℝ := 8.570158400000000000397500891109e-20
def cap : ℝ := 5.4694555120456722164716206364818269159973913

def reserve (N : ℕ) := ((outside N).card:ℝ) + excess N (outside N) + combined N +
    volume * densitySave N + extra N

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _)
    (B95N20.excess_nn hn (show outside N ⊆ B95N20.triples N from sdiff_subset)))
    (combined_nonneg N)) (mul_nonneg (by norm_num [volume]) (A94N20.densitySave_nn hn he)))
    (A96N10.extra_nn hn)

theorem saving_uniform (hn : threshold ≤ N) (he : Even N) :
    deltaH * H N + volume * densitySave N ≤ saving N := by
  rw [saving_eq]
  have hh : deltaH ≤ (V-volume)*coeff + 5.4694555109e-40 := by
    norm_num [deltaH,V,volume,coeff,A94N20.massCap,A94N20.excCap]
  linarith only [mul_le_mul_of_nonneg_right hh (P13.hpos (above hn)).le,residual_lower hn he]

theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    deltaH * H N + excess N (part N 3) + ((outside N).card:ℝ) + excess N (outside N) +
      combined N + volume * densitySave N ≤ credit N := by
  unfold credit
  linarith only [saving_uniform hn he,A96N10.refund_lower hn,combined_le hn]

theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    deltaH * H N + excess N (part N 3) + reserve N ≤ gain N := by
  refine le_trans ?_ (le_max_left _ _)
  unfold reserve
  linarith only [credit_lower hn he]

theorem uniform (hn : threshold ≤ N) (he : Even N) :
    8.570158400000000000397500891109e-20 * H N ≤ gain N := by
  change deltaH * H N ≤ _
  linarith only [gain_lower hn he,reserve_nn hn he,
    B95N20.excess_nn hn (B95N20.inside hn)]

theorem extra_upper (hn : threshold ≤ N) (he : Even N) : extra N ≤ H N / 10^241 := by
  let T := (A95N10.S N).filter fun s ↦ 0 ≤ discrepancy N s
  have ht : T ⊆ A95N10.S N := filter_subset _ _
  refine le_trans ?_ (B95N20.transfer hn he ht)
  unfold T extra
  rw [sum_filter]
  refine sum_le_sum fun s hs ↦ ?_
  split
  · rename_i hp
    rw [max_eq_right hp]
    exact mul_le_of_le_one_left hp (sub_le_self _ (dp.le.trans (info hn hs).2.2.1))
  rename_i hp
  rw [max_eq_left (le_of_not_ge hp),mul_zero]

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + excess N (part N 3) + reserve N < cap * H N := by
  have h := (A96N12.triangle_interval hn he).2
  unfold reserve
  have hk : coeff * V - deltaH + 2 / 10^241 < cap := by
    norm_num [coeff,V,deltaH,cap,A94N20.massCap,A94N20.excCap]
  linarith only [h,credit_lower hn he,extra_upper hn he,mul_lt_mul_of_pos_right hk (P13.hpos (above hn))]

def unspent (N : ℕ) := max (excess N (part N 3) + reserve N) (A96N10.lift N (reserve N))

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + unspent N < cap * H N := by
  rw [unspent,add_max,max_lt_iff]
  refine ⟨by rw [← add_assoc]; exact three hn he,?_⟩
  have hp := P13.hpos (above hn)
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have ht := mul_lt_mul_of_pos_left (three hn he) (by positivity : 0 < 1.252762 * (N:ℝ))
  have hq := A96N10.quadratic hn (Subset.refl (part N 3))
  have hs := sq_nonneg (((part N 3).card:ℝ) - (5.469 * H N + H N / 10^150))
  rw [A96N10.lift,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  unfold cap at ht ⊢
  linarith only [ht,hq,hs,sq_nonneg (H N),Nat.cast_nonneg (α:=ℝ) (part N 3).card]

theorem numeric (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + 29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) <
      5.4694555120456722164716206364818269159973913 * H N := by
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (upper hn he)
  have hh := (A96N10.lift_mono hn (reserve_nn hn he)).trans
    (le_max_right (excess N (part N 3) + reserve N) _)
  simpa only [unspent,A96N10.lift,mul_zero,add_zero] using hh

#print axioms combined_le
#print axioms credit_lower
#print axioms gain_lower
#print axioms uniform
#print axioms upper
#print axioms numeric

/- Integration with Risk96. Its limit already contains the actual
three-factor charge. Give a stronger explicit floor, with no second
addition of a saving already present in the limit. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    ((Square94.rest N).card:ℝ) - (part N 2).card + unspent N + Risk96.fourReturn N <
      6.0745615710082711839081027623898269159973914 * H N := by
  have ht := upper hn he
  unfold cap at ht
  linarith only [Pair95.split hn,ht,Risk96.fourth hn he,A96N05.five hn he,
    High95.six hn he,P13.hpos (above hn)]

def retainedFloor (N : ℕ) :=
  unspent N + Risk96.fourReturn N + A96N12.spare N + A96N11.supplement N

theorem retainedFloor_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retainedFloor N := by
  have hu : 0 ≤ unspent N :=
    (add_nonneg (B95N20.excess_nn hn (B95N20.inside hn)) (reserve_nn hn he)).trans (le_max_left _ _)
  exact add_nonneg (add_nonneg (add_nonneg hu (le_max_left _ _)) (A96N12.spare_nn N))
    (A96N11.supplement_nn N)

theorem limit_lower (hn : threshold ≤ N) (he : Even N) :
    0.8722121025263708860791178376101730840026085 * H N + retainedFloor N <
      Risk96.limit N := by
  unfold retainedFloor Risk96.limit Risk96.release Pair95.quadLimit Pair95.limit
    Pair95.retained A96N12.spare
  linarith only [high hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.8722121025263708860791178376101730840026085 * H N + retainedFloor N -
        (B95N17.actual N).card) < (D b170 N:ℝ) := by
  linarith only [limit_lower hn he,Risk96.margin hn he]

#print axioms high
#print axioms retainedFloor_nn
#print axioms limit_lower
#print axioms margin
end Article169.A97N10
