import High95
import A95N10

/-! In the three-factor switch order the two primes in the cofactor.
Only the lower half of the triangle needs a reciprocal sum.  Its
dilogarithm argument never exceeds 1/2. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B95N20
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region)
open Square94 (part)
open A95N10 (d top P pairs S prod logpos term refund cells used count u)
open private Article169.A94N20.fall Article169.A94N20.eps Article169.A94N20.li
  Article169.A94N20.li_deriv Article169.A94N20.partialLog Article169.A94N20.partial_upper from A94N20
local notation "Li" => Article169.A94N20.li
local notation "L" => Article169.A94N20.partialLog
local notation "eps" => Article169.A94N20.eps
variable {N : ℕ} {x y z : ℝ}

def B : ℝ := 1-d
def M : ℝ := B/2
def F (n : ℕ) (x : ℝ) :=
  (1/10^36) * log (x/B) - log (x/B)^2/2 - Li n (x/B)
def slope (n : ℕ) (x : ℝ) := (1/10^36 - log (x/B) - L n (x/B))/x
def kernel (x : ℝ) := (log ((B-x)/x) + 1/10^36)/x

theorem dp : 0 < d := by norm_num [d]
theorem bp : 0 < B := by norm_num [B,d]
theorem dm : d ≤ M := by norm_num [M,B,d]

theorem deriv (n : ℕ) (hx : d ≤ x) : HasDerivAt (F n) (slope n x) x := by
  have h := dp.trans_le hx
  have hb := bp
  have hz := div_pos h hb
  have g := (hasDerivAt_id' x).div_const B
  have a := g.log hz.ne'
  have hh := ((a.const_mul (1/10^36)).sub ((a.pow 2).div_const 2)).sub
    ((Article169.A94N20.li_deriv n hz).comp x g)
  convert hh using 1
  · rfl
  unfold slope
  field_simp
  ring

theorem major (n : ℕ) (hx : d ≤ x) (hu : x ≤ M) : kernel x ≤ slope n x := by
  have h := dp.trans_le hx
  have hb := bp
  have hz := div_pos h hb
  have ht : x/B < 1 := (div_lt_one hb).mpr (by unfold M at hu; linarith)
  have e : (B-x)/x = (1-x/B)/(x/B) := by field_simp
  unfold kernel slope
  rw [e,log_div (sub_pos.mpr ht).ne' hz.ne']
  exact div_le_div_of_nonneg_right (by linarith only [Article169.A94N20.partial_upper n hz ht]) h.le

theorem ratio (hx : d ≤ x) (hy : x ≤ M) : 1 ≤ (B-x)/x :=
  (le_div_iff₀ (dp.trans_le hx)).mpr (by unfold M at hy; linarith)

theorem anti (hx : d ≤ x) (hy : x ≤ y) (hu : y ≤ M) : kernel y ≤ kernel x := by
  have h := dp.trans_le hx
  have k := h.trans_le hy
  have hr := ratio (hx.trans hy) hu
  have he : (B-y)/y ≤ (B-x)/x := by
    rw [sub_div,sub_div,div_self h.ne',div_self k.ne']
    exact sub_le_sub (div_le_div_of_nonneg_left bp.le h hy) le_rfl
  unfold kernel
  exact (div_le_div_of_nonneg_left (add_nonneg (log_nonneg hr) (by norm_num)) h hy).trans
    (div_le_div_of_nonneg_right (add_le_add (log_le_log (zero_lt_one.trans_le hr) he) le_rfl) h.le)

theorem step (n : ℕ) (ha : d ≤ x) (hab : x ≤ y) (hb : y ≤ M) :
    kernel y ≤ kernel x ∧ (y-x)*kernel y ≤ F n y-F n x := by
  refine ⟨anti ha hab hb,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (F n) (slope n) h
    (fun t ht => (deriv n (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => deriv n (ha.trans ht.1.le))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((anti (ha.trans ht.1.le) ht.2.le hb).trans
    ((major n (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

private theorem log2 : 0.69314718055994530941723212 ≤ log 2 ∧
    log 2 ≤ 0.69314718055994530941723213 := by
  have h := Real.sum_range_sub_log_div_le (x:=1/3) (by norm_num) 32
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = 2 by norm_num] at h
  norm_num [sum_range_succ] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

private theorem log5 : log (B/d) ≤ 1.6094379124341003746487594 := by
  have h := Real.sum_range_sub_log_div_le (x:=(B-4*d)/(B+4*d)) (by norm_num [B,d]) 15
  rw [show (1+(B-4*d)/(B+4*d))/(1-(B-4*d)/(B+4*d)) = B/d/2/2 by norm_num [B,d],
    log_div (by norm_num [B,d]) (by norm_num), log_div (by norm_num [B,d]) (by norm_num)] at h
  norm_num [sum_range_succ,B,d] at h ⊢
  linarith only [(abs_le.mp h).2,log2.2]

private theorem endpoint : F 72 M - F 72 d + eps * kernel d ≤
    0.683681939005709027042317 := by
  have hl : Li 72 (d/B) ≤ Li 72 (1/5) := by
    unfold Article169.A94N20.li
    exact sum_le_sum fun j _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num [B,d]) (by norm_num [B,d]) _) (sq_nonneg _)
  have hli : Li 72 (1/5) - Li 72 (1/2) ≤ -0.37123675102530773329147118 :=
    by norm_num [Article169.A94N20.li,sum_range_succ]
  have hk : kernel d ≤ 30 := by
    have hh := log_le_sub_one_of_pos (by norm_num [B,d] : 0 < (B-d)/d)
    rw [kernel,div_le_iff₀ dp]
    exact (add_le_add hh le_rfl).trans (by norm_num [B,d])
  have hb : 0 ≤ log (B/d) := log_nonneg (by norm_num [B,d])
  have hs := pow_le_pow_left₀ hb log5 2
  have ht := pow_le_pow_left₀ (by norm_num) log2.1 2
  unfold F
  rw [show M/B = (1:ℝ)/2 by norm_num [M,B,d],
    show log (1/2) = -log 2 by rw [one_div,log_inv],
    show log (d/B) = -log (B/d) by rw [← log_inv,inv_div]]
  unfold Article169.A94N20.eps
  linarith only [hl,hli,hk,hs,ht,log2.1,log5]

#print axioms endpoint

theorem reciprocal (hn : threshold ≤ N) (ha : d ≤ x) (hb : x ≤ y) :
    (∑ p ∈ strip N x y, (1:ℝ)/p) ≤ log (y/x) + 1/10^36 := by
  have hx := dp.trans_le ha
  have h := Article169.A94N20.fall hn ((by norm_num [d] : 0.087 ≤ d).trans ha) hb
    (fun u ↦ 1/u) log (by have := hx.trans_le hb; positivity) (by
      intro u v hu huv _
      have up := hx.trans_le hu
      have vp := up.trans_le huv
      refine ⟨one_div_le_one_div_of_le up huv,?_⟩
      have hh := log_le_sub_one_of_pos (div_pos up vp)
      rw [log_div up.ne' vp.ne'] at hh
      rw [mul_one_div,sub_div,div_self vp.ne']
      linarith only [hh])
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans ?_)
  · intro p hp
    have hx' := hx.trans_le (mem_filter.mp hp).2.1
    unfold W
    field_simp
  · rw [log_div (hx.trans_le hb).ne' hx.ne']
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le dp ha)
      (by norm_num [Article169.A94N20.eps] : 0 ≤ eps)).trans
        (by norm_num [Article169.A94N20.eps,d])

def ordered (N : ℕ) := ((strip N d M) ×ˢ A95N10.P N).filter fun x ↦
  size N x.1 ≤ size N x.2 ∧ size N x.1 + size N x.2 ≤ B ∧ x.1 ≠ x.2

theorem cover (N : ℕ) : A95N10.S N ⊆ (ordered N).image prod := by
  intro m hm
  obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨h,hne,hu⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  change p ≠ q at hne
  change size N p + size N q ≤ B at hu
  rcases le_total (size N p) (size N q) with h|h
  · have h' := mem_filter.mp hp
    have ht : p ∈ strip N d M := mem_filter.mpr
      ⟨h'.1,h'.2.1,by unfold M; linarith only [h,hu]⟩
    exact mem_image.mpr ⟨(p,q),mem_filter.mpr
      ⟨mem_product.mpr ⟨ht,hq⟩,h,hu,hne⟩,rfl⟩
  · have h' := mem_filter.mp hq
    have ht : q ∈ strip N d M := mem_filter.mpr
      ⟨h'.1,h'.2.1,by unfold M; linarith only [h,hu]⟩
    exact mem_image.mpr ⟨(q,p),mem_filter.mpr
      ⟨mem_product.mpr ⟨ht,hp⟩,h,by change size N q + size N p ≤ B; rwa [add_comm],hne.symm⟩,
        Nat.mul_comm q p⟩

theorem triangle (hn : threshold ≤ N) :
    (∑ s ∈ A95N10.S N, (1:ℝ)/s) ≤ 0.683681939005709027042317 := by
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
  have hu : size N p ≤ B-size N p := by unfold M at hb; linarith
  let T := (A95N10.P N).filter fun q => size N p ≤ size N q ∧ size N p + size N q ≤ B ∧ p ≠ q
  have hsub : T ⊆ strip N (size N p) (B-size N p) := by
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

open A95N10 (bill info pband pinfo reindex)
open A90N09.Joint (mass moduli payment weight cutPrimes)
open Product86 (exceptionSet)
open Annulus94 (epsilon)
open A94N20 (densitySave)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

def rate (N : ℕ) := mass N + epsilon N
def V : ℝ := 0.683681939005709027042318
def room (N : ℕ) := V * ((N:ℝ) / log N) - ∑ s ∈ A95N10.S N, u N s * count N s
def discrepancy (N s : ℕ) := bill N s - rate N * count N s
def returned (N : ℕ) := ∑ s ∈ A95N10.S N, u N s * max 0 (-discrepancy N s)
def saving (N : ℕ) := V * densitySave N + rate N * room N + returned N

theorem room_nn (hn : threshold ≤ N) : 0 ≤ room N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=A95N10.S N) fun _ hs ↦ A95N10.row hn hs
  rw [← mul_sum] at h
  refine sub_nonneg.mpr (h.trans ((mul_le_mul_of_nonneg_left (triangle hn)
    (by positivity)).trans ?_))
  rw [mul_div_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [V]) (by positivity)

theorem rate_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rate N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := logpos hn
  unfold rate epsilon
  exact add_nonneg (A90N09.Joint.mass_pos hn he).le (by positivity)

theorem saving_lower (hn : threshold ≤ N) (he : Even N) : V * densitySave N ≤ saving N := by
  have hr : 0 ≤ returned N := sum_nonneg fun _ hs =>
    mul_nonneg (dp.le.trans (info hn hs).2.2.1) (le_max_left _ _)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (rate_nn hn he) (room_nn hn)))
    (le_add_of_nonneg_right hr)

theorem saving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saving N :=
  (mul_nonneg (by norm_num [V] : 0 ≤ V) (A94N20.densitySave_nn hn he)).trans (saving_lower hn he)

/-- Uniformity on arbitrary row subsets lets us keep the entire negative
part of the discrepancy after charging the positive part once. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ} (hs : T ⊆ A95N10.S N) :
    (∑ s ∈ T, discrepancy N s) ≤ H N / 10^241 := by
  have hr : T ⊆ Ioc (Product85.w N) N := fun _ h ↦ (info hn (hs h)).1
  have hc : A90N09.Joint.Flex.Compatible T (A95N10.P N) N := fun q hq ↦
    ⟨fun _ h ↦ (info hn (hs h)).2.1 q hq,fun _ h ↦ (pinfo hn h).2.2 q hq⟩
  have h₁ : ∑ s ∈ T, bill N s = ∑ x ∈ region T (A95N10.P N) N, payment N (weight N) x := by
    simpa [bill] using Clip94.fibers N T (A95N10.P N) (fun _ ↦ True) (payment N (weight N))
  have h₂ : ∑ s ∈ T, count N s = ((region T (A95N10.P N) N).card:ℝ) := by
    simpa [count] using Clip94.fibers N T (A95N10.P N) (fun _ ↦ True) (fun _ ↦ 1)
  unfold discrepancy rate epsilon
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
  linarith only [h,A90N09.Joint.Flex.exceptional_cost T (A95N10.P N) hn he]

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) + returned N ≤
      rate N * (∑ s ∈ A95N10.S N, u N s * count N s) + H N / 10^241 := by
  let T := (A95N10.S N).filter fun s ↦ 0 ≤ discrepancy N s
  have h : (∑ s ∈ A95N10.S N, u N s * discrepancy N s) + returned N ≤ ∑ s ∈ T, discrepancy N s := by
    unfold T returned
    rw [← sum_add_distrib,sum_filter]
    refine sum_le_sum fun s hs ↦ ?_
    rw [← mul_add]
    split
    · rename_i hp
      rw [max_eq_left (neg_nonpos.mpr hp),add_zero]
      exact mul_le_of_le_one_left hp (info hn hs).2.2.2
    · rename_i hp
      rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge hp)),add_neg_cancel,mul_zero]
  have hh := h.trans (transfer hn he (filter_subset _ _))
  unfold discrepancy at hh
  simp only [mul_sub,mul_left_comm (u N _) (rate N),sum_sub_distrib,← mul_sum] at hh
  rw [reindex]
  linarith only [hh]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (A95N10.S N) (A95N10.P N) N, term N x) + saving N <
      5.46945551204567221655733 * H N := by
  have hid : V * densitySave N + rate N * (V * ((N:ℝ) / log N)) = A94N20.coeff * V * H N := by
    unfold densitySave rate epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold saving room
  unfold A94N20.coeff A94N20.massCap A94N20.excCap V at hid
  unfold V
  linarith only [hid,weighted hn he,P13.hpos (above hn)]

#print axioms saving_nn
#print axioms cost

/-- The same three orientations also pay for rough squarefree triples
outside the original screened set.  A triple costs 3 - 2 log_N(m),
so the old small-m cutoff and the corresponding loss are unnecessary. -/
def triples (N : ℕ) := (Ioo 1 N).filter fun m ↦ Squarefree m ∧
  m.primeFactorsList.length = 3 ∧
  (∀ p : ℕ, p ∈ m.primeFactorsList → (N:ℝ)^d ≤ (p:ℝ)) ∧
  ∀ t ∈ cutPrimes N, ¬ t ∣ N-m

def outside (N : ℕ) := triples N \ part N 3
def excess (N : ℕ) (T : Finset ℕ) := ∑ m ∈ T, 2 * (1-size N m)
variable {a b c m : ℕ}

theorem inside (hn : threshold ≤ N) : part N 3 ⊆ triples N := by
  intro m hm
  obtain ⟨h0,hl,hg⟩ := A95N10.clean hn hm
  obtain ⟨hr,h3⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  have hz := ((Distinct94.shape hn ha).2.2.resolve_left hp).2.2
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨h0,hl⟩,hs,h3,hz,hg⟩

/- Adapt the three distinct cells of A95N10.charge, retaining the full
row weight instead of replacing each one by the last prime's size. -/
theorem split_one (hn : threshold ≤ N) (hm : m ∈ triples N)
    (ha : a ∈ A95N10.P N) (hb : b ∈ A95N10.P N) (hc : c ∈ A95N10.P N) (hab : a ≠ b)
    (e : a*b*c = m) (hs : size N a + size N b + size N c ≤ 1) :
    (a*b,c) ∈ cells N m ∧ 1 - (size N a + size N b) ≤ term N (a*b,c) := by
  have he : a*b ∈ A95N10.S N := mem_image.mpr ⟨(a,b),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,hb⟩,hab,show size N a + size N b ≤ 1-d by
      linarith only [hs,(mem_filter.mp hc).2.1]⟩,rfl⟩
  have hr : (a*b,c) ∈ region (A95N10.S N) (A95N10.P N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨he,hc⟩,e.trans_le (mem_Ioo.mp (mem_filter.mp hm).1).2.le⟩
  have hp : 1 ≤ payment N (weight N) (a*b,c) := by
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn hr)
    change 1 ≤ siftInd (cutPrimes N) (N-a*b*c)
    rw [e,siftInd,ite_eq_left (mem_filter.mp hm).2.2.2.2]
  have hu : 1 - (size N a + size N b) ≤ u N (a*b) := by
    have pa := (pinfo hn ha).1
    have pb := (pinfo hn hb).1
    unfold u size
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pa.ne_zero) (by exact_mod_cast pb.ne_zero),add_div]
  exact ⟨mem_filter.mpr ⟨hr,e⟩,hu.trans (le_mul_of_one_le_right
    ((by norm_num [d] : 0 ≤ d).trans (info hn he).2.2.1) hp)⟩

theorem charge (hn : threshold ≤ N) (hm : m ∈ triples N) :
    1 + 2 * (1-size N m) ≤ ∑ x ∈ cells N m, term N x := by
  obtain ⟨hr,hs,h3,hz,_⟩ := mem_filter.mp hm
  obtain ⟨h0,hl⟩ := mem_Ioo.mp hr
  have hn0 : m ≠ 0 := by omega
  obtain ⟨a,b,c,e⟩ := List.length_eq_three.mp h3
  have he := Nat.prod_primeFactorsList hn0
  rw [e] at he
  simp only [List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at he
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn0,e] at hs
  simp at hs
  have hab : a ≠ b := by tauto
  have hac : a ≠ c := by tauto
  have hbc : b ≠ c := by tauto
  have entry (t : ℕ) (ht : t ∈ m.primeFactorsList) :
      t ∈ primes N ∧ d ≤ size N t := by
    have pr := Nat.prime_of_mem_primeFactorsList ht
    have hd := ((Nat.mem_primeFactorsList hn0).mp ht).2
    have hlog := log_le_log (rpow_pos_of_pos
      (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)) _) (hz t ht)
    rw [log_rpow (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn))] at hlog
    exact ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) hd).trans_lt hl),pr⟩,
      (le_div_iff₀ (logpos hn)).mpr hlog⟩
  obtain ⟨pa,xa⟩ := entry a (by simp [e])
  obtain ⟨pb,xb⟩ := entry b (by simp [e])
  obtain ⟨pc,xc⟩ := entry c (by simp [e])
  have hpa : (a:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pa).2.ne_zero
  have hpb : (b:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pb).2.ne_zero
  have hpc : (c:ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp pc).2.ne_zero
  have eq : size N m = size N a + size N b + size N c := by
    unfold size
    rw [← he,Nat.cast_mul,Nat.cast_mul,log_mul (mul_ne_zero hpa hpb) hpc,
      log_mul hpa hpb,add_div,add_div]
  have hu : size N a + size N b + size N c ≤ 1 := by
    rw [← eq,size,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hl.le)
  have ha' : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,xa,by unfold top; linarith only [hu,xb,xc]⟩
  have hb' : b ∈ A95N10.P N := mem_filter.mpr ⟨pb,xb,by unfold top; linarith only [hu,xa,xc]⟩
  have hc' : c ∈ A95N10.P N := mem_filter.mpr ⟨pc,xc,by unfold top; linarith only [hu,xa,xb]⟩
  obtain ⟨h₁,k₁⟩ := split_one hn hm ha' hb' hc' hab he hu
  obtain ⟨h₂,k₂⟩ := split_one hn hm ha' hc' hb' hac
    (by rw [← he]; ring) (by linarith only [hu])
  obtain ⟨h₃,k₃⟩ := split_one hn hm hb' hc' ha' hbc
    (by rw [← he]; ring) (by linarith only [hu])
  have hsub : {(a*b,c),(a*c,b),(b*c,a)} ⊆ cells N m :=
    insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ h _ ↦ A95N10.nn hn (mem_filter.mp h).1))
  rw [sum_insert (by simp [Ne.symm hac,Ne.symm hbc]),
    sum_insert (by simp [Ne.symm hab]),sum_singleton]
  linarith only [eq,k₁,k₂,k₃]

theorem subtotal (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ triples N) :
    (T.card:ℝ) + excess N T ≤ ∑ x ∈ T.biUnion (cells N), term N x := by
  have hd : (↑T : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have h := sum_le_sum (s:=T) fun _ hm ↦ charge hn (ht hm)
  rw [← sum_biUnion hd,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem refund_lower (hn : threshold ≤ N) :
    ((outside N).card:ℝ) + excess N (outside N) ≤ refund N := by
  have hs : (outside N).biUnion (cells N) ⊆
      region (A95N10.S N) (A95N10.P N) N \ used N := by
    intro x hx
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro hu
    obtain ⟨r,hr,hy⟩ := mem_biUnion.mp hu
    have e : r = m := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2
    exact (mem_sdiff.mp hm).2 (e ▸ hr)
  exact (subtotal hn sdiff_subset).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ h _ => A95N10.nn hn (mem_sdiff.mp h).1))

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + excess N (part N 3) + refund N + saving N <
      5.46945551204567221655733 * H N := by
  have hs : used N ⊆ region (A95N10.S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := subtotal hn (inside hn)
  refine lt_of_le_of_lt (add_le_add (add_le_add h le_rfl) le_rfl) (lt_of_eq_of_lt ?_ (cost hn he))
  rw [add_comm _ (refund N)]
  exact congrArg (· + saving N) (sum_sdiff hs)
#print axioms charge
#print axioms refund_lower
#print axioms upper

private theorem distances (T : Finset ℕ) (ht : T ⊆ triples N) :
    (T.card:ℝ) * (T.card+1:ℝ) ≤ 2 * ∑ m ∈ T, ((N:ℝ)-m) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨m,hm,hmin⟩ := T.exists_min_image id hne
    have hs : T ⊆ Ico m N := fun r hr =>
      mem_Ico.mpr ⟨hmin r hr,(mem_Ioo.mp (mem_filter.mp (ht hr)).1).2⟩
    have h := card_le_card hs
    rw [Nat.card_Ico] at h
    have hm' := (mem_Ico.mp (hs hm)).2
    have hc : (T.card:ℝ) ≤ (N:ℝ)-m := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show T.card + m ≤ N by omega)
    have hi := ih (T.erase m) (erase_ssubset hm) ((erase_subset m T).trans ht)
    rw [← card_erase_add_one hm,Nat.cast_add,Nat.cast_one] at hc ⊢
    rw [← add_sum_erase _ _ hm]
    linarith only [hi,hc]

/-- Even if the triples are as close as possible to N, their distinct
distances yield a quadratic lower bound for the extra logarithmic weight. -/
theorem excess_floor (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ triples N) :
    (T.card:ℝ) * (T.card+1:ℝ) / ((N:ℝ) * log N) ≤ excess N T := by
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hl := logpos hn
  rw [div_le_iff₀ (mul_pos hN hl),excess,sum_mul]
  refine (distances T ht).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have h0 := (mem_Ioo.mp (mem_filter.mp (ht hm)).1).1
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt h0)
  have h := log_le_sub_one_of_pos (div_pos hp hN)
  rw [log_div hp.ne' hN.ne',le_sub_iff_add_le,le_div_iff₀ hN] at h
  unfold size
  field_simp
  linarith only [h]

theorem excess_nn (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ triples N) :
    0 ≤ excess N T := by
  have := logpos hn
  exact le_trans (by positivity) (excess_floor hn ht)

def credit (N : ℕ) := excess N (part N 3) + refund N + saving N

theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    ((outside N).card:ℝ) + ((triples N).card:ℝ) * ((triples N).card+1:ℝ) /
      ((N:ℝ) * log N) + V * densitySave N ≤ credit N := by
  have hx : excess N (outside N) + excess N (part N 3) = excess N (triples N) :=
    sum_sdiff (inside hn)
  unfold credit
  linarith only [hx,refund_lower hn,saving_lower hn he,excess_floor hn (Subset.refl (triples N))]

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (excess_nn hn (inside hn)) (A95N10.refund_nn hn)) (saving_nn hn he)

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + credit N < 5.46945551204567221655733 * H N := by
  unfold credit
  linarith only [upper hn he]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 3 6, ((part N k).card:ℝ)) + credit N <
      6.20965243981968989635734 * H N := by
  rw [show Icc 3 6 = ({3,4,5,6} : Finset ℕ) by decide]
  simp only [sum_insert (by decide : (3:ℕ) ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : (5:ℕ) ∉ ({6} : Finset ℕ)),sum_singleton]
  linarith only [three hn he,High95.four hn he,High95.five hn he,High95.six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.73712123371494898979246 * H N +
      Composite94.credit N / 2 + credit N <
    (D b170 N:ℝ) + ((part N 2).card:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc 2 6 = insert 2 (Icc 3 6 : Finset ℕ) by decide,
    sum_insert (by decide : (2:ℕ) ∉ Icc 3 6)] at h
  unfold Square94.limit at h
  linarith only [h,high hn he]

#print axioms excess_floor
#print axioms credit_lower
#print axioms credit_nn
#print axioms three
#print axioms high
#print axioms margin

/- A lower bound for the saving that does not require any particular
triple to exist. Apply the tangent inequality to all triples together.
After charging the external triples, only the remaining refund enters. -/
def cap (N : ℕ) := 5.46945551204567221655733 * H N
def scale (N : ℕ) := (N:ℝ) * log N
def residual (N : ℕ) :=
  refund N - (((outside N).card:ℝ) + excess N (outside N)) + saving N
def floorGain (N : ℕ) := cap N * (cap N + 1) / (scale N + 2 * cap N + 1)
def guaranteed (N : ℕ) := ((outside N).card:ℝ) + floorGain N +
  scale N * residual N / (scale N + 2 * cap N + 1)
def best (N : ℕ) := max (credit N) (guaranteed N)

theorem cap_pos (hn : threshold ≤ N) : 0 < cap N :=
  mul_pos (by norm_num) (P13.hpos (above hn))

theorem scale_pos (hn : threshold ≤ N) : 0 < scale N :=
  mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))) (logpos hn)

theorem floor_pos (hn : threshold ≤ N) : 0 < floorGain N := by
  have := cap_pos hn
  have := scale_pos hn
  unfold floorGain
  positivity

theorem residual_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ residual N :=
  add_nonneg (sub_nonneg.mpr (refund_lower hn)) (saving_nn hn he)

theorem best_lower (hn : threshold ≤ N) (he : Even N) :
    ((outside N).card:ℝ) + floorGain N ≤ best N := by
  have ha := cap_pos hn
  have hb := scale_pos hn
  have hc := residual_nn hn he
  refine le_trans ?_ (le_max_right _ _)
  unfold guaranteed
  exact le_add_of_nonneg_right (by positivity)

theorem best_pos (hn : threshold ≤ N) (he : Even N) : 0 < best N :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (floor_pos hn)) (best_lower hn he)

theorem full (hn : threshold ≤ N) (he : Even N) :
    ((triples N).card:ℝ) + ((triples N).card:ℝ) * ((triples N).card+1:ℝ) / scale N +
       residual N < cap N := by
  have hx : excess N (outside N) + excess N (part N 3) = excess N (triples N) :=
    sum_sdiff (inside hn)
  have hc : ((outside N).card:ℝ) = ((triples N).card:ℝ) - ((part N 3).card:ℝ) := by
    rw [outside,card_sdiff_of_subset (inside hn),Nat.cast_sub (card_le_card (inside hn))]
  unfold residual cap scale
  linarith only [upper hn he,hx,hc,excess_floor hn (Subset.refl (triples N))]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + best N < 5.46945551204567221655733 * H N := by
  rw [best,add_max,max_lt_iff]
  refine ⟨three hn he,?_⟩
  have hs := scale_pos hn
  have hc := cap_pos hn
  have h := full hn he
  rw [← lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hs] at h
  have ht : ((part N 3).card:ℝ) + ((outside N).card:ℝ) = ((triples N).card:ℝ) := by
    rw [outside,card_sdiff_of_subset (inside hn),Nat.cast_sub (card_le_card (inside hn))]
    ring
  change ((part N 3).card:ℝ) + guaranteed N < cap N
  rw [guaranteed,floorGain,← add_assoc,← add_assoc,ht,add_assoc,← add_div,
    ← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith only [h,sq_nonneg (((triples N).card:ℝ)-cap N)]

theorem sharp_high (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 3 6, ((part N k).card:ℝ)) + best N <
      6.20965243981968989635734 * H N := by
  rw [show Icc 3 6 = ({3,4,5,6} : Finset ℕ) by decide]
  simp only [sum_insert (by decide : (3:ℕ) ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : (5:ℕ) ∉ ({6} : Finset ℕ)),sum_singleton]
  linarith only [sharp hn he,High95.four hn he,High95.five hn he,High95.six hn he,P13.hpos (above hn)]

theorem sharp_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.73712123371494898979246 * H N +
      Composite94.credit N / 2 + best N <
    (D b170 N:ℝ) + ((part N 2).card:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc 2 6 = insert 2 (Icc 3 6 : Finset ℕ) by decide,
    sum_insert (by decide : (2:ℕ) ∉ Icc 3 6)] at h
  unfold Square94.limit at h
  linarith only [h,sharp_high hn he]

#print axioms best_pos
#print axioms best_lower
#print axioms full
#print axioms sharp
#print axioms sharp_high
#print axioms sharp_margin
end Article169.B95N20
