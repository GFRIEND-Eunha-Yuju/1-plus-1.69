import Close87
import C86N01
import C86N10

/-! Weighted switching for the zero-side part of Panel87. The two
least primes determine a single modulus. Only the positive excess
over the switched model is charged to the distribution error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A88N01
open Finset Real Sift Charge55
open V04 (size)
open A85N11 (adjusted)
open C86N05 (W strip strip_mass)
open C86N10 (big partners region largeSurvivors)
open A86N09 (z weight)
open Product85 (payment)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.C86N01.paid_pair Article169.C86N01.least from C86N01
variable {N p r s m : ℕ} {a b x y : ℝ} {t : ℕ × ℕ}

def zero (N : ℕ) := (Panel87.remaining N).filter fun p => Base60.b N p = 0
def low (x : ℝ) := max x (0.4499999-x)
def top (x : ℝ) := (1-x)/2
def inn (N r : ℕ) := strip N (low (size N r)) (top (size N r))
def out (N : ℕ) := strip N 0.16935 0.2945
def box (N : ℕ) := ((out N) ×ˢ (primes N)).filter fun t => t.2 ∈ inn N t.1
def mark (t : ℕ × ℕ) := t.1*t.2
def price (x y : ℝ) := min (x-0.1165) (x+y-0.411)
def wt (N : ℕ) (t : ℕ × ℕ) := price (size N t.1) (size N t.2)
def hits (N m : ℕ) := (partners N m).filter fun q => (N-m*q).Prime ∧ z N < N-m*q
def main (N m : ℕ) := 8.001618 * CN N / log N * (partners N m).card

private theorem shape (ht : t ∈ box N) :
    t.1.Prime ∧ t.2.Prime ∧ 0.16935 ≤ size N t.1 ∧ size N t.1 ≤ 0.2945 ∧
    size N t.1 ≤ size N t.2 ∧ 0.4499999 ≤ size N t.1 + size N t.2 ∧
    size N t.2 ≤ top (size N t.1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp ht
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp (mem_product.mp h).1
  obtain ⟨hs,hv,hw⟩ := mem_filter.mp h'
  obtain ⟨hx,hy⟩ := max_le_iff.mp hv
  exact ⟨(mem_filter.mp hr).2,(mem_filter.mp hs).2,hl,hu,hx,by linarith only [hy],hw⟩

private theorem wpos (ht : t ∈ box N) : 0 ≤ wt N t ∧ wt N t ≤ 1 := by
  obtain ⟨_,_,hl,hu,_,hv,_⟩ := shape ht
  exact ⟨le_min (by linarith) (by linarith),min_le_of_left_le (by linarith)⟩

private theorem inj (hn : threshold ≤ N) : Set.InjOn mark ↑(box N) := by
  intro t ht v hv h
  obtain ⟨pr,ps,_,_,hr,_,_⟩ := shape ht
  obtain ⟨pu,pv,_,_,hu,_,_⟩ := shape hv
  change t.1*t.2 = v.1*v.2 at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have ord {i j : ℕ} (pi : i.Prime) (pj : j.Prime) (h : size N i ≤ size N j) : i ≤ j := by
    exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr pi.pos) (Nat.cast_pos.mpr pj.pos)).mp
      ((div_le_div_iff_of_pos_right hL).mp h)
  have e : t.1 = v.1 := by
    by_cases hne : t.1 = v.1
    · exact hne
    have eh : t.1 = v.2 := (Nat.prime_dvd_prime_iff_eq pr pv).mp
      (((Nat.coprime_primes pr pu).mpr hne).dvd_of_dvd_mul_left
        (show t.1 ∣ v.1*v.2 by rw [← h]; exact dvd_mul_right _ _))
    have eh' : v.1 = t.2 := (Nat.prime_dvd_prime_iff_eq pu ps).mp
      (((Nat.coprime_primes pu pr).mpr (Ne.symm hne)).dvd_of_dvd_mul_left
        (show v.1 ∣ t.1*t.2 by rw [h]; exact dvd_mul_right _ _))
    exact le_antisymm ((ord pr ps hr).trans_eq eh'.symm) ((ord pu pv hu).trans_eq eh.symm)
  rw [← e] at h
  exact Prod.ext e (Nat.mul_left_cancel pr.pos h)

private theorem logmark (ht : t ∈ box N) :
    log (mark t) = log t.1 + log t.2 := by
  obtain ⟨pr,ps,_⟩ := shape ht
  rw [mark,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']

private theorem good (hn : threshold ≤ N) {B : Finset (ℕ × ℕ)} (hb : B ⊆ box N) :
    C86N10.Good N (B.image mark) := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,hl,hu,hr,_,hs⟩ := shape (hb ht)
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  obtain ⟨hw,hc⟩ := C86N10.eligible hn pr ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N t.1 by linarith))
  have hs' := (C86N10.eligible hn ps ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N t.2 by linarith))).2
  refine ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),?_,fun q hq => (hc q hq).mul_left (hs' q hq)⟩
  have h : size N t.1 + size N t.2 ≤ 1 := by unfold top at hs; linarith
  rw [size,size,← add_div,← logmark (hb ht),div_le_iff₀ hL,one_mul] at h
  exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos))
    (Nat.cast_pos.mpr (zero_lt_one.trans (above hn)))).mp h

/-- Payment on switched partners whose complement is not a large prime. -/
def unused (N m : ℕ) := ∑ q ∈ partners N m \ hits N m, payment N (weight N) (m,q)
def rebate (N : ℕ) := ∑ t ∈ box N, wt N t * unused N (mark t)

/-- A count of rough composites alone suffices for this portion of the rebate. -/
def composite (N m : ℕ) := (partners N m).filter fun q =>
    1 < N-m*q ∧ ¬ (N-m*q).Prime ∧
      siftInd (A86N09.cutPrimes N) (N-m*q) = 1

def roughCredit (N : ℕ) := ∑ t ∈ box N, wt N t * (composite N (mark t)).card

theorem rough_le (hn : threshold ≤ N) : roughCredit N ≤ rebate N := by
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (wpos ht).1
  let m := mark t
  have hsub : composite N m ⊆ partners N m \ hits N m := by
    intro q hq
    obtain ⟨hp,_,h,_⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨hp,fun hq => h (mem_filter.mp hq).2.1⟩
  have hd (q : ℕ) (hq : q ∈ partners N m) :
      siftInd (A86N09.cutPrimes N) (N-m*q) ≤ payment N (weight N) (m,q) :=
    C86N10.dominates (S:={m}) (t:=(m,q)) hn
      (mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,(mem_filter.mp hq).1⟩,(mem_filter.mp hq).2⟩)
  have eq : ((composite N m).card:ℝ) = ∑ _ ∈ composite N m, (1:ℝ) := by simp
  refine eq.le.trans ((sum_le_sum (g:=fun q => payment N (weight N) (m,q))
    (fun q hq => ?_)).trans (sum_le_sum_of_subset_of_nonneg hsub ?_))
  · exact (mem_filter.mp hq).2.2.2.ge.trans (hd q (mem_filter.mp hq).1)
  intro q hq _
  exact le_trans (by unfold siftInd; split <;> norm_num) (hd q (mem_sdiff.mp hq).1)

theorem rebate_nn (hn : threshold ≤ N) : 0 ≤ rebate N :=
  le_trans (sum_nonneg (s:=box N) (f:=fun t => wt N t * (composite N (mark t)).card)
    (fun _ ht => mul_nonneg (wpos ht).1 (Nat.cast_nonneg _))) (rough_le hn)

private theorem switch (hn : threshold ≤ N) (he : Even N)
    {B : Finset (ℕ × ℕ)} (hb : B ⊆ box N) :
    (∑ t ∈ B, (((hits N (mark t)).card:ℝ) + unused N (mark t) - main N (mark t))) ≤ H N / 10^241 := by
  let S := B.image mark
  have h := C86N10.switch_bound hn he (good hn hb)
  have er : ((region N S).card:ℝ) = ∑ m ∈ S, ((partners N m).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have es : (∑ t ∈ region N S, payment N (weight N) t) =
      ∑ m ∈ S, (((hits N m).card:ℝ) + unused N m) := by
    rw [region,sum_filter,sum_product]
    refine sum_congr rfl fun m hm => ?_
    simp only
    rw [← sum_filter]
    change (∑ q ∈ partners N m, payment N (weight N) (m,q)) = _
    have hsub : hits N m ⊆ partners N m := filter_subset _ _
    rw [← sum_sdiff hsub,add_comm,unused]
    refine congrArg (· + _) ?_
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) ?_]
    · simp
    intro q hq
    obtain ⟨hq,hp,hz⟩ := mem_filter.mp hq
    obtain ⟨hbig,hmq⟩ := mem_filter.mp hq
    exact C86N10.prime_eq (S:=S) (t:=(m,q)) hn
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm,hbig⟩,hmq⟩,hp⟩) hz
  rw [er,es,mul_sum] at h
  rw [← sum_image ((inj hn).mono (show (↑B:Set (ℕ × ℕ)) ⊆ ↑(box N) from hb))
    (f:=fun m => ((hits N m).card:ℝ) + unused N m - main N m),sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr h

private theorem repr_row (hn : threshold ≤ N) (hp : p ∈ zero N) :
    adjusted N p ≤ 1 ∧ (z N < p → ∃ t ∈ box N, adjusted N p ≤ wt N t ∧
      p ∈ (hits N (mark t)).image (fun q => N-mark t*q)) := by
  obtain ⟨h,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,hz⟩ := Panel87.shape hn h
  obtain ⟨_,_,hm,⟨v,hv,hv'⟩,hh⟩ := hz.resolve_right (fun h' => by have := h'.1; omega)
  have ht : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
  have hc : p ∈ C86N01.blank N := mem_filter.mpr ⟨ht,hb,hu⟩
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hm' := (Article169.C86N01.least hn hc).1
  have hcore : p ∈ C86N10.core N 0.16935 := by
    refine mem_filter.mpr ⟨ht,hb,fun r hr => hm.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hm').pos)
        (Nat.cast_le.mpr (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
          (Nat.dvd_of_mem_primeFactors hr)))) hL.le
  obtain ⟨hpp,_,_,_,_,hw⟩ := C86N10.facts hn hcore
  refine ⟨hw.trans (by norm_num),fun hz => ?_⟩
  obtain ⟨r,s,q,pr,ps,pq,lr,hrs,hsq,hlow,hup,heq,hmin,hr,hs,hne⟩ := C86N10.triple hn hcore
  have ur := (hmin v hv).trans_lt hv'
  obtain ⟨hp,pp⟩ := mem_filter.mp hpp
  have hpn := mem_range.mp hp
  have hprod := heq.le.trans_lt (Nat.sub_lt (pp.pos.trans hpn) pp.pos)
  have hqN := (Nat.le_mul_of_pos_left q (Nat.mul_pos pr.pos ps.pos)).trans_lt hprod
  have hrsN := (Nat.le_mul_of_pos_right (r*s) pq.pos).trans_lt hprod
  have hrN : r ∈ primes N := mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_mul_of_pos_right _ ps.pos).trans_lt hrsN),pr⟩
  have hsN : s ∈ primes N := mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_mul_of_pos_left _ pr.pos).trans_lt hrsN),ps⟩
  have hq : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pq,by rw [← heq]; exact dvd_mul_left _ _,(Nat.sub_pos_of_lt hpn).ne'⟩
  have hin : s ∈ inn N r := mem_filter.mpr ⟨hsN,max_le hrs
    (by linarith only [hh q hq,hlow]),by unfold top; linarith only [hup,hsq]⟩
  refine ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hrN,lr,ur.le⟩,hsN⟩,hin⟩,?_,?_⟩
  · refine le_min ?_ (Article169.C86N01.paid_pair hn hc hr hs hne)
    have h' := (C86N18.zero_band hn ht hb).2
    unfold Base57.score Base57.cost at h'
    have hm := single_le_sum (f:=Base57.pay N) (fun i _ => BG01.pay_nonneg N i) hr
    change adjusted N p ≤ size N r - 0.1165
    linarith only [h',hm,show 0.2945-size N r ≤ Base57.pay N r from le_max_right _ _]
  have eq : N-r*s*q = p := by omega
  have hbig : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,pq⟩,
    (lt_div_iff₀ hL).mp (show 0.33333329 < size N q by linarith only [hrs,hsq,hlow])⟩
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hbig,hprod.le⟩,
    show (N-r*s*q).Prime by rwa [eq],show z N < N-r*s*q by rwa [eq]⟩,eq⟩

theorem switched (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (zero N) + rebate N ≤ (∑ t ∈ box N, wt N t * main N (mark t)) + H N / 10^98 := by
  let hit (t : ℕ × ℕ) := (hits N (mark t)).image (fun q => N-mark t*q)
  let fee (p : ℕ) (t : ℕ × ℕ) := if p ∈ hit t then wt N t else 0
  have hn' (p : ℕ) (t : ℕ × ℕ) (ht : t ∈ box N) : 0 ≤ fee p t := by
    unfold fee
    split
    · exact (wpos ht).1
    exact le_rfl
  have hrow : Cut87.bill N (zero N) ≤
      ∑ p ∈ zero N, ((if p ≤ z N then 1 else 0) + ∑ t ∈ box N, fee p t) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hu,hh⟩ := repr_row hn hp
    split
    · exact hu.trans (le_add_of_nonneg_right (sum_nonneg (hn' p)))
    · rename_i h
      obtain ⟨t,ht,hw,hmem⟩ := hh (not_le.mp h)
      rw [zero_add]
      exact (hw.trans_eq (ite_eq_left (show p ∈ hit t from hmem)).symm).trans
        (single_le_sum (f:=fee p) (hn' p) ht)
  rw [sum_add_distrib,sum_boole,sum_comm] at hrow
  have hsmall : (((zero N).filter fun p => p ≤ z N).card:ℝ) ≤ (z N:ℝ)+1 := by
    exact_mod_cast (card_le_card (show ((zero N).filter fun p => p ≤ z N) ⊆ range (z N+1)
      from fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))).trans_eq (card_range _)
  let delta (t : ℕ × ℕ) := ((hits N (mark t)).card:ℝ) + unused N (mark t) - main N (mark t)
  have hbill : (∑ t ∈ box N, ∑ p ∈ zero N, fee p t) + rebate N ≤
      (∑ t ∈ box N, wt N t * main N (mark t)) +
      ∑ t ∈ (box N).filter (fun t => 0 < delta t), delta t := by
    rw [rebate,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    unfold fee
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hcard := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card
      (show ((zero N).filter (· ∈ hit t)) ⊆ hit t from fun _ h => (mem_filter.mp h).2)).trans card_image_le)
    obtain ⟨hw,hu⟩ := wpos ht
    refine (add_le_add (mul_le_mul_of_nonneg_right hcard hw) le_rfl).trans ?_
    unfold delta
    split
    · rename_i h
      linarith only [mul_le_mul_of_nonneg_right hu h.le]
    · rename_i h
      linarith only [mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_gt h)]
  have hh := switch hn he (filter_subset (fun t => 0 < delta t) (box N))
  change (∑ t ∈ (box N).filter (fun t => 0 < delta t), delta t) ≤ _ at hh
  linarith only [hrow,hsmall,Product86.cutoff_small hn,hbill,hh,P13.hpos (above hn)]

#print axioms switched
private theorem partners_le (hn : threshold ≤ N) (ht : t ∈ box N) :
    ((partners N (mark t)).card:ℝ) * ((1-size N t.1-size N t.2)*log N) ≤
      1.00002 * ((N:ℝ)/mark t) := by
  obtain ⟨pr,ps,_,hu,_,_,hv⟩ := shape ht
  unfold top at hv
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : 0 < (mark t:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have he : (1-size N t.1-size N t.2)*log N = log ((N:ℝ)/mark t) := by
    rw [log_div hN.ne' hm.ne',logmark ht,size,size]
    field_simp
    ring
  rw [he]
  have hbig : 10^38 ≤ log ((N:ℝ)/mark t) := by
    rw [← he]
    linarith only [K15.huge hn,mul_le_mul_of_nonneg_right
      (show 0.35 ≤ 1-size N t.1-size N t.2 by linarith) hL.le]
  refine A86N16.prime_count (by linarith only [hbig,log_le_sub_one_of_pos (div_pos hN hm)]) hbig _ ?_
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hm).mpr ?_⟩
  rw [mul_comm]; exact_mod_cast hri

private theorem main_le (hn : threshold ≤ N) (ht : t ∈ box N) {f : ℝ}
    (hf : 8.002 * wt N t ≤ f * size N t.1 * size N t.2 * (1-size N t.1-size N t.2)) :
    wt N t * main N (mark t) ≤ W N t.1 * (W N t.2 * f) * H N := by
  obtain ⟨pr,ps,_,hu,_,_,hv⟩ := shape ht
  unfold top at hv
  have hpos : 0 < 1-size N t.1-size N t.2 := by linarith
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hw := (wpos ht).1
  have h0 := mul_le_mul_of_nonneg_left (partners_le hn ht)
    (show 0 ≤ wt N t * (8.001618 * CN N / log N) by positivity)
  have ht' : 8.001618 * 1.00002 * wt N t ≤ f * size N t.1 * size N t.2 * (1-size N t.1-size N t.2) :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) hw) hf
  have h1 := mul_le_mul_of_nonneg_right ht'
    (show 0 ≤ (CN N / log N)*((N:ℝ)/mark t) by positivity)
  apply (mul_le_mul_iff_left₀ (mul_pos hpos hl)).mp
  unfold main W H
  rw [mark]
  rw [mark,Nat.cast_mul] at h1 h0
  simp only [div_eq_mul_inv, mul_inv_rev] at h1 h0 ⊢
  have htlog : (log N)⁻¹ ^ 2 * log N = (log N)⁻¹ := by field_simp
  linear_combination h0 + h1 + (-((size N t.1)*((t.1:ℝ)⁻¹)*(size N t.2)*((t.2:ℝ)⁻¹)*f*CN N*N*(1-size N t.1-size N t.2))) * htlog

/- Keep the curvature dependent on the first exponent. This allows
both regions to use the same univariate certificate at their seam. -/
def curve (x : ℝ) := 83+1540*(0.2945-x)
def cap (x t : ℝ) := 190*t-71.42-curve x*(t-0.512)^2
def L (x y : ℝ) := cap x (x+y) - (1300*(x+y)-333)*(0.2945-x)*(0.2945-y)
def R (x y : ℝ) := cap x (x+0.2945) - (1600*x-180)*(y-0.2945)*(1-x-0.2945-y)

private theorem cap_le {t : ℝ} (hx : x ≤ 0.2945) (hxt : t ≤ x+0.2945) :
    8.002*(t-0.411) ≤ cap x t * (0.2945*(t-0.2945)) * (1-t) := by
  have hu : t ≤ 0.589 := by linarith
  have h : 0.2945*(t-0.2945)*(1-t) ≤ 0.036 := by
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 0.7055-t by linarith)]
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg
    (show 0 ≤ curve x by unfold curve; linarith) (sq_nonneg (t-0.512)))
  have h2 := mul_nonneg (sub_nonneg.mpr hxt) (sq_nonneg (t-0.512))
  unfold cap
  unfold curve at h1 ⊢
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (t-0.512)),
    sq_nonneg (t-0.52),sq_nonneg (t-0.512)]

private theorem aux_low {t : ℝ} (hl : 0.4499999 ≤ t) (hu : t ≤ 0.589)
    (hx : t ≤ x+0.2945) :
    (1300*t-333)*t^2/4 ≤ cap x t := by
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold cap curve
  linarith only [h,hl,hu,mul_nonneg h (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (t-0.512))]

private theorem low_bound (_hx : 0.16935 ≤ x) (hu : x ≤ 0.2945)
    (hl : 0.4499999 ≤ x+y) (hs : y ≤ 0.2945) :
    8.002 * price x y ≤ L x y * x * y * (1-x-y) := by
  have ht : (1300*(x+y)-333)*x*y ≤ cap x (x+y) := by
    linarith only [aux_low (x:=x) hl (by linarith) (by linarith),
      mul_nonneg (show 0 ≤ 1300*(x+y)-333 by linarith) (sq_nonneg (x-y))]
  have hf := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs))
  unfold L price
  linarith only [cap_le (t:=x+y) hu (by linarith),mul_nonneg hf (show 0 ≤ 1-x-y by linarith),
    min_le_right (x-0.1165) (x+y-0.411)]

private theorem high_bound (hx : 0.16935 ≤ x) (hu : x ≤ 0.2945)
    (hl : 0.2945 ≤ y) (hs : y ≤ top x) :
    8.002 * price x y ≤ R x y * x * y * (1-x-y) := by
  unfold top at hs
  have ht : (1600*x-180)*((1-x)/2)^2 ≤ cap x (x+0.2945) := by
    unfold cap curve
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-0.202)),
      sq_nonneg (x-0.202),sq_nonneg (x-0.212),sq_nonneg (x-0.192)]
  have hw : (1600*x-180)*y*(1-x-y) ≤ cap x (x+0.2945) := by
    linarith only [ht,mul_nonneg (show 0 ≤ 1600*x-180 by linarith) (sq_nonneg ((1-x)/2-y))]
  have hf := mul_nonneg (sub_nonneg.mpr hw) (mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 1-x-0.2945-y by linarith))
  unfold R price
  linarith only [cap_le (t:=x+0.2945) hu le_rfl,
    mul_nonneg hf (show 0 ≤ x by linarith),min_le_left (x-0.1165) (x+y-0.411)]


private theorem wn (N r : ℕ) : 0 ≤ W N r :=
  div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)

/- A discrete quadrature bound. Peel the cheaper end of the ordered
support and charge each level only its Mertens interval error. -/
private theorem integral (hn : threshold ≤ N) {S : Finset ℕ} (f G : ℝ → ℝ)
    (ha : 0.10 ≤ a) (hab : a ≤ b) (hs : S ⊆ strip N a b)
    (hf : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x ∧ f x ≤ 100)
    (hm : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → min (f x) (f z) ≤ f y)
    (hg : ∀ x y, a ≤ x → x ≤ y → y ≤ b → min (f x) (f y) * (y-x) ≤ G y-G x) :
    (∑ r ∈ S, W N r * f (size N r)) ≤ G b-G a + 1/10^12 := by
  suffices h : ∀ (T : Finset ℕ) (l u k : ℝ), a ≤ l → l ≤ u → u ≤ b →
      T ⊆ strip N l u → k ≤ f l → k ≤ f u →
      (∑ r ∈ T, W N r * (f (size N r)-k)) ≤
        G u-G l-k*(u-l)+(100-k)/10^14 by
    simpa only [sub_zero,zero_mul,show (100:ℝ)/10^14 = 1/10^12 by norm_num] using
      h S a b 0 le_rfl hab le_rfl hs (hf a le_rfl hab).1 (hf b hab le_rfl).1
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro l u k hl hlu hu hT hkl hku
    have hmin (v : ℝ) (hv : l ≤ v) (hv' : v ≤ u) : k ≤ f v :=
      (le_min hkl hku).trans (hm l v u hl hv hv' hu)
    have hi (v w : ℝ) (hv : l ≤ v) (hvw : v ≤ w) (hw : w ≤ u) :
        k*(w-v) ≤ G w-G v :=
      (mul_le_mul_of_nonneg_right (le_min (hmin v hv (hvw.trans hw))
        (hmin w (hv.trans hvw) hw)) (sub_nonneg.mpr hvw)).trans (hg v w (hl.trans hv) hvw (hw.trans hu))
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      linarith only [hi l u le_rfl hlu le_rfl,hkl,(hf l hl (hlu.trans hu)).2]
    obtain ⟨r,hr,hlo⟩ := T.exists_min_image (size N) h
    obtain ⟨s,hst,hhi⟩ := T.exists_max_image (size N) h
    have h1 := (mem_filter.mp (hT hr)).2.1
    have h2 := (mem_filter.mp (hT hst)).2.2
    have hrs := hlo s hst
    have hsub : T ⊆ strip N (size N r) (size N s) := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (hT hq)).1,hlo q hq,hhi q hq⟩
    let d := min (f (size N r)) (f (size N s))
    have hd : k ≤ d := le_min (hmin _ h1 (hrs.trans h2)) (hmin _ (h1.trans hrs) h2)
    have he : ∃ q ∈ T, f (size N q) = d := by
      rcases le_total (f (size N r)) (f (size N s)) with h|h
      · exact ⟨r,hr,(min_eq_left h).symm⟩
      exact ⟨s,hst,(min_eq_right h).symm⟩
    obtain ⟨q,hq,hq'⟩ := he
    have hrec := ih (T.erase q) (erase_ssubset hq) _ _ d (hl.trans h1) hrs (h2.trans hu)
      ((erase_subset _ _).trans hsub) (min_le_left _ _) (min_le_right _ _)
    have hw := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wn N i)).trans
      (strip_mass hn (ha.trans (hl.trans h1)) hrs)
    have hsplit : (∑ t ∈ T, W N t * (f (size N t)-k)) =
        (∑ t ∈ T.erase q, W N t * (f (size N t)-d)) + (∑ t ∈ T, W N t)*(d-k) := by
      rw [sum_mul,← add_sum_erase T (fun t => W N t * (f (size N t)-k)) hq,
        ← add_sum_erase T (fun t => W N t*(d-k)) hq,hq',add_left_comm,← sum_add_distrib]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
    rw [hsplit]
    linarith only [hrec,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hd),
      hi l _ le_rfl h1 (hrs.trans h2),hi _ u (h1.trans hrs) h2 le_rfl]

def V (A B C t : ℝ) := A*t^3/3+B*t^2/2+C*t
def J (A B C a b : ℝ) := V A B C b - V A B C a

private theorem quad (hn : threshold ≤ N) {S : Finset ℕ} (f : ℝ → ℝ)
    (A B C : ℝ) (e : ∀ x, f x = A*x^2+B*x+C)
    (ha : 0.10 ≤ a) (hab : a ≤ b) (hs : S ⊆ strip N a b)
    (hf : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x ∧ f x ≤ 100)
    (hc : A ≤ 0 ∨ (0 ≤ A ∧ 2*A*b+B ≤ 0)) :
    (∑ r ∈ S, W N r * f (size N r)) ≤ J A B C a b + 1/10^12 := by
  refine integral hn f (V A B C) ha hab hs hf ?_ ?_
  · intro x y z _ hxy hyz hz
    by_cases h : 0 ≤ A*(x+y)+B
    · refine min_le_of_left_le ?_
      rw [e,e]
      linarith only [mul_nonneg h (sub_nonneg.mpr hxy)]
    refine min_le_of_right_le ?_
    have h1 : A*(y+z)+B ≤ 0 := by
      rcases hc with hA|⟨hA,hB⟩
      · linarith only [h,mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.mpr (hxy.trans hyz))]
      linarith only [hB,mul_le_mul_of_nonneg_left hz hA,mul_le_mul_of_nonneg_left hyz hA]
    rw [e,e]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr hyz)]
  intro x y _ hxy hy
  have h3 : 0 ≤ (y-x)^3 := pow_nonneg (sub_nonneg.mpr hxy) _
  unfold V
  rcases hc with hA|⟨hA,hB⟩
  · have he : min (f x) (f y) ≤ (f x+f y)/2 := by
      linarith only [min_le_left (f x) (f y),min_le_right (f x) (f y)]
    refine (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)).trans ?_
    rw [e,e]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hA h3]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hxy)).trans ?_
  have ht : 2*A*y+B ≤ 0 := by linarith only [hB,mul_le_mul_of_nonneg_left hy hA]
  rw [e]
  linarith only [mul_nonneg hA h3,mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg (y-x))]

def linL (x : ℝ) := 190-2*curve x*(x-0.512)+(0.2945-x)*(1300*x-333-1300*0.2945)
def linR (x : ℝ) := -(1600*x-180)*(1-x)
def innerArea (x l : ℝ) :=
  J (-curve x + 1300*(0.2945-x)) (linL x) (L x 0) l 0.2945 +
  J (1600*x-180) (linR x) (R x 0) 0.2945 (top x) + 2/10^12
def join (x y : ℝ) := if y ≤ 0.2945 then L x y else R x y

private theorem innerArea_le (hn : threshold ≤ N) (hr : r ∈ out N) :
    (∑ s ∈ inn N r, W N s * join (size N r) (size N s)) ≤
      innerArea (size N r) (low (size N r)) := by
  obtain ⟨_,hx,hu⟩ := mem_filter.mp hr
  let x := size N r
  change 0.16935 ≤ x at hx
  change x ≤ 0.2945 at hu
  have hlo : 0.10 ≤ low x := le_trans (by linarith only [hx] : 0.10 ≤ x) (le_max_left _ _)
  have hl : low x ≤ 0.2945 := max_le hu (by linarith)
  have ht : 0.2945 ≤ top x := by unfold top; linarith
  let S := (inn N r).filter (fun s => size N s ≤ 0.2945)
  let T := (inn N r).filter (fun s => ¬ size N s ≤ 0.2945)
  have hs : S ⊆ strip N (low x) 0.2945 := by
    intro s h
    obtain ⟨hs,h⟩ := mem_filter.mp h
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,hl,h⟩
  have hT : T ⊆ strip N 0.2945 (top x) := by
    intro s h
    obtain ⟨hs,h⟩ := mem_filter.mp h
    obtain ⟨hp,_,hu⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,(not_le.mp h).le,hu⟩
  have hleft := quad hn (L x) (-curve x + 1300*(0.2945-x)) (linL x) (L x 0)
    (by intro y; unfold L linL cap; ring) hlo hl hs (by
      intro y hy hy'
      obtain ⟨hxy,hsum⟩ := max_le_iff.mp hy
      have h0 : 0.4499999 ≤ x+y := by linarith
      have h1 : x+y ≤ 0.589 := by linarith
      have h2 : 0 ≤ (0.2945-x)*(0.2945-y) :=
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy')
      have h3 := mul_nonneg (show 0 ≤ 1300*(x+y)-333 by linarith) h2
      have h4 := mul_nonneg (show 0 ≤ curve x by unfold curve; linarith) (sq_nonneg (x+y-0.512))
      constructor
      · have hp : 0 < price x y := lt_min (by linarith) (by linarith)
        have hq := lt_of_lt_of_le (mul_pos (by norm_num) hp) (low_bound hx hu h0 hy')
        by_contra! hh
        exact hq.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hh.le (by linarith)) (by linarith)) (by linarith))
      unfold L cap
      linarith only [h1,h3,h4]) (.inl (by unfold curve; linarith))
  have hk : 0 ≤ 1600*x-180 := by linarith
  have hright := quad hn (R x) (1600*x-180) (linR x) (R x 0)
    (by intro y; unfold R linR; ring) (by norm_num) ht hT (by
      intro y hy hy'
      unfold top at hy'
      have h1 : 0 ≤ (y-0.2945)*(1-x-0.2945-y) :=
        mul_nonneg (sub_nonneg.mpr hy) (by linarith)
      have h2 := mul_nonneg (show 0 ≤ curve x by unfold curve; linarith) (sq_nonneg (x+0.2945-0.512))
      constructor
      · have hp : 0 < price x y := lt_min (by linarith) (by linarith)
        have hq := lt_of_lt_of_le (mul_pos (by norm_num) hp) (high_bound hx hu hy hy')
        by_contra! hh
        exact hq.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hh.le (by linarith)) (by linarith)) (by linarith))
      unfold R cap
      linarith only [hu,h2,mul_nonneg hk h1]) (.inr
      ⟨hk,by unfold linR top; exact le_of_eq (by ring)⟩)
  have eq : (∑ s ∈ inn N r, W N s * join x (size N s)) =
      (∑ s ∈ S, W N s * L x (size N s)) + (∑ s ∈ T, W N s * R x (size N s)) := by
    unfold S T
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : size N s ≤ 0.2945 <;> simp [join,h]
  change (∑ s ∈ inn N r, W N s * join x (size N s)) ≤ innerArea x (low x)
  rw [eq,innerArea]
  linarith only [hleft,hright]

def cost (N r : ℕ) := W N r * innerArea (size N r) (low (size N r))
def poly (m A B C x : ℝ) := A*(x-m)^2+B*(x-m)+C

private theorem panel (hn : threshold ≤ N) {S : Finset ℕ} (m A B C : ℝ)
    (ha : 0.10 ≤ a) (hab : a ≤ b) (hs : S ⊆ strip N a b)
    (hnA : A ≤ 0)
    (hf : ∀ x, a ≤ x → x ≤ b → 0 ≤ poly m A B C x ∧ poly m A B C x ≤ 100)
    (hg : ∀ x, a ≤ x → x ≤ b → innerArea x (low x) ≤ poly m A B C x) :
    (∑ r ∈ S, cost N r) ≤
       J A (B-2*m*A) (poly m A B C 0) a b + 1/10^12 := by
  refine le_trans ?_ (quad hn (poly m A B C) A (B-2*m*A) (poly m A B C 0)
    (by intro x; unfold poly; ring) ha hab hs hf (.inl hnA))
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hu⟩ := mem_filter.mp (hs hr)
  exact mul_le_mul_of_nonneg_left (hg _ hl hu) (wn N r)

private theorem left_price (hn : threshold ≤ N) {S : Finset ℕ}
    (hs : S ⊆ strip N 0.16935 0.22499995) :
    ∑ r ∈ S, cost N r ≤ 0.16351107 := by
  refine (panel hn 0.197174975 (-16) 31.81014 2.942336 (by norm_num) (by norm_num) hs (by norm_num)
    ?_ ?_).trans (by norm_num [J,V,poly])
  · intro x hl hu
    unfold poly
    constructor <;> linarith only [hl,hu,sq_nonneg (x-0.197174975),mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  intro x hl hu
  rw [low,max_eq_right (by linarith : x ≤ 0.4499999-x)]
  have hsq : (x-0.197174975)^2 ≤ 0.027826^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg (x-0.197174975))
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x-0.197174975))
  unfold poly innerArea J V L R linL linR top cap curve
  linarith only [h3,h4,hl,hu,sq_nonneg (x-0.197174975)]

private theorem mid_price (hn : threshold ≤ N) {S : Finset ℕ}
    (hs : S ⊆ strip N 0.22499995 0.26) :
    ∑ r ∈ S, cost N r ≤ 0.13146590 := by
  refine (panel hn 0.242499975 (-407.9) (-8.56418) 3.797803 (by norm_num) (by norm_num) hs (by norm_num)
    ?_ ?_).trans (by norm_num [J,V,poly])
  · intro x hl hu
    unfold poly
    constructor <;> linarith only [hl,hu,sq_nonneg (x-0.242499975),mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  intro x hl hu
  rw [low,max_eq_left (by linarith : 0.4499999-x ≤ x)]
  have hsq : (x-0.242499975)^2 ≤ 0.01751^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg (x-0.242499975))
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x-0.242499975))
  unfold poly innerArea J V L R linL linR top cap curve
  linarith only [h3,h4,hl,hu,sq_nonneg (x-0.242499975),sq_nonneg ((x-0.242499975)^2)]

private theorem end_price (hn : threshold ≤ N) {S : Finset ℕ}
    (hs : S ⊆ strip N 0.26 0.2945) :
    ∑ r ∈ S, cost N r ≤ 0.10285320 := by
  refine (panel hn 0.27725 (-365.6) (-35.76435) 3.017515 (by norm_num) (by norm_num) hs (by norm_num)
    ?_ ?_).trans (by norm_num [J,V,poly])
  · intro x hl hu
    unfold poly
    constructor <;> linarith only [hl,hu,sq_nonneg (x-0.27725),mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  intro x hl hu
  rw [low,max_eq_left (by linarith : 0.4499999-x ≤ x)]
  have hsq : (x-0.27725)^2 ≤ 0.01725^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg (x-0.27725))
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (x-0.27725))
  unfold poly innerArea J V L R linL linR top cap curve
  linarith only [h3,h4,hl,hu,sq_nonneg (x-0.27725),sq_nonneg ((x-0.27725)^2)]

theorem outer_price (hn : threshold ≤ N) :
    ∑ r ∈ out N, cost N r ≤ 0.39783017 := by
  rw [← sum_filter_add_sum_filter_not (out N) (fun r => size N r ≤ 0.22499995),
    ← sum_filter_add_sum_filter_not ((out N).filter (fun r => ¬ size N r ≤ 0.22499995))
      (fun r => size N r ≤ 0.26)]
  refine le_trans (add_le_add (left_price hn ?_) (add_le_add (mid_price hn ?_)
    (end_price hn ?_))) (by norm_num)
  · intro r h
    obtain ⟨ho,h⟩ := mem_filter.mp h
    obtain ⟨hp,hl,_⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨hp,hl,h⟩
  · intro r h
    obtain ⟨ho,h⟩ := mem_filter.mp h
    obtain ⟨hp,hl⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(not_le.mp hl).le,h⟩
  intro r h
  obtain ⟨ho,h⟩ := mem_filter.mp h
  obtain ⟨hp,_,hu⟩ := mem_filter.mp (mem_filter.mp ho).1
  exact mem_filter.mpr ⟨hp,(not_le.mp h).le,hu⟩

#print axioms outer_price

private theorem point_price (hn : threshold ≤ N) (ht : t ∈ box N) :
    wt N t * main N (mark t) ≤
      W N t.1 * (W N t.2 * join (size N t.1) (size N t.2)) * H N := by
  obtain ⟨_,_,hx,hu,_,hl,hs⟩ := shape ht
  apply main_le hn ht
  unfold join
  split
  · exact low_bound hx hu hl (by assumption)
  · rename_i h
    exact high_bound hx hu (not_le.mp h).le hs

theorem model_bound (hn : threshold ≤ N) :
    ∑ t ∈ box N, wt N t * main N (mark t) ≤ 0.39783017 * H N := by
  refine (sum_le_sum (fun _ ht => point_price hn ht)).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (outer_price hn)) (P13.hpos (above hn)).le
  rw [box,sum_filter,sum_product]
  refine sum_le_sum fun r hr => ?_
  simp only
  rw [← sum_filter]
  have eq : (primes N).filter (fun s => s ∈ inn N r) = inn N r := by
    ext s
    exact mem_filter.trans (and_iff_right_iff_imp.mpr fun h => (mem_filter.mp h).1)
  rw [eq,← mul_sum]
  exact mul_le_mul_of_nonneg_left (innerArea_le hn hr) (wn N r)

theorem paid (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (zero N) + rebate N ≤ 0.397830171 * H N := by
  linarith only [switched hn he,model_bound hn,P13.hpos (above hn)]

/-- Gross cost for every remaining row without a side prime. -/
theorem zero_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (zero N) ≤ 0.397830171 * H N := by
  linarith only [paid hn he,rebate_nn hn]

def one (N : ℕ) := (Panel87.remaining N).filter fun p => Base60.b N p = 1

theorem split_bill (hn : threshold ≤ N) :
    Cut87.bill N (Panel87.remaining N) = Cut87.bill N (zero N) + Cut87.bill N (one N) := by
  unfold Cut87.bill zero one
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases (Panel87.shape hn hp).2.2 with h|h <;> simp [h.1]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + rebate N ≤ Cut87.bill N (one N) - Panel87.credit N + 0.397830171 * H N := by
  unfold Close87.net
  linarith only [paid hn he,split_bill hn]

#print axioms rough_le
#print axioms paid

#print axioms model_bound
#print axioms zero_bound
#print axioms net

def compositeCount (N : ℕ) := ∑ t ∈ box N, (composite N (mark t)).card

theorem rough_floor (hn : threshold ≤ N) :
    0.0389999 * (compositeCount N:ℝ) ≤ rebate N := by
  refine le_trans ?_ (rough_le hn)
  rw [compositeCount,Nat.cast_sum,mul_sum,roughCredit]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain ⟨_,_,hl,_,_,hh,_⟩ := shape ht
  unfold wt price
  exact le_min (by linarith only [hl]) (by linarith only [hh])

#print axioms rough_floor
end Article169.A88N01
