import Rank101
import A101N17
import A101N02
import A101N01
import Article169.K03

/-! Shared AP transfer on disjoint modulus sets. The high sector keeps
the original maximum, including the branch obtained by a quadratic lift.
The adjacent sector uses the exact reciprocal complementary size. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A102N02
open Finset Real Angle Pricing
open V04 (size)
open C86N05 (strip W)
open A88N05 (region)
open A95N10 (prod logpos term cells count u bill info)
open B95N20 (rate discrepancy)
open A100N02 (modSet box core actual remainder)
open A99N02 (triples shift label weight Triple)
open A101N02 (reserve overcount cap best credit lifted stretch rest occupied)
open private Article169.A101N02.count_le from A101N02
variable {N : ℕ} {x y : ℝ}

def positive (N : ℕ) (T : Finset ℕ) := ∑ s ∈ T, max (discrepancy N s) 0
def unspent (N : ℕ) := H N / 10^241 - positive N (modSet N)

theorem once (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ} (ht : T ⊆ A95N10.S N) :
    positive N T ≤ H N / 10^241 := by
  have h := B95N20.transfer hn he (T:=T.filter fun s => 0 ≤ discrepancy N s)
    ((filter_subset _ _).trans ht)
  rw [sum_filter] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro s _
  split
  · exact max_eq_left (by assumption)
  · exact max_eq_right (le_of_not_ge (by assumption))

theorem unspent_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unspent N :=
  sub_nonneg.mpr (once hn he (filter_subset _ _))

theorem separated (N : ℕ) : Disjoint (modSet N) (A101N01.modSet N) := by
  refine disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp (mem_inter.mp ht).2
  obtain ⟨hab,hu,_⟩ := mem_filter.mp h
  have pa := (mem_filter.mp (mem_filter.mp (mem_product.mp hab).1).1).2
  exact hu.not_ge ((mem_filter.mp hs).2.1 a pa (dvd_mul_right _ _))

theorem common_transfer (hn : threshold ≤ N) (he : Even N) :
    positive N (A101N01.modSet N) ≤ unspent N := by
  have h := once hn he (T:=modSet N ∪ A101N01.modSet N)
    (union_subset (filter_subset _ _) inter_subset_left)
  unfold positive at h
  rw [sum_union (separated N)] at h
  exact le_sub_iff_add_le'.mpr h

/-- Exact AP charge left after the old reserve. -/
theorem high_balance (N : ℕ) :
    (∑ x ∈ box N, term N x) + reserve N =
      A101N02.rowPrice * A94N20.coeff * H N + positive N (modSet N) := by
  have eq : (∑ x ∈ box N, term N x) = ∑ s ∈ modSet N, u N s * bill N s := by
    have hf : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, term N x =
        ∑ x ∈ box N, term N x := by
      simpa [A100N02.box] using Clip94.fibers N (modSet N) (A95N10.P N) (fun _ => True) (term N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [A95N10.term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hf : (∑ x ∈ box N, term N x) + A101N02.drift N =
      rate N * A101N02.rows N + positive N (modSet N) := by
    rw [eq,A101N02.drift,A101N02.rows,positive,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold discrepancy
    ring
  have h : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold reserve
  linarith only [hf,congrArg (fun z => A101N02.rowPrice * z) h]

theorem high_raw (hn : threshold ≤ N) :
    ((actual N).card:ℝ) + (reserve N + overcount N) +
      (8.66e-38 * H N + unspent N) ≤ cap N := by
  have h := high_balance N
  unfold A101N02.rowPrice A94N20.coeff A94N20.massCap A94N20.excCap at h
  unfold cap unspent
  linarith only [h,A101N02.switched_count hn,P13.hpos (above hn)]

private theorem small_cap (hn : threshold ≤ N) :
    2000 * cap N ≤ stretch * N := by
  have hl := logpos hn
  have hs : √(log N) ≤ log N := by
    have hv : 1 ≤ log N := by linarith only [Grid80.tall hn]
    nlinarith only [hv,Real.sq_sqrt hl.le,Real.sqrt_nonneg (log N)]
  have hc : CN N ≤ 100 * log N := (K03.cn_sqrt hn).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h : 1000 * H N ≤ N := by
    rw [H,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl)]
    have h' := mul_le_mul_of_nonneg_left (Grid80.tall hn) hl.le
    have ht : 1000 * CN N ≤ log N ^ 2 := by linarith only [hc,h',hl]
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) N)]
  unfold cap stretch
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]

theorem lifted_high (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + lifted N + 0.999 * (8.66e-38 * H N + unspent N) ≤ cap N := by
  have hp := P13.hpos (above hn)
  have hc : 0 < cap N := by unfold A101N02.cap; positivity
  have ht : 0 ≤ stretch * N := by unfold stretch; positivity
  have hu : ((actual N).card:ℝ) + rest N + B95N20.excess N (core N) +
      (8.66e-38 * H N + unspent N) ≤ cap N := by
    have h := high_raw hn
    unfold overcount at h
    unfold rest
    linarith only [h]
  have hq : 0 ≤ 8.66e-38 * H N + unspent N := add_nonneg (by positivity) (unspent_nn hn he)
  unfold lifted A101N02.floorGain
  rw [add_right_comm,← add_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu ht,A101N02.occupied_excess hn,
    mul_le_mul_of_nonneg_left (Article169.A101N02.count_le hn) hc.le,
    sq_nonneg (((occupied N).card:ℝ)-cap N),mul_le_mul_of_nonneg_right (small_cap hn) hq,
    mul_nonneg hc.le hq]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) + best N + 17.982 * unspent N ≤
      4.441460039058620051999174504497952896443 * H N := by
  rw [A101N02.actual_weight,best,add_max,← max_add_add_right,max_le_iff]
  constructor
  · have h := high_raw hn
    unfold cap at h
    unfold credit
    linarith only [h,P13.hpos (above hn),unspent_nn hn he]
  have h := lifted_high hn he
  unfold cap at h
  linarith only [h,P13.hpos (above hn)]

#print axioms high
#print axioms common_transfer

open A101N02 (width primitive slope)
open private Article169.A101N02.deriv from A101N02
open private Article169.A94N20.fall Article169.A94N20.eps Article169.A94N20.li
  Article169.A94N20.partialLog Article169.A94N20.partial_upper from A94N20
local notation "Li" => Article169.A94N20.li

/-- The two orientations containing the smallest prime pay at least 1-x.
Dividing by 1-x exactly gives a translated logarithmic triangle under
the change of variables z = width*x/(1-x). -/
def z (x : ℝ) := width*x/(1-x)
def f (x : ℝ) := (log ((1-2*x)/x) + 1/10^36) / (x*(1-x))
def F (x : ℝ) := primitive 112 (z x)
def derivF (x : ℝ) := slope 112 (z x) * (width/(1-x)^2)

private theorem differential (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    HasDerivAt F (derivF x) x := by
  have hu : 0 < 1-x := by linarith
  have hp : 0 < x := by linarith
  have hw : 0 < width := by norm_num [width]
  have hz : HasDerivAt z (width/(1-x)^2) x := by
    have h := ((hasDerivAt_id' x).const_mul width).div ((hasDerivAt_id' x).const_sub 1) hu.ne'
    convert h using 1
    · rfl
    ring
  exact (Article169.A101N02.deriv 112 (show 0 < z x by unfold z; positivity)).comp x hz

private theorem upper (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    f x ≤ derivF x := by
  have hu : 0 < 1-x := by linarith
  have hp : 0 < x := by linarith
  have hw : 0 < width := by norm_num [width]
  have ht : x/(1-x) < 1 := (div_lt_one hu).mpr (by linarith)
  have hn := Article169.A94N20.partial_upper 112 (div_pos hp hu) ht
  have ea : z x / width = x/(1-x) := by unfold z; field_simp
  have eb : (1-2*x)/x = (1-x/(1-x))/(x/(1-x)) := by field_simp; ring
  rw [f,derivF,A101N02.slope,ea,eb,log_div (sub_pos.mpr ht).ne' (div_pos hp hu).ne']
  unfold z
  field_simp
  rw [show (1-x-x)/(1-x) = 1-x/(1-x) by field_simp]
  linarith only [hn]

private theorem step (ha : 0.28 ≤ x) (hab : x ≤ y) (hb : y ≤ 0.2945) :
    f y ≤ f x ∧ (y-x)*f y ≤ F y-F x := by
  have anti {t : ℝ} (ht : 0.28 ≤ t) (hy : t ≤ y) : f y ≤ f t := by
    have tp : 0 < t := by linarith
    have yp := tp.trans_le hy
    have hr : 1 ≤ (1-2*y)/y := (le_div_iff₀ yp).mpr (by linarith)
    have hr' : (1-2*y)/y ≤ (1-2*t)/t := by
      rw [div_le_div_iff₀ yp tp]
      linarith
    have hd : t*(1-t) ≤ y*(1-y) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ 1-t-y)]
    have hp := mul_pos tp (by linarith : 0 < 1-t)
    unfold f
    exact (div_le_div_of_nonneg_left (add_nonneg (log_nonneg hr) (by norm_num)) hp hd).trans
      (div_le_div_of_nonneg_right (add_le_add (log_le_log (zero_lt_one.trans_le hr) hr') le_rfl) hp.le)
  refine ⟨anti ha hab,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope F derivF h
    (fun t ht => (differential (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht => differential (ha.trans ht.1.le) (ht.2.le.trans hb))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((anti (ha.trans ht.1.le) ht.2.le).trans
    ((upper (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

private theorem lowerLog : 0.8736277682012272977868150847342862409301 ≤ log (1411/589) := by
  have h := Real.sum_range_sub_log_div_le (x:=411/1000) (by norm_num) 56
  rw [show (1+(411/1000:ℝ))/(1-(411/1000:ℝ)) = 1411/589 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1]

private theorem upperLog : log (18/7) ≤ 0.9444616088408513871023698518600482477334 := by
  have h := Real.sum_range_sub_log_div_le (x:=11/25) (by norm_num) 62
  rw [show (1+(11/25:ℝ))/(1-(11/25:ℝ)) = 18/7 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).2]

private theorem delta :
    Li 112 (7/18) - Li 112 (589/1411) ≤ -0.0365447390562034149269958311688641081133 := by
  norm_num [Article169.A94N20.li,sum_range_succ]

theorem integral :
    F 0.2945 - F 0.28 + Article169.A94N20.eps * f 0.28 ≤
      0.0278463875447926035318415723331514282 := by
  have hk : f 0.28 ≤ 3 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1-2*0.28)/0.28)
    rw [f,div_le_iff₀ (by norm_num : (0:ℝ) < 0.28*(1-0.28))]
    linarith only [h]
  have h₁ := pow_le_pow_left₀ (log_nonneg (by norm_num)) upperLog 2
  have h₂ := pow_le_pow_left₀ (by norm_num) lowerLog 2
  unfold F primitive
  rw [show z 0.2945 / width = 589/1411 by norm_num [z,width],
    show z 0.28 / width = 7/18 by norm_num [z,width],
    show log (589/1411) = -log (1411/589) by rw [← log_inv,inv_div],
    show log (7/18) = -log (18/7) by rw [← log_inv,inv_div]]
  unfold Article169.A94N20.eps
  linarith only [delta,hk,h₁,h₂,lowerLog,upperLog]

#print axioms integral

open A101N01 (sector pair good layer)

def factor (N s : ℕ) := max 0 (1/(1-size N s.minFac))
def scale (N s : ℕ) := factor N s * u N s
def scaled (N : ℕ) (p : ℕ × ℕ) := factor N p.1 * term N p

lemma factor_eq (hn : threshold ≤ N) {a b : ℕ} (pa : a.Prime) (pb : b.Prime)
    (hu : size N a ≤ 0.2945) (hab : size N a ≤ size N b) :
    factor N (a*b) = 1/(1-size N a) := by
  have le : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp ((log_le_log_iff (Nat.cast_pos.mpr pa.pos)
    (Nat.cast_pos.mpr pb.pos)).mp ((div_le_div_iff_of_pos_right (logpos hn)).mp hab))
  have pm := Nat.minFac_prime (pa.one_lt.trans_le (Nat.le_mul_of_pos_right a pb.pos)).ne'
  have hm : (a*b).minFac = a := by
    have up := Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b)
    rcases pm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pm pa).mp h
    have e := (Nat.prime_dvd_prime_iff_eq pm pb).mp h
    omega
  rw [factor,hm,max_eq_right (div_nonneg zero_le_one (by linarith))]

theorem scale_bounds (hn : threshold ≤ N) {s : ℕ} (hs : s ∈ A101N01.modSet N) :
    0 ≤ scale N s ∧ scale N s ≤ 11/18 := by
  have hu := (info hn (mem_inter.mp hs).1).2.2.1
  refine ⟨mul_nonneg (le_max_left _ _) (B95N20.dp.le.trans hu),?_⟩
  obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp (mem_inter.mp hs).2
  obtain ⟨hp,_,hab,_⟩ := mem_filter.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨ha,hl,hr⟩ := mem_filter.mp ha
  have pa := (mem_filter.mp ha).2
  have pb := (mem_filter.mp (mem_filter.mp hb).1).2
  change size N a ≤ size N b at hab
  have e : size N (a*b) = size N a + size N b := by
    unfold size
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pa.ne_zero) (by exact_mod_cast pb.ne_zero),add_div]
  change scale N (a*b) ≤ _
  rw [scale,factor_eq hn pa pb hr hab,u,e,one_div,inv_mul_le_iff₀ (by linarith)]
  linarith

theorem adjacent_volume (hn : threshold ≤ N) :
    (∑ s ∈ A101N01.modSet N, factor N s * ((1:ℝ)/s)) ≤
      0.0278463875447926035318415723331514282 := by
  have h0 : 0 ≤ f 0.2945 := div_nonneg (add_nonneg
    (log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.28)
    (by norm_num : (0.28:ℝ) ≤ 0.2945) f F h0 (fun _ _ ha hab hb => step ha hab hb)
  have sub : A101N01.modSet N ⊆ (sector N).image prod := inter_subset_right
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (le_max_left _ _) (by positivity))) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (by positivity))) ?_
  refine le_trans ?_ (h.trans integral)
  unfold sector
  rw [sum_filter,sum_product]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha,hl,hu⟩ := mem_filter.mp ha
  let T := (strip N 0.28 0.44).filter fun q =>
    size N a < 0.2945 ∧ size N a ≤ size N q ∧ 2*size N a + size N q ≤ 1
  have ht : T ⊆ strip N (size N a) (1-2*size N a) := by
    intro q hq
    obtain ⟨hq,_,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans (B95N20.reciprocal hn
    ((by norm_num [A95N10.d] : A95N10.d ≤ 0.28).trans hl) (by linarith))
  have hp : 0 < 1-size N a := by linarith
  have hx : 0 < size N a := by linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1/(1-size N a) * (1/(a:ℝ)))).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    simp only [prod]
    split
    next hq' =>
      rw [factor_eq hn (mem_filter.mp ha).2 (mem_filter.mp (mem_filter.mp hq).1).2 hu hq'.2.1]
      simp only [Nat.cast_mul,one_div,mul_inv]
      exact le_of_eq (by ring)
    · exact le_rfl
  · unfold W f
    field_simp

#print axioms adjacent_volume

def price : ℝ := 0.0278463875447926035318415723331514285
def rows (N : ℕ) := ∑ s ∈ A101N01.modSet N, scale N s * count N s
def drift (N : ℕ) := ∑ s ∈ A101N01.modSet N,
  (max (discrepancy N s) 0 - scale N s * discrepancy N s)
def saved (N : ℕ) := drift N + rate N * (price * ((N:ℝ)/log N) - rows N) +
  price * A94N20.densitySave N
def total (N : ℕ) := ∑ x ∈ A101N01.box N, scaled N x

theorem rows_le (hn : threshold ≤ N) : rows N ≤ price * ((N:ℝ)/log N) := by
  have hl := logpos hn
  have hc := sum_le_sum (s:=A101N01.modSet N) fun s hs =>
    mul_le_mul_of_nonneg_left (A95N10.row hn (mem_inter.mp hs).1)
      (show 0 ≤ factor N s from le_max_left _ _)
  simp only [← mul_assoc, mul_comm (factor N _) (1.00000000000000000000000000000000001 * (N:ℝ) / log N)] at hc
  simp only [mul_assoc (1.00000000000000000000000000000000001 * (N:ℝ) / log N), ← mul_sum] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (adjacent_volume hn) (by positivity)).trans ?_)
  rw [mul_div_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [price]) (by positivity)

theorem drift_bound (hn : threshold ≤ N) :
    7/18 * positive N (A101N01.modSet N) ≤ drift N := by
  rw [positive,mul_sum,drift]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hl,hu⟩ := scale_bounds hn hs
  rcases le_total 0 (discrepancy N s) with h|h
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hu h]
  rw [max_eq_right h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hl h]

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N :=
  add_nonneg (add_nonneg ((mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => le_max_right _ _)).trans (drift_bound hn))
    (mul_nonneg (B95N20.rate_nn hn he) (sub_nonneg.mpr (rows_le hn))))
    (mul_nonneg (by norm_num [price]) (A94N20.densitySave_nn hn he))

theorem adjacent_balance (N : ℕ) :
    total N + saved N = price * A94N20.coeff * H N + positive N (A101N01.modSet N) := by
  have hf : ∑ s ∈ A101N01.modSet N, ∑ x ∈ region {s} (A95N10.P N) N, scaled N x =
      total N := by
    simpa [total,A101N01.box] using Clip94.fibers N (A101N01.modSet N) (A95N10.P N)
      (fun _ => True) (scaled N)
  have eq : total N + drift N = rate N * rows N + positive N (A101N01.modSet N) := by
    rw [← hf,drift,rows,positive,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have heq : ∑ x ∈ region {s} (A95N10.P N) N, scaled N x = scale N s * bill N s := by
      rw [bill,mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [scaled,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
      rfl
    rw [heq,discrepancy]
    ring
  have h : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold saved
  linarith only [eq,congrArg (fun z => price * z) h]

/-- The AP discrepancy for the union is charged just once. -/
theorem joint_ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) + total N + (reserve N + saved N) ≤
      (A101N02.rowPrice + price) * A94N20.coeff * H N + H N / 10^241 := by
  have h := common_transfer hn he
  unfold unspent at h
  linarith only [high_balance N,adjacent_balance N,h]

#print axioms joint_ap
#print axioms saved_nn

/-- Both cells use the same minimal prime. Their two complementary
sizes sum to at least 1-x, so the normalized mass is at least one. -/
theorem pair_paid (hn : threshold ≤ N) {t : Triple} (ht : t ∈ good N) :
    1 ≤ ∑ x ∈ pair t, scaled N x := by
  obtain ⟨a,b,c⟩ := t
  have hm := A101N01.switched hn ht
  change a*b*c ∈ B95N20.triples N at hm
  obtain ⟨h,ha,hu⟩ := mem_filter.mp (mem_filter.mp ht).1
  change 0.28 ≤ size N a at ha
  change size N a < 0.2945 at hu
  obtain ⟨hab,hbc,hs⟩ := A101N01.sizes hn h
  obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp h
  change a < b at h₁
  change b < c at h₂
  obtain ⟨pa,hp⟩ := mem_product.mp hp
  obtain ⟨pb,pc⟩ := mem_product.mp hp
  have xa : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,by unfold A95N10.d; linarith,
    by unfold A95N10.top A95N10.d; linarith⟩
  have xb : b ∈ A95N10.P N := mem_filter.mpr ⟨pb,by unfold A95N10.d; linarith,
    by unfold A95N10.top A95N10.d; linarith⟩
  have xc : c ∈ A95N10.P N := mem_filter.mpr ⟨pc,by unfold A95N10.d; linarith,
    by unfold A95N10.top A95N10.d; linarith⟩
  have k₁ := (B95N20.split_one hn hm xa xb xc h₁.ne rfl hs).2
  have k₂ := (B95N20.split_one hn hm xa xc xb (h₁.trans h₂).ne
    (by ring) (by linarith only [hs])).2
  change 1 ≤ ∑ x ∈ ({(a*b,c),(a*c,b)} : Finset (ℕ × ℕ)), scaled N x
  rw [sum_insert (by simp [Ne.symm h₂.ne]),sum_singleton]
  change 1 ≤ factor N (a*b) * term N (a*b,c) + factor N (a*c) * term N (a*c,b)
  rw [factor_eq hn (mem_filter.mp pa).2 (mem_filter.mp pb).2 hu.le hab,
    factor_eq hn (mem_filter.mp pa).2 (mem_filter.mp pc).2 hu.le (hab.trans hbc),
    ← mul_add,one_div,le_inv_mul_iff₀ (by linarith : 0 < 1-size N a)]
  linarith only [hs,k₁,k₂]

def waste (N : ℕ) := total N - (good N).card
def cutback (N : ℕ) := 14.8301887 * (layer N).card - A101N01.cost N
def double (N : ℕ) := (layer N).filter fun t => (A101N17.word (label N t)).length = 2

theorem waste_nn (hn : threshold ≤ N) : 0 ≤ waste N := by
  have h := sum_le_sum (s:=good N) fun _ ht => pair_paid hn ht
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_biUnion (A101N01.pair_disjoint N)] at h
  have hs : (good N).biUnion pair ⊆ A101N01.box N := by
    intro x hx
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hx
    exact (A101N01.project hn ht).1 h
  refine sub_nonneg.mpr (h.trans (sum_le_sum_of_subset_of_nonneg hs ?_))
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact mul_nonneg (le_max_left _ _) (A95N10.nn hn
    (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hs).1,hc⟩,hx⟩))

theorem cutback_lower (hn : threshold ≤ N) :
    3.1698113 * (double N).card ≤ cutback N := by
  have h : ∀ t ∈ layer N, weight (label N t) +
      (if (A101N17.word (label N t)).length = 2 then (3.1698113:ℝ) else 0) ≤ 14.8301887 := by
    intro t ht
    have ht' : t ∈ A101N17.rest N := mem_sdiff.mpr
      ⟨(mem_filter.mp ht).1,disjoint_left.mp (A101N01.disjoint N) ht⟩
    have hc := A101N17.cap hn ht'
    split
    · linarith only [hc.2.1 (by assumption)]
    exact (add_zero _).trans_le hc.1
  have hs := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  unfold cutback double A101N01.cost
  linarith only [hs]

theorem charged (hn : threshold ≤ N) :
    A101N01.cost N + cutback N + 14.8301887 * (waste N + saved N) ≤
      3.303737455220832102064125307851512904 * H N +
      14.8301887 * positive N (A101N01.modSet N) := by
  have h := adjacent_balance N
  unfold price A94N20.coeff A94N20.massCap A94N20.excCap at h
  have hcard : ((layer N).card:ℝ) = ((layer N \ good N).card:ℝ) + (good N).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card (show good N ⊆ layer N from filter_subset _ _)).symm
  unfold cutback waste
  linarith only [h,hcard,A101N01.discarded hn,P13.hpos (above hn)]

/-- The actual high and adjacent debits share one positive-error budget.
The adjacent charge uses less of that budget per modulus. -/
def refund (N : ℕ) :=
  cutback N + 14.8301887 * (waste N + saved N) +
    (17.982 * unspent N - 14.8301887 * positive N (A101N01.modSet N))

theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    3.1698113 * (double N).card + 14.8301887 * (waste N + saved N) +
      3.1518113 * unspent N ≤ refund N := by
  unfold refund
  linarith only [common_transfer hn he,cutback_lower hn]

theorem refund_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N :=
  le_trans (by have := waste_nn hn; have := saved_nn hn he; have := unspent_nn hn he
               positivity) (refund_floor hn he)

theorem both (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ actual N, weight (label N t)) + A101N01.cost N + best N + refund N ≤
      7.745197494279452154063299812349465800443 * H N := by
  unfold refund
  linarith only [high hn he,charged hn]

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + best N + refund N ≤
      Rank101.lower N + 7.745197494279452154063299812349465800443 * H N := by
  rw [A100N02.rank_exact,A101N01.split,Rank101.lower]
  linarith only [both hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (5.333184795260072303587500187650534199557 * H N + Rank101.credits N + refund N -
        A99N13.tailDebt N - Rank101.lower N) / 18 < (D b170 N:ℝ) := by
  unfold Rank101.credits
  linarith only [Rank101.three hn he,rank3 hn he]

theorem available (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (4.995378277961752934872305043751519785309 * H N + Rank101.credits N +
        A101N04.refund N + refund N - Rank101.lower N - Rank101.last N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [margin hn he,Rank101.tail N,A101N04.rank4_refund hn he]

#print axioms refund_nn
#print axioms rank3
#print axioms margin
#print axioms available

/-- A second restriction covers only the excess over the two-label tariff.
The larger of the two modulus primes has to reach the high cutoff. -/
def wide (N s : ℕ) := 0.2945 ≤ size N (s / s.minFac)
def large (N : ℕ) := (A101N01.modSet N).filter (wide N)
def topBox (N : ℕ) := region (large N) (A95N10.P N) N
def expensive (N : ℕ) := (good N).filter fun t => 0.2945 ≤ size N t.2.1

lemma wide_iff (hn : threshold ≤ N) {a b : ℕ} (pa : a.Prime) (pb : b.Prime)
    (hab : size N a ≤ size N b) : wide N (a*b) ↔ 0.2945 ≤ size N b := by
  have le : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp ((log_le_log_iff (Nat.cast_pos.mpr pa.pos)
    (Nat.cast_pos.mpr pb.pos)).mp ((div_le_div_iff_of_pos_right (logpos hn)).mp hab))
  have pm := Nat.minFac_prime (pa.one_lt.trans_le (Nat.le_mul_of_pos_right a pb.pos)).ne'
  have hm : (a*b).minFac = a := by
    have up := Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b)
    rcases pm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pm pa).mp h
    have e := (Nat.prime_dvd_prime_iff_eq pm pb).mp h
    omega
  rw [wide,hm,Nat.mul_div_cancel_left _ pa.pos]

def g (x : ℝ) := 1.992 - 25.5*(x-0.28)
def G (x : ℝ) := 1.992*x - 12.75*(x-0.28)^2

private theorem affine (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    log ((1-2*x)/0.2945) + 1/10^36 ≤ g x * x * (1-x) := by
  have ht := Real.sum_range_sub_log_div_le (x:=291/1469) (by norm_num) 6
  rw [show (1+(291/1469:ℝ))/(1-(291/1469:ℝ)) = 0.44/0.2945 by norm_num] at ht
  norm_num [sum_range_succ] at ht
  have hh : log (0.44/0.2945) ≤ 0.401496 := by
    norm_num
    linarith only [(abs_le.mp ht).2]
  have hp : 0 < 1-2*x := by linarith
  have he := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 0.44))
  rw [log_div hp.ne' (by norm_num)] at he ⊢
  rw [log_div (by norm_num) (by norm_num)] at hh
  have hd : 0 ≤ x-0.28 := by linarith
  have hk := mul_le_mul_of_nonneg_right (by linarith : x-0.28 ≤ 0.0145) hd
  unfold g
  have hc := pow_nonneg hd 3
  ring_nf at hd hk hc hh he ⊢
  linarith only [hd,hk,hc,hh,he]

theorem top_volume (hn : threshold ≤ N) :
    (∑ s ∈ large N, factor N s * ((1:ℝ)/s)) ≤ 0.02620331250001 := by
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.28)
    (by norm_num : (0.28:ℝ) ≤ 0.2945) g G (by norm_num [g]) (by
      intro x y _ hxy _
      unfold g G
      constructor
      · linarith
      · linarith only [sq_nonneg (y-x)])
  let S := (strip N 0.28 0.2945 ×ˢ strip N 0.2945 0.44).filter fun p =>
    2*size N p.1 + size N p.2 ≤ 1
  have sub : large N ⊆ S.image prod := by
    intro s hs
    obtain ⟨h,hw⟩ := mem_filter.mp hs
    obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    obtain ⟨ht,_,hab,hu⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    obtain ⟨hb,_,hb'⟩ := mem_filter.mp hb
    have hm := (wide_iff hn (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp hb).2 hab).mp hw
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,mem_filter.mpr ⟨hb,hm,hb'⟩⟩,hu⟩,rfl⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (le_max_left _ _) (by positivity))) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (by positivity))) ?_
  refine le_trans ?_ (h.trans (by norm_num [g,G,Article169.A94N20.eps]))
  unfold S
  rw [sum_filter,sum_product]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha,hl,hu⟩ := mem_filter.mp ha
  let T := (strip N 0.2945 0.44).filter fun q => 2*size N a + size N q ≤ 1
  have ht : T ⊆ strip N 0.2945 (1-2*size N a) := by
    intro q hq
    obtain ⟨hq,h1⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans ((B95N20.reciprocal hn
    (by norm_num [A95N10.d] : A95N10.d ≤ 0.2945) (by linarith)).trans (affine hl hu))
  have hp : 0 < 1-size N a := by linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1/(1-size N a) * (1/(a:ℝ)))).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    simp only [prod]
    split
    · rw [factor_eq hn (mem_filter.mp ha).2 (mem_filter.mp (mem_filter.mp hq).1).2 hu
        (hu.trans (mem_filter.mp hq).2.1)]
      simp only [Nat.cast_mul,one_div,mul_inv]
      exact le_of_eq (by ring)
    · exact le_rfl
  · unfold W
    field_simp

#print axioms top_volume

def top_price : ℝ := 0.02620331250002
def top_rows (N : ℕ) := ∑ s ∈ large N, scale N s * count N s
def top_drift (N : ℕ) := ∑ s ∈ large N,
  (max (discrepancy N s) 0 - scale N s * discrepancy N s)
def top_saved (N : ℕ) := top_drift N + rate N * (top_price * ((N:ℝ)/log N) - top_rows N) +
  top_price * A94N20.densitySave N
def top_total (N : ℕ) := ∑ x ∈ topBox N, scaled N x

theorem top_rows_le (hn : threshold ≤ N) : top_rows N ≤ top_price * ((N:ℝ)/log N) := by
  have hl := logpos hn
  have hc := sum_le_sum (s:=large N) fun s hs =>
    mul_le_mul_of_nonneg_left (A95N10.row hn (mem_inter.mp (mem_filter.mp hs).1).1)
      (show 0 ≤ factor N s from le_max_left _ _)
  simp only [← mul_assoc, mul_comm (factor N _) (1.00000000000000000000000000000000001 * (N:ℝ) / log N)] at hc
  simp only [mul_assoc (1.00000000000000000000000000000000001 * (N:ℝ) / log N), ← mul_sum] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (top_volume hn) (by positivity)).trans ?_)
  rw [mul_div_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [top_price]) (by positivity)

theorem top_drift_bound (hn : threshold ≤ N) :
    7/18 * positive N (large N) ≤ top_drift N := by
  rw [positive,mul_sum,top_drift]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hl,hu⟩ := scale_bounds hn (mem_filter.mp hs).1
  rcases le_total 0 (discrepancy N s) with h|h
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hu h]
  rw [max_eq_right h]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hl h]

theorem top_saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ top_saved N :=
  add_nonneg (add_nonneg ((mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => le_max_right _ _)).trans (top_drift_bound hn))
    (mul_nonneg (B95N20.rate_nn hn he) (sub_nonneg.mpr (top_rows_le hn))))
    (mul_nonneg (by norm_num [top_price]) (A94N20.densitySave_nn hn he))

theorem top_adjacent_balance (N : ℕ) :
    top_total N + top_saved N = top_price * A94N20.coeff * H N + positive N (large N) := by
  have hf : ∑ s ∈ large N, ∑ x ∈ region {s} (A95N10.P N) N, scaled N x =
      top_total N := by
    simpa [top_total,topBox] using Clip94.fibers N (large N) (A95N10.P N)
      (fun _ => True) (scaled N)
  have eq : top_total N + top_drift N = rate N * top_rows N + positive N (large N) := by
    rw [← hf,top_drift,top_rows,positive,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have heq : ∑ x ∈ region {s} (A95N10.P N) N, scaled N x = scale N s * bill N s := by
      rw [bill,mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [scaled,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
      rfl
    rw [heq,discrepancy]
    ring
  have h : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold top_saved
  linarith only [eq,congrArg (fun z => top_price * z) h]

lemma top_good (hn : threshold ≤ N) :
    ((expensive N).card:ℝ) ≤ top_total N := by
  have hs : (expensive N).biUnion pair ⊆ topBox N := by
    intro x hx
    obtain ⟨⟨a,b,c⟩,ht,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hg,hb⟩ := mem_filter.mp ht
    obtain ⟨hm,hl⟩ := mem_filter.mp ((A101N01.project hn hg).1 hx)
    obtain ⟨hs,hc⟩ := mem_product.mp hm
    have h := (mem_filter.mp (mem_filter.mp hg).1).1
    obtain ⟨hab,hbc,_⟩ := A101N01.sizes hn h
    obtain ⟨pa,hp⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨pb,pc⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,?_⟩,hc⟩,hl⟩
    change 0.2945 ≤ size N b at hb
    rcases mem_insert.mp hx with rfl|hx
    · exact (wide_iff hn (mem_filter.mp pa).2 (mem_filter.mp pb).2 hab).mpr hb
    rw [mem_singleton.mp hx]
    exact (wide_iff hn (mem_filter.mp pa).2 (mem_filter.mp pc).2 (hab.trans hbc)).mpr (hb.trans hbc)
  have h := sum_le_sum (s:=expensive N) fun _ ht => pair_paid hn (mem_filter.mp ht).1
  have hd : (↑(expensive N) : Set Triple).PairwiseDisjoint pair :=
    fun _ hx _ hy he => A101N01.pair_disjoint N (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_biUnion hd] at h
  refine h.trans (sum_le_sum_of_subset_of_nonneg hs ?_)
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact mul_nonneg (le_max_left _ _) (A95N10.nn hn
    (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_filter.mp hs).1).1,hc⟩,hx⟩))

lemma partial_bill (hn : threshold ≤ N) :
    A101N01.cost N ≤ 11.6603774 * (good N).card + 3.1698113 * (expensive N).card +
      14.8301887 * (H N / 10^150) := by
  have h : ∀ t ∈ good N, weight (label N t) ≤
      11.6603774 + (if 0.2945 ≤ size N t.2.1 then (3.1698113:ℝ) else 0) := by
    rintro ⟨a,b,c⟩ ht
    have hl := (mem_filter.mp ht).1
    obtain ⟨hm,_,hu⟩ := mem_filter.mp hl
    split
    · linarith only [A101N01.tariff hn hl]
    next h =>
      have ha := A101N17.below (show size N a < 0.2945 from hu)
      have hb := A101N17.below (show size N b < 0.2945 from lt_of_not_ge h)
      have hr : (a,b,c) ∈ A101N17.rest N :=
        mem_sdiff.mpr ⟨hm,disjoint_left.mp (A101N01.disjoint N) hl⟩
      have hx := A100N14.support hn (A101N17.rank_mem hm)
      rw [A101N17.low_eq hm] at hx
      rw [add_zero]
      apply (A101N17.cap hn hr).2.1
      apply le_antisymm hx
      change 2 ≤ (([Tables.level N a,Tables.level N b,Tables.level N c].insertionSort
        (· ≤ ·)).filter (· < 16)).length
      rw [((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq]
      simp [ha,hb]
  have hg := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hg
  have hd := sum_le_sum (s:=layer N \ good N) fun _ ht => A101N01.tariff hn (mem_sdiff.mp ht).1
  rw [sum_const,nsmul_eq_mul] at hd
  unfold A101N01.cost expensive
  rw [← sum_sdiff (show good N ⊆ layer N from filter_subset _ _)]
  linarith only [hg,hd,A101N01.discarded hn]

#print axioms top_good
#print axioms partial_bill

def bonus (N : ℕ) := 11.6603774 * (saved N + waste N) +
    3.1698113 * top_saved N + 3.1518113 * unspent N

theorem bonus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ bonus N := by
  unfold bonus
  linarith only [saved_nn hn he,waste_nn hn,top_saved_nn hn he,unspent_nn hn he]

theorem sharp_rank3 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 + best N + bonus N ≤
      Rank101.lower N + 7.703531591538620051999174504497952896443 * H N := by
  have hp : positive N (large N) ≤ unspent N :=
    (sum_le_sum_of_subset_of_nonneg (show large N ⊆ A101N01.modSet N from filter_subset _ _)
      (fun _ _ _ => le_max_right _ _)).trans (common_transfer hn he)
  have h := adjacent_balance N
  have ht := top_adjacent_balance N
  unfold price A94N20.coeff A94N20.massCap A94N20.excCap at h
  unfold top_price A94N20.coeff A94N20.massCap A94N20.excCap at ht
  rw [A100N02.rank_exact,A101N01.split,Rank101.lower]
  unfold bonus waste
  linarith only [high hn he,partial_bill hn,top_good hn,h,ht,hp,common_transfer hn he,P13.hpos (above hn)]

#print axioms sharp_rank3
#print axioms bonus_nn
end Article169.A102N02
