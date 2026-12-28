import Square94
import A94N20

/-! Switch all three choices of final prime with a logarithmic weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A95N10
open Finset Real
open V04 (size)
open C86N05 (strip W rem)
open A88N05 (region partners PrimeBand)
open A90N09.Joint (payment weight cutPrimes)
open Square94 (part)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
open private Article169.A93N12.prime_count from A93N12
variable {N a b c m : ℕ}
def d : ℝ := 0.16666666666666666666
def top : ℝ := 1-2*d
def P (N : ℕ) := strip N d top
def pairs (N : ℕ) := (P N ×ˢ P N).filter fun x ↦
  x.1 ≠ x.2 ∧ size N x.1 + size N x.2 ≤ 1-d
def prod (x : ℕ × ℕ) := x.1*x.2
def S (N : ℕ) := (pairs N).image prod

theorem logpos (hn : threshold ≤ N) : 0 < log N :=
  log_pos (by exact_mod_cast above hn)

theorem reciprocal (hn : threshold ≤ N) {t : ℝ} (ht : d ≤ t) :
    (∑ p ∈ strip N d t, (1:ℝ)/p) ≤ log (t/d) + 1/10^36 := by
  have hd : 0 < d := by norm_num [d]
  have h := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht
    (fun x ↦ 1/x) log (by have := hd.trans_le ht; positivity) (by
      intro u v hu huv _
      have up := hd.trans_le hu
      have vp := up.trans_le huv
      refine ⟨one_div_le_one_div_of_le up huv,?_⟩
      have hh := log_le_sub_one_of_pos (div_pos up vp)
      rw [log_div up.ne' vp.ne'] at hh
      rw [mul_one_div,sub_div,div_self vp.ne']
      linarith only [hh])
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans ?_)
  · intro p hp
    have hx := hd.trans_le (mem_filter.mp hp).2.1
    unfold W
    field_simp
  · rw [log_div (hd.trans_le ht).ne' hd.ne']
    exact add_le_add le_rfl (by norm_num [Article169.A94N20.eps,d])

def C : ℝ := 1.688
def K : ℝ := 2.1

theorem log_quad {z : ℝ} (hp : 0 < z) (hu : z ≤ 1.5) :
    log z ≤ z-1-0.2*(z-1)^2 := by
  have h := log_le_sub_one_of_pos (show 0 < z / ((1+z)/2) by positivity)
  rw [log_div hp.ne' (by positivity)] at h
  have h' := log_le_sub_one_of_pos (show 0 < (1+z)/2 by positivity)
  have ht : z / ((1+z)/2) - 1 + ((1+z)/2 - 1) ≤ z-1-0.2*(z-1)^2 := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (z-1))]
  linarith only [h,h',ht]

theorem tangent {x : ℝ} (ha : d ≤ x) (hx : x ≤ top) :
    log ((1-d-x)/d) + 1/10^36 ≤ C-(1.47+0.882*x)*x := by
  have hp : 0 < 1-d-x := by unfold top d at *; linarith
  have hd : 0 < d := by norm_num [d]
  have h := log_quad (show 0 < K*(1-d-x) by unfold K; positivity) (by unfold K; unfold d at *; linarith only [ha])
  have hl : log (1/(K*d)) ≤ 1.0501 := by
    have h0 := Real.sum_range_sub_log_div_le (x:=(1-K*d)/(1+K*d)) (by norm_num [K,d]) 8
    norm_num [sum_range_succ,K,d] at h0 ⊢
    linarith only [(abs_le.mp h0).2]
  rw [show (1-d-x)/d = K*(1-d-x)*(1/(K*d)) by unfold K; field_simp,
      log_mul (by unfold K; positivity) (by unfold K; positivity)]
  unfold top at hx
  unfold C K d at *
  linarith only [h,hl,ha,hx]

theorem double_sum (hn : threshold ≤ N) :
    (∑ x ∈ pairs N, (1:ℝ)/prod x) ≤ 1.422 := by
  have hd : 0 < d := by norm_num [d]
  have ht : d ≤ top := by norm_num [top,d]
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht
    (fun x ↦ C/x-(1.47+0.882*x)) (fun x ↦ C*log x - 1.47*x - 0.441*x^2) (by norm_num [C,top,d]) (by
      intro u v hu huv _
      have up := hd.trans_le hu
      have vp := up.trans_le huv
      refine ⟨sub_le_sub (div_le_div_of_nonneg_left (by norm_num [C]) up huv) (by linarith only [huv]),?_⟩
      have hh := log_le_sub_one_of_pos (div_pos up vp)
      rw [log_div up.ne' vp.ne'] at hh
      rw [mul_sub,← mul_div_assoc,mul_comm (v-u) C,mul_div_assoc,sub_div,div_self vp.ne']
      unfold C
      linarith only [hh,sq_nonneg (v-u)])
  have hlog : log top - log d ≤ 1.3864 := by
    rw [← log_div (hd.trans_le ht).ne' hd.ne']
    have h := Real.sum_range_sub_log_div_le (x:=(top-d)/(top+d)) (by norm_num [top,d]) 10
    norm_num [sum_range_succ,top,d] at h ⊢
    linarith only [(abs_le.mp h).2]
  refine le_trans ?_ (hf.trans ?_)
  · unfold pairs
    rw [sum_filter,sum_product]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    have hv : d ≤ 1-d-size N p := by unfold top at hb; linarith
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
    have hsz := hd.trans_le ha
    let R := (P N).filter fun q ↦ p ≠ q ∧ size N p + size N q ≤ 1-d
    have hr : R ⊆ strip N d (1-d-size N p) := by
      intro q hq
      obtain ⟨hq,_,hu⟩ := mem_filter.mp hq
      obtain ⟨hq,hl,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hl,by linarith⟩
    have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (1:ℝ)/q) hr
      (fun _ _ _ ↦ by positivity)).trans ((reciprocal hn hv).trans (tangent ha hb))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
    · rw [mul_sum]
      unfold R
      rw [sum_filter]
      refine sum_le_sum fun q _ ↦ ?_
      simp only [prod,Nat.cast_mul,one_div,mul_inv]
      exact le_rfl
    · unfold W
      field_simp
  · unfold C
    have he : Article169.A94N20.eps * (1.688/d-(1.47+0.882*d)) ≤ 1/10^35 :=
      by norm_num [Article169.A94N20.eps,d]
    linarith only [hlog,he,show top - d ≥ 0.5 by norm_num [top,d],
      show top^2-d^2 ≥ 5/12 by norm_num [top,d]]

#print axioms double_sum

theorem half (hn : threshold ≤ N) : (∑ s ∈ S N, (1:ℝ)/s) ≤ 0.711 := by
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

theorem pinfo (hn : threshold ≤ N) (ha : a ∈ P N) :
    a.Prime ∧ Product85.w N < a ∧ ∀ q, weight N q ≠ 0 → a.Coprime q := by
  obtain ⟨ha,h,_⟩ := mem_filter.mp ha
  have hp := (mem_filter.mp ha).2
  exact ⟨hp,A90N09.Joint.Flex.eligible hn hp ((le_div_iff₀ (logpos hn)).mp h)⟩

theorem pband (hn : threshold ≤ N) : PrimeBand (P N) N := by
  have hl := logpos hn
  constructor
  · intro r hr
    obtain ⟨hr,h,_⟩ := mem_filter.mp hr
    exact ⟨(mem_filter.mp hr).2,(mem_range.mp (mem_filter.mp hr).1).le,
      (mul_le_mul_of_nonneg_right (by norm_num [d] : (0.166633:ℝ) ≤ d) hl.le).trans
        ((le_div_iff₀ hl).mp h)⟩
  intro r hr s hs t ht hrt hts
  have pr := (pinfo hn hr).1
  obtain ⟨_,h,_⟩ := mem_filter.mp hr
  obtain ⟨hs,_,k⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (hts.trans_lt (mem_range.mp (mem_filter.mp hs).1)),ht⟩,
    h.trans (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pr.pos)
      (Nat.cast_le.mpr hrt)) hl.le),
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ht.pos)
      (Nat.cast_le.mpr hts)) hl.le).trans k⟩

def u (N s : ℕ) := 1-size N s

theorem info (hn : threshold ≤ N) (h : m ∈ S N) :
    m ∈ Ioc (Product85.w N) N ∧ (∀ q, weight N q ≠ 0 → m.Coprime q) ∧
    d ≤ u N m ∧ u N m ≤ 1 := by
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hy,_,hu⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hy
  obtain ⟨pa,hw,ca⟩ := pinfo hn ha
  obtain ⟨pb,_,cb⟩ := pinfo hn hb
  change size N a + size N b ≤ _ at hu
  have hs : size N (a*b) ≤ 1-d := by
    unfold size at hu ⊢
    rwa [Nat.cast_mul,log_mul (by exact_mod_cast pa.ne_zero) (by exact_mod_cast pb.ne_zero),add_div]
  have hv : a*b ≤ N := by
    have hl := logpos hn
    have hp := Nat.mul_pos pa.pos pb.pos
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff (Nat.cast_pos.mpr hp) (by exact_mod_cast (show N > 0 by have := above hn; omega))]
    linarith only [(div_le_iff₀ hl).mp hs,mul_nonneg (by norm_num [d] : 0 ≤ d) hl.le]
  refine ⟨mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_right a pb.pos),hv⟩,
    fun q hq ↦ (ca q hq).mul_left (cb q hq),?_,?_⟩
  · change d ≤ 1-size N (a*b)
    linarith only [hs]
  exact sub_le_self _ (div_nonneg (log_natCast_nonneg _) (logpos hn).le)

def count (N s : ℕ) : ℝ := (region {s} (P N) N).card
def bill (N s : ℕ) := ∑ x ∈ region {s} (P N) N, payment N (weight N) x

theorem row (hn : threshold ≤ N) (h : m ∈ S N) :
    u N m * count N m ≤
      (1.00000000000000000000000000000000001 * (N:ℝ) / log N) * (1/m:ℝ) := by
  have hl := logpos hn
  obtain ⟨hm,_,hu,_⟩ := info hn h
  have hm0 := Nat.cast_pos (α:=ℝ) |>.mpr (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1)
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have e : log ((N:ℝ)/m) = u N m * log N := by
    rw [log_div hN.ne' hm0.ne',u,size,sub_mul,one_mul,div_mul_cancel₀ _ hl.ne']
  have ht : 10^38 ≤ log ((N:ℝ)/m) := by
    rw [e]
    unfold d at hu
    linarith only [Grid80.tall hn,mul_le_mul_of_nonneg_right hu hl.le]
  have hp := Article169.A93N12.prime_count
    (by linarith only [ht,log_le_sub_one_of_pos (div_pos hN hm0)]) ht
    (partners (P N) N m) (by
      intro t ht
      obtain ⟨ht,hb⟩ := mem_filter.mp ht
      refine ⟨(pinfo hn ht).1,(le_div_iff₀ hm0).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hb)
  have hh : region {m} (P N) N = ({m} : Finset ℕ) ×ˢ partners (P N) N m := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [count,hh,card_product,card_singleton,one_mul]
  rw [e] at hp
  refine le_trans ?_ (le_of_eq (show 1.00000000000000000000000000000000001 *
    ((N:ℝ)/m) / log N = _ by ring))
  rw [le_div_iff₀ hl]
  linarith only [hp]

#print axioms half
#print axioms row

theorem transfer (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ} (hs : T ⊆ S N) :
    (∑ s ∈ T, (bill N s - A90N09.rate N * count N s)) ≤ H N / 10^241 := by
  have hr : T ⊆ Ioc (Product85.w N) N := fun _ h ↦ (info hn (hs h)).1
  have hc : A90N09.Joint.Flex.Compatible T (P N) N := fun q hq ↦
    ⟨fun _ h ↦ (info hn (hs h)).2.1 q hq,fun _ h ↦ (pinfo hn h).2.2 q hq⟩
  have h₁ : ∑ s ∈ T, bill N s = ∑ x ∈ region T (P N) N, payment N (weight N) x := by
    simpa [bill] using Clip94.fibers N T (P N) (fun _ ↦ True) (payment N (weight N))
  have h₂ : ∑ s ∈ T, count N s = ((region T (P N) N).card:ℝ) := by
    simpa [count] using Clip94.fibers N T (P N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [sum_sub_distrib,← mul_sum,h₁,h₂,sub_le_iff_le_add',add_comm]
  have h := A90N09.Joint.Flex.switched T (P N) hn he (pband hn) hr hc
  linarith only [h,mul_le_mul_of_nonneg_right
    (A90N09.rate_le N) (Nat.cast_nonneg (α:=ℝ) (region T (P N) N).card)]

def term (N : ℕ) (x : ℕ × ℕ) := u N x.1 * payment N (weight N) x

theorem reindex (N : ℕ) :
    (∑ x ∈ region (S N) (P N) N, term N x) = ∑ s ∈ S N, u N s * bill N s := by
  have h : ∑ s ∈ S N, ∑ x ∈ region {s} (P N) N, term N x =
      ∑ x ∈ region (S N) (P N) N, term N x := by
    simpa using Clip94.fibers N (S N) (P N) (fun _ ↦ True) (term N)
  rw [← h]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [bill,mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (S N) (P N) N, term N x) ≤
      A90N09.rate N * (∑ s ∈ S N, u N s * count N s) + H N / 10^241 := by
  let f (s : ℕ) := bill N s - A90N09.rate N * count N s
  let T := (S N).filter fun s ↦ 0 ≤ f s
  have h : (∑ s ∈ S N, u N s * f s) ≤ ∑ s ∈ T, f s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨_,_,hu,hv⟩ := info hn hs
    split
    · rename_i hp
      exact mul_le_of_le_one_left hp hv
    · rename_i hp
      exact mul_nonpos_of_nonneg_of_nonpos ((by norm_num [d] : 0 ≤ d).trans hu)
        (le_of_not_ge hp)
  have hh := h.trans (transfer hn he (filter_subset _ _))
  unfold f at hh
  simp only [mul_sub,mul_left_comm (u N _) (A90N09.rate N),sum_sub_distrib,← mul_sum] at hh
  rw [reindex]
  linarith only [hh]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (S N) (P N) N, term N x) ≤ 5.68800000000000002 * H N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=S N) fun _ hs ↦ row hn hs
  rw [← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (half hn) (by positivity))) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (1.00000000000000000000000000000000001 * (N:ℝ) /
      log N * 0.711) = 8.000000000000000016 * 1.00000000000000000000000000000000001 *
        0.711 * H N by unfold A90N09.rate H; ring] at hh
  linarith only [hh,weighted hn he,P13.hpos (above hn)]

#print axioms cost

theorem complement (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ Distinct94.W N ∪ Distinct94.T N) :
    ∀ t ∈ cutPrimes N, ¬ t ∣ x.1*x.2 := by
  have hx' : x ∈ region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hx with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx').1
  intro t ht hd
  have pr := Sift.is_prime N _ t ht
  have block {r : ℕ} (h : r ∈ Annulus94.support N) : ¬ t ∣ r := by
    intro hv
    obtain ⟨_,hr,hu⟩ := mem_filter.mp h
    have e := (Nat.prime_dvd_prime_iff_eq pr hr).mp hv
    have hlog := log_lt_log (rpow_pos_of_pos
      (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)) _) hu
    rw [log_rpow (zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn))] at hlog
    have hsmall := (div_lt_iff₀ (logpos hn)).mp (mem_filter.mp ht).2.1
    rw [e] at hsmall
    linarith only [hlog,hsmall,logpos hn]
  exact (pr.dvd_mul.mp hd).elim (block ha) (block hb)

theorem clean (hn : threshold ≤ N) (hm : m ∈ part N 3) :
    1 < m ∧ m < N ∧ ∀ t ∈ cutPrimes N, ¬ t ∣ N-m := by
  obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1
  obtain ⟨hl,_,hx⟩ := Distinct94.shape hn ha
  refine ⟨(hx.resolve_left hp).1,hl,?_⟩
  obtain ⟨x,hmem,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨_,_,_,_,_,hu,e,_⟩ := Distinct94.ordered hn hmem
  unfold rem
  rw [Nat.sub_sub_self (e.trans_le hu)]
  exact complement hn hmem

#print axioms clean

def cells (N m : ℕ) := (region (S N) (P N) N).filter fun x ↦ prod x = m

theorem nn (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ region (S N) (P N) N) :
    0 ≤ term N x := by
  have hu := (info hn (mem_product.mp (mem_filter.mp hx).1).1).2.2.1
  refine mul_nonneg ((by norm_num [d] : 0 ≤ d).trans hu) (le_trans ?_
    (A90N09.Joint.Flex.dominates _ _ hn hx))
  unfold siftInd
  split <;> norm_num

theorem split_one (hn : threshold ≤ N) (hm : m ∈ part N 3)
    (ha : a ∈ P N) (hb : b ∈ P N) (hc : c ∈ P N) (hab : a ≠ b)
    (e : a*b*c = m) (hs : size N a + size N b + size N c ≤ 1) :
    (a*b,c) ∈ cells N m ∧ size N c ≤ term N (a*b,c) := by
  have he : a*b ∈ S N := mem_image.mpr ⟨(a,b),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,hb⟩,hab,show size N a + size N b ≤ 1-d by
      linarith only [hs,(mem_filter.mp hc).2.1]⟩,rfl⟩
  have hr : (a*b,c) ∈ region (S N) (P N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨he,hc⟩,e.trans_le (clean hn hm).2.1.le⟩
  have hp : 1 ≤ payment N (weight N) (a*b,c) := by
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn hr)
    change 1 ≤ siftInd (cutPrimes N) (N-a*b*c)
    rw [e,siftInd,ite_eq_left (clean hn hm).2.2]
  have hu : size N c ≤ u N (a*b) := by
    have pa := (pinfo hn ha).1
    have pb := (pinfo hn hb).1
    unfold u size
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pa.ne_zero) (by exact_mod_cast pb.ne_zero),add_div]
    unfold size at hs
    linarith only [hs]
  exact ⟨mem_filter.mpr ⟨hr,e⟩,hu.trans (le_mul_of_one_le_right
    ((by norm_num [d] : 0 ≤ d).trans (info hn he).2.2.1) hp)⟩

theorem charge (hn : threshold ≤ N) (hm : m ∈ part N 3) :
    size N m ≤ ∑ x ∈ cells N m, term N x := by
  obtain ⟨h0,hl,_⟩ := clean hn hm
  obtain ⟨hr,h3⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  have hz := ((Distinct94.shape hn ha).2.2.resolve_left hp).2.2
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
  have ha' : a ∈ P N := mem_filter.mpr ⟨pa,xa,by unfold top; linarith only [hu,xb,xc]⟩
  have hb' : b ∈ P N := mem_filter.mpr ⟨pb,xb,by unfold top; linarith only [hu,xa,xc]⟩
  have hc' : c ∈ P N := mem_filter.mpr ⟨pc,xc,by unfold top; linarith only [hu,xa,xb]⟩
  obtain ⟨h₁,k₁⟩ := split_one hn hm ha' hb' hc' hab he hu
  obtain ⟨h₂,k₂⟩ := split_one hn hm ha' hc' hb' hac
    (by rw [← he]; ring) (by linarith only [hu])
  obtain ⟨h₃,k₃⟩ := split_one hn hm hb' hc' ha' hbc
    (by rw [← he]; ring) (by linarith only [hu])
  have hsub : {(a*b,c),(a*c,b),(b*c,a)} ⊆ cells N m :=
    insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ h _ ↦ nn hn (mem_filter.mp h).1))
  rw [sum_insert (by simp [Ne.symm hac,Ne.symm hbc]),
    sum_insert (by simp [Ne.symm hab]),sum_singleton]
  linarith only [eq,k₁,k₂,k₃]

#print axioms charge

/-- Retain the actual weighted excess outside the three representations per m. -/
def used (N : ℕ) := (part N 3).biUnion (cells N)
def refund (N : ℕ) :=
  ∑ x ∈ region (S N) (P N) N \ used N, term N x

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  sum_nonneg fun _ h ↦ nn hn (mem_sdiff.mp h).1

theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ part N 3, size N m) + refund N ≤ 5.68800000000000002 * H N := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : used N ⊆ region (S N) (P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := sum_le_sum (s:=part N 3) fun _ hm ↦ charge hn hm
  rw [← sum_biUnion hd] at h
  refine le_trans (add_le_add h le_rfl) (le_trans (le_of_eq ?_) (cost hn he))
  rw [add_comm]
  exact sum_sdiff hs

def tiny (N : ℕ) := (part N 3).filter fun (m : ℕ) ↦ (m:ℝ) ≤ Sector.tiny N

theorem small (hn : threshold ≤ N) : ((tiny N).card:ℝ) ≤ H N / 10^150 := by
  have hs : tiny N ⊆ Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro m h
    obtain ⟨hm,h⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(clean hn hm).1.le,Nat.le_floor h⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  exact (Nat.cast_le.mpr hc).trans ((Nat.floor_le ht).trans (Sector.tiny_bound hn))

theorem lower (hn : threshold ≤ N) :
    (1-1/10^236) * ((part N 3).card:ℝ) ≤
      (∑ m ∈ part N 3, size N m) + H N / 10^150 := by
  refine le_trans ?_ (add_le_add le_rfl (small hn))
  rw [tiny,← sum_boole,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m _ ↦ ?_
  split
  · linarith only [show 0 ≤ size N m from div_nonneg (log_natCast_nonneg _) (logpos hn).le]
  rename_i h
  rw [add_zero,size,le_div_iff₀ (logpos hn)]
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    have := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
    positivity
  exact (D89N06.tiny_log_fine hn).trans (log_le_log ht (le_of_not_ge h))

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + refund N < 5.688000000000000021 * H N := by
  linarith only [lower hn,collect hn he,refund_nn hn,P13.hpos (above hn)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((Square94.part N 3).card:ℝ) < 5.688000000000000021 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  linarith only [upper hn he,refund_nn hn]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 1.2587736735346388651498 * H N +
      Composite94.credit N / 2 + refund N <
    (D b170 N:ℝ) + ∑ k ∈ (Icc 2 6).erase 3, ((part N k).card:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,← add_sum_erase _ _ (show 3 ∈ Icc (2:ℕ) 6 by decide)] at h
  unfold Square94.limit at h
  linarith only [h,upper hn he]

#print axioms collect
#print axioms upper
#print axioms explicit
#print axioms margin
end Article169.A95N10
