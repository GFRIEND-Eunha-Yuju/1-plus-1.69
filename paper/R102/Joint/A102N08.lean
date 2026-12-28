import B95N01
import A101N08
import A101N11
import Dual101
import B95N02
import A95N01

/-! A moving least-factor cutoff for the actual centered debit.
The dilation below preserves the logarithmic ratio in the triple switch. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A102N08
open Real Finset
open V04 (size)
open C86N05 (strip rem)
open A95N10 (prod logpos)
open Centered100 (credit score debit kept)
open Annulus94 (small tall)
open Square94 (part)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
open private Article169.B95N02.log_eq from B95N02
variable {N m : ℕ} {a : ℝ}

def k (a : ℝ) := 0.7055 / (1-a)
def f (a x : ℝ) := k a * High100.f (k a * x)
def F (a x : ℝ) := High100.F (k a * x)
def integral (a : ℝ) :=
  F a ((1-a)/2) - F a a + Article169.A94N20.eps * f a a

lemma dilate (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    0 < k a ∧ 1 ≤ k a ∧ k a * ((1-a)/2) = 0.35275 := by
  have hp : 0 < 1-a := by linarith
  unfold k
  refine ⟨by positivity,(le_div_iff₀ hp).mpr (by linarith),?_⟩
  field_simp
  ring

lemma envelope (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) {x : ℝ}
    (hl : a ≤ x) (hu : x ≤ (1-a)/2) :
    log ((1-a-x)/x) + 1/10^36 ≤ x * f a x := by
  obtain ⟨hk,hk1,he⟩ := dilate ha hb
  have hx : 0 < x := by linarith
  have hl' := ha.trans (hl.trans (le_mul_of_one_le_left hx.le hk1))
  have hu' := (mul_le_mul_of_nonneg_left hu hk.le).trans_eq he
  have h := High100.slope hl' hu'
  rw [show (0.7055-k a*x)/(k a*x) = (1-a-x)/x by
    rw [div_eq_div_iff (mul_pos hk hx).ne' hx.ne']
    linarith only [congrArg (fun z : ℝ ↦ z*x) he]] at h
  unfold f
  linarith only [h]

lemma decreasing (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) {x y : ℝ}
    (hxy : x ≤ y) (hy : y ≤ (1-a)/2) :
    f a y ≤ f a x ∧ (y-x)*f a y ≤ F a y - F a x := by
  obtain ⟨hk,_,he⟩ := dilate ha hb
  obtain ⟨h1,h2⟩ := High100.decreasing (mul_le_mul_of_nonneg_left hxy hk.le)
    ((mul_le_mul_of_nonneg_left hy hk.le).trans_eq he)
  refine ⟨mul_le_mul_of_nonneg_left h1 hk.le,?_⟩
  unfold f F
  linarith only [h2]

def mods (N : ℕ) (a : ℝ) := (A95N10.S N).filter fun s ↦
  (∀ p : ℕ, p.Prime → p ∣ s → a ≤ size N p) ∧ size N s ≤ 1-a

def triangle (N : ℕ) (a : ℝ) :=
  ((strip N a ((1-a)/2)) ×ˢ (strip N a (1-2*a))).filter fun x ↦
    size N x.1 ≤ size N x.2 ∧ size N x.1 + size N x.2 ≤ 1-a

lemma cover (N : ℕ) (a : ℝ) : mods N a ⊆ (triangle N a).image prod := by
  intro s hs
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hs
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp (B95N20.cover N hs)
  obtain ⟨hpq,hle,_⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have pp := (mem_filter.mp hp).1
  have pq := (mem_filter.mp hq).1
  have pr := (mem_filter.mp pp).2
  have qr := (mem_filter.mp pq).2
  have hp' := hl p pr (dvd_mul_right p q)
  have hq' := hl q qr (dvd_mul_left q p)
  change size N p ≤ size N q at hle
  have eq : size N (prod (p,q)) = size N p + size N q := by
    change log ((↑(p*q):ℝ)) / log N = _
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast qr.ne_zero),add_div]
    rfl
  rw [eq] at hu
  exact mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨pp,hp',by linarith⟩,mem_filter.mpr ⟨pq,hq',by linarith⟩⟩,hle,hu⟩,rfl⟩

theorem volume (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    (∑ s ∈ mods N a, (1:ℝ)/s) ≤ integral a := by
  have h0 : 0 ≤ f a ((1-a)/2) := by
    obtain ⟨hk,_,he⟩ := dilate ha hb
    rw [f,he]
    exact mul_nonneg hk.le (by norm_num [High100.f])
  have h := Article169.A94N20.fall hn (by linarith : (0.087:ℝ) ≤ a)
    (by linarith : a ≤ (1-a)/2) (f a) (F a) h0 (fun _ _ _ hxy hy ↦ decreasing ha hb hxy hy)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (cover N a) (fun _ _ _ ↦ by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ ↦ by positivity)) ?_
  refine le_trans ?_ h
  unfold triangle
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hp
  let T := (strip N a (1-2*a)).filter fun q ↦
    size N p ≤ size N q ∧ size N p + size N q ≤ 1-a
  have ht : T ⊆ strip N (size N p) (1-a-size N p) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (1:ℝ)/q) ht
    (fun _ _ _ ↦ by positivity)).trans ((B95N20.reciprocal hn
    ((by norm_num [A95N10.d] : A95N10.d ≤ 0.2945).trans (ha.trans hl)) (by linarith)).trans
      (envelope ha hb hl hu))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q _ ↦ ?_
    simp [prod,one_div,mul_comm]
  unfold C86N05.W
  ring


def triple (N : ℕ) (a : ℝ) := (part N 3).filter fun m ↦ a ≤ size N m.minFac
def mark (N : ℕ) (a : ℝ) (m : ℕ) : ℝ := if m ∈ triple N a then 1 else 0
def projection (N : ℕ) (a : ℝ) := Dual101.ceiling N (mark N a)
def returned (N : ℕ) (a : ℝ) := Dual101.refund N (triple N a) (mark N a)

lemma marks (N : ℕ) (a : ℝ) (m : ℕ) : mark N a m ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split <;> norm_num

lemma least_le (hn : threshold ≤ N) {p : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    size N m.minFac ≤ size N p := by
  exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
    (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hd))) (logpos hn).le

lemma projected_mod (hn : threshold ≤ N) {s : ℕ} (hs : s ∈ A95N10.S N)
    (h : 0 < projection N a s) : s ∈ mods N a := by
  by_contra hnmem
  apply (not_le.mpr h)
  refine Dual101.least.mpr ⟨le_rfl,?_⟩
  rintro ⟨p,q⟩ hx
  obtain ⟨hpq,hm⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  change p * q ≤ N at hm
  change p ∈ ({s} : Finset ℕ) at hp
  obtain rfl : p = s := mem_singleton.mp hp
  change mark N a (p*q) ≤ 0
  rw [mark]
  split
  · rename_i ht
    exfalso
    apply hnmem
    have low := (mem_filter.mp ht).2
    have pr := (A95N10.pinfo hn hq).1
    have hl : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (A95N10.info hn hs).1).1
    have hsum : size N p + size N q ≤ 1 := by
      unfold size
      rw [← add_div,← log_mul (by exact_mod_cast hl.ne') (by exact_mod_cast pr.ne_zero),
        ← Nat.cast_mul,div_le_iff₀ (logpos hn),one_mul]
      exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hl pr.pos)) (Nat.cast_le.mpr hm)
    refine mem_filter.mpr ⟨hs,fun t ht hd ↦ low.trans
      (least_le hn ht (dvd_mul_of_dvd_left hd q)),?_⟩
    linarith only [hsum,low.trans (least_le hn pr (dvd_mul_left q p))]
  exact le_rfl

theorem projected_volume (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    Density101.volume N (projection N a) ≤ integral a := by
  refine le_trans ?_ (volume hn ha hb)
  unfold Density101.volume mods
  rw [sum_filter]
  refine sum_le_sum fun s hs ↦ ?_
  have h : projection N a s ≤ 1 :=
    (Dual101.bounds zero_le_one (fun m ↦ (marks N a m).2) s).2
  split
  · exact mul_le_of_le_one_left (by positivity) h
  rename_i hneg
  exact mul_nonpos_of_nonpos_of_nonneg
    (le_of_not_gt fun hv ↦ hneg (mem_filter.mp (projected_mod hn hs hv)).2) (by positivity)

def triplePrice (a : ℝ) := Density101.priceFactor * integral a + 1/10^241

theorem returned_nn (hn : threshold ≤ N) (he : Even N) (a : ℝ) : 0 ≤ returned N a :=
  Dual101.refund_nn hn he ((filter_subset _ _).trans (B95N20.inside hn))
    zero_le_one (marks N a)

theorem triple_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    ((triple N a).card:ℝ) + returned N a ≤ triplePrice a * H N := by
  have h := Dual101.switched hn he
    (show triple N a ⊆ B95N20.triples N from (filter_subset _ _).trans (B95N20.inside hn))
    zero_le_one (marks N a)
  rw [sum_congr rfl (show ∀ m ∈ triple N a, mark N a m = (1:ℝ) from
    fun _ hm ↦ by rw [mark,ite_eq_left hm]),sum_const,nsmul_eq_mul,mul_one] at h
  have hp := P13.hpos (above hn)
  refine h.trans ?_
  have ht := mul_le_mul_of_nonneg_left (projected_volume hn ha hb)
    (by unfold Density101.priceFactor; positivity : 0 ≤ Density101.priceFactor * H N)
  unfold projection at ht
  unfold triplePrice
  linarith only [ht]

def cutoff : ℝ := 0.3004

theorem triple_value : triplePrice cutoff ≤ 0.180985793 := by
  norm_num [triplePrice,Density101.priceFactor,integral,f,F,k,cutoff,High100.f,High100.F,
    Article169.A94N20.eps]

theorem pair_value : B95N02.price cutoff 0.5 ≤ 6.763150587 := by
  have h := Real.sum_range_sub_log_div_le (x:=(0.3992:ℝ)) (by norm_num) 14
  unfold B95N02.price
  rw [Article169.B95N02.log_eq (by norm_num [cutoff]) (by norm_num)
    (by norm_num [cutoff]) (by norm_num)]
  norm_num [sum_range_succ,cutoff,Transfer95.coeff,A86N05.kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]


def upper (N : ℕ) (a : ℝ) :=
  (Square94.rest N).filter fun m ↦ a ≤ size N m.minFac

lemma classify (hn : threshold ≤ N) (ha : 0.2945 ≤ a) :
    upper N a ⊆ B95N02.slice N a 0.5 ∪ triple N a := by
  intro m hm
  obtain ⟨hr,hmin⟩ := mem_filter.mp hm
  obtain ⟨hacc,hp⟩ := mem_filter.mp (mem_filter.mp hr).1
  obtain ⟨hm,_,h⟩ := Distinct94.shape hn hacc
  obtain ⟨h1,hk,_⟩ := h.resolve_left hp
  have hl := (mem_Icc.mp hk).1
  have hn' := A95N01.large hn
  have hN := zero_lt_one.trans hn'
  have hfac : (N:ℝ)^a ≤ m.minFac := by
    rw [← log_le_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr (Nat.minFac_pos _)),
      log_rpow hN]
    exact (le_div_iff₀ (logpos hn)).mp hmin
  have hne : m ≠ 0 := by omega
  have ht := A95N01.lower_prod (rpow_pos_of_pos hN a).le m.primeFactorsList (by
    intro p hp
    obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hne).mp hp
    exact hfac.trans (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.two_le hd)))
  rw [Nat.prod_primeFactorsList hne,← rpow_mul_natCast hN.le] at ht
  have hlen : a * m.primeFactorsList.length < (1:ℝ) := by
    by_contra! hge
    have hh := rpow_le_rpow_of_exponent_le hn'.le hge
    rw [rpow_one] at hh
    exact (Nat.cast_lt.mpr hm).not_ge (hh.trans ht)
  have hmin2 : (2:ℝ) ≤ m.primeFactorsList.length := by exact_mod_cast hl
  have hmax : (m.primeFactorsList.length:ℝ) < 4 := by
    linarith only [hlen,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ)
      m.primeFactorsList.length)]
  have hmax' : m.primeFactorsList.length < 4 := by exact_mod_cast hmax
  by_cases h2 : m.primeFactorsList.length = 2
  · have hm2 : m ∈ part N 2 := mem_filter.mpr ⟨hr,h2⟩
    have hhi := (B95N01.interval hn hm2 (a:=a)).mp (mem_filter.mpr ⟨hm2,hfac⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hm2,hmin,
      hhi.2.le.trans (by norm_num)⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by omega⟩,hmin⟩)

def refund (N : ℕ) (a : ℝ) := B95N02.refund N a 0.5 + returned N a
def cost (a : ℝ) := B95N02.price a 0.5 + triplePrice a

theorem refund_nn (hn : threshold ≤ N) (he : Even N) (a : ℝ) : 0 ≤ refund N a :=
  add_nonneg (B95N02.refund_nn hn) (returned_nn hn he a)

theorem upper_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    ((upper N a).card:ℝ) + refund N a ≤ cost a * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (classify hn ha)).trans
    (card_union_le _ _))
  rw [Nat.cast_add] at h
  have hs := B95N02.sieve hn he
    ((by norm_num [Transfer95.a] : Transfer95.a ≤ 0.2945).trans ha)
    (by linarith : a ≤ 0.5) le_rfl
  unfold cost refund B95N02.refund
  linarith only [h,hs,triple_bound hn he ha hb]

def residual (N : ℕ) (a : ℝ) := (A100N10.clean N).filter fun x ↦ size N (rem N x).minFac < a

lemma clean_sub (N : ℕ) : A100N10.clean N ⊆ debit N (small N) (tall N) := by
  intro x hx
  have hh := A95N19.keptWide_sub N (mem_filter.mp hx).1
  obtain ⟨hb,hs⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hs.2.2⟩,
    Classical.byContradiction fun ho ↦ hs.2.1 ((Centered100.obstruction _).mp ho)⟩

lemma clean_split (hn : threshold ≤ N) (a : ℝ) :
    (A100N10.clean N).card ≤ (residual N a).card + (upper N a).card := by
  have h : (A100N10.clean N \ residual N a).card ≤ (upper N a).card := by
    apply card_le_card_of_injOn (rem N)
    · intro x hx
      obtain ⟨hc,hr⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨?_,le_of_not_gt fun h ↦ hr (mem_filter.mpr ⟨hc,h⟩)⟩
      rw [A95N19.exact_cover hn]
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hc).1)
    exact (Composite94.residue_injective hn).mono
      (sdiff_subset.trans ((filter_subset _ _).trans
        ((A95N19.keptWide_sub N).trans (filter_subset _ _))))
  have hs : residual N a ⊆ A100N10.clean N := filter_subset _ _
  have hh := card_sdiff_add_card_eq_card hs
  omega

/-- Actual centered debits outside the remaining small-factor subblock.
Endpoints, repeated primes, and noncoprime residues are included in the paid portion. -/
def paid (N : ℕ) (S : Finset ℕ) (a : ℝ) := debit N S (tall N) \ residual N a

theorem paid_bound (hn : threshold ≤ N) (he : Even N) (ha : 0.2945 ≤ a) (hb : a ≤ 1/3) :
    ((paid N (small N) a).card:ℝ) + refund N a ≤ (cost a + 3.5e-300) * H N := by
  have hd := A101N11.errors hn
  rw [sum_sub_distrib,A101N11.debit_sum,A101N11.local_sum] at hd
  have h := Nat.cast_le (α:=ℝ) |>.mpr (clean_split hn a)
  rw [Nat.cast_add] at h
  have hs : residual N a ⊆ debit N (small N) (tall N) :=
    (filter_subset _ _).trans (clean_sub N)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  unfold paid
  linarith only [hc,h,hd,A101N11.sharp_loss hn,upper_bound hn he ha hb]

theorem paid_cutoff (hn : threshold ≤ N) (he : Even N) :
    ((paid N (small N) cutoff).card:ℝ) + refund N cutoff ≤ 6.944136381 * H N := by
  refine (paid_bound hn he (a:=cutoff) (by norm_num [cutoff]) (by norm_num [cutoff])).trans
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  unfold cost
  linarith only [triple_value,pair_value]


open A101N08 (vol unitRate weak noisy room)
open Variation100 (drift)
variable {S : Finset ℕ} {r : ℕ}

def unpaid (N : ℕ) (S : Finset ℕ) (a : ℝ) := debit N S (tall N) ∩ residual N a

theorem exact_split (N : ℕ) (S : Finset ℕ) (a : ℝ) :
    ((paid N S a).card:ℝ) + (unpaid N S a).card = (debit N S (tall N)).card := by
  rw [← Nat.cast_add,paid,unpaid,card_sdiff_add_card_inter]

theorem whole (N : ℕ) (a : ℝ) : unpaid N (small N) a = residual N a :=
  inter_eq_right.mpr ((filter_subset _ _).trans (clean_sub N))

theorem counted (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ small N) (a : ℝ) :
    credit N S (tall N) - (paid N S a).card - H N / 10^241 ≤
      (D b170 N:ℝ) + (unpaid N S a).card := by
  have h := (abs_le.mp (Centered100.close hn he (hs.trans (Box100.hs N))
    (Box100.ht hn) (Box100.hb hn))).1
  have hm : kept N S (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (hm.trans (Box100.sub N))).trans (Box100.box_le hn))
  unfold score at h
  linarith only [exact_split N S a,h,hu]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.00231990188 * H N + Composite94.saved N + refund N cutoff <
      (D b170 N:ℝ) + (residual N cutoff).card := by
  have hu := counted hn he (Subset.refl (small N)) cutoff
  rw [whole] at hu
  linarith only [A101N11.credit_floor hn he,hu,paid_cutoff hn he,P13.hpos (above hn)]

lemma paid_add (N : ℕ) (S : Finset ℕ) (a : ℝ) :
    ∑ r ∈ S, ((paid N {r} a).card:ℝ) = ((paid N S a).card:ℝ) := by
  have eq (T : Finset ℕ) : paid N T a = (A88N05.region T (tall N) N).filter
      (fun x ↦ Centered100.clean N (rem N x) ∧ Centered100.obstructed (rem N x) ∧
        x ∉ residual N a) := by
    ext x
    simp only [paid,debit,Centered100.pool,mem_filter,mem_sdiff]
    tauto
  simp_rw [eq]
  simpa using Clip94.fibers N S (tall N)
    (fun x ↦ Centered100.clean N (rem N x) ∧ Centered100.obstructed (rem N x) ∧
      x ∉ residual N a) (fun _ ↦ 1)

lemma vol_nn (N : ℕ) (S : Finset ℕ) : 0 ≤ vol N S := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  exact mul_nonneg (div_nonneg hc (log_natCast_nonneg _)) (Nat.cast_nonneg _)

lemma noisy_volume (hn : threshold ≤ N) (he : Even N) :
    vol N (noisy N) ≤ 2e-40 * H N := by
  have hs : noisy N ⊆ small N := filter_subset _ _
  have hh := Variation100.total hn he (hs.trans (Box100.hs N)) (Box100.ht hn) (Box100.hb hn)
  have h : (∑ r ∈ noisy N, 1e-201 * vol N {r}) ≤
      ∑ r ∈ noisy N, |drift N (tall N) r| := sum_le_sum fun _ hr ↦ (mem_filter.mp hr).2.le
  rw [← mul_sum,A101N08.volume_add] at h
  linarith only [h,hh]

def good (N : ℕ) := small N \ (weak N ∪ noisy N)

theorem good_volume (hn : threshold ≤ N) (he : Even N) :
    1.25270225388437821464 * H N < vol N (good N) := by
  have hs : weak N ∪ noisy N ⊆ small N := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := sum_sdiff (f:=fun r ↦ vol N {r}) hs
  have hi : (∑ r ∈ weak N ∪ noisy N, vol N {r}) + (∑ r ∈ weak N ∩ noisy N, vol N {r}) =
    (∑ r ∈ weak N, vol N {r}) + ∑ r ∈ noisy N, vol N {r} := sum_union_inter
  simp only [A101N08.volume_add] at h hi
  have hv : 1.252702253884378214645309667221051967729 * H N < vol N (small N) :=
    A100N10.scale hn
  unfold good
  linarith only [h,hi,hv,vol_nn N (weak N ∩ noisy N),A101N08.weak_volume hn he,
    noisy_volume hn he,P13.hpos (above hn)]

/-- Row balance after removing all upper-factor, noncoprime, repeated and
endpoint debits, and charging the full absolute AP drift. No back payments
are used in this quantity. -/
def balance (N r : ℕ) :=
  unitRate * vol N {r} - (paid N {r} cutoff).card - |drift N (tall N) r|

theorem balance_row (hn : threshold ≤ N) (he : Even N) (r : ℕ) :
    balance N r + (∑ x ∈ A96N11.cell N (A100N08.free N r), A94N19.back N x) ≤
      ((kept N {r} (tall N)).card:ℝ) + (unpaid N {r} cutoff).card := by
  have h := A101N08.score_floor hn he r
  unfold A101N08.bill at h
  have hd := neg_le_abs (drift N (tall N) r)
  unfold balance
  unfold drift at hd ⊢
  linarith only [hd,h,exact_split N {r} cutoff]

theorem good_balance (hn : threshold ≤ N) (he : Even N) :
    0.00231990188 * H N + refund N cutoff < ∑ r ∈ good N, balance N r := by
  have hs : good N ⊆ small N := sdiff_subset
  have hp : paid N (good N) cutoff ⊆ paid N (small N) cutoff :=
    sdiff_subset_sdiff (filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))) (Subset.refl _)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hp)
  have hh := Variation100.total hn he (hs.trans (Box100.hs N)) (Box100.ht hn) (Box100.hb hn)
  unfold balance
  rw [sum_sub_distrib,sum_sub_distrib,paid_add,← mul_sum,A101N08.volume_add]
  unfold unitRate A95N11.rate
  linarith only [good_volume hn he,hu,hh,paid_cutoff hn he,P13.hpos (above hn)]


theorem find_row (hn : threshold ≤ N) (he : Even N) :
    ∃ r ∈ good N, 0.0018 * vol N {r} < balance N r := by
  by_contra! h
  have hs : good N ⊆ small N := sdiff_subset
  have hp : paid N (good N) cutoff ⊆ paid N (small N) cutoff :=
    sdiff_subset_sdiff (filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))) (Subset.refl _)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hp)
  have hh := Variation100.total hn he (hs.trans (Box100.hs N)) (Box100.ht hn) (Box100.hb hn)
  have h1 := sum_le_sum h
  unfold balance at h1
  simp only [sum_sub_distrib,paid_add,← mul_sum,A101N08.volume_add] at h1
  unfold unitRate A95N11.rate at h1
  linarith only [h1,good_volume hn he,hu,hh,paid_cutoff hn he,refund_nn hn he cutoff,
    P13.hpos (above hn)]

theorem forced_row (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    ∃ r ∈ small N, 2.105 * vol N {r} < room N r ∧
      |drift N (tall N) r| ≤ 1e-201 * vol N {r} ∧
      0.0018 * vol N {r} < balance N r ∧
      0.00215 * H N < (r:ℝ) * (unpaid N {r} cutoff).card := by
  obtain ⟨r,hr,hb⟩ := find_row hn he
  obtain ⟨hr,hg⟩ := mem_sdiff.mp hr
  have h1 : 2.105 * vol N {r} < room N r := lt_of_not_ge fun hu ↦
    hg (mem_union_left _ (mem_filter.mpr ⟨hr,hu⟩))
  have h2 : |drift N (tall N) r| ≤ 1e-201 * vol N {r} := le_of_not_gt fun hu ↦
    hg (mem_union_right _ (mem_filter.mpr ⟨hr,hu⟩))
  refine ⟨r,hr,h1,h2,hb,?_⟩
  have hk : kept N {r} (tall N) ⊆ kept N (small N) (tall N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (singleton_subset_iff.mpr hr) (Subset.refl _))))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (hk.trans (Box100.sub N))).trans (Box100.box_le hn))
  rw [hz,Nat.cast_zero] at hc
  have hbk : 0 ≤ ∑ x ∈ A96N11.cell N (A100N08.free N r), A94N19.back N x :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  have hh : 0.0018 * vol N {r} < (unpaid N {r} cutoff).card := by
    linarith only [balance_row hn he r,hc,hb,hbk]
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (Wide94.facts hn hr).1.pos
  have hv := (div_le_iff₀ hp).mp (A101N08.row_lower hn hr)
  linarith only [hv,mul_lt_mul_of_pos_left hh hp,P13.hpos (above hn)]


def least (N : ℕ) (x : ℕ × ℕ) := (rem N x).minFac
def factors (N r : ℕ) := (unpaid N {r} cutoff).image (least N)
def block (N r : ℕ) := (N:ℝ)^(0.833334:ℝ) / r
variable {x y : ℕ × ℕ}

lemma data (hn : threshold ≤ N) (hr : r ∈ small N) (hx : x ∈ unpaid N {r} cutoff) :
    rem N x ≡ N [MOD r] ∧ r.Coprime (least N x) ∧
      (N:ℝ)^(0.166666:ℝ) ≤ least N x ∧ size N (least N x) < cutoff := by
  obtain ⟨hd,hc⟩ := mem_inter.mp hx
  obtain ⟨hc,hlo⟩ := mem_filter.mp hc
  obtain ⟨hw,hcp⟩ := mem_filter.mp hc
  have hh := A95N19.keptWide_sub N hw
  have hm := (mem_filter.mp hh).2.1
  obtain ⟨hx,hb⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1
  have he := mem_singleton.mp (mem_product.mp hx).1
  have hv : r ∣ N - rem N x := by
    unfold rem
    rw [Nat.sub_sub_self hb,he]
    exact dvd_mul_right _ _
  refine ⟨(Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr hv,?_,?_,hlo⟩
  · have pr := (Wide94.facts hn hr).1
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    have hdm : r ∣ rem N x := h.trans (Nat.minFac_dvd _)
    have hdn := dvd_add hv hdm
    rw [Nat.sub_add_cancel (show rem N x ≤ N from Nat.sub_le _ _)] at hdn
    exact (pr.coprime_iff_not_dvd.mp (hcp.of_dvd_left hdm)) hdn
  have hN := A95N01.large hn
  refine (rpow_le_rpow_of_exponent_le hN.le
    (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666)).trans ?_
  exact (Composite94.factors hn (mem_union_left _ hh)).1 _
    ((Nat.mem_primeFactorsList (by omega : rem N x ≠ 0)).mpr
      ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _⟩)

lemma cofactor_index (hn : threshold ≤ N) (hr : r ∈ small N) (hx : x ∈ unpaid N {r} cutoff) :
    rem N x / least N x / r ≤ ⌊block N r⌋₊ := by
  have hN := zero_lt_one.trans (A95N01.large hn)
  have h := (data hn hr hx).2.2.1
  refine Nat.le_floor (Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  refine Nat.cast_div_le.trans ?_
  have h1 : (rem N x:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  refine ((div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (rpow_pos_of_pos hN _) h)).trans_eq ?_
  rw [div_eq_iff (rpow_pos_of_pos hN _).ne',← rpow_add hN,
    show (0.833334:ℝ) + 0.166666 = 1 by norm_num,rpow_one]

/-- Once the row and least factor are fixed, the cofactor is determined
by its quotient on division by r. The residue is forced by N modulo r. -/
theorem row_capacity (hn : threshold ≤ N) (hr : r ∈ small N) :
    (unpaid N {r} cutoff).card ≤ (factors N r).card * (⌊block N r⌋₊ + 1) := by
  let f (x : ℕ × ℕ) := (least N x,rem N x / least N x / r)
  have h : (unpaid N {r} cutoff).card ≤
      (factors N r ×ˢ range (⌊block N r⌋₊ + 1)).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,
        mem_range.mpr (Nat.lt_succ_of_le (cofactor_index hn hr hx))⟩
    intro x hx y hy e
    have he : least N x = least N y := congrArg Prod.fst e
    have hq : rem N x / least N x / r = rem N y / least N y / r := congrArg Prod.snd e
    have hs : least N x * (rem N x / least N x) = rem N x :=
      Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have ht : least N y * (rem N y / least N y) = rem N y :=
      Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hmod : rem N x / least N x ≡ rem N y / least N y [MOD r] := by
      apply Nat.ModEq.cancel_left_of_coprime (data hn hr hx).2.1
      rw [hs,he,ht]
      exact (data hn hr hx).1.trans (data hn hr hy).1.symm
    have eq : rem N x / least N x = rem N y / least N y := by
      exact (Nat.mod_add_div _ _).symm.trans
        ((congrArg₂ (· + ·) hmod (congrArg (r * ·) hq)).trans (Nat.mod_add_div _ _))
    have sub : unpaid N {r} cutoff ⊆ Extent94.box N :=
      inter_subset_right.trans ((filter_subset _ _).trans ((filter_subset _ _).trans
        ((A95N19.keptWide_sub N).trans (filter_subset _ _))))
    exact Composite94.residue_injective hn (sub hx) (sub hy)
      (hs.symm.trans ((congrArg₂ (· * ·) he eq).trans ht))
  rwa [card_product,card_range] at h

theorem few (hn : threshold ≤ N) (hr : r ∈ small N)
    (hf : ((factors N r).card:ℝ) ≤ (N:ℝ)^(0.166665:ℝ)) :
    (r:ℝ) * (unpaid N {r} cutoff).card ≤ 2 * (H N / 10^300) := by
  have hN := A95N01.large hn
  have hp := zero_lt_one.trans hN
  have hrp := Nat.cast_pos (α:=ℝ) |>.mpr (Wide94.facts hn hr).1.pos
  have hru : (r:ℝ) ≤ (N:ℝ)^(0.833334:ℝ) := by
    rw [← log_le_log_iff hrp (rpow_pos_of_pos hp _),log_rpow hp]
    exact (div_le_iff₀ (logpos hn)).mp ((Wide94.facts hn hr).2.2.trans (by norm_num))
  have hb : 1 ≤ block N r := (le_div_iff₀ hrp).mpr (by rwa [one_mul])
  have hl : (⌊block N r⌋₊:ℝ) + 1 ≤ 2 * block N r := by
    linarith only [hb,Nat.floor_le (zero_le_one.trans hb)]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (row_capacity hn hr)
  push_cast at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul hf hl (by positivity) (by positivity))) hrp.le).trans ?_
  rw [show (r:ℝ) * ((N:ℝ)^(0.166665:ℝ) * (2 * block N r)) =
      2 * (N:ℝ)^(0.999999:ℝ) by
    unfold block
    rw [show (0.999999:ℝ) = 0.166665 + 0.833334 by norm_num,rpow_add hp]
    field_simp]
  exact mul_le_mul_of_nonneg_left (A100N17.power_cap hn (by norm_num)) (by norm_num)

theorem barrier (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    ∃ r ∈ small N, 2.105 * vol N {r} < room N r ∧
      |drift N (tall N) r| ≤ 1e-201 * vol N {r} ∧
      0.0018 * vol N {r} < balance N r ∧
      (N:ℝ)^(0.166665:ℝ) < (factors N r).card := by
  obtain ⟨r,hr,hm,hd,hb,hc⟩ := forced_row hn he hz
  refine ⟨r,hr,hm,hd,hb,lt_of_not_ge fun h ↦ ?_⟩
  linarith only [hc,few hn hr h,P13.hpos (above hn)]

#print axioms dilate
#print axioms envelope
#print axioms decreasing
#print axioms cover
#print axioms volume
#print axioms marks
#print axioms least_le
#print axioms projected_mod
#print axioms projected_volume
#print axioms returned_nn
#print axioms triple_bound
#print axioms triple_value
#print axioms pair_value
#print axioms classify
#print axioms refund_nn
#print axioms upper_bound
#print axioms clean_sub
#print axioms clean_split
#print axioms paid_bound
#print axioms paid_cutoff
#print axioms exact_split
#print axioms whole
#print axioms counted
#print axioms margin
#print axioms paid_add
#print axioms vol_nn
#print axioms noisy_volume
#print axioms good_volume
#print axioms balance_row
#print axioms good_balance
#print axioms find_row
#print axioms forced_row
#print axioms data
#print axioms cofactor_index
#print axioms row_capacity
#print axioms few
#print axioms barrier
end Article169.A102N08
