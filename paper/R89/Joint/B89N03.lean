import Close88
import A88N03
import A88N08
import A88N11
import A88N13

/-! Price only the part of a singleton above 0.132 by switching. The
remaining price is shared with the higher multiplicities in the ordinary
sieve.  The grid below adapts A88N15 to the whole ordered range. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B89N03
open Finset Real Sift Charge55
open V04 (size)
open C86N05 (partners region)
open A88N15 (products mem_products product_mass area partner_count support accumulate unit
  unit_eq second triples factors key key_facts portion exceptional exceptional_card)
open A85N11 (adjusted)
open private Article169.A88N15.cover Article169.A88N15.sum_acc Article169.A88N15.identify from A88N15
variable {N m p : ℕ} {S : Finset ℕ}

/-- For m = rs with r < s, the constraint tests rs² ≤ N. -/
def top (N m : ℕ) : ℝ :=
  if size N m + size N (m/m.minFac) ≤ 1 then max (unit N m - 0.132) 0 else 0

theorem top_nn (N m : ℕ) : 0 ≤ top N m := by
  unfold top
  split
  · exact le_max_right _ _
  exact le_rfl

namespace Grid
def X (i : ℕ) := 105000 + 500*i
def Z (j : ℕ) := 271000 + 500*j
def x (i : ℕ) : ℝ := (X i:ℝ) / 1000000
def z (j : ℕ) : ℝ := (Z j:ℝ) / 1000000
def cell (N i j : ℕ) := products N (x i) (x (i+1)) (z j) (z (j+1))

def price (w : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if Z (j+1) < X i + 166750 then 0 else
    (500000001 * 500000001 * w i j) /
      (X i * (Z j - X i) * (1000000 - Z (j+1))) + 1
def grid (w : ℕ → ℕ → ℕ) :=
  accumulate (fun i => accumulate (price w i) 593) 59

def width (i j : ℕ) := min (Z (j+1) - X i - 116500) 178000 - 132000
def quote (i j : ℕ) := if 2*Z j ≤ 1000000 + X (i+1)
  then width i j * 1000020 / 1000000 + 1 else 0

set_option maxHeartbeats 15000000 in
private theorem numeric : grid quote ≤ 10555331343 := by decide +kernel
#print axioms numeric

def full (N : ℕ) := products N 0.105 0.1345 0.27 0.5675

theorem grid_cover (hs : S ⊆ full N) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ S, f m ≤ ∑ i ∈ range 59, ∑ j ∈ range 593, ∑ m ∈ cell N i j, f m := by
  have sub : S ⊆ products N (x 0) (x 59) (z 0) (z 593) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,_,hb,hn,he⟩ := mem_products.mp (hs hm)
    refine mem_products.mpr ⟨r,s,hr,hs,?_,?_,h3,?_,?_,hn,he⟩ <;>
      norm_num [x,X,z,Z] <;> linarith only [h1,h2,h3,hb]
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => hf m).trans ?_
  refine (Article169.A88N15.cover hf x (fun l u => products N l u (z 0) (z 593)) ?_ 59 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,ha,hb,hn,he⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,ha,hb,hn,he⟩)
  refine sum_le_sum fun i _ => Article169.A88N15.cover hf z (products N (x i) (x (i+1))) ?_ 593 (by decide)
  intro l u v m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
  rcases le_total (size N r + size N s) u with h|h
  · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,h,hn,he⟩)
  exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hb,hn,he⟩)

variable {i j : ℕ} {w : ℕ → ℕ → ℕ} {D : ℝ} {f : ℕ → ℝ}

private theorem x_bounds (hi : i < 59) :
    0.105 ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 0.1345 := by
  have h : (i:ℝ) ≤ 58 := by exact_mod_cast (show i ≤ 58 by omega)
  unfold x X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

private theorem z_bounds (hj : j < 593) :
    0.27 ≤ z j ∧ z j ≤ z (j+1) ∧ z (j+1) ≤ 0.5675 := by
  have h : (j:ℝ) ≤ 592 := by exact_mod_cast (show j ≤ 592 by omega)
  unfold z Z
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) j]
  constructor <;> linarith only [h]

private theorem rounded (hi : i < 59) (hj : j < 593)
    (h : X i + 166750 ≤ Z (j+1)) :
    (w i j:ℝ) / 1000000 * area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      ((price w i j:ℝ)/10^12) * (x i * (z j-x i) * (1-z (j+1))) := by
  have hd : X i < Z j := by unfold X Z; omega
  have he : Z (j+1) < 1000000 := by unfold Z; omega
  have hp : 0 < X i * (Z j - X i) * (1000000 - Z (j+1)) :=
    Nat.mul_pos (Nat.mul_pos (by unfold X; omega) (by omega)) (by omega)
  have hq : 500000001 * 500000001 * w i j ≤
      X i * (Z j-X i) * (1000000-Z (j+1)) * price w i j := by
    rw [price,ite_eq_right (not_lt.mpr h)]
    exact (Nat.lt_mul_div_succ _ hp).le
  have hu := (Nat.cast_le (α:=ℝ)).mpr hq
  rw [Nat.cast_mul (X i * _ * _),Nat.cast_mul (X i * _),Nat.cast_mul (X i),
    Nat.cast_sub hd.le,Nat.cast_sub he.le] at hu
  push_cast at hu
  have ha : area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      (500000001:ℝ)*500000001 / 10^24 := by
    have hx : x (i+1) - x i = 0.0005 := by unfold x X;push_cast;ring
    have hz : z (j+1) - z j = 0.0005 := by unfold z Z;push_cast;ring
    rw [area,hx,hz]
    norm_num
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (w i j:ℝ)/1000000)).trans ?_
  unfold x z
  linarith only [hu]

theorem cell_price (hn : threshold ≤ N) (hi : i < 59) (hj : j < 593) (hd : 0 ≤ D)
    (hf : ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ cell N i j, f m ≤ (price w i j:ℝ) / 10^12 * D := by
  by_cases h : X i + 166750 ≤ Z (j+1)
  · obtain ⟨hl,hlu,hu⟩ := x_bounds hi
    obtain ⟨ha,hab,hb⟩ := z_bounds hj
    have hM := product_mass hn hl hlu hu ha hab (Subset.refl (cell N i j))
    have hq := sum_le_sum hf
    rw [← mul_sum,← mul_sum] at hq
    have hr := rounded (w:=w) hi hj h
    have hx : 0 < x i * (z j - x i) := mul_pos (by linarith only [hl]) (by linarith only [ha,hlu,hu])
    have hz : 0 < 1-z (j+1) := by linarith only [hb]
    apply le_of_mul_le_mul_left _ (mul_pos hx hz)
    linarith only [mul_le_mul_of_nonneg_left hq hx.le,mul_le_mul_of_nonneg_right hr hd,
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (w i j:ℝ)/1000000 * D by positivity)]
  have he : cell N i j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨r,s,_,_,hr,_,hs,_,hb,_⟩ := mem_products.mp hm
    have hc : ((Z (j+1)):ℝ) < (X i:ℝ) + 166750 := by exact_mod_cast (lt_of_not_ge h)
    unfold x at hr
    unfold z at hb
    linarith only [hc,hr,hs,hb]
  rw [he,sum_empty]
  positivity

theorem grid_bound (hn : threshold ≤ N) (hs : S ⊆ full N)
    (hf : ∀ m, 0 ≤ f m) (hd : 0 ≤ D)
    (hw : ∀ i < 59, ∀ j < 593, ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ S, f m ≤ (grid w:ℝ) / 10^12 * D := by
  refine (grid_cover hs hf).trans ?_
  have h := sum_le_sum (s:=range 59) fun i hi => sum_le_sum (s:=range 593) fun j hj =>
    cell_price (f:=f) (w:=w) hn (mem_range.mp hi) (mem_range.mp hj) hd
      (hw i (mem_range.mp hi) j (mem_range.mp hj))
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at h
  exact h

private theorem partner_scaled (hn : threshold ≤ N) (hj : j < 593)
    (hm : m ∈ cell N i j) :
    (1-z (j+1)) * ((partners N m).card:ℝ) ≤
      1.00002 * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hb := (z_bounds hj).2.2
  have h := partner_count hn (show z (j+1) ≤ 0.5882 by linarith only [hb]) hm
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hb] : 0 < 1-z (j+1))] at h
  rwa [mul_comm] 

private theorem scaled (hi : i < 59) (hm : m ∈ cell N i j) :
    top N m * 1.00002 ≤ (quote i j:ℝ)/1000000 := by
  have hlo := (support hm).2.2.1
  unfold top
  split
  next hg =>
    obtain ⟨r,s,hr,hs,h1,h2,h3,h4,h5,_,rfl⟩ := mem_products.mp hm
    have pr := (mem_filter.mp hr).2
    have ps := (mem_filter.mp hs).2
    have hrs : r < s := by
      by_contra! hh
      have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
        (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
      change size N s ≤ size N r at hx
      linarith only [hx,h2,h3,(x_bounds hi).2.2]
    rw [second pr ps hrs] at hg
    have gate : 2*Z j ≤ 1000000 + X (i+1) := by
      have h : 2*(Z j:ℝ) ≤ 1000000 + (X (i+1):ℝ) := by
        unfold x at h2
        unfold z at hlo h4
        linarith only [hlo,hg,h2,h4]
      exact_mod_cast h
    have hcost : unit N (r*s) ≤
        ((min (Z (j+1)-X i-116500) 178000:ℕ):ℝ)/1000000 := by
      rw [unit_eq pr ps hrs,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
      apply le_min
      · refine min_le_of_right_le (max_le (by positivity) ?_)
        have hz : X i + 116500 ≤ Z (j+1) := by unfold X Z; omega
        rw [Nat.cast_sub (by omega : 116500 ≤ Z (j+1)-X i),Nat.cast_sub (by omega : X i ≤ Z (j+1))]
        unfold x at h1
        unfold z at h5
        push_cast
        linarith only [h1,h5]
      exact min_le_of_left_le (by norm_num)
    have hw : min (Z (j+1)-X i-116500) 178000 ≤ width i j + 132000 := by
      unfold width
      omega
    have hw' := (Nat.cast_le (α:=ℝ)).mpr hw
    have hc : width i j * 1000020 ≤ 1000000 * quote i j := by
      rw [quote,ite_eq_left gate]
      exact (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
    have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hc' hw'
    rcases le_total (unit N (r*s) - 0.132) 0 with h|h
    · rw [max_eq_right h,zero_mul]
      positivity
    rw [max_eq_left h]
    linarith only [hcost,hw',hc']
  rw [zero_mul]
  positivity

theorem volume (hn : threshold ≤ N) :
    ∑ v ∈ region (full N) N, top N v.1 ≤ 0.010555331343 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [Switch88.fibers]
  simp only [sum_const,nsmul_eq_mul]
  refine (grid_bound (w:=quote) hn (Subset.refl (full N))
    (fun m => mul_nonneg (Nat.cast_nonneg _) (top_nn N m)) hd ?_).trans ?_
  · intro i hi j hj m hm
    have h := mul_le_mul_of_nonneg_left (partner_scaled hn hj hm) (top_nn N m)
    have h' := mul_le_mul_of_nonneg_right (scaled hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  apply mul_le_mul_of_nonneg_right _ hd
  have h : (grid quote:ℝ) ≤ 10555331343 := by exact_mod_cast numeric
  linarith only [h]

#print axioms volume
end Grid

def excess (N p : ℕ) : ℝ := max (adjusted N p - 0.132) 0

private theorem ordered (hn : threshold ≤ N) (hp : p ∈ triples N) :
    p ∈ portion N (Grid.full N) ∧
    size N (key N p).1 + size N ((key N p).1 / (key N p).1.minFac) ≤ 1 := by
  obtain ⟨_,_,r,s,t,hr,hs,ht,hrs,hst,he,h1,h2,h3,h4,_⟩ := factors hn hp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hk := Article169.A88N15.identify pr ps pt hrs hst he
  have hn' : r*s*t ≤ N := he.trans_le (Nat.sub_le N p)
  constructor
  · refine mem_filter.mpr ⟨hp,?_⟩
    rw [show A88N15.firstTwo (N-p) = r*s from congrArg Prod.fst hk]
    exact mem_products.mpr ⟨r,s,hr,hs,h1,h2.le,h3,by linarith only [h1,h3],
      by linarith only [h4],(Nat.le_mul_of_pos_right _ pt.pos).trans hn',rfl⟩
  rw [hk,second pr ps hrs]
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast above hn)
  have hm : 0 < (r:ℝ) * s := by exact_mod_cast Nat.mul_pos pr.pos ps.pos
  have ha := log_le_log (mul_pos hm (Nat.cast_pos.mpr ps.pos))
    (show (r:ℝ)*s*s ≤ N by exact_mod_cast (Nat.mul_le_mul_left _ hst.le).trans hn')
  rw [log_mul hm.ne' (Nat.cast_pos.mpr ps.pos).ne'] at ha
  rw [size,size,Nat.cast_mul,← add_div,div_le_one hl]
  exact ha

open C86N05 (rem)
open Switch88 (loadAt)
open C86N03 (single)
open C86N04 (four)

theorem triple_excess (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ triples N, excess N p) ≤ 0.084459725 * H N := by
  let S := Grid.full N
  let T := triples N \ exceptional N
  have ht (p : ℕ) (hp : p ∈ T) : key N p ∈ region S N ∧ rem N (key N p) = p ∧
      p.Prime ∧ A86N09.z N < p ∧ excess N p = top N (key N p).1 := by
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hg⟩ := ordered hn hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := key_facts hn ha hx
    exact ⟨h1,h2,h3,h4,by rw [top,ite_eq_left hg,excess,h5]⟩
  have hsub : T.image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq eq
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) eq).trans (ht q hq).2.1)
  have hgood : ∑ p ∈ T, excess N p ≤ ∑ v ∈ region S N, top N v.1 * loadAt N v := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (top_nn N _) (Product86.nonnegative hn _)))
    rw [sum_image hinj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,heq,hp',hz,hu⟩ := ht p hp
    rw [Switch88.loadAt,heq,C86N05.pay_prime hn hp' hz,mul_one,hu]
  have hbad : ∑ p ∈ triples N ∩ exceptional N, excess N p ≤
      ((exceptional N).card:ℝ) := by
    apply le_trans (b:=∑ _p ∈ triples N ∩ exceptional N, (1:ℝ))
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ := factors hn (mem_inter.mp hp).1
      exact max_le (by linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t]) zero_le_one
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card
      (show triples N ∩ exceptional N ⊆ exceptional N from inter_subset_right))
  have hpay : ∀ m ∈ S, 0 ≤ top N m ∧ top N m ≤ 1 := by
    intro m hm
    refine ⟨top_nn N m,?_⟩
    unfold top
    split
    · exact max_le (by linarith only [show unit N m ≤ 0.178 from min_le_left _ _]) zero_le_one
    exact zero_le_one
  have h := Switch88.weighted hn he (Band88.admissible hn (Subset.refl S)) _ hpay
  have hv := mul_le_mul_of_nonneg_left (Grid.volume hn) (Band88.rate_nn N)
  rw [Band88.to_H] at hv
  have hs : (∑ p ∈ T, excess N p) + ∑ p ∈ triples N ∩ exceptional N, excess N p =
      ∑ p ∈ triples N, excess N p := by
    rw [show T = triples N \ (triples N ∩ exceptional N) by ext a; simp [T]]
    exact sum_sdiff (show triples N ∩ exceptional N ⊆ triples N from inter_subset_left)
  change Switch88.rate N * (∑ v ∈ region S N, top N v.1) ≤ _ at hv
  linarith only [hs,hgood,hbad,h,hv,exceptional_card hn,P13.hpos (above hn)]

end Article169.B89N03

/-! Re-specialize the A88N04 completed switch and primitive estimates
    to a different weight on the rank-three second coordinate.  A
    positive weight forces its smallest prime above N^0.2485, so only
    the last three intervals of each A88N04 certificate are needed. -/
namespace Article169.B89N03.Quartic
open Finset Real Base59 Sift Charge55 Wider51
open A86N09 (z cutPrimes radius weight support transfer mass response)
open Product85 (payment moduli w U largeMod)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
open LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open C86N04 (four)
open A85N11 (adjusted)
open V04 (size)
open A88N04 (anchors outer region anchor_prime leftMask big_anchor big_outer
  scale completed scale_pos test test_nn major test_eq prime_eq payment_eq atom kernel
  pref short_sum)
variable {N p q r m : ℕ} {x : ℕ × ℕ}

def tailCost (N : ℕ) := ∑ p ∈ four N, excess N p * (89/23)
def price (N m : ℕ) : ℝ := if 0.132 < A88N04.price N m then A88N04.price N m else 0

theorem price_bounds (N m : ℕ) : 0 ≤ price N m ∧ price N m ≤ 1 := by
  unfold price
  split
  · exact A88N04.price_bounds _ _
  exact ⟨le_rfl,zero_le_one⟩

theorem factor (hn : threshold ≤ N) (hp : p ∈ four N) :
    p.Prime ∧ ∃ x ∈ region N, N - x.1*x.2 = p ∧ excess N p * (89/23) ≤ price N x.2 := by
  obtain ⟨h,x,hx,he,ha⟩ := A88N04.factor hn hp
  refine ⟨h,x,hx,he,?_⟩
  have ht : adjusted N p ≤ 0.178 := by
    have hh : 0 ≤ ∑ q ∈ A79N07.others N p, Base57.pay N q :=
      sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    linarith only [hh,(C86N04.geometry hn hp).2.2.2.1]
  by_cases h0 : adjusted N p ≤ 0.132
  · rw [excess,max_eq_right (sub_nonpos.mpr h0 :
        adjusted N p - 0.132 ≤ 0),zero_mul]
    exact (price_bounds _ _).1
  rw [excess,max_eq_left (sub_nonneg.mpr (le_of_not_ge h0)),price,ite_eq_left ((lt_of_not_ge h0).trans_le ha)]
  linarith only [ht,ha]

def rightMask (N m : ℕ) : ℂ := if m ∈ outer N then price N m else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ x ∈ region N, (price N x.2:ℂ) * χ ((x.1*x.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Product85.cut (leftMask N) (rightMask N) N (w N) χ = twist N χ := by
  have sub : anchors N ⊆ Ioc (w N) N := by
    intro r h
    have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
    refine mem_Ioc.mpr ⟨big_anchor hn h, (mem_Ioc.mp (mem_filter.mp h).1).2.trans ?_⟩
    exact Nat.floor_le_of_le (rpow_le_self_of_one_le hN.le (by norm_num))
  have sub' : outer N ⊆ Ioc (w N) (w N+N) := fun _ h =>
    mem_Ioc.mpr ⟨big_outer hn h,(mem_Icc.mp (mem_filter.mp h).1).2.trans (Nat.le_add_left _ _)⟩
  unfold Product85.cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := Product85.term (leftMask N) (rightMask N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), Product85.term (leftMask N) (rightMask N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ anchors N
    · have ht : t ∉ outer N := fun ht => h ⟨hr,ht⟩
      simp [F,Product85.term,rightMask,ht]
    · simp [F,Product85.term,leftMask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,Product85.term,leftMask,rightMask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem tail (hn : threshold ≤ N) (he : Even N) :
    largeMod N (fun p => ‖twist N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hf : ∀ r, ‖leftMask N r‖ ≤ 1 := by intro r; unfold leftMask; split <;> simp
  have hg : ∀ m, ‖rightMask N m‖ ≤ 1 := by
    intro m
    unfold rightMask
    split
    · simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (price_bounds N m).1] using
        (price_bounds N m).2
    · simp
  have h := Product85.weight hn he _ _ hf hg
  simp_rw [exact_twist hn] at h
  exact h
def total (N : ℕ) := ∑ x ∈ region N, price N x.2 * completed N x

theorem switched (hn : threshold ≤ N) :
    scale * tailCost N ≤ (z N:ℝ) + 1 + total N := by
  let S := (four N).filter fun p => z N < p
  have hs : S ⊆ four N := filter_subset _ _
  let f (p : ℕ) := scale * (excess N p * (89/23))
  have ht : ∑ p ∈ four N \ S, f p ≤ (z N:ℝ) + 1 := by
    have hsub : four N \ S ⊆ range (z N + 1) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_sdiff.mp hp
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))))
    have h1 : ∑ p ∈ four N \ S, f p ≤ ∑ _p ∈ four N \ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,x,hx,_,hb⟩ := factor hn (mem_sdiff.mp hp).1
      exact (mul_le_of_le_one_left (mul_nonneg (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 89/23))
        (show scale ≤ 1 by norm_num [scale])).trans (hb.trans (price_bounds _ _).2)
    refine h1.trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)
  rw [tailCost,mul_sum]
  change ∑ p ∈ four N, f p ≤ _
  rw [← sum_sdiff hs]
  refine add_le_add ht ?_
  have hex (p : ℕ) (hp : p ∈ S) := (factor hn (hs hp)).2
  choose! g hmem hback hprice using hex
  have hinj : Set.InjOn g S := by
    intro p hp t ht heq
    exact (hback p hp).symm.trans (by rw [heq,hback t ht])
  have hsub : S.image g ⊆ region N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hmem p hp
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
    mul_nonneg (price_bounds _ _).1 ((mul_nonneg scale_pos.le (test_nn hn _)).trans (major hn hx)))
  rw [sum_image hinj]
  refine sum_le_sum fun p hp => ?_
  have hx := hmem p hp
  have hh := (mem_filter.mp hx).2
  have he : test N (N-(g p).1*(g p).2) = 1 := by
    rw [test_eq hn,← payment_eq hn (x:=g p) hh]
    exact prime_eq hn hh (by rw [hback p hp]; exact (factor hn (hs hp)).1)
      (by rw [hback p hp]; exact (mem_filter.mp hp).2)
  have hv := major hn hx
  rw [he,mul_one] at hv
  rw [show f p = (excess N p * (89/23)) * scale from mul_comm _ _]
  exact mul_le_mul (hprice p hp) hv scale_pos.le (price_bounds _ _).1


def volume (N : ℕ) := ∑ x ∈ region N, price N x.2
def proj (N : ℕ) (t : Pair) := ((starRingEnd ℂ) (t.2 N) * twist N t.2).re
def low (N q : ℕ) := ∑ t ∈ atMod (capN N) q, if U N < t.1 then 0 else proj N t
def bias (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * low N q

theorem proj_eq (N : ℕ) (t : Pair) :
    proj N t = ∑ x ∈ region N, price N x.2 * atom N (x.1*x.2) t := by
  unfold proj twist atom
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem spectral (N : ℕ) :
    total N = ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
      (volume N + ∑ t ∈ atMod (capN N) q, proj N t) := by
  unfold total completed
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have h : volume N + ∑ t ∈ atMod (capN N) q, proj N t =
      ∑ x ∈ region N, price N x.2 * kernel N (x.1*x.2) q := by
    simp_rw [proj_eq]
    rw [sum_comm,volume,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [kernel,mul_add,mul_one,mul_sum]
  rw [h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem proj_le (N : ℕ) (t : Pair) : |proj N t| ≤ ‖twist N t.2‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (t.2.norm_le_one _)

theorem truncate (hn : threshold ≤ N) (he : Even N) :
    total N ≤ mass N * volume N + bias N + (N:ℝ) / (10^25 * log N ^ 4) := by
  refine le_trans ?_ (add_le_add le_rfl (tail hn he))
  have hsub : ∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ *
        ∑ t ∈ atMod (capN N) q, (if U N < t.1 then ‖twist N t.2‖ else 0) ≤
        largeMod N (fun t => ‖twist N t.2‖) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q _ _
    exact mul_nonneg (by positivity) (sum_nonneg fun t _ => by split <;> positivity)
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [spectral,mass,bias,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  rw [low,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp only [ht,ite_true,mul_zero,zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
      (proj_le N t) (abs_nonneg _) (by positivity)
  simp [ht]

theorem regroup (N : ℕ) :
    bias N = ∑ x ∈ A86N09.conductors N, response N x.1 * proj N x := by
  unfold bias low atMod
  simp only [sum_filter,mul_sum]
  rw [sum_comm,A86N09.conductors,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hc : (x.1:ℝ) ≤ Product85.U N
  · have eq : (∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
        (if x.1 ∣ q then (if Product85.U N < x.1 then 0 else proj N x) else 0)) =
        response N x.1 * proj N x := by
      rw [response,sum_mul]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hd : x.1 ∣ q <;> simp [hd,not_lt.mpr hc]
    rw [eq]
    by_cases hd : x.1 ∈ A86N09.factors N
    · rw [ite_eq_left ⟨hc,hd⟩]
    simp [hd,A86N09.response_zero hd]
  simp [hc,not_le.mp hc]

theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale * tailCost N ≤ 8.001617521 * CN N / log N * volume N +
      (∑ t ∈ A86N09.conductors N, response N t.1 * proj N t) + H N / 10^24 := by
  have hv : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1
  rw [← regroup]
  linarith only [switched hn,truncate hn he,A86N09.endpoints hn,A86N09.distribution_cost hn,
    P13.hpos (above hn),mul_le_mul_of_nonneg_right (A86N09.mass_bound hn he) hv]

open Product86 (exceptionSet)
variable {t : Pair}
theorem split_twist (N : ℕ) (χ : DirichletCharacter ℂ q) :
    twist N χ = ∑ m ∈ outer N, (price N m:ℂ) * χ m * pref N χ (N/m) := by
  unfold twist region
  rw [sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro m hm
  have h0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [pref,sum_filter,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.le_div_iff_mul_le h0,Nat.cast_mul,map_mul,mul_ite,mul_zero]
  split <;> ring

theorem character (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) :
    ‖twist N t.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hs : ∑ m ∈ outer N, (m:ℝ)⁻¹ ≤ 1 + log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans h
  rw [split_twist]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10^7 * (N:ℝ) / log N ^ 13)).trans ?_))
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
    have hp : price N m * ‖t.2 m‖ ≤ 1 :=
      (mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)).trans (price_bounds _ _).2
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ((short_sum hn ht he _).trans ?_)
    have hd : ((N/m:ℕ):ℝ) ≤ N / (m:ℝ) := (le_div_iff₀ hm0).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)).trans_eq
      (by ring)
  · have hne : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
    field_simp
    linarith only [hL]


/- Apply A86N20's primitive count to the new weighted twist. -/
namespace Short
open A80N05 (active)
variable {T : Finset Pair}
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ A80N05.low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : A80N05.low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary N T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinary
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary N T) (ordinary_nn N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

private theorem log_large (hn : threshold ≤ N) : 10^140 ≤ log N := by
  have h : 10^140 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^140 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 140 ≤ 14000 by decide)
  exact (show (10:ℝ)^140 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem ordinary_total (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (ordinary_sharp hn he h).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Only the exact projections from the prescribed exceptional set remain. -/
def exrow (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ A80N05.low N N ∩ T, if p.1 ∣ q then proj N p else 0
theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    exrow N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj N p else 0 := by
  have hs : ((A80N05.low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,A80N05.low,A80N05.active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [exrow,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]


theorem remove_regular (hn : threshold ≤ N) (he : Even N) :
    bias N ≤ (∑ t ∈ exceptionSet N, response N t.1 * proj N t) + H N / 10^241 := by
  have hoff := ordinary_total hn he (T:=exceptionSet N) (fun _ ht hx => character hn ht hx)
  have hfee : ∑ q ∈ moduli N, fee N (exceptionSet N) q ≤ H N / 10^241 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fee_nn _ _ _)).trans
      (hoff.trans (A86N20.error_H hn))
  have hsub : exceptionSet N ⊆ A80N05.low N N := filter_subset _ _
  rw [← inter_eq_right.mpr hsub]
  refine le_trans ?_ (add_le_add le_rfl hfee)
  unfold bias response
  simp only [sum_mul]
  rw [sum_comm (s:=A80N05.low N N ∩ exceptionSet N), ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hsum : (∑ t ∈ A80N05.low N N ∩ exceptionSet N,
      (if t.1 ∣ q then weight N q / (q.totient:ℝ) else 0) * proj N t) =
      weight N q / (q.totient:ℝ) * exrow N (exceptionSet N) q := by
    rw [exrow,mul_sum]
    exact sum_congr rfl fun t _ => by split <;> simp
  rw [hsum,row_eq (mem_filter.mp hq).1,low,fee,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp [ordinary,ht]
  by_cases he' : t ∈ exceptionSet N
  · simp [ordinary,ht,he']
  simp only [ordinary,ht,he',ite_false,mul_zero,zero_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
    (proj_le N t) (abs_nonneg _) (by positivity)
end Short

theorem volume_nn (N : ℕ) : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1

theorem norm_le_volume (N : ℕ) (t : Pair) : |proj N t| ≤ volume N := by
  refine (proj_le N t).trans ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
  exact mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)

theorem exceptional (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ exceptionSet N, response N t.1 * proj N t) ≤
      (8.001617521 * (1 / 10^40)) * CN N / log N * volume N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty]
    exact mul_nonneg (by positivity) (volume_nn _)
  obtain ⟨_,z,hz⟩ := mem_filter.mp h
  rw [Product86.single hn hz,sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he (Page81.large hn hz))
    (norm_le_volume N t) (abs_nonneg _) (by positivity)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    tailCost N ≤ 8.001617522 * CN N / log N * volume N + H N / 10^23 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp := mul_nonneg (div_nonneg hc hl) (volume_nn N)
  have h := estimate hn he
  rw [← regroup,scale] at h
  have hexc := exceptional hn he
  simp only [mul_div_assoc, mul_assoc] at hexc h ⊢
  linarith only [h,Short.remove_regular hn he,hexc,hp,P13.hpos (above hn)]


#print axioms tail_bound

open C86N05 (strip W)
open private Article169.BG06.large from Route57.G06
open A88N04 (Tri val first fiber lastSet runway K eps cost base)
open private Article169.A88N04.index Article169.A88N04.P_nn Article169.A88N04.massW
  Article169.A88N04.step Article169.A88N04.finish from A88N04
variable {a s u : ℝ}
def sectionCost (N r : ℕ) := ∑ m ∈ outer N with r*m ≤ N, price N m

private theorem dispatch (hn : threshold ≤ N) (hr : r ∈ anchors N) (ha : a ≤ 0.2485) :
    sectionCost N r ≤ runway N r a := by
  let S := (outer N).filter fun m => r*m ≤ N ∧ 0 < price N m
  let f (x : Tri) := A88N04.P (size N x.1) (size N x.2.1)
  let R := ((first N r).filter fun i => a ≤ size N i).sigma fun i =>
    (A88N04.second N r i).sigma (lastSet N r i)
  have he : sectionCost N r = ∑ m ∈ S, price N m := by
    symm
    refine sum_subset (fun m h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩) ?_
    intro m hm h
    exact le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,hp⟩)) (price_bounds _ _).1
  have ex (m : ℕ) (hm : m ∈ S) : ∃ x ∈ R, val x = m ∧ price N m ≤ f x := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hm
    have h4 : 0.132 < A88N04.price N m := by
      by_contra hh
      rw [price,ite_eq_right hh] at h3
      exact lt_irrefl _ h3
    obtain ⟨x,hx,hv,hp⟩ := Article169.A88N04.index hn hr h1 h2 (lt_trans (by norm_num) h4)
    obtain ⟨hi,hj⟩ := mem_sigma.mp hx
    have h5 : a ≤ size N x.1 := by
      have h6 := hp.trans (min_le_left _ _)
      linarith only [h6,h4,ha]
    exact ⟨x,mem_sigma.mpr ⟨mem_filter.mpr ⟨hi,h5⟩,hj⟩,hv,by rw [price,ite_eq_left h4]; exact hp⟩
  choose! g hg hg' hf using ex
  have hi : Set.InjOn g S := fun m hm n hn h => (hg' m hm).symm.trans (by rw [h,hg' n hn])
  have hs : S.image g ⊆ R := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact hg m hm
  rw [he]
  refine le_trans (b:=∑ x ∈ R, f x) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=f) ?_)
    · rw [sum_image hi]
      exact sum_le_sum hf
    intro x hx _
    obtain ⟨hi,h⟩ := mem_sigma.mp hx
    exact Article169.A88N04.P_nn (mem_filter.mp (mem_filter.mp hi).1).2.1
      (mem_filter.mp (mem_sigma.mp h).1).2.1
  simp only [R,runway,fiber,sum_sigma,f,sum_const,nsmul_eq_mul,le_refl]

def block (N : ℕ) (s : ℝ) := ∑ r ∈ anchors N with s ≤ size N r, sectionCost N r

private theorem advance (hn : threshold ≤ N) {R T F : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hF : 0 ≤ F) (hh : ∀ r ∈ anchors N, s ≤ size N r → size N r ≤ u →
      sectionCost N r ≤ K N r * F)
    (hc : cost s u * F + T ≤ R) (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R := by
  let D := (anchors N).filter fun r => s ≤ size N r ∧ size N r < u
  have he : block N s = (∑ r ∈ D, sectionCost N r) + block N u := by
    have hd : Disjoint D ((anchors N).filter fun i => u ≤ size N i) :=
      disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2
    have eq : ((anchors N).filter fun i => s ≤ size N i) =
        D ∪ ((anchors N).filter fun i => u ≤ size N i) := by
      ext i
      simp only [mem_filter,mem_union,D]
      constructor
      · rintro ⟨hi,h⟩
        exact (lt_or_ge (size N i) u).imp (fun h' => ⟨hi,h,h'⟩) (fun h' => ⟨hi,h'⟩)
      rintro (⟨hi,h,_⟩|⟨hi,h⟩)
      · exact ⟨hi,h⟩
      exact ⟨hi,hu.trans h⟩
    rw [block,eq,sum_union hd]
    rfl
  have h0 : 0 < u := by linarith
  have hsub : D ⊆ strip N s u := by
    intro r hr
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
    have pr := anchor_prime hr
    have hl := log_pos (Article169.BG06.large hn)
    have hlt : r < N := by
      have h := Nat.le_floor_iff (by unfold A88N04.top; positivity : 0 ≤ A88N04.top N) |>.mp
        (mem_Ioc.mp (mem_filter.mp hr).1).2
      have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) h
      rw [A88N04.top,log_rpow (zero_lt_one.trans (Article169.BG06.large hn))] at h1
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (zero_lt_one.trans
        (Article169.BG06.large hn))).mp (by linarith only [h1,hl])
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,h1,h2.le⟩
  have hw : (∑ r ∈ D, (r:ℝ)⁻¹) ≤ cost s u := by
    have hj := C86N10.triangle (S:=D) hn (le_trans (by norm_num) hs) hu (fun r hr =>
      ⟨anchor_prime (mem_filter.mp hr).1,(mem_filter.mp hr).2.1,(mem_filter.mp hr).2.2.le⟩)
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (Article169.A88N04.massW hn hs hu hsub) h0.le)
      (div_le_div_of_nonneg_right hj h0.le))
    rw [sum_div,sum_div,← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    unfold W
    field_simp
    ring
  have hl := log_natCast_nonneg N
  have hpos : 0 ≤ 1.00002 * ((N:ℝ)/log N) := by positivity
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hpos)
  rw [mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hF) hpos)) ht
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  rw [← mul_assoc]
  exact hh r hr h1 h2.le

open private Article169.A88N04.cert6_3 Article169.A88N04.cert6_4 Article169.A88N04.cert6_5 from A88N04
private theorem row6 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.130288 ≤ size N r) (hu : size N r ≤ 0.134503) :
    sectionCost N r ≤ K N r * 0.0105204418 := by
  refine (dispatch hn hr (by norm_num : (0.239261604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0051723949) Article169.A88N04.cert6_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0014393154) Article169.A88N04.cert6_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert6_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert5_3 Article169.A88N04.cert5_4 Article169.A88N04.cert5_5 from A88N04
private theorem row5 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.126073 ≤ size N r) (hu : size N r ≤ 0.130288) :
    sectionCost N r ≤ K N r * 0.0108710404 := by
  refine (dispatch hn hr (by norm_num : (0.239823604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0053483198) Article169.A88N04.cert5_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0014910513) Article169.A88N04.cert5_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert5_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert4_3 Article169.A88N04.cert4_4 Article169.A88N04.cert4_5 from A88N04
private theorem row4 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.121858 ≤ size N r) (hu : size N r ≤ 0.126073) :
    sectionCost N r ≤ K N r * 0.0112213933 := by
  refine (dispatch hn hr (by norm_num : (0.240385604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0055233414) Article169.A88N04.cert4_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0015419285) Article169.A88N04.cert4_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert4_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert3_3 Article169.A88N04.cert3_4 Article169.A88N04.cert3_5 from A88N04
private theorem row3 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.117643 ≤ size N r) (hu : size N r ≤ 0.121858) :
    sectionCost N r ≤ K N r * 0.0115708149 := by
  refine (dispatch hn hr (by norm_num : (0.240947604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0056969363) Article169.A88N04.cert3_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0015914684) Article169.A88N04.cert3_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert3_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert2_3 Article169.A88N04.cert2_4 Article169.A88N04.cert2_5 from A88N04
private theorem row2 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.113428 ≤ size N r) (hu : size N r ≤ 0.117643) :
    sectionCost N r ≤ K N r * 0.0119195019 := by
  refine (dispatch hn hr (by norm_num : (0.241509604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0058690662) Article169.A88N04.cert2_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0016396563) Article169.A88N04.cert2_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert2_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert1_3 Article169.A88N04.cert1_4 Article169.A88N04.cert1_5 from A88N04
private theorem row1 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.109213 ≤ size N r) (hu : size N r ≤ 0.113428) :
    sectionCost N r ≤ K N r * 0.0122670247 := by
  refine (dispatch hn hr (by norm_num : (0.242071604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0060397123) Article169.A88N04.cert1_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0016864748) Article169.A88N04.cert1_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert1_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
open private Article169.A88N04.cert0_3 Article169.A88N04.cert0_4 Article169.A88N04.cert0_5 from A88N04
private theorem row0 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.104998 ≤ size N r) (hu : size N r ≤ 0.109213) :
    sectionCost N r ≤ K N r * 0.0126136431 := by
  refine (dispatch hn hr (by norm_num : (0.242633604:ℝ) ≤ 0.2485)).trans ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0062087791) Article169.A88N04.cert0_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0.0017318936) Article169.A88N04.cert0_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine Article169.A88N04.step hn hr hs hu (by norm_num) (T:=0) Article169.A88N04.cert0_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact Article169.A88N04.finish hs (by norm_num)
theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.00287786432 := by
  have ha (r : ℕ) (hr : r ∈ anchors N) : 0.104998 ≤ size N r ∧ size N r < 0.134503 := by
    have hL := log_pos (Article169.BG06.large hn)
    have h0 := zero_lt_one.trans (Article169.BG06.large hn)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    have h1' := log_lt_log (by unfold base; positivity : 0 < base N)
      ((Nat.floor_lt (by unfold base; positivity)).mp h1)
    have h2' := log_le_log hr' ((Nat.le_floor_iff (by unfold A88N04.top; positivity)).mp h2)
    rw [base,log_rpow h0] at h1'
    rw [A88N04.top,log_rpow h0] at h2'
    unfold size
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [h1',h2',hL]
  have he : ((anchors N).filter fun r => 0.134503 ≤ size N r) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      (ha r (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
  have hv : volume N = block N 0.104998 := by
    rw [volume,region,sum_filter,sum_product,block,filter_true_of_mem (fun r hr => (ha r hr).1)]
    simp only [sectionCost,sum_filter]
  rw [hv]
  refine advance hn (T:=0.00238127825) (by norm_num) (by norm_num) (by norm_num) (row0 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00191663743) (by norm_num) (by norm_num) (by norm_num) (row1 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00148164192) (by norm_num) (by norm_num) (by norm_num) (row2 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00107424407) (by norm_num) (by norm_num) (by norm_num) (row3 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00069259073) (by norm_num) (by norm_num) (by norm_num) (row4 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00033501820) (by norm_num) (by norm_num) (by norm_num) (row5 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0) (by norm_num) (by norm_num) (by norm_num) (row6 hn) (by norm_num [cost,eps]) ?_
  rw [block,he, sum_empty,mul_zero]
#print axioms volume_bound

end Article169.B89N03.Quartic

namespace Article169.B89N03
open Finset Real Sift Charge55
open V04 (size)
open A88N15 (triples)
open C86N03 (single)
open C86N04 (four)
open A85N11 (adjusted)
variable {N p : ℕ}

theorem four_excess (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ four N, excess N p) ≤ 0.005951064 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (Quartic.volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.00287786432) =
    (8.001617522 * 1.00002 * 0.00287786432) * H N by unfold H; ring] at h
  have ht := Quartic.tail_bound hn he
  rw [Quartic.tailCost,← sum_mul] at ht
  linarith only [h,ht,P13.hpos (above hn)]

theorem single_excess (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ single N, excess N p) ≤ 0.090410789 * H N := by
  have eq : single N = triples N ∪ four N := by
    ext p
    simp only [C86N03.single,A88N15.triples,C86N04.four,mem_filter,mem_union]
    constructor
    · rintro ⟨ht,hb⟩
      rcases A85N11.ranks hn (mem_filter.mp ht).1 with h|h
      · exact .inl ⟨ht,hb,h⟩
      exact .inr ⟨ht,hb,h⟩
    rintro (⟨h,hb,_⟩|⟨h,hb,_⟩) <;> exact ⟨h,hb⟩
  have hd : Disjoint (triples N) (four N) := by
    apply disjoint_left.mpr
    intro p h1 h2
    have := (mem_filter.mp h1).2.2
    have := (mem_filter.mp h2).2.2
    omega
  rw [eq,sum_union hd]
  linarith only [triple_excess hn he,four_excess hn he]

#print axioms triple_excess
#print axioms four_excess
#print axioms single_excess

open A81N07 (u stage hits)
open Base60 (b)
open Unified77 (free)
open C86N02 (latePay marks)
open A88N08 (value)
open private Article169.A81N07.facts Article169.A81N07.side_cnt Article169.A81N07.mid_cnt
  Article169.A81N07.cnt Article169.A81N07.free_sub from A81N07
open private Article169.A88N03.cap Article169.A88N03.subset from A88N03
open private Article169.BQ16.side_eq from Route60.Q16
local notation "facts" => Article169.A81N07.facts

/-- The joint prime-factor support excludes e.g. (4,5) and (5,4). -/
theorem room (hn : threshold ≤ N) (hf : p ∈ free N) :
    1050*b N p + 1345*u N p < 10000 := by
  let L := (A81N07.left N).filter fun r => r ∣ N-p
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  have hm := mem_filter.mp (mem_filter.mp hs).1
  have pr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := Nat.sub_lt (pr.pos.trans hlt) pr.pos
  have ht : size N (N-p) < 1 := by
    rw [size,div_lt_one (Real.log_pos (by exact_mod_cast hm.2.1.trans hN))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)
  have hsub : L ∪ marks N p ⊆ (N-p).primeFactors := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨h,hd⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(facts hn h).1,hd,(zero_lt_one.trans hm.2.1).ne'⟩
    obtain ⟨h,hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(facts hn h).1,hd,(zero_lt_one.trans hm.2.1).ne'⟩
  have hd : Disjoint L (marks N p) := by
    refine disjoint_left.mpr fun q hr hq => ?_
    exact (facts hn (mem_filter.mp hr).1).2.2.2.not_ge (facts hn (mem_filter.mp hq).1).2.2.1
  have hl : (∑ _q ∈ L, (0.105:ℝ)) + (∑ _q ∈ marks N p, (0.1345:ℝ)) < 1 := by
    rw [← (BG19.clean_sizes hc).2] at ht
    refine lt_of_le_of_lt ?_ ht
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
      div_nonneg (log_natCast_nonneg q) (log_natCast_nonneg N)))
    rw [sum_union hd]
    exact add_le_add (sum_le_sum fun q hq => (facts hn (mem_filter.mp hq).1).2.2.1)
      (sum_le_sum fun q hq => (facts hn (mem_filter.mp hq).1).2.2.1)
  have hL : L.card = b N p := Article169.A81N07.side_cnt hn hs
  have hM : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hL,hM] at hl
  exact_mod_cast (show 1050*(b N p:ℝ)+1345*(u N p:ℝ) < 10000 by linarith only [hl])

/-- Each extra medium hit and the pure side triples have an explicit
    nonnegative remainder. Units are millionths. -/
def bonus (i t : ℕ) : ℕ :=
  if i = 1 then 47467*t else if i = 2 then 59184*t else if i = 3 then 10900+24901*t else 0

private theorem table : ∀ i ∈ range 12, ∀ t ∈ range 12, 1050*i + 1345*t < 10000 →
    1 ≤ i → 2 ≤ i+t →
    let lhs := 178000 + 86000*i.choose 2 + bonus i t
    lhs + 48375*(i*t) ≤ 132000*i + 57000*i.choose 3 + 178000*t ∧
    lhs + 34283*(i*t) ≤ 132000*i + 50900*i.choose 3 + 127750*t := by decide +kernel

def P (c : ℝ) (i : ℕ) : ℝ :=
  0.132*i - 0.086*i.choose 2 + c*i.choose 3

def give (N p : ℕ) : ℝ :=
  (if b N p = 1 ∧ u N p = 0 then max (latePay N p - 0.046) 0 else latePay N p) +
  (bonus (b N p) (u N p):ℝ) / 1000000

theorem give_nn (N p : ℕ) : 0 ≤ give N p := by
  refine add_nonneg ?_ (by positivity)
  split
  · exact le_max_right _ _
  exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _

private theorem raw_price (hn : threshold ≤ N) (hf : p ∈ free N) :
    Exact78.raw N p + latePay N p + 0.12775 * u N p ≤ 0.178 := by
  have hm : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  have hd : C86N02.debit N p ≤ 0.05025 * u N p := by
    rw [← hm,mul_comm,← nsmul_eq_mul,← sum_const,C86N02.debit]
    refine sum_le_sum fun q hq => ?_
    unfold C86N02.rate
    linarith only [(facts hn (mem_filter.mp hq).1).2.2.2]
  linarith only [hd,C86N02.raw_split hn hf]

theorem price_row (hn : threshold ≤ N) (hf : p ∈ free N) (hp : 0 < b N p) :
    value N p + give N p + 0.048375 * hits N p ≤ P 0.057 (b N p) +
      (if p ∈ single N then excess N p else 0) ∧
    Exact78.raw N p + give N p + 0.034283 * hits N p ≤ P 0.0509 (b N p) +
      (if p ∈ single N then excess N p else 0) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hh := Article169.A88N03.cap hs
  by_cases h : b N p = 1 ∧ u N p = 0
  · obtain ⟨hb,hu⟩ := h
    have h2 : BQ16.countAt N p 2 < 3 := by have := Article169.BQ16.side_eq hs; omega
    have hm : (marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
    have hd : C86N02.debit N p = 0 := by rw [C86N02.debit,card_eq_zero.mp hm,sum_empty]
    have ha : adjusted N p = Exact78.raw N p := by
      rw [A85N11.adjusted_eq hf hn,Nat.choose_eq_zero_of_lt h2]
      simp [hits,hb,hu]
    have hv : Exact78.raw N p = 0.178 - latePay N p := by
      rw [C86N02.raw_split hn hf,hd,hu]
      norm_num
    have he : max (adjusted N p - 0.132) 0 = if p ∈ single N then excess N p else 0 := by
      split
      · rfl
      next ho =>
        have hx : adjusted N p ≤ 0 := le_of_not_gt fun hpos => ho
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hpos⟩,by omega⟩,hb⟩)
        exact max_eq_right (by linarith only [hx])
    rw [← he,ha,hv]
    norm_num [give,value,P,hits,hb,hu,bonus,Nat.choose]
    simp only [max_def]
    split_ifs <;> linarith
  have h0 : p ∉ single N := fun ha => h (C86N03.single_shape ha)
  have ht := table (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
    (room hn hf) hp (by omega)
  have hv := (Nat.cast_le (α:=ℝ)).mpr ht.1
  have hr := (Nat.cast_le (α:=ℝ)).mpr ht.2
  push_cast at hv hr
  simp only [give,ite_eq_right h,ite_eq_right h0,add_zero,hits,value,P]
  constructor
  · linarith only [hv]
  linarith only [hr,raw_price hn hf]

#print axioms price_row

open A88N08 (side zeros)

theorem side_subset (hn : threshold ≤ N) : side N ⊆ stage N :=
  fun _ hp => Article169.A88N03.subset hn (mem_sdiff.mp hp).1

private theorem side_pos (hp : p ∈ side N) : 0 < b N p :=
  Nat.pos_of_ne_zero fun hb => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hb⟩)

theorem exact_single (N : ℕ) : (side N).filter (· ∈ single N) = single N := by
  refine filter_mem_eq_inter.trans (inter_eq_right.mpr ?_)
  intro p hp
  have hf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact mem_sdiff.mpr ⟨hf,fun hz => by
    have := (mem_filter.mp hz).2
    have := (mem_filter.mp hp).2
    omega⟩

def withheld (N : ℕ) (c : ℝ) :=
  (∑ p ∈ side N, give N p) + ∑ p ∈ stage N \ side N, P c (b N p)

theorem withheld_nn (N : ℕ) {c : ℝ} (hc : 0.0509 ≤ c) : 0 ≤ withheld N c := by
  refine add_nonneg (sum_nonneg fun _ _ => give_nn _ _) (sum_nonneg fun p hp => ?_)
  have hl := Article169.A88N03.cap (mem_filter.mp (mem_sdiff.mp hp).1).1
  have hb : b N p ≤ 11 := by omega
  have hh : 0 ≤ P 0.0509 (b N p) := by
    interval_cases b N p <;> norm_num [P,Nat.choose]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))

theorem combine (hn : threshold ≤ N) (he : Even N) (f : ℕ → ℝ) (c k : ℝ)
    (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hr : ∀ p ∈ side N, f p + give N p + k * hits N p ≤
        P c (b N p) + (if p ∈ single N then excess N p else 0)) :
    (∑ p ∈ side N, f p) + withheld N c ≤
      (0.132*2.7829312 - 0.086*0.184517233 + c*0.072005 - k*0.152623892813 +
        0.090410789) * H N := by
  have h := sum_le_sum hr
  have h0 : ∑ p ∈ zeros N, hits N p = 0 :=
    sum_eq_zero fun _ hp => by simp [hits,(mem_filter.mp hp).2]
  have hi : (∑ p ∈ side N, hits N p) = ∑ p ∈ free N, hits N p := by
    rw [A88N08.side,sum_sdiff_eq_sub (show zeros N ⊆ free N from filter_subset _ _),h0,sub_zero]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,hi,← sum_filter,exact_single] at h
  have ht : (∑ p ∈ stage N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have hd : (∑ p ∈ stage N, P c (b N p)) = 0.132 * C86N08.singles N -
      0.086 * C86N08.stagePairs N + c * (∑ p ∈ stage N, ((b N p).choose 3:ℝ)) := by
    simp only [P,sum_add_distrib,sum_sub_distrib,← mul_sum,C86N08.singles,C86N08.stagePairs]
  rw [withheld,sum_sdiff_eq_sub (side_subset hn)]
  linarith only [h,hd,C86N08.singles_upper hn he,C86N08.stage_lower hn he,
    mul_le_mul_of_nonneg_left (ht.trans (C86N03.cube_upper hn he)) hc,
    mul_le_mul_of_nonneg_left (A86N11.incidence hn he) hk,single_excess hn he]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N +
      withheld N 0.0509 + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤
      A88N03.zero N + 0.417266925 * H N := by
  have h := combine hn he (Exact78.raw N) 0.0509 0.034283 (by norm_num) (by norm_num)
    (fun _ hp => (price_row hn (mem_sdiff.mp hp).1 (side_pos hp)).2)
  have hs : (∑ p ∈ side N, Exact78.raw N p) + A88N03.zero N = Exact78.signed N :=
    sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)
  linarith only [h,hs,Balance78.separate hn,A88N03.spent_lower hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.027949629432707406 * H N + withheld N 0.0509 + 0.0115 * Fine66.cube N 2 +
      0.356 * A78N17.plus00 N + A88N14.reserve N <
      A88N03.zero N + 0.178 * Close86.gap N := by
  linarith only [direct hn he,A88N14.direct hn he]

def returns (N : ℕ) := A88N08.kept N + A88N08.outside N + A88N08.reserve N + withheld N 0.057

theorem returns_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returns N :=
  add_nonneg (add_nonneg (add_nonneg (A88N08.kept_nn hn he) (A88N08.outside_nn hn))
    (A88N08.reserve_nn N)) (withheld_nn N (by norm_num))

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + returns N ≤ Cut87.bill N (C86N01.blank N) + 0.380914672 * H N := by
  have h := combine hn he (value N) 0.057 0.048375 (by norm_num) (by norm_num)
    (fun _ hp => (price_row hn (mem_sdiff.mp hp).1 (side_pos hp)).1)
  have hs : (∑ p ∈ side N, value N p) + (∑ p ∈ zeros N, value N p) = ∑ p ∈ free N, value N p :=
    sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)
  change Close87.left N + returns N ≤ A88N08.clear N + _
  unfold returns
  linarith only [h,hs,A88N08.exact_left hn,A88N08.zero_cancel hn,C86N08.pairs_lower hn he,
    P13.hpos (above hn)]

#print axioms direct
#print axioms margin
#print axioms returns_nn
#print axioms left

theorem marked (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N03.single N) - Panel87.credit N + returns N ≤ 0.380914672 * H N := by
  have h : C86N02.rest N = Cut87.bill N (C86N03.single N) +
      Cut87.bill N (C86N01.blank N) := by
    have hs : C86N01.blank N ⊆ Cut87.plain N := by
      intro p hp
      obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
      have := (mem_filter.mp h).2.2
      omega
    have hh : Cut87.plain N \ C86N01.blank N = C86N03.single N := by
      ext p
      simp only [Cut87.plain,C86N01.blank,C86N03.single,C86N02.single,mem_sdiff,mem_filter]
      by_cases ht : p ∈ B86N11.thin N
      · have := (mem_filter.mp ht).2
        simp only [ht,true_and]
        omega
      simp [ht]
    rw [← hh,Cut87.bill,Cut87.bill,sum_sdiff hs]
    rfl
  have hl := left hn he
  rw [Close87.left,h] at hl
  linarith only [hl]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Cut87.bill N (A88N11.removed N) + returns N ≤ 0.778415872 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : Cut87.bill N (A88N11.inner N) ≤ Cut87.bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hh : Cut87.plain N \ C86N01.blank N = C86N03.single N := by
    ext p
    simp only [Cut87.plain,C86N01.blank,C86N03.single,C86N02.single,mem_sdiff,mem_filter]
    by_cases ht : p ∈ B86N11.thin N
    · have := (mem_filter.mp ht).2
      simp only [ht,true_and]
      omega
    simp [ht]
  have hx := A88N11.panel_split N
  rw [hh] at hx
  linarith only [ht,hx,A88N10.zero_bill hn he,marked hn he]

#print axioms marked
#print axioms panel

/-- The only part of the old late return consumed by the new cap.
    The deduction stops at 0.046 even on a negative singleton. -/
def drawn (N : ℕ) := ∑ p ∈ side N, if b N p = 1 ∧ u N p = 0
    then min (latePay N p) 0.046 else 0

def additional (N : ℕ) :=
  0.178 * A88N08.excess N +
    (∑ p ∈ side N, (bonus (b N p) (u N p):ℝ) / 1000000) +
    ∑ p ∈ stage N \ side N, P 0.057 (b N p)

theorem reconciliation (N : ℕ) :
    returns N + drawn N = A88N11.signedSaving N + additional N := by
  have hs : (∑ p ∈ side N, give N p) + drawn N =
      (∑ p ∈ side N, A88N11.keep N p) +
      ∑ p ∈ side N, (bonus (b N p) (u N p):ℝ) / 1000000 := by
    rw [drawn,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hb : b N p ≠ 0 := (side_pos hp).ne'
    simp only [give,A88N11.keep,hb,false_and,ite_false]
    split
    · rcases le_total (latePay N p) 0.046 with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
        ring
      rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
    ring
  have hz : A88N08.reserve N = (∑ p ∈ zeros N, A88N11.keep N p) + 0.178 * A88N08.excess N := by
    rw [A88N08.reserve,A88N08.excess,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hb : b N p = 0 := (mem_filter.mp hp).2
    by_cases h : u N p = 0
    · simp [A88N08.reserveAt,A88N11.keep,hb,h]
    simp only [A88N08.reserveAt,A88N11.keep,hb,h,true_and,ite_false,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h),Nat.cast_one]
    ring
  have ht : (∑ p ∈ side N, A88N11.keep N p) + (∑ p ∈ zeros N, A88N11.keep N p) =
      ∑ p ∈ free N, A88N11.keep N p := sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)
  unfold returns A88N08.kept A88N08.outside withheld A88N11.signedSaving additional
  linarith only [hs,hz,ht]

theorem returns_floor (hn : threshold ≤ N) :
    0.00013898422389 * H N + 0.356 * A78N17.plus00 N + 0.178 * A79N13.anchorErr N +
      A88N14.reserve N ≤ returns N := by
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold returns A88N08.kept
  linarith only [hc,A88N14.credit hn,A88N08.outside_nn hn,A88N08.reserve_nn N,
    withheld_nn N (by norm_num : (0.0509:ℝ) ≤ 0.057)]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.77827688777611 * H N ∧
    Close87.left N ≤ 0.84328958557611 * H N ∧
    Balance87.thinNet N ≤ 0.92557785557611 * H N := by
  have h : 0.00013898422389 * H N ≤ returns N := by
    linarith only [returns_floor hn,A78N17.plus_nonneg N,A79N13.anchorErr_nonneg N,
      A88N14.reserve_nn hn he]
  have hl : Close87.left N ≤ 0.84328958557611 * H N := by
    linarith only [h,left hn he,A88N11.bare hn he]
  exact ⟨by linarith only [h,panel hn he,A88N11.removed_nn N],hl,
    by linarith only [hl,A88N11.shift hn he]⟩

#print axioms reconciliation
#print axioms returns_floor
#print axioms absolute
end Article169.B89N03
