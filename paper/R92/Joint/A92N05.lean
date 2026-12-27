import Close91
import B90N03

/-! Refunds for the switched regions with the moving lower limit.
A larger final factor with the same remainder makes a prime pair redundant.
All sieve payments on nonprime remainders are retained separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N05
open Finset Real
open A90N09 (pay_nn)
open A90N09.Joint (payment weight z cutPrimes)
open A90N09.Lift (restrict admissible Admissible full distribution)
open A90N09.Joint.Flex (collect exceptional_cost)
open A88N05 (region survivors outputs onAP)
open C86N05 (rem)
open Product86 (exceptionSet)
open Move90 (high high_band)
open A90N18 (core wing Y)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ} {S R X : Finset ℕ}

def coeff : ℝ := 8.000000000000000015 * (1 + 1/10^40)

theorem strict_rate : coeff < 8.000000000000000016 := by norm_num [coeff]

theorem price (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (high N) N, payment N (weight N) x) ≤
      coeff * CN N / log N * (region S (high N) N).card + H N / 10^125 := by
  let T := high N
  have h : (∑ q ∈ A90N09.Joint.moduli N, weight N q * full S T N q) -
      (∑ q ∈ A90N09.Joint.moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S T hn (high_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ A90N09.Joint.moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hm := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  unfold coeff
  rw [mul_add,mul_one,add_mul,add_div,add_mul]
  linarith only [h,eq,hm,Precision91.unit_loss hn hs,exceptional_cost S T hn he,P13.hpos (above hn)]

abbrev domain (N : ℕ) (R : Finset ℕ) := region (restrict R N) (high N) N
abbrev good (N : ℕ) (R : Finset ℕ) := survivors (restrict R N) (high N) N

def redundant (N : ℕ) (R : Finset ℕ) :=
  (good N R).filter fun x ↦ ∃ y ∈ domain N R, rem N y = rem N x ∧ x.2 < y.2

def rejected (N : ℕ) (R : Finset ℕ) : ℝ :=
  ∑ x ∈ domain N R \ good N R, payment N (weight N) x

def rough (N : ℕ) (R : Finset ℕ) :=
  (domain N R \ good N R).filter fun x ↦ ∀ p ∈ cutPrimes N, ¬ p ∣ rem N x

theorem rejected_lower (hn : threshold ≤ N) (R : Finset ℕ) :
    ((rough N R).card : ℝ) ≤ rejected N R := by
  unfold rough rejected
  rw [← sum_boole]
  exact sum_le_sum fun x hx ↦ A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hx).1

/-- Count just the pair with largest last prime in each nonempty fibre. -/
theorem select_max (hX : X ⊆ outputs (restrict R N) (high N) N) :
    X.card + (redundant N R).card ≤ (good N R).card := by
  have hs : redundant N R ⊆ good N R := filter_subset _ _
  have hm : X ⊆ (good N R \ redundant N R).image (rem N) := by
    intro p hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp (hX hp)
    obtain ⟨x,hx,hxp⟩ := mem_image.mp hi
    let F := (domain N R).filter fun y ↦ rem N y = p
    have hf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxp⟩⟩
    obtain ⟨y,hy,hmax⟩ := exists_max_image F Prod.snd hf
    obtain ⟨hdom,heq⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hdom,heq.symm ▸ hpr⟩,?_⟩,heq⟩
    intro hr
    obtain ⟨t,ht,hte,hlt⟩ := (mem_filter.mp hr).2
    exact hlt.not_ge (hmax t (mem_filter.mpr ⟨ht,hte.trans heq⟩))
  exact (Nat.add_le_add_right ((card_le_card hm).trans card_image_le) _).trans_eq
    (card_sdiff_add_card_eq_card hs)

def credit (N : ℕ) (R : Finset ℕ) : ℝ := (redundant N R).card + rejected N R

theorem credit_nn (hn : threshold ≤ N) (R : Finset ℕ) : 0 ≤ credit N R :=
  add_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (rejected_lower hn R))

theorem cap (hn : threshold ≤ N) (he : Even N) {a : ℝ}
    (hX : X ⊆ outputs (restrict R N) (high N) N)
    (hv0 : ((region R (high N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) + credit N R ≤ (coeff * a + 1/10^99) * H N := by
  let S := restrict R N
  let T := high N
  have hs : Admissible S N := admissible _ _
  have hsub : region S T N ⊆ region R T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hspl : rejected N R + (∑ x ∈ survivors S T N, payment N (weight N) x) =
      ∑ x ∈ region S T N, payment N (weight N) x :=
    sum_sdiff (show survivors S T N ⊆ region S T N from filter_subset _ _)
  have hn0 : 0 ≤ coeff * CN N / log N :=
    div_nonneg (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have hv : coeff * CN N / log N * (region S T N).card ≤ coeff * a * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans hv0) hn0).trans_eq ?_
    unfold H
    ring
  have hc : (X.card:ℝ) + (redundant N R).card ≤ (survivors S T N).card := by
    exact_mod_cast select_max hX
  unfold credit
  linarith only [h,hspl,price hn he hs,hv,A90N09.Joint.Flex.small_pairs S T hn hs.range (high_band hn),
    hc,P13.hpos (above hn)]

#print axioms strict_rate
#print axioms price
#print axioms rejected_lower
#print axioms select_max
#print axioms credit_nn
#print axioms cap

open V04 (size)
open Tail90 (tailT)

theorem wing_sub (hn : threshold ≤ N) :
    wing N Y ⊆ outputs (restrict (E90N01.S N) N) (high N) N := by
  intro p hp
  obtain ⟨hw,hk⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hb⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  exact Precision91.enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (E90N01.cover hr hs ha (hb hk) hc (Shift89.below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

theorem core_sub (hn : threshold ≤ N) :
    core N Y ⊆ outputs (restrict (E90N02.S N) N) (high N) N := by
  intro p hp
  obtain ⟨hw,hk⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hlt,hc,hb,_⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  have hd := Shift89.below hn pr ps hst hle
  exact Precision91.enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (E90N02.cover hr hs (hb hk) (by linarith only [hlt,hd]) hlt.le hd
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

namespace Volume
open C86N05 (strip W)
open A88N10 (eps W_nn)
open private Article169.E90N01.G Article169.E90N01.L Article169.E90N01.D
  Article169.E90N01.D_low Article169.E90N01.L_nn Article169.E90N01.G_bounds
  Article169.E90N01.fall Article169.E90N01.reduction Article169.E90N01.row_bound
  Article169.E90N01.row Article169.E90N01.scale Article169.E90N01.scale_nn
  Article169.E90N01.count Article169.E90N01.ys from E90N01
local notation "g" => Article169.E90N01.G
local notation "ell" => Article169.E90N01.L
local notation "den" => Article169.E90N01.D
local notation "sc" => Article169.E90N01.scale
local notation "row" => Article169.E90N01.row
variable {a x u v : ℝ}

/-- Two finite dilogarithms give an upper primitive without subdivision. -/
def Li (n : ℕ) (t : ℝ) := ∑ i ∈ range n, t^(i+1)/((i:ℝ)+1)^2
def P (n : ℕ) (t : ℝ) := ∑ i ∈ range n, t^(i+1)/((i:ℝ)+1)

theorem trunc (n : ℕ) (hx : 0 < x) (hu : x < 1) : P n x ≤ -log (1-x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by rwa [abs_of_pos hx])
  refine le_trans ?_ h.tsum_eq.le
  exact h.summable.sum_le_tsum _ (fun i _ ↦ by positivity)

theorem dLi (n : ℕ) (hx : 0 < x) : HasDerivAt (Li n) (P n x / x) x := by
  induction n with
  | zero =>
    rw [show Li 0 = fun _ ↦ 0 by funext t; simp [Li]]
    simpa [P] using (hasDerivAt_const x (0:ℝ))
  | succ i ih =>
    rw [show Li (i+1) = fun t ↦ Li i t + t^(i+1)/((i:ℝ)+1)^2 by
          funext t; simp only [Li,sum_range_succ],
        show P (i+1) x = P i x + x^(i+1)/((i:ℝ)+1) by simp only [P,sum_range_succ]]
    have h := ih.add (((hasDerivAt_id' x).pow (i+1)).div_const (((i:ℝ)+1)^2))
    convert h using 1
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ x i]
    field_simp

def F (n : ℕ) (t : ℝ) :=
  log ((778/1149)/(371/1149)) * log t - Li n (t/(778/1149)) -
    (log ((1-t)/(371/1149)))^2/2 - Li n ((371/1149)/(1-t))

def slope (n : ℕ) (t : ℝ) :=
  (log ((778/1149)/(371/1149)) - P n (t/(778/1149)))/t +
  (log ((1-t)/(371/1149)) - P n ((371/1149)/(1-t)))/(1-t)

theorem dF (n : ℕ) (hx : 0.087 ≤ x) (hu : x ≤ 371/1149) :
    HasDerivAt (F n) (slope n x) x := by
  have hx0 : 0 < x := by linarith
  have ht : 0 < 1-x := by linarith
  have ht' : 0 < (1-x)/(371/1149) := by positivity
  have h1 := ((hasDerivAt_id' x).log hx0.ne').const_mul (log ((778/1149)/(371/1149)))
  have h2 := (dLi n (by positivity : 0 < x/(778/1149))).comp x
    ((hasDerivAt_id' x).div_const (778/1149))
  have hh := (hasDerivAt_id' x).const_sub 1
  have h3 := ((((hh.div_const (371/1149)).log ht'.ne').pow 2).div_const 2)
  have h4 := (dLi n (by positivity : 0 < (371/1149)/(1-x))).comp x
    ((hasDerivAt_const x ((371:ℝ)/1149)).div hh ht.ne')
  convert (((h1.sub h2).sub h3).sub h4) using 1
  · rfl
  unfold slope
  field_simp
  ring

theorem major (n : ℕ) (hx : 0.087 ≤ x) (hu : x ≤ 371/1149) :
    g x ≤ slope n x := by
  have hp : 0 < x := by linarith
  have hq : 0 < 1-x := by linarith
  have h1 : ell x ≤ log ((778/1149)/(371/1149)) - P n (x/(778/1149)) := by
    have h := trunc n (by positivity : 0 < x/(778/1149)) (by linarith)
    have he : (778/1149-x)/(371/1149) = ((778/1149)/(371/1149))*(1-x/(778/1149)) := by ring
    unfold Article169.E90N01.L
    rw [he,log_mul (by norm_num) (by linarith : 1-x/(778/1149) ≠ 0)]
    linarith only [h]
  have h2 : ell x ≤ log ((1-x)/(371/1149)) - P n ((371/1149)/(1-x)) := by
    have hlt : (371/1149)/(1-x) < 1 := (div_lt_iff₀ hq).mpr (by linarith)
    have h := trunc n (by positivity : 0 < (371/1149)/(1-x)) hlt
    have he : (778/1149-x)/(371/1149) = ((1-x)/(371/1149))*(1-(371/1149)/(1-x)) := by
      field_simp
      ring
    unfold Article169.E90N01.L
    rw [he,log_mul (by positivity) (sub_pos.mpr hlt).ne']
    linarith only [h]
  refine le_trans (le_of_eq ?_) (add_le_add (div_le_div_of_nonneg_right h1 hp.le)
    (div_le_div_of_nonneg_right h2 hq.le))
  unfold Article169.E90N01.G Article169.E90N01.D
  field_simp
  ring

theorem falling (ha : 0.087 ≤ u) (hab : u ≤ v) (hb : v ≤ 371/1149) : g v ≤ g u := by
  have h : ell v ≤ ell u := log_le_log (by linarith : 0 < (778/1149-v)/(371/1149))
    (by linarith)
  have hd : den u ≤ den v := by
    unfold Article169.E90N01.D
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-u-v by linarith)]
  have dp : 0 < den u := by linarith only [Article169.E90N01.D_low ha (hab.trans hb)]
  exact (div_le_div_of_nonneg_right h (dp.le.trans hd)).trans
    (div_le_div_of_nonneg_left ((Article169.E90N01.L_nn hb).trans h) dp hd)

theorem increment (n : ℕ) (ha : 0.087 ≤ u) (hab : u ≤ v) (hb : v ≤ 371/1149) :
    (v-u)*g v ≤ F n v - F n u := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (F n) (slope n) h
    (fun t ht ↦ (dF n (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ dF n (ha.trans ht.1.le) (ht.2.le.trans hb))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((falling (ha.trans ht.1.le) ht.2.le hb).trans
    ((major n (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

#print axioms increment

theorem bound (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hb : a ≤ 371/1149)
    (n : ℕ) :
    (∑ r ∈ strip N a (371/1149), row N r) ≤
      sc N * (F n (371/1149) - F n a + 5/10^12) := by
  have hm := Article169.E90N01.fall hn ha hb (fun t ↦ g t + 14/10^13)
    (fun t ↦ F n t + 14/10^13 * t)
    (add_nonneg (Article169.E90N01.G_bounds (ha.trans hb) le_rfl).1 (by norm_num))
    (fun u v hu huv hv ↦ ⟨add_le_add_left (falling (ha.trans hu) huv hv) _,
      by linarith only [increment n (ha.trans hu) huv hv]⟩)
  have ht : (∑ r ∈ strip N a (371/1149), W N r * (g (size N r) + 14/10^13)) ≤
      F n (371/1149) - F n a + 5/10^12 := by
    unfold eps at hm
    linarith only [hm,ha,(Article169.E90N01.G_bounds ha hb).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Article169.E90N01.scale_nn N))
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  refine (Article169.E90N01.row_bound hn hr (ha.trans hl) hu).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (W_nn _ _)) (Article169.E90N01.scale_nn N))
  have hd := Article169.E90N01.D_low (ha.trans hl) hu
  have dp : 0 < den (size N r) := by linarith
  rw [add_div,Article169.E90N01.G]
  apply add_le_add le_rfl
  rw [div_le_iff₀ dp,eps]
  linarith only [hd]

#print axioms bound

local notation "y₀" => ((371:ℝ)/1149)
local notation "c₀" => ((778:ℝ)/1149)

lemma common_log : 0.7405244615709 ≤ log (c₀/y₀) ∧ log (c₀/y₀) ≤ 0.740524461571 := by
  have h := Real.sum_range_sub_log_div_le (x:=(407:ℝ)/1149) (by norm_num) 17
  norm_num [sum_range_succ] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

lemma estimate {m h q : ℝ} (ha : 0 < a) (hb : a ≤ y₀)
    (hm : log (y₀/a) ≤ m) (hh : log ((1-a)/y₀) ≤ h)
    (hq : q ≤ 2 * Li 32 (y₀/c₀) - Li 32 (a/c₀) - Li 32 (y₀/(1-a))) :
    F 32 y₀ - F 32 a ≤
      0.740524461571*m + h^2/2 - 0.7405244615709^2/2 - q := by
  have hm0 : 0 ≤ log (y₀/a) := log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have hh0 : 0 ≤ log ((1-a)/y₀) := log_nonneg (by linarith)
  obtain ⟨hl,hu⟩ := common_log
  have hmul := mul_le_mul hu hm hm0 (by norm_num)
  rw [log_div (by norm_num : y₀ ≠ 0) ha.ne'] at hmul
  unfold F
  rw [show 1-y₀ = c₀ by norm_num]
  linarith only [hmul,pow_le_pow_left₀ hh0 hh 2,pow_le_pow_left₀ (by norm_num) hl 2,hq]

lemma left_log : log (y₀/(100/1149)) ≤ 1.3110318766195 := by
  have h := Real.sum_range_sub_log_div_le (x:=(271:ℝ)/471) (by norm_num) 29
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma right_log : log (y₀/0.105) ≤ 1.1233497135834 := by
  have h := Real.sum_range_sub_log_div_le (x:=(y₀-0.105)/(y₀+0.105)) (by norm_num) 26
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma left_top : log ((1-100/1149)/y₀) ≤ 1.039390545789 := by
  have h := Real.sum_range_sub_log_div_le (x:=(678:ℝ)/1420) (by norm_num) 23
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma right_top : log ((1-0.105)/y₀) ≤ 1.0195136545342 := by
  have h := Real.sum_range_sub_log_div_le (x:=(0.895-y₀)/(0.895+y₀)) (by norm_num) 22
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma left_loss : 0.5769296377681 ≤ 2 * Li 32 (y₀/c₀) -
    Li 32 ((100/1149)/c₀) - Li 32 (y₀/(1-100/1149)) := by
  norm_num [Li,sum_range_succ]

lemma right_loss : 0.5395278743595 ≤ 2 * Li 32 (y₀/c₀) -
    Li 32 (0.105/c₀) - Li 32 (y₀/(1-0.105)) := by
  norm_num [Li,sum_range_succ]

lemma left_value : F 32 y₀ - F 32 (100/1149) ≤ 0.659899651014 := by
  exact (estimate (by norm_num) (by norm_num) left_log left_top left_loss).trans (by norm_num)

lemma right_value : F 32 y₀ - F 32 0.105 ≤ 0.537855874247 := by
  exact (estimate (by norm_num) (by norm_num) right_log right_top right_loss).trans (by norm_num)

theorem wing_volume (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card:ℝ) ≤ 0.659899651020 * ((N:ℝ)/log N) := by
  have ht := (Article169.E90N01.reduction N).trans
    (bound hn (by norm_num) (by norm_num) 32)
  refine ht.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left left_value _) (Article169.E90N01.scale_nn N)).trans ?_
  unfold Article169.E90N01.scale
  rw [mul_div_assoc]
  linarith only [div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)]

theorem tail_volume (hn : threshold ≤ N) :
    ((region (B90N16.tailS N) (high N) N).card:ℝ) ≤ 0.537855874253 * ((N:ℝ)/log N) := by
  have heq : (region (B90N16.tailS N) (high N) N).card =
      ∑ m ∈ B90N16.tailS N, (A88N05.partners (high N) N m).card := by
    unfold region A88N05.partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ B90N16.tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  refine (bound hn (by norm_num : (0.087:ℝ) ≤ 0.105) (by norm_num) 32).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left right_value _) (Article169.E90N01.scale_nn N)).trans ?_
  unfold Article169.E90N01.scale
  rw [mul_div_assoc]
  linarith only [div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)]

#print axioms wing_volume
#print axioms tail_volume
end Volume

theorem wing_cap (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) + credit N (E90N01.S N) ≤
      (coeff * 0.659899651020 + 1/10^99) * H N := by
  exact cap hn he (wing_sub hn) (Volume.wing_volume hn)

theorem core_cap (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) + credit N (E90N02.S N) ≤
      (coeff * 0.002210369061007841 + 1/10^99) * H N := by
  apply cap hn he (core_sub hn)
  rw [← mul_div_assoc]
  exact E90N02.region_count hn

theorem tail_cap (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + credit N (B90N16.tailS N) ≤
      (coeff * 0.537855874253 + 1/10^99) * H N :=
  cap hn he (Best91.tail_embedding hn) (Volume.tail_volume hn)

def gain (N : ℕ) : ℝ :=
  credit N (E90N01.S N)/3 + credit N (E90N02.S N) + credit N (B90N16.tailS N)/6

theorem gain_nn (hn : threshold ≤ N) : 0 ≤ gain N := by
  unfold gain
  linarith only [credit_nn hn (E90N01.S N),credit_nn hn (E90N02.S N),credit_nn hn (B90N16.tailS N)]

open Sift Charge55
open A90N18 (M)

/-- Apply the density floor only after removing the first band.
The first band and pair errors share one budget. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.5225296294691538424796 * H N + 5.95227988 * (H N / log N) + 4/3 * A78N17.plus00 N <
      2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := A90N18.joint_product hn he A90N18.Y_lt.le
  have g := mul_le_mul_of_nonneg_right (B90N06.grid hn) hbase
  have f := B90N06.first hn he
  unfold BE11.base at g h f
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h,g,f,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),
    h1,h3,B90N06.corrected hn he,B90N06.Pair.pair_price hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764291404582506799673 * H N + 2/3 * A78N17.plus00 N +
      2.97613994 * (H N / log N) + gain N < (D12 N:ℝ) := by
  have hw := wing_cap hn he
  have hc := core_cap hn he
  have ht := tail_cap hn he
  unfold coeff at hw hc ht
  unfold gain
  linarith only [joint hn he,B90N08.weighted hn,B90N08.cross_lower hn he,
    hw,hc,ht,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764291404582506799673 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,gain_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open A90N09.Coupled (pairWave)
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.407458905225315790802 * H N + 16/3 * A78N17.plus00 N + 8 * gain N +
      23.80911952 * (H N / log N) + B90N03.correction N < pairWave N 4 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd,B90N03.adjusted hn he]

#print axioms wing_cap
#print axioms core_cap
#print axioms tail_cap
#print axioms gain_nn
#print axioms joint
#print axioms signed
#print axioms chen
#print axioms forced

/-- A witness of failure at the article's exponent must absorb every
returned switched pair, as well as the residue from the original pair sieve. -/
def limit (N : ℕ) :=
  0.407458905225315790802 * H N + 16/3 * A78N17.plus00 N + 8 * gain N +
    23.80911952 * (H N / log N) + B90N03.correction N

theorem limit_improves (hn : threshold ≤ N) :
    Close91.limit N + 8 * gain N < limit N := by
  have hc : 0 ≤ B90N03.correction N :=
    le_trans (mul_nonneg (by norm_num) (B90N03.falsePlus_nn N)) (B90N03.correction_nn hn)
  unfold limit Close91.limit
  have hp := P13.hpos (above hn)
  linarith only [hp,hc,div_nonneg hp.le (log_natCast_nonneg N)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hw : pairWave N 4 ≤ limit N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  lt_of_not_ge fun hd ↦ (forced hn he hd).not_ge hw

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → pairWave N 4 ≤ limit N) :
    Statement312 := fun N he hn ↦ point hn he (h N he hn)

theorem log_cut :
    log ((1-0.47613415054177138686382)/0.47613415054177138686382) ≤ 0.0955359956655633418607 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47613415054177138686382) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count_credit (hn : threshold ≤ N) (he : Even N) :
    0.000003439258000063 * H N + gain N + A90N09.refund N 0.47613415054177138686382 / 2 +
      2/3 * A78N17.plus00 N + 2.97613994 * (H N / log N) <
      (D 0.90888564512113096 N:ℝ) := by
  have h := signed hn he
  rw [P01.split 0.90888564512113096,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90888564512113096) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D 0.90888564512113096 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [count_credit hn he,gain_nn hn,A90N09.refund_nn hn 0.47613415054177138686382,
    A78N17.plus_nonneg N,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90888564512113096 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  exact count hn he

theorem one_plus_1p90888564512113096 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90888564512113096 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    0.000000000000000048 * H N < (D 0.90888525438468669 N:ℝ) := by
  have hc : log ((1-0.47613404330982602942922)/0.47613404330982602942922) ≤
      0.0955364255728133437530 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47613404330982602942922) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := chen hn he
  rw [P01.split 0.90888525438468669,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90888525438468669) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc
  linarith only [h,h',A90N09.refund_nn hn 0.47613404330982602942922,P13.hpos (above hn)]

theorem one_plus_1p90888525438468669 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90888525438468669 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms limit_improves
#print axioms point
#print axioms printed
#print axioms count_credit
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90888564512113096
#print axioms count_pos
#print axioms one_plus_1p90888525438468669

/-- Detect duplicate prime representations by looking at one pair alone. -/
def descent (N : ℕ) (R : Finset ℕ) :=
  (good N R).filter fun x ↦ ∃ q ∈ x.1.primeFactors, x.2 < q

open Product85 (w)

private theorem swap (hn : threshold ≤ N) {r s t : ℕ}
    (hx : (r*s,t) ∈ good N R) (hr : r ∈ primes N) (hs : s ∈ primes N)
    (ha : 0.087 ≤ size N r) (hb : size N r ≤ size N s)
    (hd : ∃ q ∈ (r*s).primeFactors, t < q)
    (hcover : t ∈ primes N → 371/1149 ≤ size N t → size N t < size N s →
      r*t ≤ N → r*t ∈ R) :
    (r*s,t) ∈ redundant N R := by
  obtain ⟨hdom,_⟩ := mem_filter.mp hx
  obtain ⟨hm,hprod⟩ := mem_filter.mp hdom
  change r*s*t ≤ N at hprod
  have ht : t ∈ high N := (mem_product.mp hm).2
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2.1
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hmono {u v : ℕ} (pu : u.Prime) (hlt : u < v) : size N u < size N v :=
    div_lt_div_of_pos_right (log_lt_log (Nat.cast_pos.mpr pu.pos) (Nat.cast_lt.mpr hlt)) hL
  have hrs : r ≤ s := le_of_not_gt fun h ↦ hb.not_gt (hmono ps h)
  obtain ⟨q,hq,hlt⟩ := hd
  obtain ⟨pq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
  have hts : t < s := by
    rcases pq.dvd_mul.mp hdiv with hd|hd
    · rw [(Nat.prime_dvd_prime_iff_eq pq pr).mp hd] at hlt
      exact hlt.trans_le hrs
    rwa [(Nat.prime_dvd_prime_iff_eq pq ps).mp hd] at hlt
  have ht' : t ∈ primes N := mem_filter.mpr ⟨mem_range.mpr
    (hts.trans (mem_range.mp (mem_filter.mp hs).1)),pt⟩
  have hy : 371/1149 ≤ size N t := by
    have h := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp ht).2.2
    rw [log_rpow hN] at h
    exact (le_div_iff₀ hL).mpr h.le
  have hs' : s ∈ high N := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp hs).1)),ps,
    (mem_filter.mp ht).2.2.trans (Nat.cast_lt.mpr hts)⟩
  have hw : w N < r := by
    by_contra! h
    linarith only [log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h),hL,
      (le_div_iff₀ hL).mp ha,Product85.w_upper hn]
  have hp : r*t*s ≤ N := by rwa [Nat.mul_right_comm]
  have hrt := (Nat.le_mul_of_pos_right _ ps.pos).trans hp
  have he : r*t ∈ restrict R N := mem_filter.mpr ⟨mem_inter.mpr
    ⟨hcover ht' hy (hmono pt hts) hrt,mem_Ioc.mpr
      ⟨hw.trans_le (Nat.le_mul_of_pos_right _ pt.pos),hrt⟩⟩,Precision91.side_tag hn pr pt ha hy⟩
  refine mem_filter.mpr ⟨hx,(r*t,s),mem_filter.mpr ⟨mem_product.mpr ⟨he,hs'⟩,hp⟩,?_,hts⟩
  change N-r*t*s = N-r*s*t
  rw [Nat.mul_right_comm]

theorem wing_swap (hn : threshold ≤ N) :
    descent N (E90N01.S N) ⊆ redundant N (E90N01.S N) := by
  rintro ⟨m,t⟩ hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  have hm : m ∈ restrict (E90N01.S N) N :=
    (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨r,s,hr,hs,ha,hb,hc,hd',_,rfl⟩ :=
    E90N01.mem_S.mp (mem_inter.mp (mem_filter.mp hm).1).1
  refine swap hn hx hr hs (by linarith only [ha]) (hb.le.trans hc) hd ?_
  intro ht ht0 ht1 hrt
  exact E90N01.cover hr ht ha hb ht0 (by linarith only [hd',ht1]) hrt

theorem core_swap (hn : threshold ≤ N) :
    descent N (E90N02.S N) ⊆ redundant N (E90N02.S N) := by
  rintro ⟨m,t⟩ hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  have hm : m ∈ restrict (E90N02.S N) N :=
    (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨r,s,hr,hs,ha,hb,hc,hd',_,rfl⟩ :=
    E90N02.mem_S.mp (mem_inter.mp (mem_filter.mp hm).1).1
  refine swap hn hx hr hs (by linarith only [ha]) hc hd ?_
  intro ht ht0 ht1 hrt
  rcases le_total (size N r) (size N t) with h|h
  · exact E90N02.cover hr ht ha hb h (by linarith only [hd',ht1]) hrt
  rw [Nat.mul_comm] at hrt ⊢
  exact E90N02.cover ht hr ht0 (h.trans_lt hb) h (by linarith only [h,hb]) hrt

def witnesses (N : ℕ) (R : Finset ℕ) : ℝ :=
  ((descent N R).card:ℝ) + (rough N R).card

theorem gain_lower (hn : threshold ≤ N) :
    witnesses N (E90N01.S N)/3 + witnesses N (E90N02.S N) +
      ((rough N (B90N16.tailS N)).card:ℝ)/6 ≤ gain N := by
  unfold witnesses gain credit
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (wing_swap hn)),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (core_swap hn)),rejected_lower hn (E90N01.S N),
    rejected_lower hn (E90N02.S N),rejected_lower hn (B90N16.tailS N),
    Nat.cast_nonneg (α:=ℝ) (redundant N (B90N16.tailS N)).card]

#print axioms wing_swap
#print axioms core_swap
#print axioms gain_lower

theorem tail_swap (hn : threshold ≤ N) :
    descent N (B90N16.tailS N) ⊆ redundant N (B90N16.tailS N) := by
  rintro ⟨m,t⟩ hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  have hm : m ∈ restrict (B90N16.tailS N) N :=
    (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hm' : m ∈ B90N16.tailS N := (mem_inter.mp (mem_filter.mp hm).1).1
  obtain ⟨⟨r,s⟩,hmem,he⟩ := mem_image.mp hm'
  change r*s = m at he
  subst m
  obtain ⟨hr,hs⟩ := mem_sigma.mp hmem
  change r ∈ C86N05.strip N 0.105 (371/1149) at hr
  change s ∈ C86N05.strip N (371/1149) ((1-size N r)/2) at hs
  obtain ⟨pr,ha,hb⟩ := mem_filter.mp hr
  obtain ⟨ps,hc,hf⟩ := mem_filter.mp hs
  refine swap hn hx pr ps (by linarith only [ha]) (hb.trans hc) hd ?_
  intro ht ht0 ht1 _
  exact mem_image.mpr ⟨⟨r,t⟩,mem_sigma.mpr ⟨hr,mem_filter.mpr ⟨ht,ht0,ht1.le.trans hf⟩⟩,rfl⟩

/-- Observable integer counts. The prime descents and the rough nonprimes
are disjoint. A single representation is never charged in both groups. -/
def observable (N : ℕ) :=
  witnesses N (E90N01.S N)/3 + witnesses N (E90N02.S N) + witnesses N (B90N16.tailS N)/6

theorem observable_le (hn : threshold ≤ N) : observable N ≤ gain N := by
  unfold observable witnesses gain credit
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (wing_swap hn)),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (core_swap hn)),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (tail_swap hn)),
    rejected_lower hn (E90N01.S N),rejected_lower hn (E90N02.S N),rejected_lower hn (B90N16.tailS N)]

theorem chen_observable (hn : threshold ≤ N) (he : Even N) :
    0.764291404582506799673 * H N + observable N < (D12 N:ℝ) := by
  linarith only [signed hn he,observable_le hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- At modulus six there is no phase-one composite contribution.
Keep the unused payment on the pair sieve as well as all three switches. -/
theorem six_exact (hn : threshold ≤ N) :
    pairWave N 6 - B90N03.unused N = 5 * B90N03.primeMass N -
      A90N09.refund N A90N09.edge := by
  have h := B90N09.identity hn (k:=6) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_six hn le_rfl] at h
  norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at h
  change pairWave N 6 = 6 * B90N03.primeMass N - B90N03.rough N at h
  unfold B90N03.unused
  linarith only [h,B90N03.rough_eq N]

theorem six_cost (hn : threshold ≤ N) (he : Even N) :
    12 * (B b170 N:ℝ) + B90N03.unused N ≤
      5.706844817370738606582 * H N + pairWave N 6 := by
  have h := A90N09.bad_with_refund hn he (b:=b170) (by norm_num [b170])
    (by norm_num [A90N09.edge]) (by norm_num [A90N09.edge])
    (by norm_num [A90N09.edge,b170]) A90N09.edge_log
  linarith only [B90N03.prime_floor hn,six_exact hn,h,P13.hpos (above hn)]

def six_limit (N : ℕ) := 3.464610766523342989494 * H N + 8 * A78N17.plus00 N +
    12 * gain N + 35.71367928 * (H N / log N) + B90N03.unused N

theorem six_forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) : six_limit N < pairWave N 6 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold six_limit
  linarith only [h,hd,six_cost hn he]

def Remaining (N : ℕ) : Prop :=
  pairWave N 6 ≤ six_limit N ∨ pairWave N 4 ≤ limit N ∨ Close91.Remaining N

theorem any_point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h
  · exact lt_of_not_ge fun hd ↦ (six_forced hn he hd).not_ge h
  · exact point hn he h
  · exact Close91.point hn he h

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := any_point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms tail_swap
#print axioms observable_le
#print axioms chen_observable
#print axioms six_exact
#print axioms six_cost
#print axioms six_forced
#print axioms any_point
#print axioms public_point

theorem redundant_sub (N : ℕ) (R : Finset ℕ) :
    redundant N R ⊆ descent N R := by
  intro x hx
  obtain ⟨hx,y,hy,he,hlt⟩ := mem_filter.mp hx
  obtain ⟨hxp,hxle⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hyp,hyle⟩ := mem_filter.mp hy
  have px := (mem_filter.mp (mem_product.mp hxp).2).2.1
  have py := (mem_filter.mp (mem_product.mp hyp).2).2.1
  have hm : w N < x.1 :=
    (mem_Ioc.mp (mem_inter.mp (mem_filter.mp (mem_product.mp hxp).1).1).2).1
  change N - y.1*y.2 = N - x.1*x.2 at he
  have heq : x.1*x.2 = y.1*y.2 := by omega
  have hd : y.2 ∣ x.1*x.2 := heq.symm ▸ dvd_mul_left _ _
  have hu : y.2 ∣ x.1 := (py.dvd_mul.mp hd).resolve_right
    (fun h ↦ hlt.not_ge (Nat.le_of_dvd px.pos h))
  exact mem_filter.mpr ⟨hx,y.2,Nat.mem_primeFactors.mpr ⟨py,hu,by omega⟩,hlt⟩

theorem exact_swaps (hn : threshold ≤ N) :
    redundant N (E90N01.S N) = descent N (E90N01.S N) ∧
    redundant N (E90N02.S N) = descent N (E90N02.S N) ∧
    redundant N (B90N16.tailS N) = descent N (B90N16.tailS N) :=
  ⟨Subset.antisymm (redundant_sub _ _) (wing_swap hn),
   Subset.antisymm (redundant_sub _ _) (core_swap hn),
   Subset.antisymm (redundant_sub _ _) (tail_swap hn)⟩

theorem gain_local (hn : threshold ≤ N) :
    gain N = (((descent N (E90N01.S N)).card:ℝ) + rejected N (E90N01.S N))/3 +
      (((descent N (E90N02.S N)).card:ℝ) + rejected N (E90N02.S N)) +
      (((descent N (B90N16.tailS N)).card:ℝ) + rejected N (B90N16.tailS N))/6 := by
  obtain ⟨hw,hc,ht⟩ := exact_swaps hn
  unfold gain credit
  rw [hw,hc,ht]

#print axioms redundant_sub
#print axioms exact_swaps
#print axioms gain_local
end Article169.A92N05
