import Best91

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A92N16
open Finset Real
open A88N05 (region survivors outputs abovePrimes partners)
open A90N09 (rate rate_nn pay_nn)
open A90N09.Joint (payment weight z)
open A90N09.Lift (restrict admissible Admissible)
open C86N05 (rem strip W)
open Move90 (high high_band)
open Tail90 (tailT)
open B90N16 (tailS)
variable {N : ℕ}

/- Count one prime output per fibre. The remaining copies are disjoint
from composite payments, even in a fibre with several representations. -/
def rejects (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ x ∈ region S (high N) N \ survivors S (high N) N, payment N (weight N) x

def copies (N : ℕ) (S : Finset ℕ) : ℕ :=
  let U := survivors S (high N) N
  U.card - (U.image (rem N)).card

def recovery (N : ℕ) (R X : Finset ℕ) : ℝ :=
  let S := restrict R N
  let U := survivors S (high N) N
  rejects N S + copies N S + ((U.image (rem N) \ X).card:ℝ)

theorem recovery_nn (hn : threshold ≤ N) (R X : Finset ℕ) : 0 ≤ recovery N R X := by
  have hh : 0 ≤ rejects N (restrict R N) :=
    sum_nonneg fun _ hx => pay_nn hn (mem_sdiff.mp hx).1
  unfold recovery
  dsimp only
  positivity

theorem account {R X : Finset ℕ} (hx : X ⊆ outputs (restrict R N) (high N) N) :
    (X.card:ℝ) + recovery N R X =
      ((survivors (restrict R N) (high N) N).card:ℝ) + rejects N (restrict R N) := by
  let U := survivors (restrict R N) (high N) N
  have hi : X ⊆ U.image (rem N) := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp (hx hp)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp'⟩,rfl⟩
  have hle : (U.image (rem N)).card ≤ U.card := card_image_le
  change (X.card:ℝ) + (rejects N (restrict R N) +
    ((U.card - (U.image (rem N)).card : ℕ):ℝ) +
    ((U.image (rem N) \ X).card:ℝ)) = (U.card:ℝ) + _
  rw [card_sdiff_of_subset hi,Nat.cast_sub hle,Nat.cast_sub (card_le_card hi)]
  ring

theorem paid_cap (hn : threshold ≤ N) (he : Even N) {X R : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict R N) (high N) N)
    (hv0 : ((region R (high N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) + recovery N R X ≤ (8.000000000000000016 * a + 1/10^99) * H N := by
  rw [account hX]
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
  have hp := sum_sdiff (f:=payment N (weight N))
    (show survivors S T N ⊆ region S T N from filter_subset _ _)
  have hv : rate N * (region S T N).card ≤ 8.000000000000000016 * a * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans
      hv0) (rate_nn N)).trans_eq ?_
    unfold rate H
    ring
  change ((survivors S T N).card:ℝ) +
    (∑ x ∈ region S T N \ survivors S T N, payment N (weight N) x) ≤ _
  linarith only [h,hp,hv,Precision91.price hn he hs,
    A90N09.Joint.Flex.small_pairs S T hn hs.range (high_band hn),P13.hpos (above hn)]

theorem paid_tail (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) ≤
      (8.000000000000000016 * 0.53785589500964260589500910475 + 1/10^99) * H N :=
  paid_cap hn he (Best91.tail_embedding hn) (B90N16.tail_grid hn)

theorem paid_signed (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N + 2/3 * A78N17.plus00 N +
    3.3815567756723429 * (H N / log N) + recovery N (tailS N) (tailT N) / 6 < (D12 N:ℝ) := by
  linarith only [B90N06.joint hn he,B90N08.weighted hn,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,paid_tail hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms account
#print axioms recovery_nn
#print axioms paid_cap
#print axioms paid_signed

/- Integrate the quadratic remainder instead of charging its maximum.
The old integer midpoint sums are reused verbatim as imported theorems. -/
open V04 (size)
open A88N10 (eps W_nn)
open private Article169.E90N01.D Article169.E90N01.L Article169.E90N01.G
  Article169.E90N01.J Article169.E90N01.L_nn Article169.E90N01.log_line
  Article169.E90N01.G_bounds Article169.E90N01.fall Article169.E90N01.scale
  Article169.E90N01.scale_nn Article169.E90N01.row Article169.E90N01.row_bound
  Article169.E90N01.row_nonneg Article169.E90N01.node Article169.E90N01.X
  Article169.E90N01.center Article169.E90N01.center_eq Article169.E90N01.Z
  Article169.E90N01.node_bounds Article169.E90N01.value Article169.E90N01.price
  Article169.E90N01.reduction Article169.E90N01.grid_cover Article169.E90N01.price_sum
  Article169.E90N01.count from E90N01
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.B90N16.right_sum Article169.B90N16.first_cell from B90N16
local notation "den" => Article169.E90N01.D
local notation "ell" => Article169.E90N01.L
local notation "ker" => Article169.E90N01.G
local notation "slope" => Article169.E90N01.J
local notation "sc" => Article169.E90N01.scale
local notation "row" => Article169.E90N01.row
local notation "node" => Article169.E90N01.node
local notation "price" => Article169.E90N01.price
local notation "ctr" => Article169.E90N01.center
variable {a b x c : ℝ} {i : ℕ}

private theorem den_bound (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) :
    0.079 ≤ den x ∧ den x ≤ 1 := by
  unfold Article169.E90N01.D
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-0.087-x by linarith only [hb])]
  linarith only [sq_nonneg x,hb]

private theorem sharp_kernel (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) :
    0 ≤ ker x ∧ ker x ≤ 8 := by
  have hd := (den_bound ha hb).1
  have h : 0 < (778/1149-x)/(371/1149) := by linarith only [hb]
  have hl := log_le_sub_one_of_pos (div_pos h (by norm_num : (0:ℝ) < 2))
  rw [log_div h.ne' (by norm_num)] at hl
  refine ⟨(Article169.E90N01.G_bounds ha hb).1,?_⟩
  unfold Article169.E90N01.G Article169.E90N01.L
  exact (div_le_iff₀ (by linarith only [hd] : 0 < den x)).mpr
    (by linarith only [hl,Real.log_two_lt_d9,ha,hd])

private theorem sharp_slope (ha : 0.087 ≤ x) (hb : x ≤ 371/1149) :
    1 ≤ slope x ∧ slope x ≤ 123 := by
  obtain ⟨hd,hu⟩ := den_bound ha hb
  have hdp : 0 < den x := by linarith only [hd]
  have ht : 0 < 778/1149-x := by linarith only [hb]
  have h1 : 1 ≤ 1/(778/1149-x) := (le_div_iff₀ ht).mpr (by linarith only [ha])
  have h2 : 1/(778/1149-x) ≤ 3 := (div_le_iff₀ ht).mpr (by linarith only [hb])
  obtain ⟨hg,hg'⟩ := sharp_kernel ha hb
  have hf : 0 ≤ 1-2*x := by linarith only [hb]
  unfold Article169.E90N01.J
  constructor
  · exact (le_div_iff₀ hdp).mpr (by linarith only [h1,hu,mul_nonneg hg hf])
  exact (div_le_iff₀ hdp).mpr (by
    linarith only [hd,h2,mul_le_mul_of_nonneg_right hg' hf,ha])

private def quad (c x : ℝ) :=
  ker c - slope c*(x-c) + 1400*(x-c)^2 + 2/10^12

private def prim (c x : ℝ) :=
  (ker c + 2/10^12)*x - slope c*(x-c)^2/2 + 1400*(x-c)^3/3

private theorem major (ha : 0.087 ≤ c) (hb : c ≤ 371/1149)
    (hx : 0.087 ≤ x) (hy : x ≤ 371/1149) :
    (ell x + eps*10)/den x ≤ quad c x := by
  have hd := (den_bound hx hy).1
  have hc : 0 < den c := by linarith only [(den_bound ha hb).1]
  have hg : ker c * den c = ell c := div_mul_cancel₀ _ hc.ne'
  have hj : slope c * den c = 1/(778/1149-c) + ker c*(1-2*c) := div_mul_cancel₀ _ hc.ne'
  have he : quad c x * den x =
      ell c - (1/(778/1149-c))*(x-c) +
      (1400*den x - ker c - slope c*(1-x-c))*(x-c)^2 + 2/10^12*den x := by
    rw [← hg,show 1/(778/1149-c) = slope c * den c - ker c*(1-2*c) by linarith only [hj]]
    unfold quad Article169.E90N01.D
    ring
  have hq : 0 ≤ 1400*den x - ker c - slope c*(1-x-c) := by
    have hp : 0 ≤ 1-x-c := by linarith only [hb,hy]
    linarith only [hd,(sharp_kernel ha hb).2,ha,hx,
      mul_le_mul_of_nonneg_right (sharp_slope ha hb).2 hp]
  apply (div_le_iff₀ (show 0 < den x by linarith only [hd])).mpr
  rw [he,eps]
  linarith only [Article169.E90N01.log_line hy hb,hd,mul_nonneg hq (sq_nonneg (x-c))]

private theorem integrate (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hb : b ≤ 371/1149)
    (hl : a ≤ c) (hr : c ≤ b) (hw : c-a ≤ 1/229800) (hw' : b-c ≤ 1/229800) :
    (∑ r ∈ strip N a b, row N r) ≤ sc N * (prim c b - prim c a + 9/10^14) := by
  have has := ha.trans hl
  have hbs := hr.trans hb
  have hab := hl.trans hr
  obtain ⟨hj,hj'⟩ := sharp_slope has hbs
  have h0 : 0 ≤ quad c b := by
    have hd : 0 ≤ den b := le_trans (by norm_num) (den_bound (ha.trans hab) hb).1
    exact (div_nonneg (add_nonneg (Article169.E90N01.L_nn hb) (by norm_num [eps])) hd).trans
      (major has hbs (ha.trans hab) hb)
  have h := Article169.E90N01.fall hn ha hab (quad c) (prim c) h0 (by
    intro u v _ huv hv
    constructor
    · have hh : 0 ≤ slope c - 1400*(v+u-2*c) := by linarith only [hj,huv,hv,hw']
      unfold quad
      linarith only [mul_nonneg (sub_nonneg.mpr huv) hh]
    have hh : 0 ≤ slope c/2 - 1400*(2*v+u-3*c)/3 := by linarith only [hj,huv,hv,hw']
    unfold prim quad
    linarith only [mul_nonneg (sq_nonneg (v-u)) hh])
  have hq : quad c a ≤ 9 := by
    have hs : (a-c)^2 ≤ (1/229800:ℝ)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1/229800+(c-a) by linarith only [hl])]
    unfold quad
    linarith only [(sharp_kernel has hbs).2,hs,hw,
      mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hl)]
  rw [eps] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (show _ ≤ prim c b - prim c a + 9/10^14 by linarith only [hq]))
    (Article169.E90N01.scale_nn N))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,hl',hu⟩ := mem_filter.mp hr
  exact (Article169.E90N01.row_bound hn hr (ha.trans hl') (hu.trans hb)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (major has hbs (ha.trans hl') (hu.trans hb)) (W_nn _ _)) (Article169.E90N01.scale_nn N))

#print axioms integrate

private theorem cell (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + 1770)/10^16) := by
  obtain ⟨ha,_,hb⟩ := Article169.E90N01.node_bounds hi
  have hw : node (i+1)-node i = 1/114900 := by
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    ring
  have he := Article169.E90N01.center_eq i
  have hl : node i = ctr i - 1/229800 := by linarith only [hw,he]
  have hr : node (i+1) = ctr i + 1/229800 := by linarith only [hw,he]
  refine (integrate hn ha hb (c:=ctr i) (by linarith only [hl]) (by linarith only [hr])
    (by linarith only [hl]) (by linarith only [hr])).trans
    (mul_le_mul_of_nonneg_left ?_ (Article169.E90N01.scale_nn N))
  rw [hl,hr]
  unfold prim
  linarith only [Article169.E90N01.value hi]

private theorem initial_slope : 69.7697 ≤ slope 0.105 := by
  let u : ℝ := (778/1149-0.105)/(371/1149)
  let t := (u-1)/(u+1)
  have ht : |t| < 1 := by norm_num [t,u]
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := t) ht 7)).1
  rw [show (1+t)/(1-t) = u by norm_num [t,u]] at h
  unfold Article169.E90N01.J Article169.E90N01.G Article169.E90N01.D Article169.E90N01.L
  norm_num [sum_range_succ,t,u] at h ⊢
  linarith only [h]

theorem first_half (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.105 (node 2065), row N r) ≤ sc N * (264874198000/10^16) := by
  have hz : ctr 2064 = 0.105 := by
    norm_num [Article169.E90N01.center,Article169.E90N01.Z]
  have hG := Article169.E90N01.value (by decide : 2064 < 27100)
  rw [hz,Article169.B90N16.first_cell] at hG
  push_cast at hG
  have step : node 2065 = 0.105 + 1/229800 := by
    norm_num [Article169.E90N01.node,Article169.E90N01.X]
  refine (integrate hn (by norm_num : (0.087:ℝ) ≤ 0.105)
    (show node 2065 ≤ 371/1149 by linarith only [step]) (c:=0.105)
    le_rfl (by linarith only [step]) (by norm_num) (by linarith only [step])).trans
    (mul_le_mul_of_nonneg_left ?_ (Article169.E90N01.scale_nn N))
  rw [step]
  unfold prim
  linarith only [hG,initial_slope]

def credit (N : ℕ) : ℝ :=
  2/3 * A78N17.plus00 N + 3.3815567756723429 * (H N / log N) +
    recovery N (tailS N) (tailT N) / 6 + ((B90N16.spare N).card:ℝ)

theorem credit_nn (hn : threshold ≤ N) : 0 ≤ credit N := by
  have hp := (P13.hpos (above hn)).le
  have hl := log_natCast_nonneg N
  have hr := recovery_nn hn (tailS N) (tailT N)
  have ha := A78N17.plus_nonneg N
  unfold credit
  positivity

/- A triple cannot share its complement with a pair. This remains
true on both diagonals and does not need a squarefree hypothesis. -/
def tailRegion (N : ℕ) := region (restrict (tailS N) N) (high N) N

private theorem factor {u : ℕ × ℕ} (hu : u ∈ tailRegion N) :
    1 < u.1 ∧ ¬ u.1.Prime ∧ u.2.Prime := by
  obtain ⟨hm,ht⟩ := mem_product.mp (mem_filter.mp hu).1
  have h : u.1 ∈ tailS N := (mem_inter.mp (mem_filter.mp hm).1).1
  obtain ⟨⟨r,s⟩,hp,hx⟩ := mem_image.mp h
  obtain ⟨hr,hs⟩ := mem_sigma.mp hp
  have pr : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
  have ps : s.Prime := (mem_filter.mp (mem_filter.mp hs).1).2
  change r*s = u.1 at hx
  have hlt : r < r*s := by simpa using Nat.mul_lt_mul_of_pos_left ps.one_lt pr.pos
  rw [← hx]
  refine ⟨pr.one_lt.trans hlt,fun hpr => ?_,(mem_filter.mp ht).2.1⟩
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq pr hpr).mp (dvd_mul_right r s))

theorem no_two {u : ℕ × ℕ} (hu : u ∈ tailRegion N) : ¬ Two (N - rem N u) := by
  obtain ⟨hm,hc,ht⟩ := factor hu
  change ¬ Two (N - (N - u.1*u.2))
  rw [Nat.sub_sub_self (mem_filter.mp hu).2]
  rintro (hp|⟨r,s,pr,ps,_,he⟩)
  · have hlt : u.2 < u.1*u.2 := by simpa using Nat.mul_lt_mul_of_pos_right hm ht.pos
    exact hlt.ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp (dvd_mul_left _ _))
  have hd : u.2 ∣ r*s := he ▸ dvd_mul_left _ _
  rcases ht.dvd_mul.mp hd with h|h
  · rw [← (Nat.prime_dvd_prime_iff_eq ht pr).mp h,mul_comm u.2 s] at he
    exact hc ((Nat.mul_right_cancel ht.pos he).symm ▸ ps)
  rw [← (Nat.prime_dvd_prime_iff_eq ht ps).mp h] at he
  exact hc ((Nat.mul_right_cancel ht.pos he).symm ▸ pr)

theorem disjoint_refund (N : ℕ) (a : ℝ) :
    Disjoint ((tailRegion N).image (rem N))
      ((region (abovePrimes N a) (abovePrimes N a) N).image (rem N)) ∧
    Disjoint ((tailRegion N).image (rem N)) (B90N16.spare N) := by
  constructor
  · refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,e⟩ := mem_image.mp hp'
    apply no_two hu
    rw [← e]
    change Two (N - (N - v.1*v.2))
    rw [Nat.sub_sub_self (mem_filter.mp hv).2]
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hv).1
    have pr := (mem_filter.mp hr).2.1
    have ps := (mem_filter.mp hs).2.1
    rcases le_total v.1 v.2 with h|h
    · exact Or.inr ⟨_,_,pr,ps,h,rfl⟩
    exact Or.inr ⟨_,_,ps,pr,h,mul_comm _ _⟩
  refine disjoint_left.mpr fun p hp hp' => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact no_two hu (mem_filter.mp (mem_sdiff.mp hp').1).2

def roughRejects (N : ℕ) :=
  ((tailRegion N) \ survivors (restrict (tailS N) N) (high N) N).filter
    fun u => ∀ q ∈ A90N09.Joint.cutPrimes N, ¬ q ∣ rem N u

theorem rough_paid (hn : threshold ≤ N) :
    ((roughRejects N).card:ℝ) ≤ rejects N (restrict (tailS N) N) := by
  unfold roughRejects rejects
  rw [← sum_boole]
  refine sum_le_sum fun u hu => ?_
  refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hu).1)
  rfl

#print axioms no_two
#print axioms disjoint_refund
#print axioms rough_paid

/- Refine the quadratic coefficient on long intervals away from the left
endpoint. The cost is the difference of two cumulative integer sums. -/
namespace Bands
open private Article169.E90N02.fall Article169.E90N02.eps from E90N02

private def valid (q g j k : ℝ) : Prop :=
  0.10 ≤ q ∧ 0 ≤ g ∧ 0 ≤ j ∧ 0 ≤ k ∧ k ≤ 1400 ∧
    0.693148 + (778/1149-q)/(371/1149)/2 - 1 ≤ g*(q*(1-q)) ∧
    3 + g*(1-2*q) ≤ j*(q*(1-q)) ∧ g + j*(1-2*q) ≤ k*(q*(1-q))

variable {q g j k : ℝ}

private theorem curvature (hv : valid q g j k) (hc : q ≤ c) (hb : c ≤ 371/1149)
    (hx : q ≤ x) (hy : x ≤ 371/1149) :
    0 ≤ k*den x - ker c - slope c*(1-x-c) := by
  obtain ⟨hq,hg,hj,hk,_,h1,h2,h3⟩ := hv
  have hd (y : ℝ) (h : q ≤ y) (hy : y ≤ 371/1149) : q*(1-q) ≤ den y := by
    unfold Article169.E90N01.D
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-q-y by linarith only [h,hy])]
  have hd' : 0 < den c := by
    linarith only [(den_bound (by linarith only [hq,hc] : 0.087 ≤ c) hb).1]
  have hG : ker c ≤ g := by
    have h : 0 < (778/1149-c)/(371/1149) := by linarith only [hb]
    have hl := log_le_sub_one_of_pos (div_pos h (by norm_num : (0:ℝ) < 2))
    rw [log_div h.ne' (by norm_num)] at hl
    unfold Article169.E90N01.G Article169.E90N01.L
    exact (div_le_iff₀ hd').mpr (by
      linarith only [hl,Real.log_two_lt_d9,hc,h1,mul_le_mul_of_nonneg_left (hd c hc hb) hg])
  have hJ : slope c ≤ j := by
    have ht : 0 < 778/1149-c := by linarith only [hb]
    have ht' : 1/(778/1149-c) ≤ 3 := (div_le_iff₀ ht).mpr (by linarith only [hb])
    unfold Article169.E90N01.J
    apply (div_le_iff₀ hd').mpr
    linarith only [h2,ht',mul_le_mul_of_nonneg_left (hd c hc hb) hj,
      mul_le_mul_of_nonneg_right hG (by linarith only [hb] : 0 ≤ 1-2*c),
      mul_le_mul_of_nonneg_left hc hg]
  linarith only [h3,hG,mul_le_mul_of_nonneg_left (hd x hx hy) hk,
    mul_le_mul_of_nonneg_right hJ (by linarith only [hy,hb] : 0 ≤ 1-x-c),
    mul_le_mul_of_nonneg_left hx hj,mul_le_mul_of_nonneg_left hc hj]

private def quad (k c x : ℝ) :=
  ker c - slope c*(x-c) + k*(x-c)^2 + 2/10^12

private def prim (k c x : ℝ) :=
  (ker c + 2/10^12)*x - slope c*(x-c)^2/2 + k*(x-c)^3/3

private theorem major (hv : valid q g j k) (hcq : q ≤ c) (hxq : q ≤ x) (ha : 0.087 ≤ c) (hb : c ≤ 371/1149)
    (hx : 0.087 ≤ x) (hy : x ≤ 371/1149) :
    (ell x + eps*10)/den x ≤ quad k c x := by
  have hd := (den_bound hx hy).1
  have hc : 0 < den c := by linarith only [(den_bound ha hb).1]
  have hg : ker c * den c = ell c := div_mul_cancel₀ _ hc.ne'
  have hj : slope c * den c = 1/(778/1149-c) + ker c*(1-2*c) := div_mul_cancel₀ _ hc.ne'
  have he : quad k c x * den x =
      ell c - (1/(778/1149-c))*(x-c) +
      (k*den x - ker c - slope c*(1-x-c))*(x-c)^2 + 2/10^12*den x := by
    rw [← hg,show 1/(778/1149-c) = slope c * den c - ker c*(1-2*c) by linarith only [hj]]
    unfold quad Article169.E90N01.D
    ring
  have hq := curvature hv hcq hb hxq hy
  apply (div_le_iff₀ (show 0 < den x by linarith only [hd])).mpr
  rw [he,eps]
  linarith only [Article169.E90N01.log_line hy hb,hd,mul_nonneg hq (sq_nonneg (x-c))]

private theorem integrate (hvld : valid q g j k) (hqa : q ≤ a) (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hb : b ≤ 371/1149)
    (hl : a ≤ c) (hr : c ≤ b) (hw : c-a ≤ 1/229800) (hw' : b-c ≤ 1/229800) :
    (∑ r ∈ strip N a b, row N r) ≤ sc N * (prim k c b - prim k c a + 9/10^25) := by
  have hk := hvld.2.2.2.1
  have hk' := hvld.2.2.2.2.1
  have has := ha.trans hl
  have hbs := hr.trans hb
  have hab := hl.trans hr
  obtain ⟨hj,hj'⟩ := sharp_slope has hbs
  have h0 : 0 ≤ quad k c b := by
    have hd : 0 ≤ den b := le_trans (by norm_num) (den_bound (ha.trans hab) hb).1
    exact (div_nonneg (add_nonneg (Article169.E90N01.L_nn hb) (by norm_num [eps])) hd).trans
      (major hvld (hqa.trans hl) (hqa.trans hab) has hbs (ha.trans hab) hb)
  have h := Article169.E90N02.fall hn (hvld.1.trans hqa) hab (quad k c) (prim k c) h0 (by
    intro u v _ huv hv
    constructor
    · have hh : 0 ≤ slope c - k*(v+u-2*c) := by
        linarith only [hj,hk',mul_le_mul_of_nonneg_left (show v+u-2*c ≤ 2/229800 by
          linarith only [huv,hv,hw']) hk]
      unfold quad
      linarith only [mul_nonneg (sub_nonneg.mpr huv) hh]
    have hh : 0 ≤ slope c/2 - k*(2*v+u-3*c)/3 := by
      linarith only [hj,hk',mul_le_mul_of_nonneg_left (show 2*v+u-3*c ≤ 3/229800 by
        linarith only [huv,hv,hw']) hk]
    unfold prim quad
    linarith only [mul_nonneg (sq_nonneg (v-u)) hh])
  have hq : quad k c a ≤ 9 := by
    have hs : (a-c)^2 ≤ (1/229800:ℝ)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1/229800+(c-a) by linarith only [hl])]
    unfold quad
    linarith only [(sharp_kernel has hbs).2,hk',mul_le_mul_of_nonneg_left hs hk,hw,
      mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hl)]
  rw [Article169.E90N02.eps] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (show _ ≤ prim k c b - prim k c a + 9/10^25 by linarith only [hq]))
    (Article169.E90N01.scale_nn N))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,hl',hu⟩ := mem_filter.mp hr
  exact (Article169.E90N01.row_bound hn hr (ha.trans hl') (hu.trans hb)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (major hvld (hqa.trans hl) (hqa.trans hl') has hbs (ha.trans hl') (hu.trans hb)) (W_nn _ _)) (Article169.E90N01.scale_nn N))

#print axioms integrate

private theorem local_cell {u : ℝ} (hvalid : valid q g j k) (hqa : q ≤ node i)
    (hu : 100 + 10^16*(k/12/114900^3+2/10^12/114900+9/10^25) ≤ u)
    (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + u)/10^16) := by
  obtain ⟨ha,_,hb⟩ := Article169.E90N01.node_bounds hi
  have hw : node (i+1)-node i = 1/114900 := by
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    ring
  have he := Article169.E90N01.center_eq i
  have hl : node i = ctr i - 1/229800 := by linarith only [hw,he]
  have hr : node (i+1) = ctr i + 1/229800 := by linarith only [hw,he]
  refine (integrate hvalid hqa hn ha hb (c:=ctr i) (by linarith only [hl]) (by linarith only [hr])
    (by linarith only [hl]) (by linarith only [hr])).trans
    (mul_le_mul_of_nonneg_left ?_ (Article169.E90N01.scale_nn N))
  rw [hl,hr]
  unfold prim
  linarith only [Article169.E90N01.value hi,hu]

#print axioms local_cell

private def fee (n : ℕ) : ℕ :=
  1183 * min n 1490 +
  63 * min n 2065 +
  192 * min n 4937 +
  102 * min n 8384 +
  60 * min n 12980 +
  28 * min n 17576 +
  15 * min n 22172 + 127*n

private def inc (i : ℕ) : ℝ := (fee (i+1):ℝ) - (fee i:ℝ)

private theorem total (m n : ℕ) :
    ∑ i ∈ range n, inc (m+i) = (fee (m+n):ℝ) - (fee m:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,inc,← Nat.add_assoc]
    ring

private theorem step {i u : ℕ} (hu : fee (i+1) = fee i + u) : inc i = (u:ℝ) := by
  rw [inc,hu,Nat.cast_add]
  ring

private theorem adaptive (hn : threshold ≤ N) (hi : i < 27100) :
    (∑ r ∈ strip N (node i) (node (i+1)), row N r) ≤
      sc N * (((price i:ℝ) + inc i)/10^16) := by
  by_cases h0 : i < 1490
  · rw [step (show fee (i+1) = fee i + 1770 by unfold fee; omega)]
    push_cast
    exact cell hn hi
  by_cases h1 : i < 2065
  · rw [step (show fee (i+1) = fee i + 587 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.1) (g:=6.53) (j:=91.38) (k:=885) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (1490:ℝ) ≤ i := by exact_mod_cast (show 1490 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h2 : i < 4937
  · rw [step (show fee (i+1) = fee i + 524 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.105) (g:=6.17) (j:=83.8) (k:=771) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (2065:ℝ) ≤ i := by exact_mod_cast (show 2065 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h3 : i < 8384
  · rw [step (show fee (i+1) = fee i + 332 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.13) (g:=4.78) (j:=57.81) (k:=421) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (4937:ℝ) ≤ i := by exact_mod_cast (show 4937 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h4 : i < 12980
  · rw [step (show fee (i+1) = fee i + 230 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.16) (g:=3.68) (j:=40.95) (k:=235) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (8384:ℝ) ≤ i := by exact_mod_cast (show 8384 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h5 : i < 17576
  · rw [step (show fee (i+1) = fee i + 170 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.2) (g:=2.7) (j:=28.88) (k:=126) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (12980:ℝ) ≤ i := by exact_mod_cast (show 12980 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  by_cases h6 : i < 22172
  · rw [step (show fee (i+1) = fee i + 142 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.24) (g:=2.03) (j:=22.24) (k:=75) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (17576:ℝ) ≤ i := by exact_mod_cast (show 17576 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]
  · rw [step (show fee (i+1) = fee i + 127 by unfold fee; omega)]
    push_cast
    refine local_cell (q:=0.28) (g:=1.53) (j:=18.23) (k:=48) (by norm_num [valid]) ?_
      (by norm_num) hn hi
    have hlu : (22172:ℝ) ≤ i := by exact_mod_cast (show 22172 ≤ i by omega)
    unfold Article169.E90N01.node Article169.E90N01.X
    push_cast
    linarith only [hlu]

private theorem totalWing : (∑ i ∈ range 27100, inc i) = 8741045 := by
  have h := total 0 27100
  simp only [Nat.zero_add] at h
  rw [h]
  norm_num [fee]

private theorem totalTail : (∑ i ∈ range 25035, inc (2065+i)) = 5766220 := by
  rw [total]
  norm_num [fee]

#print axioms adaptive
end Bands
open Bands

theorem wing_grid (hn : threshold ≤ N) :
    ((region (E90N01.S N) (high N) N).card : ℝ) ≤
      0.6598996516154936996516148338 * (N:ℝ) / log N := by
  refine ((Article169.E90N01.reduction N).trans (Article169.E90N01.grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 27100) fun i hi => adaptive hn (mem_range.mp hi)
  rw [← mul_sum,← sum_div,sum_add_distrib,Article169.A88N15.sum_acc,
    Article169.E90N01.price_sum,totalWing] at h
  refine h.trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (high N) N).card : ℝ) ≤
      0.5378558746469721558746464343 * ((N:ℝ)/log N) := by
  have heq : (region (tailS N) (high N) N).card =
      ∑ m ∈ tailS N, (partners (high N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.E90N01.row_nonneg N)
    (fun i ↦ node (2065+i)) (strip N) hsub 25035 (by decide)
  rw [show node (2065+25035) = 371/1149 by norm_num [Article169.E90N01.node,Article169.E90N01.X]] at h
  refine (A88N10.cut_sum N (Article169.E90N01.row N)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : (0.105:ℝ) ≤ node 2065)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : node 2065 ≤ 371/1149)
    (fun r _ => Article169.E90N01.row_nonneg N r)).trans ?_
  have h' := sum_le_sum (s := range 25035) fun i hi ↦
    adaptive hn (i:=2065+i) (by have := mem_range.mp hi; omega)
  rw [← mul_sum,← sum_div,sum_add_distrib,Article169.B90N16.right_sum,
    totalTail] at h'
  refine (add_le_add (first_half hn) (h.trans h')).trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) + recovery N (tailS N) (tailT N) ≤
      (8.000000000000000016 * 0.5378558746469721558746464343 + 1/10^99) * H N :=
  paid_cap hn he (Best91.tail_embedding hn) (tail_grid hn)

theorem wing_bound (hn : threshold ≤ N) (he : Even N) :
    ((A90N18.wing N A90N18.Y).card:ℝ) ≤
      (8.000000000000000016 * 0.6598996516154936996516148338 + 1/10^99) * H N :=
  Precision91.wing_bound hn he E90N01.cover (wing_grid hn)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764291386549069769550 * H N + 2/3 * A78N17.plus00 N +
    3.3815567756723429 * (H N / log N) + recovery N (tailS N) (tailT N) / 6 < (D12 N:ℝ) := by
  linarith only [B90N06.joint hn he,B90N08.weighted hn,B90N08.cross_lower hn he,B90N06.net hn he,
    wing_bound hn he,Fine91.core_cap hn he,tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms first_half
#print axioms wing_grid
#print axioms tail_grid
#print axioms tail_bound
#print axioms signed

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764291386549069769550 * H N + credit N < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add]
  unfold credit
  linarith only [B90N06.joint hn he,B90N16.fresh_cut hn A90N18.Y,Clip90.split N A90N18.Y,
    B90N08.combined hn,B90N08.cross_lower hn he,B90N06.net hn he,
    wing_bound hn he,Fine91.core_cap hn he,tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem target (hn : threshold ≤ N) (he : Even N) :
    0.407458760957819548400 * H N + 8 * credit N <
      8 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) + A90N09.Coupled.pairWave N 4 := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

theorem log_cut :
    log ((1-0.4761341511040323594628)/0.4761341511040323594628) ≤
      0.09553599341138372015734 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4761341511040323594628) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580000067 * H N + credit N +
      A90N09.refund N 0.4761341511040323594628 / 2 < (D 0.908885647169922462 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908885647169922462,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908885647169922462)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p908885647169922462 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.908885647169922462 N := by
  rw [← Nero.e] at hn
  have h : 0.0000034392580000067 * H N < (D 0.908885647169922462 N:ℝ) := by
    linarith only [count hn he,credit_nn hn,A90N09.refund_nn hn 0.4761341511040323594628]
  exact Chen89.standard hn (by norm_num) h

#print axioms chen
#print axioms target
#print axioms count
#print axioms one_plus_1p908885647169922462


/-- Each nonprime output surviving the small-prime cuts is paid once
per representation. Additional copies of prime outputs are separate. -/
theorem explicit_recovery (hn : threshold ≤ N) :
    ((roughRejects N).card:ℝ) + copies N (restrict (tailS N) N) ≤
      recovery N (tailS N) (tailT N) := by
  unfold recovery
  dsimp only
  exact (add_le_add (rough_paid hn) le_rfl).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem explicit_signed (hn : threshold ≤ N) (he : Even N) :
    0.764291386549069769550 * H N + 2/3 * A78N17.plus00 N +
      3.3815567756723429 * (H N / log N) + ((B90N16.spare N).card:ℝ) +
      (((roughRejects N).card:ℝ) + copies N (restrict (tailS N) N)) / 6 < (D12 N:ℝ) := by
  have h := chen hn he
  unfold credit at h
  linarith only [h, explicit_recovery hn]

#print axioms explicit_signed

/-- A switch with a strictly larger final prime and the same remainder
certifies a redundant copy. Each discarded pair is counted only once. -/
def repeated (N : ℕ) (S : Finset ℕ) :=
  let U := survivors S (high N) N
  U.filter fun x => ∃ y ∈ U, rem N y = rem N x ∧ x.2 < y.2

theorem repeated_le (N : ℕ) (S : Finset ℕ) :
    (repeated N S).card ≤ copies N S := by
  let U := survivors S (high N) N
  have sub : repeated N S ⊆ U := filter_subset _ _
  have cover : U.image (rem N) ⊆ (U \ repeated N S).image (rem N) := by
    intro p hp
    obtain ⟨x,hx,he⟩ := mem_image.mp hp
    let F := U.filter fun y => rem N y = p
    have hf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    obtain ⟨u,hu,hm⟩ := F.exists_max_image Prod.snd hf
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,he⟩
    intro h
    obtain ⟨_,v,hv,he',hlt⟩ := mem_filter.mp h
    exact hlt.not_ge (hm v (mem_filter.mpr ⟨hv,he'.trans he⟩))
  have h := (card_le_card cover).trans card_image_le
  rw [card_sdiff_of_subset sub] at h
  have hsub := card_le_card sub
  change (repeated N S).card ≤ U.card - (U.image (rem N)).card
  omega

theorem distinct_gain (hn : threshold ≤ N) :
    ((roughRejects N).card:ℝ) + ((repeated N (restrict (tailS N) N)).card:ℝ) ≤
      recovery N (tailS N) (tailT N) :=
  (add_le_add le_rfl (Nat.cast_le.mpr (repeated_le N _))).trans (explicit_recovery hn)

#print axioms repeated_le
#print axioms distinct_gain
end Article169.A92N16
