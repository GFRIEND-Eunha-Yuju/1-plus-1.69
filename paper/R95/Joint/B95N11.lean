import A95N11
import A95N10
import High95

/-! Refine the two logarithmic volumes. Use the same lower weight on both
rectangles of the shell, without charging the older price deduction.
The new and old shell estimates are alternatives, so only the larger
one enters the count of distinct squarefree remainders. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.B95N11
open Finset Real
open Annulus94 (small tall support)
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region PrimeBand)
open A93N11 (shell strip mid outer nested)
open A94N19 (back live screened tight)
open A95N11 (net rate rebate)
open Composite94 (saved wide)
open Cover94 (primeBox primeShell)
open Extent94 (box)
open Square94 (part simple repeated)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.prefix_lower Article169.Wide94.lower_abel from Wide94
local notation "ω" => Article169.BE13.w
variable {N : ℕ}

theorem endpoint : 1.252702253884378214645309667 ≤
    primitive 0.41175 - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) (by norm_num) 26
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 30
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [h,h₂]

theorem weighted (hn : threshold ≤ N) :
    1.252702253884378214645309666 ≤ ∑ p ∈ small N, ω N p * kernel (z N p) := by
  have hL := log_pos (Article169.BG06.large hn)
  have ht := Article169.Wide94.lower_abel hn (s:=small N) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175) (by norm_num)
    (fun _ h ↦ (Wide94.facts hn h).2.1) (fun _ h ↦ (Wide94.facts hn h).2.2)
    (fun _ h h' ↦ Article169.Wide94.prefix_lower hn h h')
  have hmass : 0.41175 - 1/6 - 11/log N ≤ ∑ p ∈ small N, ω N p :=
    (Article169.Wide94.prefix_lower hn (by norm_num : (1:ℝ)/6 ≤ 0.41175) le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ ↦ div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass)
    (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 11/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [he,ht,hd,endpoint]

theorem volume (hn : threshold ≤ N) :
    1.25270225388437821464530966 * ((N:ℝ)/log N) < ((box N).card:ℝ) := by
  have hL := Grid80.tall hn
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hv : 2/log N ≤ 2/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hc : 1.25270225388437821464530966 < (1-2/log N)*1.252702253884378214645309666 := by
    linarith only [hv]
  have h := sum_le_sum (s:=small N) fun r hr ↦
    Extent94.row_lower hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← Extent94.area] at h
  refine lt_of_lt_of_le ?_ h
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (hc.trans_le
    (mul_le_mul_of_nonneg_left (weighted hn) (by linarith only [hv]))) (div_pos hp hl)

theorem scale (hn : threshold ≤ N) :
    1.25270225388437821464530966 * H N < CN N / log N * (box N).card := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := mul_lt_mul_of_pos_left (volume hn) (div_pos hc hl)
  refine lt_of_eq_of_lt ?_ h
  unfold H
  ring

theorem shell_volume (hn : threshold ≤ N) :
    0.00011571492796754957585810881 * ((N:ℝ)/log N) ≤ ((shell N).card:ℝ) := by
  have hs := nested hn
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show region (mid N) (mid N) N ⊆ region (outer N) (outer N) N from
      filter_subset_filter _ (product_subset_product hs hs)))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-0.41176401384)/0.41176401384
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]

  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y]) 4
  rw [show (1+z)/(1-z) = x/y by unfold z; field_simp; ring,
    log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y] at hz
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : 0.00011571492796754957585810881 ≤ (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold x y; linarith only [hl,hu,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have lo := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  rw [← C89N05.region_eq_band hn le_rfl] at lo
  simp only [shell,outer,mid] at hc ⊢
  dsimp only [x,y] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,lo,
      C89N05.region_card hn (a:=0.41176401384) (by norm_num) (by norm_num)]

#print axioms endpoint
#print axioms scale
#print axioms shell_volume

theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.94645628288836445338258362 * H N + saved N + A95N11.gain N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h := A95N11.wide_live hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  unfold rate at h
  linarith only [h,Composite94.wide_live hn,scale hn,A92N20.four_small hn,P13.hpos (above hn)]

def shellGain (N : ℕ) := A94N19.negativeSaved N +
  rebate N (strip N) (outer N) + rebate N (mid N) (strip N)

theorem shellGain_nn (N : ℕ) : 0 ≤ shellGain N := by
  have hb : 0 ≤ A94N19.negativeSaved N := sum_nonneg fun _ _ ↦ le_max_left _ _
  exact add_nonneg (add_nonneg hb (A95N11.rebate_nn _ _ _)) (A95N11.rebate_nn _ _ _)

theorem shell_live (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card - (tight N).card + shellGain N ≤
      (∑ x ∈ shell N, live N x) + 2 * (H N / 10^98) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (nested hn).trans ho
  have h₁ := A95N11.grouped hn he hs ho (A88N05.band_above hn (by norm_num))
  have h₂ := A95N11.grouped hn he hm hs (A93N11.band_strip hn)
  have h : (∑ x ∈ shell N, net N x) + rebate N (strip N) (outer N) +
      rebate N (mid N) (strip N) ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^98) := by
    rw [A94N19.shell_sum hn,A94N19.shell_sum hn (live N)]
    linarith only [h₁,h₂]
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold tight shellGain A94N19.negativeSaved
  linarith only [h]

theorem shell_scale (hn : threshold ≤ N) :
    0.00064165980855523320927432255 * H N ≤
      rate * (CN N / log N) * (shell N).card := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := mul_le_mul_of_nonneg_left (shell_volume hn)
    (show 0 ≤ rate * (CN N / log N) by unfold rate; positivity)
  refine le_trans ?_ h
  rw [show rate * (CN N / log N) * (0.00011571492796754957585810881 * ((N:ℝ)/log N)) =
      rate * 0.00011571492796754957585810881 * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (P13.hpos (above hn)).le

/-- The old tilt may be stronger on some inputs. Convert it to the new
normalization before comparing, to keep the original lower bound. -/
def bonus (N : ℕ) := max (shellGain N)
  (A94N19.gain N - 0.0000000000000001157149279125 * H N)

theorem bonus_nn (N : ℕ) : 0 ≤ bonus N :=
  (shellGain_nn N).trans (le_max_left _ _)

theorem narrow_bound (hn : threshold ≤ N) (he : Even N) :
    0.0006416598085552332092743225 * H N + bonus N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  rw [bonus,add_max,max_lt_iff]
  constructor
  · linarith only [shell_live hn he,Composite94.live_cap hn,shell_scale hn,P13.hpos (above hn)]
  linarith only [A95N11.narrow_bound hn he]

#print axioms wide_bound
#print axioms narrow_bound
open Distinct94 (W outputs accepted composites orientations W_sub separate)
open Square94 (simple repeated rest part tiny pieces)

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.8935542255852841399744415 * H N + 2 * saved N + 2 * A95N11.gain N + bonus N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,wide_bound hn he,narrow_bound hn he,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926420699872207 * H N + saved N + A95N11.gain N + bonus N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,Distinct94.tail hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926420699872206 * H N + saved N + A95N11.gain N + bonus N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,many hn he,tiny hn,P13.hpos (above hn)]


theorem count_plain (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926420699872206 * H N < ((simple N).card:ℝ) := by
  linarith only [count hn he,Composite94.saved_nn N,A95N11.gain_nn N,bonus_nn N]

#print axioms count
#print axioms count_plain

/- Keep the logarithmic inner sum in the three-prime switch. Its
primitive involves only one dilogarithm. Truncating its derivative
gives an upper bound on each Abel increment, including the endpoint. -/
section Three
open A95N10 (d top pairs prod S reciprocal)
open V04 (size)
open private Article169.A94N20.fall Article169.A94N20.eps Article169.A94N20.li
  Article169.A94N20.partialLog Article169.A94N20.partial_upper
  Article169.A94N20.li_deriv from A94N20
local notation "Li" => Article169.A94N20.li
local notation "pl" => Article169.A94N20.partialLog
variable {x y : ℝ}

private def c : ℝ := 1.60943791243410039
private def k (x : ℝ) := (log ((1-d-x)/d) + 1/10^36) / x
private def F (m : ℕ) (x : ℝ) := c * log x - Li m (1.2*x)
private def slope (m : ℕ) (x : ℝ) := (c - pl m (1.2*x)) / x

private theorem five_log : log 5.00000000000000001 + 1/10^36 ≤ c := by
  have h := Real.sum_range_sub_log_div_le (x:=1/9) (by norm_num) 11
  rw [show ((1:ℝ)+1/9)/(1-1/9) = 5/4 by norm_num] at h
  norm_num [sum_range_succ] at h
  have h₁ := log_le_sub_one_of_pos (by norm_num : 0 < (5.00000000000000001:ℝ)/5)
  rw [log_div (by norm_num) (by norm_num)] at h₁
  have he : log (5/4) = log 5 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  unfold c
  linarith only [(abs_le.mp h).2,h₁,he,A94N11.log_two_bounds.2]

private theorem top_log : log top - log d ≤ 1.38629436111989062 := by
  have h := log_le_sub_one_of_pos (show 0 < top/(4*d) by norm_num [top,d])
  rw [log_div (by norm_num [top,d]) (by norm_num [d]),
    log_mul (by norm_num) (by norm_num [d]),show (4:ℝ) = 2^2 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold top d at *
  linarith only [h,A94N11.log_two_bounds.2]

private theorem range_lb (hx : x ≤ top) : 1 ≤ (1-d-x)/d := by
  rw [le_div_iff₀ (by norm_num [d] : 0 < d)]
  unfold top at hx
  linarith

private theorem k_decr (hx : d ≤ x) (h : x ≤ y) (hy : y ≤ top) : k y ≤ k x := by
  have hp := lt_of_lt_of_le (by norm_num [d] : 0 < d) hx
  have hl := range_lb hy
  have hq := log_le_log (zero_lt_one.trans_le hl)
    (div_le_div_of_nonneg_right (sub_le_sub_left h (1-d)) (by norm_num [d] : 0 ≤ d))
  exact (div_le_div_of_nonneg_left (add_nonneg (log_nonneg hl) (by norm_num : (0:ℝ) ≤ 1/10^36))
    hp h).trans (div_le_div_of_nonneg_right (add_le_add_left hq _) hp.le)

private theorem k_slope (m : ℕ) (hx : d ≤ x) (hu : x ≤ top) : k x ≤ slope m x := by
  have hp := lt_of_lt_of_le (by norm_num [d] : 0 < d) hx
  have hu' : 1.2*x < 1 := by unfold top d at hu; linarith
  have h : (1-d-x)/d ≤ 5.00000000000000001 * (1-1.2*x) := by
    rw [div_le_iff₀ (by norm_num [d] : 0 < d)]
    unfold top d at *
    linarith only [hu]
  have hl := log_le_log (zero_lt_one.trans_le (range_lb hu)) h
  rw [log_mul (by norm_num) (sub_pos.mpr hu').ne'] at hl
  refine div_le_div_of_nonneg_right ?_ hp.le
  linarith only [hl,five_log,Article169.A94N20.partial_upper m (by positivity) hu']

private theorem deriv (m : ℕ) (hx : d ≤ x) : HasDerivAt (F m) (slope m x) x := by
  have hp := lt_of_lt_of_le (by norm_num [d] : 0 < d) hx
  have h := ((hasDerivAt_log hp.ne').const_mul c).sub
    ((Article169.A94N20.li_deriv m (show 0 < 1.2*x by positivity)).comp x
      ((hasDerivAt_id' x).const_mul 1.2))
  convert h using 1
  · rfl
  unfold slope
  field_simp

private theorem step (m : ℕ) (hx : d ≤ x) (h : x ≤ y) (hy : y ≤ top) :
    k y ≤ k x ∧ (y-x)*k y ≤ F m y - F m x := by
  refine ⟨k_decr hx h hy,?_⟩
  rcases h.eq_or_lt with rfl|hl
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (F m) (slope m) hl
    (fun t ht ↦ (deriv m (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv m (hx.trans ht.1.le))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr hl)).mp ((k_decr (hx.trans ht.1.le) ht.2.le hy).trans
    ((k_slope m (hx.trans ht.1.le) (ht.2.le.trans hy)).trans hd.le))

private theorem li_mono (m : ℕ) (hx : 0 ≤ x) (hy : x ≤ y) : Li m x ≤ Li m y :=
  sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hy _) (sq_nonneg _)

set_option maxHeartbeats 18000000 in
private theorem numeric :
    c * 1.38629436111989062 - Li 128 0.8 + Li 128 0.2 + 1/10^34 ≤
      1.36736387801141817 := by
  norm_num [c,Article169.A94N20.li,sum_range_succ]

private theorem cost_bound : F 128 top - F 128 d + Article169.A94N20.eps * k d ≤
    1.36736387801141817 := by
  have h₁ := li_mono 128 (by norm_num : (0:ℝ) ≤ 0.8) (by norm_num [top,d] : 0.8 ≤ 1.2*top)
  have h₂ := li_mono 128 (by norm_num [d] : 0 ≤ 1.2*d) (by norm_num [d] : 1.2*d ≤ 0.2)
  have he : Article169.A94N20.eps * k d ≤ 1/10^34 := by
    have h := log_le_sub_one_of_pos (show 0 < (1-d-d)/d by norm_num [d])
    have hk : k d ≤ 100 := by
      unfold k
      rw [div_le_iff₀ (by norm_num [d] : 0 < d)]
      have hr : (1-d-d)/d ≤ 5 := by norm_num [d]
      unfold d at *
      linarith only [hr,h]
    exact (mul_le_mul_of_nonneg_left hk (by norm_num [Article169.A94N20.eps] : 0 ≤ Article169.A94N20.eps)).trans
      (by norm_num [Article169.A94N20.eps])
  unfold F
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_left top_log (by norm_num [c] : 0 ≤ c),numeric]

#print axioms cost_bound

theorem double_sum (hn : threshold ≤ N) :
    (∑ x ∈ pairs N, (1:ℝ)/prod x) ≤ 1.36736387801141817 := by
  have hd : 0 < d := by norm_num [d]
  have ht : d ≤ top := by norm_num [top,d]
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht
    k (F 128) (div_nonneg (add_nonneg (log_nonneg (range_lb le_rfl)) (by norm_num))
      (hd.trans_le ht).le) (fun _ _ ha hab hb ↦ step 128 ha hab hb)
  refine le_trans ?_ (hf.trans cost_bound)
  unfold pairs
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
  have hv : d ≤ 1-d-size N p := by unfold top at hb; linarith
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hsz := hd.trans_le ha
  let R := (A95N10.P N).filter fun q ↦ p ≠ q ∧ size N p + size N q ≤ 1-d
  have hr : R ⊆ C86N05.strip N d (1-d-size N p) := by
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
  · unfold C86N05.W k
    field_simp

#print axioms double_sum

theorem half (hn : threshold ≤ N) : (∑ s ∈ S N, (1:ℝ)/s) ≤ 0.683681939005709085 := by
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

open A95N10 (logpos row term refund cells used charge)

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (S N) (A95N10.P N) N, term N x) ≤ 5.469455512045672691 * H N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=S N) fun _ hs ↦ row hn hs
  rw [← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (half hn) (by positivity))) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (1.00000000000000000000000000000000001 * (N:ℝ) /
      log N * 0.683681939005709085) = 8.000000000000000016 * 1.00000000000000000000000000000000001 *
        0.683681939005709085 * H N by unfold A90N09.rate H; ring] at hh
  linarith only [hh,A95N10.weighted hn he,P13.hpos (above hn)]

theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ part N 3, size N m) + refund N ≤ 5.469455512045672691 * H N := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : used N ⊆ region (S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := sum_le_sum (s:=part N 3) fun _ hm ↦ charge hn hm
  rw [← sum_biUnion hd] at h
  refine le_trans (add_le_add h le_rfl) (le_trans (le_of_eq ?_) (cost hn he))
  rw [add_comm]
  exact sum_sdiff hs

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + refund N < 5.469455512045672692 * H N := by
  linarith only [A95N10.lower hn,collect hn he,A95N10.refund_nn hn,P13.hpos (above hn)]

#print axioms three
end Three

/-- The four higher multiplicities, with the unused three-prime
charges still present on the left. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (part N 4).card + (part N 5).card + (part N 6).card +
      A95N10.refund N < 6.2096524398196903718000001 * H N := by
  linarith only [three hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

def credit (N : ℕ) :=
  saved N + A95N11.gain N + bonus N / 2 + (A93N10.hits N).card + A95N10.refund N

theorem credit_nn (hn : threshold ≤ N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (Composite94.saved_nn N) (A95N11.gain_nn N))
    (div_nonneg (bonus_nn N) (by norm_num))) (Nat.cast_nonneg _)) (A95N10.refund_nn hn)

def cap (N : ℕ) := 0.7371212337149516981872204 * H N + credit N

theorem improves (hn : threshold ≤ N) :
    0.7371212337149516403 * H N + Composite94.credit N / 2 +
      A95N11.gain N + A95N10.refund N < cap N := by
  have h : A94N19.gain N - 0.0000000000000001157149279125 * H N ≤ bonus N :=
    le_max_right _ _
  unfold cap credit Composite94.credit
  linarith only [h,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (cap N - (part N 2).card) < (D b170 N:ℝ) := by
  have h : (composites N).card ≤ (rest N).card + (repeated N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    by_cases hs : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,hs⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,pieces hn,show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at hc
  norm_num [sum_insert] at hc
  unfold cap credit
  linarith only [hc,many hn he,Distinct94.split hn,tiny hn,high hn he,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N) (h : ((part N 2).card:ℝ) ≤ cap N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,h]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    6.9467771127926420699872206 * GoldbachBelowTwo.H N < ((Square94.simple N).card:ℝ) ∧
      ((Square94.part N 3).card:ℝ) + A95N10.refund N <
        5.469455512045672692 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  exact ⟨count_plain hn he,three hn he⟩

#print axioms high
#print axioms improves
#print axioms credit_nn
#print axioms margin
#print axioms point
#print axioms explicit
end Article169.B95N11
