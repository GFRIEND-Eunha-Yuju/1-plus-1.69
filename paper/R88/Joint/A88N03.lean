import Close87
import C86N03
import C86N08
import C86N13

/-! A capped variable payment for the second member of a side/medium
pair.  We use both signs of the side moments and retain the actual
late-prime charge on every row with at most three sides. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A88N03
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open V04 (size)
open A81N07 (stage u hits left right d box)
open C86N02 (marks latePay)
open private Article169.A81N07.facts Article169.A81N07.main Article169.A81N07.X
  Article169.A81N07.base_lower Article169.A81N07.delta Article169.A81N07.discrepancy
  Article169.A81N07.rank_price Article169.A81N07.free_sub Article169.A81N07.rad
  Article169.A81N07.stage_eq Article169.A81N07.side_cnt Article169.A81N07.mid_cnt
  Article169.A81N07.cnt from A81N07
open private Article169.A85N11.Shift.discrepancy from A85N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A86N11.split_interval Article169.A86N11.rect
  Article169.A86N11.c00 Article169.A86N11.c01 Article169.A86N11.c02 Article169.A86N11.c03
  Article169.A86N11.c10 Article169.A86N11.c11 Article169.A86N11.c12 Article169.A86N11.c13
  Article169.A86N11.c20 Article169.A86N11.c21 Article169.A86N11.c22 Article169.A86N11.c23
  Article169.A86N11.c30 Article169.A86N11.c31 Article169.A86N11.c32 from A86N11
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p q : ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "facts" => Article169.A81N07.facts
local notation "M₀" => Article169.A81N07.main
local notation "X₀" => Article169.A81N07.X
local notation "err" => Article169.A81N07.delta
local notation "rad" => Article169.A81N07.rad
local notation "rect" => Article169.A86N11.rect

def rate (N q : ℕ) := min (0.143875:ℝ) (pay N q)
def mass (N p : ℕ) := ∑ q ∈ marks N p, rate N q
def mixed (N p : ℕ) := (Base60.b N p:ℝ) * mass N p

private theorem nn (N q : ℕ) : 0 ≤ rate N q := le_min (by norm_num) (BG01.pay_nonneg N q)

private def tile (N : ℕ) (a b c e : ℝ) :=
  ∑ r ∈ strip N a b, ∑ q ∈ strip N c e, rate N q * max (M₀ N (r,q)) 0

private theorem tile_lb (hn : threshold ≤ N) {a b c e w : ℝ}
    (hw : 0 ≤ w) (hc : w ≤ 0.143875) (he : w + e ≤ 0.2945) :
    w * rect N a b c e ≤ tile N a b c e := by
  rw [Article169.A86N11.rect,tile]
  simp only [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => ?_
  have hp : 0.2945 - size N q ≤ pay N q := le_max_right _ _
  have hq' := (facts hn hq).2.2.2
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hw).trans
    (mul_le_mul_of_nonneg_right (le_min hc (by linarith only [hp,hq',he])) (le_max_right _ _))

private theorem splitL (hn : threshold ≤ N) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) (x y : ℝ) :
    tile N a c x y = tile N a b x y + tile N b c x y := by
  unfold tile
  obtain ⟨eq,h⟩ := Article169.A86N11.split_interval hn ha hb
  rw [eq,sum_union h]

private theorem splitR (hn : threshold ≤ N) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) (x y : ℝ) :
    tile N x y a c = tile N x y a b + tile N x y b c := by
  unfold tile
  obtain ⟨eq,h⟩ := Article169.A86N11.split_interval hn ha hb
  simp only [eq,sum_union h,sum_add_distrib]

private theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    0.0217878 * H N ≤ ∑ x ∈ box N, rate N x.2 * max (M₀ N x) 0 := by
  rw [A81N07.box,sum_product,A81N07.left,A81N07.right]
  change _ ≤ tile N 0.105 0.1345 0.1345 0.16675
  have hL0 := splitL hn (by norm_num : (0.105:ℝ) ≤ 0.112375) (by norm_num : (0.112375:ℝ) ≤ 0.1345)
  have hL1 := splitL hn (by norm_num : (0.112375:ℝ) ≤ 0.11975) (by norm_num : (0.11975:ℝ) ≤ 0.1345)
  have hL2 := splitL hn (by norm_num : (0.11975:ℝ) ≤ 0.127125) (by norm_num : (0.127125:ℝ) ≤ 0.1345)
  have hR0 := splitR hn (by norm_num : (0.1345:ℝ) ≤ 0.1425625) (by norm_num : (0.1425625:ℝ) ≤ 0.16675)
  have hR1 := splitR hn (by norm_num : (0.1425625:ℝ) ≤ 0.150625) (by norm_num : (0.150625:ℝ) ≤ 0.16675)
  have hR2 := splitR hn (by norm_num : (0.150625:ℝ) ≤ 0.1586875) (by norm_num : (0.1586875:ℝ) ≤ 0.16675)
  simp only [hL0, hL1, hL2, hR0, hR1, hR2]
  have h00 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c00 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h01 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c01 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h02 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c02 hn he) (by norm_num : (0:ℝ) ≤ 0.1358125)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h03 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c03 hn he) (by norm_num : (0:ℝ) ≤ 0.12775)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h10 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c10 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h11 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c11 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h12 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c12 hn he) (by norm_num : (0:ℝ) ≤ 0.1358125)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h13 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c13 hn he) (by norm_num : (0:ℝ) ≤ 0.12775)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h20 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c20 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h21 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c21 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h22 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c22 hn he) (by norm_num : (0:ℝ) ≤ 0.1358125)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h23 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c23 hn he) (by norm_num : (0:ℝ) ≤ 0.12775)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h30 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c30 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h31 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c31 hn he) (by norm_num : (0:ℝ) ≤ 0.143875)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h32 := (mul_le_mul_of_nonneg_left (Article169.A86N11.c32 hn he) (by norm_num : (0:ℝ) ≤ 0.1358125)).trans
    (tile_lb hn (by norm_num) (by norm_num) (by norm_num))
  have h33 : 0 ≤ tile N 0.127125 0.1345 0.1586875 0.16675 :=
    sum_nonneg fun r _ => sum_nonneg fun q _ => mul_nonneg (nn N q) (le_max_right _ _)
  linarith only [Article169.A81N07.base_lower hn he,P13.hpos (above hn),
    h00,h01,h02,h03,h10,h11,h12,h13,h20,h21,h22,h23,h30,h31,h32,h33]

private theorem error_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, err N (d x)) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    linarith only [Article169.A81N07.discrepancy hn he,A81N07.localErr_le N 0.1345 0.185,ht,hp]
  linarith only [Article169.A85N11.Shift.discrepancy hn he hm,hb,hp]

private def obs (N : ℕ) (x : ℕ × ℕ) := V04.restricted N 0.105 (fun _ => 1) (d x)

private theorem obs_eq (N : ℕ) (x : ℕ × ℕ) :
    obs N x = ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
  rw [obs,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

private theorem transfer (hn : threshold ≤ N) (he : Even N) :
    0.0217608 * H N ≤ ∑ x ∈ box N, rate N x.2 * obs N x := by
  have h : (∑ x ∈ box N, rate N x.2 * max (M₀ N x) 0) ≤
      (∑ x ∈ box N, rate N x.2 * obs N x) + 0.143875 * ∑ x ∈ box N, err N (d x) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have ht : max (M₀ N x) 0 ≤ obs N x + err N (d x) := by
      refine max_le ?_ (add_nonneg ?_ (abs_nonneg _))
      · have h := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
        change M₀ N x ≤ V04.restricted N 0.105 (fun _ => 1) (d x) +
          |Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - M₀ N x|
        linarith only [h,neg_le_abs (Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - M₀ N x)]
      rw [obs_eq]
      exact sum_nonneg fun p _ => by split <;> norm_num
    refine (mul_le_mul_of_nonneg_left ht (nn N _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  linarith only [main_bound hn he,h,error_bound hn he,P13.hpos (above hn)]

#print axioms main_bound
#print axioms transfer

private theorem subset (hn : threshold ≤ N) : Unified77.free N ⊆ stage N :=
  fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1

private theorem mixed_eq (hn : threshold ≤ N) :
    (∑ p ∈ stage N, mixed N p) = ∑ x ∈ box N, rate N x.2 * obs N x := by
  simp only [obs_eq,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have eq : ((box N).filter fun x => d x ∣ N-p) =
      ((left N).filter fun q => q ∣ N-p) ×ˢ ((right N).filter fun q => q ∣ N-p) := by
    refine Finset.ext fun x => ?_
    constructor
    · intro hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hm⟩,
        mem_filter.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) hm⟩⟩
    intro hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp ha
    obtain ⟨hq,he⟩ := mem_filter.mp hb
    have hne : x.1 ≠ x.2 := by
      intro h
      have hr' := (facts hn hr).2.2.2
      rw [h] at hr'
      exact hr'.not_ge (facts hn hq).2.2.1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,
      ((Nat.coprime_primes (facts hn hr).1 (facts hn hq).1).mpr hne).mul_dvd_of_dvd_of_dvd hd he⟩
  rw [← sum_filter,eq,sum_product]
  simp only [sum_const,nsmul_eq_mul]
  rw [mixed,← Article169.A81N07.side_cnt hn (mem_filter.mp hp).1]
  rfl

private theorem mass_cap (hn : threshold ≤ N) (p : ℕ) :
    mass N p ≤ 0.143875 * u N p := by
  have hm : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [← hm,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => min_le_left _ _

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.02176079 * H N ≤ ∑ p ∈ Unified77.free N, mixed N p := by
  have hx := C86N13.actual_le hn
  rw [A81N07.actual,← sum_sdiff (subset hn)] at hx
  have ht := transfer hn he
  rw [← mixed_eq hn,← sum_sdiff (subset hn)] at ht
  have hm : (∑ p ∈ stage N \ Unified77.free N, mixed N p) ≤
      0.143875 * (∑ p ∈ stage N \ Unified77.free N, hits N p) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mixed,A81N07.hits,mul_left_comm (0.143875:ℝ)]
    exact mul_le_mul_of_nonneg_left (mass_cap hn p) (Nat.cast_nonneg _)
  linarith only [hm,hx,ht,P13.hpos (above hn)]

#print axioms mixed_lower

open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A85N06.mixed_loss from A85N06

theorem spent_lower (hn : threshold ≤ N) (he : Even N) :
    0.02305495 * H N + 0.0115 * Fine66.cube N 2 ≤ Balance78.spent N := by
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hh (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  rw [Balance78.spent_eq]
  linarith only [hf,hs,ht,hx,hh 5,hh 8,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms spent_lower

private def P (b : ℕ) : ℝ := 0.178*b - 0.1766*b.choose 2 + 0.1738*b.choose 3

private theorem p_low {b : ℕ} (hb : 1 ≤ b) (hu : b ≤ 11) : 0.178 ≤ P b := by
  interval_cases b <;> norm_num [P,Nat.choose]

private theorem total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, P (Base60.b N p)) ≤ 0.47529048 * H N := by
  have hc : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have ha := C86N08.singles_upper hn he
  have hb := C86N08.stage_lower hn he
  unfold C86N08.singles at ha
  unfold C86N08.stagePairs at hb
  simp only [P,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [ha,hb,hc,C86N03.cube_upper hn he,P13.hpos (above hn)]

#print axioms total

private theorem cap (hs : p ∈ V20.survivors N) : Base60.b N p + u N p ≤ 11 := by
  have := Clip76.cap hs
  rw [Article169.BQ16.side_eq hs,u]
  omega

/-- A table only on multiplicities.  For b ≥ 4 compare the bound
    from the total logarithmic mass with the actual medium payments. -/
private theorem large_table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 4 ≤ b →
    let fee := 143875 * (b*t) + 529800*b.choose 2
    let price := 534000*b + 521400*b.choose 3
    534000 + fee ≤ price + 431625*t ∨
    3534000 + fee ≤ price + 315000*b + 883500*t := by decide +kernel

private theorem raw_mass (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p + latePay N p + mass N p ≤ 0.178 := by
  have hm : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  have h : mass N p + C86N02.debit N p ≤ (u N p:ℝ)*0.178 := by
    rw [← hm,← nsmul_eq_mul,← sum_const,mass,C86N02.debit,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hu := (facts hn (mem_filter.mp hq).1).2.2.2
    have heq : pay N q = 0.2945 - size N q := max_eq_right (by unfold Base57.y; linarith only [hu])
    unfold C86N02.rate
    linarith only [heq,show rate N q ≤ pay N q from min_le_right _ _]
  linarith only [h,C86N02.raw_split hn hf]

private theorem big (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : 4 ≤ Base60.b N p) :
    Exact78.raw N p + mixed N p / 3 ≤ P (Base60.b N p) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hh := cap hs
  have ht := large_table (Base60.b N p) (mem_range.mpr (by omega)) (u N p)
    (mem_range.mpr (by omega)) hh hb
  dsimp only at ht
  have hw := mass_cap hn p
  have hp : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hb' : (4:ℝ) ≤ Base60.b N p := by exact_mod_cast hb
  unfold mixed P
  rcases ht with h1|h1
  · have h2 := (Nat.cast_le (α:=ℝ)).mpr h1
    push_cast at h2
    have he := mul_le_mul_of_nonneg_left hw (by linarith only [hb'] :
      (0:ℝ) ≤ (Base60.b N p:ℝ) - 3)
    linarith only [he,hp,raw_mass hn hf,h2]
  have h2 := (Nat.cast_le (α:=ℝ)).mpr h1
  push_cast at h2
  have he := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) (Base60.b N p))
  have h3 := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at h3
  linarith only [he,h2,h3,Article169.A81N07.rank_price hn hf,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

/-- Keep all late payments and the unassigned part of the medium
    payment on the first three multiplicities, including negative rows. -/
def back (N p : ℕ) := if Base60.b N p ∈ Icc 1 3 then
    latePay N p + (1 - (Base60.b N p:ℝ)/3) * mass N p else 0

theorem back_nn (N p : ℕ) : 0 ≤ back N p := by
  unfold back
  split
  · rename_i h
    have h3 : (Base60.b N p:ℝ) ≤ 3 := by exact_mod_cast (mem_Icc.mp h).2
    exact add_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
      (mul_nonneg (by linarith only [h3]) (sum_nonneg fun _ _ => nn N _))
  exact le_rfl

theorem row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p + mixed N p / 3 + back N p ≤ P (Base60.b N p) +
      (if Base60.b N p = 0 then Exact78.raw N p else 0) := by
  have h := cap (mem_inter.mp (Support77.clean hn hf)).1
  by_cases hz : Base60.b N p = 0
  · simp [back,mixed,hz,P]
  rw [ite_eq_right hz,add_zero,back]
  by_cases hh : Base60.b N p ∈ Icc 1 3
  · rw [ite_eq_left hh,mixed]
    linarith only [raw_mass hn hf,p_low (mem_Icc.mp hh).1 (by omega)]
  rw [ite_eq_right hh,add_zero]
  rw [mem_Icc] at hh
  exact big hn hf (by omega)

def zero (N : ℕ) := ∑ p ∈ Unified77.free N with Base60.b N p = 0, Exact78.raw N p
def marked (N : ℕ) := ∑ p ∈ Unified77.free N with 0 < Base60.b N p, Exact78.raw N p
def absent (N : ℕ) := (stage N \ Unified77.free N).filter fun p => 0 < Base60.b N p
def rebate (N : ℕ) := (∑ p ∈ Unified77.free N, back N p) + 0.178 * (absent N).card

theorem rebate_nn (N : ℕ) : 0 ≤ rebate N :=
  add_nonneg (sum_nonneg fun _ _ => back_nn _ _) (by positivity)

theorem split (N : ℕ) : Exact78.signed N = marked N + zero N := by
  rw [Exact78.signed,marked,zero,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos (Base60.b N p) with h|h
  · simp [h]
  simp [h,h.ne']

theorem marked_bound (hn : threshold ≤ N) (he : Even N) :
    marked N + rebate N ≤ 0.468036884 * H N := by
  have ht := sum_le_sum fun p hp => row hn (p:=p) hp
  rw [sum_add_distrib,sum_add_distrib,← sum_div,sum_add_distrib,← sum_filter] at ht
  have hc : 0.178 * (absent N).card ≤ ∑ p ∈ stage N \ Unified77.free N, P (Base60.b N p) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,absent,sum_filter]
    refine sum_le_sum fun p hp => ?_
    have h := cap (mem_filter.mp (mem_sdiff.mp hp).1).1
    split
    · exact p_low (by omega) (by omega)
    next hz => simp [P,Nat.eq_zero_of_not_pos hz]
  have hh := total hn he
  rw [← sum_sdiff (subset hn)] at hh
  change Exact78.signed N + _ + _ ≤ _ + zero N at ht
  unfold rebate
  linarith only [ht,hc,hh,mixed_lower hn he,split N,P13.hpos (above hn)]

def retained (N : ℕ) := rebate N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem retained_nn (N : ℕ) : 0 ≤ retained N :=
  add_nonneg (add_nonneg (rebate_nn N) (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _))) (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))

theorem direct (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + retained N ≤
    zero N + 0.444981934 * H N := by
  unfold retained
  linarith only [marked_bound hn he,spent_lower hn he,Balance78.separate hn,split N]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.000062506058724178 * H N + retained N + Balance87.credit N <
      zero N + 0.178 * Close86.gap N := by
  linarith only [direct hn he,Balance87.direct hn he]

#print axioms row
#print axioms marked_bound
#print axioms direct
#print axioms margin

private theorem pair_total (N : ℕ) :
    Balance78.spent N + (∑ p ∈ V20.survivors N, A85N11.pair N p) =
      0.1559 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
  rw [Balance78.spent,A86N11.pair_count,Fine66.cube,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
  exact sum_congr rfl fun p hp => (add_comm _ _).trans (A85N11.paid_pair hp)

open private Article169.C86N08.receipt_lower from C86N08

theorem thin (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + Balance87.credit N + retained N ≤ zero N + 0.407593997 * H N := by
  have h := C86N08.refund_exact hn
  unfold Rank86.openCost at h
  unfold Balance87.thinNet retained
  linarith only [h,Article169.C86N08.receipt_lower hn,A86N11.incidence hn he,
    C86N08.pairs_lower hn he,pair_total N,A85N11.account hn,Balance78.separate hn,
    split N,marked_bound hn he,P13.hpos (above hn)]

theorem left_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Balance87.credit N + retained N + (∑ p ∈ stage N, C86N02.debit N p)
      ≤ zero N + 0.410341226376 * H N := by
  have h := C86N02.signed_identity hn
  unfold A79N08.higher at h
  unfold Close87.left Panel87.credit retained
  linarith only [h,C86N02.net_identity hn,pair_total N,Balance78.separate hn,split N,
    marked_bound hn he,C86N08.pairs_lower hn he]

#print axioms thin
#print axioms left_bound

/-- Signed terms with a side prime. -/
def side (N : ℕ) :=
  ∑ p ∈ Unified77.free N with 0 < Base60.b N p, C86N02.row N p

def extra (N p : ℕ) : ℝ := latePay N p + 0.0115 * (countAt N p 2).choose 3 +
    max (0.178 - 0.05085 * (Base60.b N p:ℝ)) 0 * u N p

def reserve (N : ℕ) := ∑ p ∈ Unified77.free N with 0 < Base60.b N p, extra N p

theorem reserve_nn (N : ℕ) : 0 ≤ reserve N := by
  refine sum_nonneg fun p hp => add_nonneg (add_nonneg ?_ (by positivity))
    (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
  exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _

private def poly (b : ℕ) : ℝ := 0.178*b - 0.356*b.choose 2 + 0.178*b.choose 3

private theorem tableS : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 0 < b →
    17800 + 17800*b.choose 2 + 5085*(b*t) ≤
      17800*b + 17800*b.choose 3 + 17800*t ∧
    17800 + 17800*b.choose 2 ≤ 17800*b + 17800*b.choose 3 := by decide +kernel

private theorem signed_point (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    (if 0 < Base60.b N p then C86N02.row N p else 0) +
    (if 0 < Base60.b N p then extra N p else 0) + 0.05085 * A81N07.hits N p ≤
    poly (Base60.b N p) := by
  by_cases hb : 0 < Base60.b N p
  · have hc := cap (mem_inter.mp (Support77.clean hn hf)).1
    have h := tableS (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hc hb
    have h₁ := (Nat.cast_le (α:=ℝ)).mpr h.1
    have h₂ := (Nat.cast_le (α:=ℝ)).mpr h.2
    push_cast at h₁ h₂
    rw [ite_eq_left hb,ite_eq_left hb,C86N02.row,extra,A81N07.hits,poly]
    rcases le_total (0.178 - 0.05085 * (Base60.b N p:ℝ)) 0 with h3|h3
    · rw [max_eq_right h3]
      linarith only [h₁]
    rw [max_eq_left h3]
    linarith only [h₂]
  simp [Nat.eq_zero_of_not_pos hb,A81N07.hits,poly]

private theorem poly_sdiff (hn : threshold ≤ N) :
    -(2 * (H N / 10^150)) ≤
      ∑ p ∈ stage N \ Unified77.free N, poly (Base60.b N p) := by
  let bad := V20.survivors N \ Base57.clean N
  have ht : ((stage N \ Unified77.free N).filter fun p => p ∈ bad) ⊆ bad :=
    fun _ hp => (mem_filter.mp hp).2
  have hc : (((stage N \ Unified77.free N).filter fun p => p ∈ bad).card:ℝ) ≤
      2 * (H N / 10^150) :=
    (Nat.cast_le.mpr (card_le_card ht)).trans (BN09.exceptional_card hn)
  refine (neg_le_neg hc).trans ?_
  rw [← mul_neg_one,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
  have hv := (mem_filter.mp hs).1
  split
  · have h := cap hv
    have h' : Base60.b N p ≤ 11 := by omega
    interval_cases Base60.b N p <;> norm_num [poly,Nat.choose]
  next ho =>
    have hclean : p ∈ Base57.clean N := by
      by_contra hh
      exact ho (mem_sdiff.mpr ⟨hv,hh⟩)
    have hm : p ∈ A81N07.missed N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs,hclean⟩,hf⟩
    have h := (A81N07.two_only hm).2
    have h' : Base60.b N p ≤ 2 := by omega
    interval_cases Base60.b N p <;> norm_num [poly,Nat.choose]

theorem signed_side (hn : threshold ≤ N) (he : Even N) :
    side N + reserve N ≤ 0.434729584 * H N := by
  have h := sum_le_sum fun p hp => signed_point hn (p:=p) hp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← mul_sum] at h
  have hs := sum_sdiff (subset hn) (f:=fun p => poly (Base60.b N p))
  have hc : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have ht : (∑ p ∈ stage N, poly (Base60.b N p)) = 0.178*C86N08.singles N -
      0.356*C86N08.stagePairs N + 0.178*(∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) := by
    simp only [poly,sum_add_distrib,sum_sub_distrib,← mul_sum,C86N08.singles,C86N08.stagePairs]
  unfold side reserve
  linarith only [h,hs,ht,hc,poly_sdiff hn,C86N03.cube_upper hn he,C86N08.singles_upper hn he,
    C86N08.stage_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms signed_side

theorem zero_eq (hn : threshold ≤ N) : zero N = C86N03.naked N := by
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hy : countAt N p 2 = 0 := by have := Article169.BQ16.side_eq hs; omega
  rw [A85N11.adjusted_eq hf hn]
  simp [A81N07.hits,hb,hy]

theorem zero_bill (hn : threshold ≤ N) : zero N = C86N08.zeroBill N := by
  rw [zero_eq hn,C86N03.naked,C86N08.zeroBill,sum_filter]
  rfl

/-- The one-side payments can all be switched at once.  The complement
    is kept separate so that none of the switched primes is paid twice. -/
def unused (N : ℕ) := ∑ p ∈ Unified77.free N \ C86N03.single N, back N p

theorem unused_nn (N : ℕ) : 0 ≤ unused N := sum_nonneg fun _ _ => back_nn _ _

theorem single_credit (hn : threshold ≤ N) :
    rebate N = unused N + C86N03.switched N (C86N03.single N) + 0.178 * (absent N).card := by
  have hsub : C86N03.single N ⊆ Unified77.free N := fun p hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h : (∑ p ∈ C86N03.single N, back N p) = C86N03.switched N (C86N03.single N) := by
    rw [C86N03.switch_pay]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hb,hu⟩ := C86N03.single_shape hp
    have hm : marks N p = ∅ :=
      card_eq_zero.mp ((show (marks N p).card = u N p from Article169.A81N07.mid_cnt hn p).trans hu)
    simp [back,hb,mass,latePay,hm]
  rw [rebate,← sum_sdiff hsub,h,unused]

def recovery (N : ℕ) := C86N03.unmarked N - zero N + unused N +
    0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem recovery_nn (hn : threshold ≤ N) : 0 ≤ recovery N := by
  rw [recovery,zero_eq hn]
  exact add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr (C86N03.naked_le hn))
    (unused_nn N)) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))

theorem single_net (hn : threshold ≤ N) (he : Even N) :
    0.178 * ((C86N03.single N).card + ((absent N).card:ℝ)) - B86N11.refund N +
      recovery N ≤ 0.407593997 * H N := by
  have h : C86N03.expense N (C86N03.single N) + C86N03.switched N (C86N03.single N) =
      0.178 * (C86N03.single N).card := by
    rw [C86N03.switch_pay,C86N03.expense,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => C86N03.actual hn hp
  have ht := thin hn he
  rw [Balance87.thinNet,retained,single_credit hn,C86N03.split] at ht
  unfold recovery
  linarith only [h,ht]

#print axioms zero_bill
#print axioms single_credit
#print axioms recovery_nn
#print axioms single_net


private theorem rank_late (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.105 * Base60.b N p + 0.1345 * u N p < 1 + latePay N p := by
  have hd : 0.018 * u N p ≤ C86N02.debit N p := by
    have hm : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
    rw [← hm,mul_comm,← nsmul_eq_mul,← sum_const,C86N02.debit]
    refine sum_le_sum fun q hq => ?_
    unfold C86N02.rate
    linarith only [(facts hn (mem_filter.mp hq).1).2.2.1]
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  rw [Article169.BQ16.side_eq hs]
  push_cast
  linarith only [C86N02.raw_split hn hf,hd,Article169.A81N07.rank_price hn hf,
    Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def extraRank (N p : ℕ) : ℝ := latePay N p / 2 + 0.0115 * (countAt N p 2).choose 3 +
    max (0.178 - 0.055625 * (Base60.b N p:ℝ)) 0 * u N p

def reserveRank (N : ℕ) := ∑ p ∈ Unified77.free N with 0 < Base60.b N p, extraRank N p

theorem reserveRank_nn (N : ℕ) : 0 ≤ reserveRank N := by
  refine sum_nonneg fun p hp => add_nonneg (add_nonneg ?_ (by positivity))
    (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
  exact div_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _) (by norm_num)

private theorem rankTable : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 0 < b →
    178000 + 178000*b.choose 2 + 55625*(b*t) ≤ 178000*b + 178000*b.choose 3 + 178000*t ∨
    678000 + 178000*b.choose 2 + 55625*(b*t) ≤ 230500*b + 178000*b.choose 3 + 245250*t :=
  by decide +kernel

private theorem ranked_point (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    (if 0 < Base60.b N p then C86N02.row N p else 0) +
    (if 0 < Base60.b N p then extraRank N p else 0) + 0.055625 * A81N07.hits N p ≤
    poly (Base60.b N p) := by
  by_cases hb : 0 < Base60.b N p
  · have hc := cap (mem_inter.mp (Support77.clean hn hf)).1
    have h := rankTable (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hc hb
    have ht : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    rw [ite_eq_left hb,ite_eq_left hb,C86N02.row,extraRank,A81N07.hits,poly]
    rcases le_total (0.178 - 0.055625 * (Base60.b N p:ℝ)) 0 with h3|h3
    · rw [max_eq_right h3]
      rcases h with ha|ha
      · have h₁ := (Nat.cast_le (α:=ℝ)).mpr ha
        push_cast at h₁
        linarith only [h₁,ht]
      have h₂ := (Nat.cast_le (α:=ℝ)).mpr ha
      push_cast at h₂
      linarith only [h₂,rank_late hn hf]
    rw [max_eq_left h3]
    have h₃ := (Nat.cast_le (α:=ℝ)).mpr (tableS (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hc hb).2
    push_cast at h₃
    linarith only [h₃,ht]
  simp [Nat.eq_zero_of_not_pos hb,A81N07.hits,poly]

theorem signed_rank (hn : threshold ≤ N) (he : Even N) :
    side N + reserveRank N ≤ 0.434000805 * H N := by
  have h := sum_le_sum fun p hp => ranked_point hn (p:=p) hp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← mul_sum] at h
  have hs := sum_sdiff (subset hn) (f:=fun p => poly (Base60.b N p))
  have hc : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have ht : (∑ p ∈ stage N, poly (Base60.b N p)) = 0.178*C86N08.singles N -
      0.356*C86N08.stagePairs N + 0.178*(∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) := by
    simp only [poly,sum_add_distrib,sum_sub_distrib,← mul_sum,C86N08.singles,C86N08.stagePairs]
  unfold side reserveRank
  linarith only [h,hs,ht,hc,poly_sdiff hn,C86N03.cube_upper hn he,C86N08.singles_upper hn he,
    C86N08.stage_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms reserveRank_nn
#print axioms signed_rank
end Article169.A88N03
