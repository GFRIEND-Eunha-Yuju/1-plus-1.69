import Close88
import A88N12
import A88N02
import C86N03
import A88N19
import C86N19

/-! The 011 reserve after correcting the common Page account.
    All refunds below are partitioned by membership in the free set. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B89N19
open Finset Real Sift Charge55 Anchor57
open BQ16 (countAt)
open Base60 (b)
open Unified77 (free)
open A81N07 (stage u)
open C86N19 (outside)
open private Article169.R70A15.budget from R70A15
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p : ℕ}

theorem moments (hn : threshold ≤ N) (he : Even N) :
    0.002009511260514 * H N + 0.00200951126652 * (H N / log N) < Fine66.tri N 0 1 ∧
    Quartic70.fourth N ≤ 0.001812725239677 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h3 := A85N15.lower011 hn he (A86N07.schedule a hn he)
  have h4 := A85N12.quartic a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A86N07.f A85N12.fee at h3
  unfold A85N12.fee at h4
  have hp := P13.hpos (above hn)
  constructor <;> linarith only [ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,h3,h4,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

open private Article169.A81N07.free_sub from A81N07

def anchored (N : ℕ) := V20.survivors N \ stage N
def weight (N p : ℕ) := ((b N p).choose 2:ℝ)
def anchorPairs (N : ℕ) := ∑ p ∈ anchored N, weight N p
def stagePairs (N : ℕ) := ∑ p ∈ stage N \ free N, weight N p

theorem partition (hn : threshold ≤ N) :
    C86N19.pairs N = anchorPairs N + stagePairs N := by
  have h : stage N ⊆ V20.survivors N := filter_subset _ _
  have f : free N ⊆ stage N := (Article169.A81N07.free_sub hn).trans inter_subset_left
  have h1 := sum_sdiff (f:=weight N) (f.trans h)
  have h2 := sum_sdiff (f:=weight N) h
  have h3 := sum_sdiff (f:=weight N) f
  change (∑ p ∈ V20.survivors N \ free N, weight N p) =
    (∑ p ∈ V20.survivors N \ stage N, weight N p) + ∑ p ∈ stage N \ free N, weight N p
  linarith only [h1,h2,h3]

/-- At (six anchors, four side primes) and (seven, three) the integer
    price is sharp. The incidence count is charged only on the exterior. -/
private theorem pair_table : ∀ k ∈ range 12, ∀ m ∈ range 10,
    100*k + 120*m ≤ 1148 →
    55 * (k * m.choose 2) ≤ (if k = 0 then 0 else 315 * m.choose 2) +
      6 * k.choose 4 := by decide +kernel

/-- The 011 test counts a pair once per anchor. The fourth-order
correction prevents an unrestricted multiplicity charge. -/
theorem multiplicity :
    55 * Fine66.tri N 0 1 ≤ 315 * anchorPairs N + 6 * Quartic70.fourth N := by
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      55 * ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ)) ≤
      (if p ∈ anchored N then 315 * ((b N p).choose 2:ℝ) else 0) +
        6 * ((start N p).card.choose 4:ℝ) := by
    have hb := Article169.R70A15.budget hp
    have heq : countAt N p 0 = (start N p).card := rfl
    have hm : countAt N p 1 ≤ b N p := by rw [Article169.BQ16.side_eq hp]; omega
    by_cases hf : (start N p).card = 0
    · rw [heq,hf,Nat.cast_zero,zero_mul,mul_zero]
      split <;> positivity
    have ho : p ∈ anchored N := mem_sdiff.mpr ⟨hp,fun h ↦ hf (mem_filter.mp h).2⟩
    have ht := pair_table (start N p).card (mem_range.mpr (by omega)) (b N p)
      (mem_range.mpr (by omega)) hb
    rw [ite_eq_right hf] at ht
    have hu := (Nat.cast_le (α:=ℝ)).mpr ht
    have hv := (Nat.cast_le (α:=ℝ)).mpr
      (Nat.mul_le_mul_left (start N p).card (Nat.choose_le_choose 2 hm))
    push_cast at hu hv
    rw [heq,ite_eq_left ho]
    linarith only [hu,hv]
  have ht := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← mul_sum] at ht
  rw [show (V20.survivors N).filter (fun p ↦ p ∈ anchored N) = anchored N from
    filter_mem_eq_inter.trans (inter_eq_right.mpr sdiff_subset)] at ht
  exact ht

theorem pair_floor (hn : threshold ≤ N) (he : Even N) :
    0.00005630833233160 * H N + 0.00006245433428327 * (H N / log N) <
      0.178 * anchorPairs N := by
  obtain ⟨ht,hq⟩ := moments hn he
  have hp := P13.hpos (above hn)
  linarith only [ht,hq,multiplicity (N:=N),hp,div_nonneg hp.le (log_natCast_nonneg N)]

def cubes (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, ((countAt N p 2).choose 3:ℝ)

theorem exterior_eq (N : ℕ) :
    C86N02.outside N = A88N19.exterior N + 0.178 * C86N19.pairs N + 0.0115 * cubes N (outside N) := by
  have h : (∑ p ∈ outside N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (b N p).choose 2)) = 0.178 * C86N19.pairs N + 0.0115 * cubes N (outside N) := by
    rw [C86N19.pairs,cubes,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1]
  unfold A88N19.exterior C86N02.outside
  unfold C86N19.outside at *
  linarith only [h]

theorem outside_floor (hn : threshold ≤ N) (he : Even N) :
    0.00005630833233160 * H N + 0.00006245433428327 * (H N / log N) +
      A88N19.exterior N + 0.0115 * cubes N (outside N) < C86N02.outside N := by
  linarith only [pair_floor hn he,exterior_eq N,partition hn,
    show 0 ≤ stagePairs N from sum_nonneg fun _ _ => Nat.cast_nonneg _]

/-- One unit can be spent on a free row only in the absence of a middle hit.
    Middle-hit rebates and the band-2 cubic have been separated first. -/
def extra (N p : ℕ) : ℝ :=
  max (C86N02.latePay N p + 0.178 * (b N p).choose 2 -
    (if u N p = 0 then 0.178 else 0)) 0

def surplus (N : ℕ) := ∑ p ∈ free N, extra N p

theorem surplus_nn (N : ℕ) : 0 ≤ surplus N := sum_nonneg fun _ _ => le_max_right _ _

theorem free_eq (hn : threshold ≤ N) (hf : p ∈ free N) :
    max (-C86N02.row N p) 0 = A88N13.rebate N p + extra N p +
      0.0115 * (countAt N p 2).choose 3 := by
  have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hm := Nat.cast_nonneg (α:=ℝ) ((b N p).choose 2)
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
  unfold C86N02.row A88N13.rebate extra
  by_cases hu : u N p = 0
  · rw [ite_eq_left hu,hu,Nat.cast_zero,max_eq_right (show (0:ℝ)-1 ≤ 0 by norm_num)]
    by_cases hb : 2 ≤ b N p
    · have h : (1:ℝ) ≤ (b N p).choose 2 := by exact_mod_cast Nat.choose_pos hb
      rw [max_eq_left (by linarith only [h,hl,hc]),max_eq_left (by linarith only [h,hl])]
      ring
    have hv := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
    rw [Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega),Nat.cast_zero,
        mul_zero,sub_zero,add_zero,mul_zero,zero_add]
    congr 1
    ring
  · have h : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.pos_of_ne_zero hu
    rw [ite_eq_right hu,max_eq_left (by linarith only [h,hl,hm,hc]),
      max_eq_left (by linarith only [h]),max_eq_left (by linarith only [hl,hm])]
    ring

theorem credit_eq (hn : threshold ≤ N) :
    C86N02.credit N = A88N19.exterior N + 0.178 * C86N19.pairs N + A88N13.earned N +
      surplus N + 0.0115 * Fine66.cube N 2 := by
  have hs : free N ⊆ V20.survivors N := fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have h : A88N19.dropped N = A88N13.earned N + surplus N + 0.0115 * cubes N (free N) := by
    rw [A88N19.dropped,A88N13.earned,surplus,cubes,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun p hp => free_eq hn hp
  rw [A88N19.panel_credit hn,h,exterior_eq,Fine66.cube,← sum_sdiff hs,cubes,cubes,C86N19.outside]
  ring

open private Article169.C86N02.rate_nn from C86N02
open C86N02 (latePay)

theorem late_five (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : b N p = 2) (hu : u N p = 0) (hr : 5 ≤ (N-p).primeFactorsList.length) :
    0.0935 < latePay N p := by
  have hv := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [hb] at hv
  have hh : (countAt N p 1:ℝ) + countAt N p 2 = 2 := by exact_mod_cast hv.symm
  have hk : (5:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hr
  have hd : 0 ≤ C86N02.debit N p :=
    sum_nonneg fun q hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  have he := C86N02.raw_split hn hf
  rw [hu,Nat.cast_zero] at he
  unfold Exact78.raw at he
  linarith only [he,hh,hk,hd,BG09.score_rank (Support77.clean hn hf),
    Exact78.side_cap N p,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def exception (N : ℕ) := (free N).filter fun p =>
  b N p = 2 ∧ u N p = 0 ∧ (N-p).primeFactorsList.length ≤ 4 ∧ latePay N p < 0.0935

def shortfall (N : ℕ) := ∑ p ∈ exception N, (0.0935 - latePay N p)

theorem stage_point (hn : threshold ≤ N) (hf : p ∈ free N) :
    0.0935 * weight N p ≤ extra N p +
      (if p ∈ exception N then 0.0935 - latePay N p else 0) := by
  have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hx : latePay N p + 0.178 * weight N p -
      (if u N p = 0 then 0.178 else 0) ≤ extra N p := le_max_left _ _
  have hy : 0 ≤ extra N p := le_max_right _ _
  have hw : 0 ≤ weight N p := Nat.cast_nonneg _
  split
  · rename_i h
    obtain ⟨hb,hu,_⟩ := (mem_filter.mp h).2
    rw [ite_eq_left hu] at hx
    have he : weight N p = 1 := by norm_num [weight,hb,Nat.choose]
    linarith only [hx,he]
  rename_i h
  rw [add_zero]
  by_cases hu : u N p = 0
  · rw [ite_eq_left hu] at hx
    rcases lt_trichotomy (b N p) 2 with hb|hb|hb
    · rw [weight,Nat.choose_eq_zero_of_lt hb,Nat.cast_zero,mul_zero]
      exact hy
    · have he : weight N p = 1 := by norm_num [weight,hb,Nat.choose]
      have hp : 0.0935 ≤ latePay N p := by
        by_contra! hg
        have hr : (N-p).primeFactorsList.length ≤ 4 := by
          by_contra! hr
          exact (late_five hn hf hb hu hr).not_ge hg.le
        exact h (mem_filter.mpr ⟨hf,hb,hu,hr,hg⟩)
      linarith only [hp,hx,he]
    have h3 : (3:ℝ) ≤ weight N p := by
      have h := Nat.choose_le_choose 2 (show 3 ≤ b N p from hb)
      norm_num [Nat.choose] at h
      unfold weight
      exact_mod_cast h
    linarith only [h3,hx,hl]
  rw [ite_eq_right hu] at hx
  linarith only [hx,hl,hw]

/- A common small progression discrepancy for both pair bands. -/
open V04 (size)
open private Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.injective_sum from A85N11
open private Article169.A78N02.scale from A78N02
open private Article169.BQ05.collect from Route60.Q05
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
open GoldbachBelowTwo.Sieve
private def kernelMain (up : Bool) (N d : ℕ) := Ideal53.price up N d 0.105 (rad N d) (T09.X N)
private def gridLoss (up : Bool) (N d : ℕ) :=
  |Kernel53.test up N d 0.105 (rad N d) (Kernel53.realAP N) - kernelMain up N d|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) (up : Bool) (S : Finset ℕ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105)
    (hu : ∀ m ∈ S, size N m ≤ 0.297)
    (ht : (∑ m ∈ S, (1:ℝ)/m.totient) ≤ 1) :
    (∑ m ∈ S, gridLoss up N m) ≤ 0.000000107 * H N := by
  obtain ⟨a,hb⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast (hf m hm).1)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N m by linarith only [hu m hm]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold gridLoss kernelMain
  rcases a.spec with h|⟨hm,_⟩
  · have ht0 : totalErr N ≤ 1.011e-61 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    obtain ⟨hi,hsub⟩ := Article169.A85N11.Shift.injective_sum hn 0.105 (by norm_num)
      1 0 up S (rad N) hf hs
    have hj : (∑ m ∈ S, |Ux17.E N m|) ≤ totalErr N :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hk : (∑ m ∈ S, |Kernel53.test up N m 0.105 (rad N m) (Kernel53.realAP N) -
        Ux17.center up N m 0.105 (rad N m)|) ≤ totalErr N := by
      simp only [Bias79.error,Bias79.rest,Bias79.bias,ite_self,sub_zero,
        zero_div] at hi
      refine le_trans ?_ hi
      exact sum_le_sum fun m hm => by rw [Ux17.test_eq (hf m hm).2.2]
    refine le_trans ?_ ((add_le_add hk (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0:ℝ) ≤ 0.000001))).trans (by linarith only [ht0,hp]))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    refine (abs_sub_le _ (Ux17.center up N m 0.105 (rad N m)) _).trans (add_le_add le_rfl ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (A81N07.small_beta hn he (by norm_num) (by norm_num) up _)
      (abs_nonneg _)
  refine (Article169.A85N11.Shift.corrected hn he hm up S (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk ht,Article169.A78N02.scale hn he]


namespace Middle
open A88N02 (two hits hits_le switch_two moment)
open A81N07 (selected missed)
open private Article169.C86N03.bound_b from C86N03
open private Article169.A88N02.facts Article169.A88N02.pair_info Article169.A88N02.range_pair
  Article169.A88N02.mass2 Article169.A88N02.vertex Article169.A88N02.vertex_lower
  Article169.A88N02.pair_kernel Article169.A88N02.pos Article169.A88N02.tot2
  Article169.A88N02.tiny Article169.A88N02.main from A88N02

private theorem pair_err (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ A88N02.pairs N, gridLoss false N (modulus t)) ≤ 0.000000107 * H N := by
  have inj : Set.InjOn modulus ↑(A88N02.pairs N) :=
    V11.modulus_injOn fun t ht q hq => (Article169.A88N02.facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj]
  refine discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := Article169.A88N02.pair_info hn ht
    exact ⟨h1,h2,h3⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (Article169.A88N02.range_pair hn ht).2
  rw [sum_image inj]
  exact Article169.A88N02.mass2 hn

theorem two_lower (hn : threshold ≤ N) (he : Even N) : 0.00524395648 * H N ≤ two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : 0.000490353 * X₀ N ≤ ∑ t ∈ A88N02.pairs N, Article169.A88N02.main false N (modulus t) := by
    refine (mul_le_mul_of_nonneg_right (Article169.A88N02.vertex_lower hn) hX).trans ?_
    simp only [sum_mul,A88N02.pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    have ht : ({p,q} : Finset ℕ) ∈ A88N02.pairs N :=
      mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Article169.A88N02.pair_kernel hn ht)
      (mul_nonneg (Article169.A88N02.pos hn hp) (Article169.A88N02.pos hn hq))) hX
    rw [(Article169.A88N02.pair_info hn ht).2.2.2,sum_pair hne] at h
    rw [Article169.A88N02.main,Ideal53.price,div_eq_mul_one_div (T09.X N),Article169.A88N02.tot2 hn hp hq hne]
    unfold Article169.A88N02.vertex Article169.A81N07.X at *
    linarith only [h]
  have h : (∑ t ∈ A88N02.pairs N, Article169.A88N02.main false N (modulus t)) ≤ two N + ∑ t ∈ A88N02.pairs N, gridLoss false N (modulus t) := by
    rw [switch_two hn,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).1
    rw [gridLoss,kernelMain,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  linarith only [h,hm,pair_err hn he,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

theorem free_lower (hn : threshold ≤ N) (he : Even N) :
    0.005243956 * H N ≤ moment N := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, ((hits N p).card.choose 2:ℝ)) ≤
      55 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hc := Article169.C86N03.bound_b (mem_sdiff.mp hp).1
    have hz := hits_le hn p
    have h : (hits N p).card ≤ 11 := by omega
    exact_mod_cast (show (hits N p).card.choose 2 ≤ 55 by
      interval_cases (hits N p).card <;> decide)
  let S := (missed N).filter fun p => 2 ≤ (hits N p).card
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,Article169.A88N02.tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, ((hits N p).card.choose 2:ℝ)) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      have hz := hits_le hn p
      rw [show (hits N p).card = 2 by omega,Nat.choose_self,Nat.cast_one]
    · rw [Nat.choose_eq_zero_of_lt (show (hits N p).card < 2 by omega),Nat.cast_zero]
  have h := two_lower hn he
  rw [two,← sum_sdiff hs,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  unfold moment
  linarith only [h,hb,hsum,ht,BN09.exceptional_card hn,P13.hpos (above hn)]

theorem earned (hn : threshold ≤ N) (he : Even N) :
    0.00026669261 * H N ≤ A88N13.earned N := by
  have h : 0.356 * moment N ≤ 7 * A88N13.earned N := by
    rw [A88N02.moment,A88N13.earned,mul_sum,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h := hits_le hn p
    have hu := A88N02.med_cap hn hp
    have hv := (Nat.cast_le (α:=ℝ)).mpr h
    have hh : (hits N p).card ≤ 7 := h.trans hu
    unfold A88N13.rebate
    have h₁ := le_max_left ((u N p:ℝ)-1) 0
    have h₂ := le_max_right ((u N p:ℝ)-1) 0
    interval_cases (hits N p).card <;>
      push_cast at hv <;> norm_num [Nat.choose] <;> linarith only [hv,h₁,h₂]
  linarith only [h,free_lower hn he,P13.hpos (above hn)]

end Middle
namespace Side
open A78N02 (sides pairs)
open C86N03 (two switch_two)
open Base57 BQ16 Duo55
open private Article169.C86N03.secant Article169.C86N03.V Article169.C86N03.diff
  Article169.C86N03.vertex Article169.C86N03.vertex_lower Article169.C86N03.log_level
  Article169.C86N03.mass2 Article169.C86N03.pair_kernel Article169.C86N03.pos
  Article169.C86N03.tot2 from C86N03
open private Article169.A78N02.pair_info Article169.A78N02.side_facts
  Article169.A78N02.bounds Article169.A78N02.one Article169.A78N02.twoData from A78N02
open private Article169.Next75A19.mass1 from Next75A19
attribute [local irreducible] Mertens52.eps
local notation "v₀" => Article169.C86N03.V
local notation "a₀" => Article169.C86N03.vertex

private theorem apart (N : ℕ) : Disjoint (J12a.band N 1) (J12a.band N 2) := by
  refine disjoint_left.mpr fun q h1 h2 => ?_
  have a := (mem_filter.mp h1).2
  have b := (mem_filter.mp h2).2
  exact (by decide : (1:ℕ) ≠ 2) (a.symm.trans b)

private def bonus (N p q : ℕ) : ℝ :=
  if p ∈ J12a.band N 1 ∧ q ∈ J12a.band N 2 then 0.0366 else 0

private theorem bonus_sum (hn : threshold ≤ N) :
    0.000559832 ≤ ∑ p ∈ sides N, ∑ q ∈ (sides N).erase p,
      bonus N p q * Z13.a p * Z13.a q := by
  have h1 : 0.129356 ≤ ∑ p ∈ J12a.band N 1, Z13.a p :=
    le_trans (by norm_num) (Article169.Next75A19.mass1 hn)
  have h2 : 0.118247 ≤ ∑ p ∈ J12a.band N 2, Z13.a p := by
    refine le_trans ?_ (BD11.band_lower hn (by decide : 2 < 16))
    rw [show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
    rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=11) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have nn (p q : ℕ) (hp : p ∈ sides N) (hq : q ∈ sides N) :
      0 ≤ bonus N p q * Z13.a p * Z13.a q :=
    mul_nonneg (mul_nonneg (by unfold bonus; split <;> norm_num) (Article169.C86N03.pos hn hp))
      (Article169.C86N03.pos hn hq)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by norm_num)
    (le_trans (by norm_num) h1)) (by norm_num : (0:ℝ) ≤ 0.0366)
  refine (le_trans (by norm_num : (0.000559832:ℝ) ≤ 0.0366 * (0.129356 * 0.118247)) h).trans ?_
  rw [← mul_assoc]
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show J12a.band N 1 ⊆ sides N from subset_union_left) (fun p hp _ =>
      sum_nonneg fun q hq => nn p q hp (mem_erase.mp hq).2))
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  have hs : J12a.band N 2 ⊆ (sides N).erase p := by
    intro q hq
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp (apart N) hp (e ▸ hq),mem_union_right _ hq⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun q hq _ =>
    nn p q (mem_union_left _ hp) (mem_erase.mp hq).2))
  exact sum_le_sum fun q hq => by rw [bonus,ite_eq_left ⟨hp,hq⟩]

private theorem cross_kernel {t : Finset ℕ} (hn : threshold ≤ N) (_ht : t ∈ A78N02.pairs N)
    (hl : 0.2245 ≤ size N (modulus t)) (hu : size N (modulus t) ≤ 0.254) :
    2.2356 - 7.085 * size N (modulus t) ≤ Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  have hc := Article169.C86N03.secant (l:=v₀ 0.254) (r:=v₀ 0.2245)
    (v:=v₀ (size N (modulus t))) (k:=2.2356) (m:=7.085)
    (by norm_num [Article169.C86N03.V]) (by norm_num [Article169.C86N03.V])
    (by norm_num [Article169.C86N03.V])
    (by unfold Article169.C86N03.V; linarith only [hu])
    (by unfold Article169.C86N03.V; linarith only [hl])
    (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
  rw [show 0.499899-0.105*v₀ (size N (modulus t)) = size N (modulus t) by
    unfold Article169.C86N03.V; ring] at hc
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,
    Article169.C86N03.log_level hn (show size N (modulus t) ≤ 0.269 by linarith only [hu])]
  rw [show (0.499899-size N (modulus t))/0.105 = v₀ (size N (modulus t)) by
    unfold Article169.C86N03.V; ring]
  linarith only [hc,Positive54.eps_small]

private theorem refined {q : ℕ} (hn : threshold ≤ N) (ht : ({p,q} : Finset ℕ) ∈ A78N02.pairs N)
    (hne : p ≠ q) :
    2.199 - 7.085 * size N (modulus {p,q}) + bonus N p q + bonus N q p ≤
      Kernel53.factor false N 0.105 (rad N (modulus {p,q})) := by
  obtain ⟨_,l,_,_,_⟩ := Article169.A78N02.one hn
  obtain ⟨_,r,_,_,_⟩ := Article169.A78N02.twoData hn
  have hm := (Article169.A78N02.pair_info hn ht).2.2.2
  rw [sum_pair hne] at hm
  unfold bonus
  split
  · rename_i h
    rw [ite_eq_right (show ¬ (q ∈ J12a.band N 1 ∧ p ∈ J12a.band N 2) from
      fun e => disjoint_left.mp (apart N) h.1 e.2)]
    have hc := cross_kernel hn ht (by linarith only [hm,l _ h.1,r _ h.2])
      (by linarith only [hm,l _ h.1,r _ h.2])
    linarith only [hc]
  split
  · rename_i h
    have hc := cross_kernel hn ht (by linarith only [hm,l _ h.1,r _ h.2])
      (by linarith only [hm,l _ h.1,r _ h.2])
    linarith only [hc]
  linarith only [Article169.C86N03.pair_kernel hn ht]

private theorem pair_err (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ A78N02.pairs N, gridLoss false N (modulus t)) ≤ 0.000000107 * H N := by
  have inj : Set.InjOn modulus ↑(A78N02.pairs N) :=
    V11.modulus_injOn fun t ht q hq => (Article169.A78N02.side_facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj]
  refine discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := Article169.A78N02.pair_info hn ht
    exact ⟨h1,h2,h3⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have hh := (Article169.A78N02.bounds hn ht).2
    unfold A78N02.rate at hh
    linarith only [hh,(Article169.A78N02.pair_info hn ht).2.2.2]
  rw [sum_image inj]
  exact Article169.C86N03.mass2 hn

theorem two_lower (hn : threshold ≤ N) (he : Even N) :
    0.17335538 * H N ≤ C86N03.two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans
    (Article169.A81N07.base_lower hn he)
  have hsum : 0.016209832 ≤ ∑ p ∈ sides N, ∑ q ∈ (sides N).erase p,
      (a₀ N p * Z13.a q + bonus N p q * Z13.a p * Z13.a q) := by
    simp only [sum_add_distrib]
    linarith only [Article169.C86N03.vertex_lower hn,bonus_sum hn]
  have hm : 0.016209832 * X₀ N ≤ ∑ t ∈ A78N02.pairs N, kernelMain false N (modulus t) := by
    refine (mul_le_mul_of_nonneg_right hsum hX).trans ?_
    simp only [sum_mul,A78N02.pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    have ht : ({p,q} : Finset ℕ) ∈ A78N02.pairs N :=
      mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (refined hn ht hne)
      (mul_nonneg (Article169.C86N03.pos hn hp) (Article169.C86N03.pos hn hq))) hX
    rw [(Article169.A78N02.pair_info hn ht).2.2.2,sum_pair hne] at h
    rw [kernelMain,Ideal53.price,div_eq_mul_one_div (T09.X N),Article169.C86N03.tot2 hn hp hq hne]
    unfold Article169.C86N03.vertex Article169.A81N07.X at *
    linarith only [h]
  have h : (∑ t ∈ A78N02.pairs N, kernelMain false N (modulus t)) ≤
      C86N03.two N + ∑ t ∈ A78N02.pairs N, gridLoss false N (modulus t) := by
    rw [switch_two hn,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).1
    rw [gridLoss,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  linarith only [h,hm,pair_err hn he,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

end Side
theorem stage_floor (hn : threshold ≤ N) (he : Even N) :
    0.01620872803 * H N ≤ 0.0935 * stagePairs N + surplus N + shortfall N := by
  have h := sum_le_sum (s:=free N) fun p hp => stage_point hn hp
  rw [sum_add_distrib,← mul_sum,← sum_filter] at h
  have hs : stagePairs N + (∑ p ∈ free N, weight N p) = C86N03.two N :=
    sum_sdiff (f:=weight N) ((Article169.A81N07.free_sub hn).trans inter_subset_left)
  rw [filter_mem_eq_inter,inter_eq_right.mpr (show exception N ⊆ free N from filter_subset _ _)] at h
  unfold surplus shortfall
  linarith only [h,hs,Side.two_lower hn he,P13.hpos (above hn)]

theorem shortfall_le (N : ℕ) : shortfall N ≤ 0.0935 * (exception N).card := by
  rw [shortfall,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => sub_le_self _ (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)

def kept (N : ℕ) :=
  A88N19.exterior N + A88N13.earned N + 0.0115 * Fine66.cube N 2 +
    0.00006245433428327 * (H N / log N)

theorem refund (hn : threshold ≤ N) (he : Even N) :
    0.00005630833233160 * H N + kept N + 0.178 * stagePairs N + surplus N <
      C86N02.credit N := by
  unfold kept
  linarith only [pair_floor hn he,partition hn,credit_eq hn]

/-- The large return and its only shortfall, with no overlap with the
    middle-band rebate or the second-band cubic. -/
theorem recovery (hn : threshold ≤ N) (he : Even N) :
    0.01626503636233160 * H N + kept N + 0.0845 * stagePairs N <
      C86N02.credit N + shortfall N := by
  linarith only [refund hn he,stage_floor hn he]

theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    0.01 * H N + kept N + 0.0845 * stagePairs N < C86N02.credit N ∨
    0.06700573 * H N < (exception N).card := by
  by_cases h : 0.06700573 * H N < (exception N).card
  · exact Or.inr h
  left
  linarith only [recovery hn he,shortfall_le N,h,P13.hpos (above hn)]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    0.107556284348434725 * H N + kept N + 0.0845 * stagePairs N +
      Balance87.credit N + A88N14.unusedError N <
    Cut87.bill N (Reduce88.survivor N) + shortfall N + 0.178 * Close86.gap N := by
  have h := Bill88.residual hn he
  unfold Bill88.net Bill88.reserve Panel87.credit at h
  linarith only [h,recovery hn he]


theorem kept_floor (hn : threshold ≤ N) (he : Even N) :
    0.00026669261 * H N ≤ kept N := by
  have hd : 0 ≤ ∑ p ∈ stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold kept A88N19.exterior
  linarith only [hd,hc,Middle.earned hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem reserve_floor (hn : threshold ≤ N) (he : Even N) :
    0.00032300094233160 * H N + 0.178 * stagePairs N + surplus N +
      Balance87.credit N + A88N14.unusedError N < Bill88.reserve N := by
  unfold Bill88.reserve Panel87.credit
  linarith only [refund hn he,kept_floor hn he]

theorem counts (hn : threshold ≤ N) (he : Even N) :
    0.091614248928434725 * H N < Cut87.bill N (Reduce88.survivor N) + 0.178 * Close86.gap N ∧
    0.107822976958434725 * H N < Cut87.bill N (Reduce88.survivor N) + shortfall N +
      0.178 * Close86.gap N := by
  have hs : 0 ≤ stagePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := Bill88.residual hn he
  unfold Bill88.net at h
  constructor
  · linarith only [hs,h,reserve_floor hn he,Balance87.credit_nn hn he,A88N14.unused_nn N,surplus_nn N]
  linarith only [hs,bill hn he,kept_floor hn he,Balance87.credit_nn hn he,A88N14.unused_nn N]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.514686791732779353 * H N < ((Reduce88.survivor N).card : ℝ) + Close86.gap N ∧
    0.605747061564240028 * H N < ((Reduce88.survivor N).card : ℝ) +
      (0.0935 / 0.178) * (exception N).card + Close86.gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  obtain ⟨h,h'⟩ := counts hn he
  constructor <;> linarith only [h,h',shortfall_le N,Reduce88.subset_price hn ht,P13.hpos (above hn)]

theorem combined_floor (hn : threshold ≤ N) (he : Even N) :
    0.00032300094233160 * H N + 0.00006245433428327 * (H N / log N) +
      A88N19.exterior N + 0.0115 * Fine66.cube N 2 + 0.178 * stagePairs N + surplus N <
    C86N02.credit N := by
  have h := refund hn he
  unfold kept at h
  linarith only [h,Middle.earned hn he]

open private Article169.A81N07.mid_cnt from A81N07

/-- The two uncharged side factors leave only one or two other prime
    factors. Each lies strictly above the exponent 0.201. -/
theorem exception_shape (hn : threshold ≤ N) (hp : p ∈ exception N) :
    b N p = 2 ∧ u N p = 0 ∧
    ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) ∧
    ∀ q ∈ A79N07.others N p, 0.201 < size N q := by
  obtain ⟨hf,hb,hu,hr,hl⟩ := mem_filter.mp hp
  have hk := (Pricing.live_rank hn (mem_filter.mp hf).1).1
  refine ⟨hb,hu,by omega,?_⟩
  have hm : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  have hz := card_eq_zero.mp (hm.trans hu)
  rw [latePay,hz,sdiff_empty] at hl
  intro q hq
  have h : Base57.pay N q ≤ ∑ r ∈ A79N07.others N p, Base57.pay N r :=
    single_le_sum (f:=Base57.pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
  linarith only [h,hl,show 0.2945 - size N q ≤ Base57.pay N q from le_max_right _ _]

theorem disjoint (hn : threshold ≤ N) :
    Disjoint (Reduce88.survivor N) (exception N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hb := (mem_filter.mp hq).2.1
  rcases (Reduce88.shape hn hp).2.2.2 with ⟨h,_⟩|⟨h,_⟩ <;> omega

/-- A counterexample needs either a large original triple population
    or a separate population of low-rank doubles off that support. -/
theorem joint_density (hn : threshold ≤ N) (he : Even N) :
    0.605747061564240028 * H N + (0.0845 / 0.178) * (exception N).card <
    ((Reduce88.survivor N ∪ exception N).card:ℝ) + Close86.gap N := by
  rw [card_union_of_disjoint (disjoint hn),Nat.cast_add]
  linarith only [(density hn he).2]

#print axioms moments
#print axioms partition
#print axioms multiplicity
#print axioms pair_floor
#print axioms exterior_eq
#print axioms outside_floor
#print axioms surplus_nn
#print axioms free_eq
#print axioms credit_eq
#print axioms late_five
#print axioms stage_point
#print axioms stage_floor
#print axioms shortfall_le
#print axioms refund
#print axioms recovery
#print axioms dichotomy
#print axioms bill
#print axioms kept_floor
#print axioms reserve_floor
#print axioms counts
#print axioms density
#print axioms combined_floor
#print axioms exception_shape
#print axioms disjoint
#print axioms joint_density
#print axioms Side.two_lower
#print axioms Middle.two_lower
#print axioms Middle.free_lower
#print axioms Middle.earned
end Article169.B89N19
