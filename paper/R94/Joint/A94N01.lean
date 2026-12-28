import Overlap93
import A93N01
import A93N10

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.A94N01
open Finset Real
open A93N10 (rows hits singles defect power lost)
open A90N13 (badRows leftover)
open A90N09 (edge)
open A90N09.Joint (z)
open C86N05 (rem)
variable {N : ℕ}

/-! A summation over the smaller prime with its own moving partner cap.
The discarded low end will be charged to a strictly shorter power tail. -/

def s : ℝ := b170⁻¹
def c : ℝ := 1 + 1e-30
def lower (a : ℝ) := a - 1e-26
def height (N : ℕ) (a : ℝ) := (N:ℝ)^a

lemma s_pos : 0 < s := by norm_num [s,b170]
lemma c_one : 1 ≤ c := by norm_num [c]
lemma c_pos : 0 < c := zero_lt_one.trans_le c_one

lemma large (hn : threshold ≤ N) : (1:ℝ) < N := by exact_mod_cast above hn

lemma tall (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    10^38 ≤ lower a * log N := by
  have h := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg N)
  unfold lower
  linarith only [h,K15.huge hn]

lemma theta_close {x : ℝ} (hx : 0 < x) (hl : 10^38 ≤ log x) :
    |Chebyshev.theta x - x| ≤ 1e-34 * x := by
  have h2 : 2 ≤ x := by linarith only [hl,log_le_sub_one_of_pos hx]
  have hL : 10^38 ≤ log x ^ 14 :=
    hl.trans (le_self_pow₀ (by linarith only [hl]) (by decide))
  refine (A81N11.theta_fourteen h2 hl).trans ?_
  rw [div_le_iff₀ (by linarith only [hL])]
  linarith only [mul_le_mul_of_nonneg_left hL hx.le,hx]

lemma theta_before {n : ℕ} (hp : (n+1).Prime)
    (hl : 10^38 ≤ log ((n+1:ℕ):ℝ)) :
    ((n+1:ℕ):ℝ) ≤ c * Chebyshev.theta n := by
  have eq : Chebyshev.theta ((n+1:ℕ):ℝ) =
      Chebyshev.theta n + log ((n+1:ℕ):ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast,Nat.floor_natCast,sum_filter,sum_filter,
      sum_Ioc_succ_top (Nat.zero_le n),ite_eq_left hp]
  generalize he : ((n+1:ℕ):ℝ) = x at eq hl ⊢
  have hx : 0 < x := he ▸ Nat.cast_pos.mpr hp.pos
  have ht := (abs_le.mp (theta_close hx hl)).1
  have h := log_le_sub_one_of_pos (div_pos hx (by positivity : (0:ℝ) < 10^34))
  rw [log_div hx.ne' (by positivity),log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold c
  linarith only [ht,eq,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),hl,
    log_le_sub_one_of_pos hx]

/-- Bernoulli's inequality at the preceding Chebyshev sum. -/
lemma increment {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (s+1) * (x^s * y) ≤ (x+y)^(s+1) - x^(s+1) := by
  have hs := s_pos
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y / x from le_trans (by norm_num) (div_nonneg hy hx.le))
    (show 1 ≤ s+1 by linarith)
  have h' := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hx (s+1)).le
  rw [← mul_rpow hx.le (by positivity),show x * (1 + y / x) = x + y by field_simp,
    rpow_add_one hx.ne'] at h'
  rw [rpow_add_one hx.ne']
  field_simp at h'
  linarith only [h']

def bases (N : ℕ) (a : ℝ) (m : ℕ) :=
  (Ioc 0 m).filter fun r : ℕ ↦ r.Prime ∧ lower a * log N < log r

lemma theta_step (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) (m : ℕ) :
    (s+1) * (∑ r ∈ bases N a m, (r:ℝ)^s * log r) ≤
      c^2 * Chebyshev.theta m ^ (s+1) := by
  induction m with
  | zero =>
    simp only [bases,Ioc_self,filter_empty,sum_empty,mul_zero]
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg (Chebyshev.theta_nonneg _) _)
  | succ n ih =>
    unfold bases at ih ⊢
    rw [sum_filter] at ih
    rw [sum_filter,sum_Ioc_succ_top (Nat.zero_le n),mul_add]
    split
    · rename_i h
      have hl := (tall hn ha).trans h.2.le
      have hprev := theta_before h.1 hl
      have ht : 0 < Chebyshev.theta n := by
        exact pos_of_mul_pos_right ((Nat.cast_pos.mpr h.1.pos).trans_le hprev) c_pos.le
      have heq : Chebyshev.theta ((n+1:ℕ):ℝ) =
          Chebyshev.theta n + log ((n+1:ℕ):ℝ) := by
        unfold Chebyshev.theta
        rw [Nat.floor_natCast,Nat.floor_natCast,sum_filter,sum_filter,
          sum_Ioc_succ_top (Nat.zero_le n),ite_eq_left h.1]
      have hb : ((n+1:ℕ):ℝ)^s ≤ c^2 * Chebyshev.theta n ^ s := by
        refine (rpow_le_rpow (Nat.cast_nonneg _) hprev s_pos.le).trans ?_
        rw [mul_rpow c_pos.le ht.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg ht.le _)
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le c_one (by norm_num [s,b170])
      have hnlog := log_natCast_nonneg (n+1)
      have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hnlog)
        (show 0 ≤ s+1 by linarith only [s_pos])
      have hi := mul_le_mul_of_nonneg_left (increment ht hnlog) (sq_nonneg c)
      rw [heq]
      linarith only [ih,hw,hi]
    · rw [mul_zero,add_zero]
      exact ih.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (Chebyshev.theta_nonneg _)
        (Chebyshev.theta_mono (Nat.cast_le.mpr (Nat.le_succ n)))
        (by linarith only [s_pos])) (sq_nonneg _))

def span (N : ℕ) (a : ℝ) := bases N a ⌊height N a⌋₊

theorem moment (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    (s+1) * (∑ r ∈ span N a, (r:ℝ)^s * log r) ≤ c^5 * power N a := by
  have hN := zero_lt_one.trans (large hn)
  have hx : 0 < height N a := rpow_pos_of_pos hN _
  have hlog : 10^38 ≤ log (height N a) := by
    rw [height,log_rpow hN]
    have ht := tall hn ha
    unfold lower at ht
    linarith only [ht,log_natCast_nonneg N]
  have ht : Chebyshev.theta ↑⌊height N a⌋₊ ≤ c * height N a := by
    refine (Chebyshev.theta_mono (Nat.floor_le hx.le)).trans ?_
    unfold c
    linarith only [(abs_le.mp (theta_close hx hlog)).2,hx]
  have hc : c^(s+1) ≤ c^3 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le c_one (by norm_num [s,b170])
  have hp : (height N a)^(s+1) = power N a := by
    rw [height,← rpow_mul hN.le,power]
    congr 1
    unfold s b170
    ring
  refine (theta_step hn ha _).trans ?_
  have hh := rpow_le_rpow (Chebyshev.theta_nonneg _) ht (show 0 ≤ s+1 by linarith only [s_pos])
  rw [mul_rpow c_pos.le hx.le,hp] at hh
  rw [show c^5 * power N a = c^2 * (c^3 * power N a) by ring]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hc
    (by unfold power; positivity))) (sq_nonneg _)

def partners (N r : ℕ) := (OffDiagonal.outer N).filter fun q : ℕ ↦
  r ≤ q ∧ (q:ℝ)^b170 < r ∧ r*q < N ∧ (N-r*q).Prime

def imageRows (N : ℕ) (a : ℝ) :=
  (span N a).biUnion fun r ↦ (partners N r).image (fun q ↦ N-r*q)

lemma partner_row (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a)
    {r : ℕ} (hr : r ∈ span N a) :
    s * (lower a * log N)^2 * (partners N r).card ≤ c * ((r:ℝ)^s * log r) := by
  obtain ⟨_,pr,hlog⟩ := mem_filter.mp hr
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hq : log N / 2 ≤ log ((r:ℝ)^s) := by
    rw [log_rpow hp]
    have h := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg N)
    unfold lower at hlog
    unfold s b170
    linarith only [h,hlog,log_natCast_nonneg N]
  have hx := A86N05.prime_row hn (rpow_pos_of_pos hp _) hq (s:=partners N r) (by
    intro q h
    obtain ⟨ho,_,hb,_⟩ := mem_filter.mp h
    refine ⟨ho,le_of_lt ?_⟩
    rw [← rpow_lt_rpow_iff (Nat.cast_nonneg q) (rpow_pos_of_pos hp s).le
      (by norm_num [b170] : 0 < b170),s,rpow_inv_rpow hp.le (by norm_num [b170])]
    exact hb)
  rw [log_rpow hp] at hx
  have hL : 0 < log N := log_pos (large hn)
  have hc : 1 + 5 / log N ≤ c := by
    unfold c
    gcongr
    rw [div_le_iff₀ hL]
    linarith only [K15.huge hn]
  have hw := mul_le_mul_of_nonneg_right
    (hx.trans (mul_le_mul_of_nonneg_right hc (rpow_pos_of_pos hp s).le)) (log_natCast_nonneg r)
  have ht : 0 ≤ lower a * log N := by linarith only [tall hn ha]
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hlog.le 2) s_pos.le)
    (Nat.cast_nonneg (α:=ℝ) (partners N r).card)
  linarith only [hk,hw]

/-- Triangular prime-pair volume with a separate partner cutoff for each r. -/
theorem triangle (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    (s+1) * s * (lower a)^2 * (log N)^2 * (imageRows N a).card ≤ c^6 * power N a := by
  have hc : (imageRows N a).card ≤ ∑ r ∈ span N a, (partners N r).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_sum] at ht
  have hr := sum_le_sum (s:=span N a) (fun _ h ↦ partner_row hn ha h)
  rw [← mul_sum,← mul_sum] at hr
  have hu := mul_le_mul_of_nonneg_left ht (mul_nonneg s_pos.le (sq_nonneg (lower a * log N)))
  have hw := mul_le_mul_of_nonneg_left (hu.trans hr) (show 0 ≤ s+1 by linarith only [s_pos])
  have hv := mul_le_mul_of_nonneg_left (moment hn ha) c_pos.le
  linarith only [hw,hv]

/-- Bad rows whose least factor is below the specified logarithmic cutoff. -/
def window (N : ℕ) (a : ℝ) := (primes N).filter fun p ↦
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-p = r*q ∧
    (q:ℝ)^b170 < r ∧ log r ≤ a * log N

lemma split_window (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    window N a ⊆ A93N10.tailRows N (lower a) ∪ imageRows N a := by
  intro p hp
  obtain ⟨hp,r,q,hr,hq,hl,he,hbad,ht⟩ := mem_filter.mp hp
  by_cases h : ((N-p:ℕ):ℝ) ≤ power N (lower a)
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  apply mem_union_right
  have hm := lt_of_not_ge h
  rw [he,Nat.cast_mul] at hm
  have hlog := A93N10.power_cut hn hr hq hbad hm
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hN := zero_lt_one.trans (large hn)
  have hu : (r:ℝ) ≤ height N a := by
    rw [height,← log_le_log_iff hr' (rpow_pos_of_pos hN _),log_rpow hN]
    exact ht
  have hv : 0.41175 * log N < log q := by
    have hv := log_lt_log (rpow_pos_of_pos hN _) hm
    rw [log_rpow hN,log_mul hr'.ne' hq'.ne'] at hv
    have h0 := mul_le_mul_of_nonneg_right ha (log_natCast_nonneg N)
    unfold lower b170 at hv
    linarith only [hv,h0,log_le_log hr' (Nat.cast_le.mpr hl),log_natCast_nonneg N]
  have hrS : r ∈ span N a := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hr.pos,Nat.le_floor hu⟩,hr,hlog⟩
  have hp0 := (mem_filter.mp hp).2
  have hpn := mem_range.mp (mem_filter.mp hp).1
  have hlt : r*q < N := he.symm.trans_lt (Nat.sub_lt (by omega) hp0.pos)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans_lt hlt
  have hback : N-r*q = p := by omega
  have hqS : q ∈ partners N r := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hq⟩,hv⟩,hl,hbad,hlt,by rw [hback]; exact hp0⟩
  exact mem_biUnion.mpr ⟨r,hrS,mem_image.mpr ⟨q,hqS,hback⟩⟩

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

theorem missed (hn : threshold ≤ N) :
    badRows N \ rows N ⊆ window N edge ∪ Icc 1 (z N) := by
  intro p hp
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hl,he,hbad⟩ := mem_filter.mp hp
  have pr := (mem_filter.mp hp).2
  by_cases hz : p ≤ z N
  · exact mem_union_right _ (mem_Icc.mpr ⟨pr.pos,hz⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨hp,r,q,hr,hq,hl,he,hbad,le_of_not_gt ?_⟩)
  intro h
  have hN := zero_lt_one.trans (large hn)
  have hc : (N:ℝ)^edge < r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
    exact h
  have hu : r*q ≤ N := he.symm.trans_le (Nat.sub_le _ _)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hu
  have hrS : r ∈ A90N09.Coupled.band N :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hl.trans hqn)),hr,hc⟩
  have hqS : q ∈ A90N09.Coupled.band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hc.trans_le (Nat.cast_le.mpr hl)⟩
  have e : rem N (r,q) = p := by
    change N-r*q = p
    rw [← he,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
  apply ho
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hrS,hqS⟩,hu⟩,?_⟩,?_⟩,e⟩
  · rwa [e]
  unfold B90N09.rough siftInd
  rw [e]
  refine ite_eq_left ?_
  intro t ht hd
  apply hz
  rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ t ht) pr).mp hd]
  exact Nat.le_floor (S10.small_lt_z hn ht).le

theorem off_tail (N : ℕ) :
    leftover N \ Q06.diagonal N ⊆ window N 0.41175 := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hl,e,hb⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,r,q,hr,hq,hl,e,hb,le_of_not_gt ?_⟩
  intro hc
  have hlt : r < q := hl.lt_of_ne fun h ↦
    hd (mem_filter.mpr ⟨hp,r,hr,by rw [e,h]⟩)
  have hpn := mem_range.mp (mem_filter.mp hp).1
  have hpos := (mem_filter.mp hp).2.pos
  have hu : r*q < N := by omega
  have hqn := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr.pos) hu
  have he : N-r*q = p := by omega
  apply hout
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hl.trans_lt hqn),hr⟩,
      mem_filter.mpr ⟨mem_range.mpr hqn,hq⟩⟩,hl,hu,?_,hb,hc⟩,hlt⟩,he⟩
  change (N-r*q).Prime
  rw [he]
  exact (mem_filter.mp hp).2

def scale (N : ℕ) (a : ℝ) := power N a / (log N)^2

lemma scale_pos (hn : threshold ≤ N) (a : ℝ) : 0 < scale N a := by
  have hx := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  unfold scale power
  positivity

lemma log_log (hn : threshold ≤ N) : log (log N) ≤ 1e-60 * log N := by
  have hl := log_pos (large hn)
  have h := log_le_sub_one_of_pos (div_pos hl (by positivity : (0:ℝ) < 10^70))
  rw [log_div hl.ne' (by positivity),log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

lemma short_charge (hn : threshold ≤ N) (a : ℝ) :
    power N (lower a) ≤ 1e-26 * scale N a := by
  have hN := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hp := scale_pos hn a
  rw [← log_le_log_iff (by unfold power; positivity) (by positivity),scale,power,power,
    log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),log_pow,
    log_rpow hN,log_rpow hN,show (1e-26:ℝ) = (10^26:ℝ)⁻¹ by norm_num,log_inv,log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold lower b170
  linarith only [K15.huge hn,log_log hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

lemma small_charges (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    (z N:ℝ) ≤ 1e-26 * scale N a ∧ ((Q06.diagonal N).card:ℝ) ≤ 1e-26 * scale N a := by
  have hN := (large hn).le
  have hx : (N:ℝ)^(1/2:ℝ) ≤ power N (lower a) := by
    apply rpow_le_rpow_of_exponent_le hN
    unfold lower b170
    linarith only [ha]
  have hc := hx.trans (short_charge hn a)
  constructor
  · refine le_trans ?_ hc
    unfold z Core53.z
    exact (Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
  refine le_trans ?_ hc
  rw [← Real.sqrt_eq_rpow]
  refine (Nat.cast_le.mpr (Q06.card_le_sqrt N)).trans ?_
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _),sq]
  exact_mod_cast Nat.sqrt_le N

def coeff (a : ℝ) := c^6 / ((s+1)*s*(lower a)^2) + 1e-26

theorem window_bound (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    ((window N a).card:ℝ) ≤ coeff a * scale N a := by
  have hl := log_pos (large hn)
  have hs := s_pos
  have hb : 0 < lower a := by unfold lower; linarith only [ha]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (split_window hn ha)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  have h : ((imageRows N a).card:ℝ) ≤ c^6 / ((s+1)*s*(lower a)^2) * scale N a := by
    rw [scale,div_mul_div_comm,le_div_iff₀ (by positivity),mul_comm]
    exact triangle hn ha
  unfold coeff
  rw [add_mul,add_comm]
  exact hc.trans (add_le_add ((A93N10.tail_card N _).trans (short_charge hn a)) h)

theorem off_bound (hn : threshold ≤ N) :
    ((leftover N).card:ℝ) ≤ 1.70011372024487844803525 * scale N 0.41175 := by
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (off_tail N))
  have h := congrArg (Nat.cast (R:=ℝ))
    (card_sdiff_add_card_eq_card (A93N10.square_left N))
  rw [Nat.cast_add] at h
  have hw := window_bound hn (a:=0.41175) le_rfl
  have hu : coeff 0.41175 + 1e-26 ≤ 1.70011372024487844803525 := by
    norm_num [coeff,c,lower,s,b170]
  linarith only [ht,h,hw,(small_charges hn (a:=0.41175) le_rfl).2,
    mul_le_mul_of_nonneg_right hu (scale_pos hn 0.41175).le]

/-- All the exceptions, including the square correction, are paid once. -/
theorem defect_bound (hn : threshold ≤ N) :
    defect N ≤ 1.699998000000000000001 * scale N edge := by
  have he : 0.41175 ≤ edge := by norm_num [edge]
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (missed hn)).trans (card_union_le _ _))
  rw [Nat.cast_add,Nat.card_Icc,Nat.add_sub_cancel] at h
  have e := congrArg (Nat.cast (R:=ℝ)) (A93N10.count_loss N)
  rw [Nat.cast_add,Nat.cast_add] at e
  have hs : ((singles N).card:ℝ) ≤ (Q06.diagonal N).card := by
    rw [A93N10.singles_eq hn]
    exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hu : coeff edge + 2e-26 ≤ 1.699998000000000000001 := by
    norm_num [coeff,c,lower,s,b170,edge]
  obtain ⟨hz,hd⟩ := small_charges hn he
  unfold defect
  linarith only [e,h,hs,hz,hd,window_bound hn he,
    mul_le_mul_of_nonneg_right hu (scale_pos hn edge).le,scale_pos hn edge]

theorem lost_le (N : ℕ) : ((lost N).card:ℝ) ≤ defect N := by
  have h : ((singles N).card:ℝ) ≤ (leftover N).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  unfold defect
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (singles N).card]

theorem lost_bound (hn : threshold ≤ N) :
    ((lost N).card:ℝ) ≤ 1.699998000000000000001 * scale N edge :=
  (lost_le N).trans (defect_bound hn)

/-- Rounded down from 1 - edge * (1 + b170) / b170. -/
def delta : ℝ := 2.3534924385498244280697944851271e-22

theorem saving (hn : threshold ≤ N) :
    1.699998000000000000001 * scale N edge ≤ H N / (N:ℝ)^delta := by
  have hN := zero_lt_one.trans (large hn)
  have hp : 0 < power N edge := rpow_pos_of_pos hN _
  have hd := rpow_pos_of_pos hN delta
  have hs : 3 * power N edge * (N:ℝ)^delta ≤ N := by
    rw [← log_le_log_iff (by positivity) hN,log_mul (by positivity) hd.ne',
      log_mul (by norm_num) hp.ne',power,log_rpow hN,log_rpow hN]
    unfold delta edge b170
    linarith only [K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [scale,H,← mul_div_assoc,div_right_comm (CN N * N)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ hd]
  linarith only [hs,mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le,mul_pos hp hd]

theorem normalized (hn : threshold ≤ N) :
    defect N ≤ H N / (N:ℝ)^delta ∧ H N / (N:ℝ)^delta ≤ H N / exp (10^218) := by
  refine ⟨(defect_bound hn).trans (saving hn),?_⟩
  apply div_le_div_of_nonneg_left (P13.hpos (above hn)).le (exp_pos _)
  rw [rpow_def_of_pos (zero_lt_one.trans (large hn)),exp_le_exp]
  unfold delta
  linarith only [K15.huge hn]

theorem seen_rows (N : ℕ) : A93N01.seen N = rows N := by
  ext p
  constructor
  · rintro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩
  intro hp
  obtain ⟨r,q,hx,hl,he⟩ := A93N10.sorted hp
  exact mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨hx,hl⟩,he⟩

theorem extra_hits (N : ℕ) : A93N01.extra N = hits N := by
  rw [A93N01.extra,seen_rows,A93N10.hits_eq]

theorem deficit_eq (hn : threshold ≤ N) : A93N01.deficit N = 8 * defect N := by
  have h := A93N01.exact_wave hn
  rw [A93N01.corrected,Frontier92.evaluate hn,extra_hits] at h
  unfold A93N01.deficit
  linarith only [h,A93N10.bad_exact hn]

theorem compatible (hn : threshold ≤ N) :
    ((A93N01.lost N).card:ℝ) ≤ H N / (N:ℝ)^delta ∧
    A93N01.deficit N ≤ 8 * (H N / (N:ℝ)^delta) ∧
    ((lost N).card:ℝ) ≤ H N / (N:ℝ)^delta := by
  have hd := (normalized hn).1
  rw [A93N01.lost,seen_rows,deficit_eq hn]
  refine ⟨?_,by linarith only [hd],(lost_le N).trans hd⟩
  have e := congrArg (Nat.cast (R:=ℝ)) (A93N10.count_loss N)
  rw [Nat.cast_add,Nat.cast_add] at e
  unfold defect at hd
  linarith only [e,hd,Nat.cast_nonneg (α:=ℝ) (singles N).card]

/-! Localise the two orientations of each hit in the original annulus. -/
open B90N09 (box rough)
open A93N01 (core innerBox side)
open A92N01 (strip thin)
open A90N09.Coupled (band)
open A90N09.Joint (weight payment mass moduli)
open A88N05 (region PrimeBand)
open Product86 (exceptionSet)
open A90N09.Joint.Flex (retained)

def annulus (N : ℕ) := box N \ innerBox N
def tagged (N : ℕ) := (A93N10.live N).filter fun x ↦ rem N x ∉ badRows N

lemma tag_sub (hn : threshold ≤ N) : tagged N ⊆ annulus N := by
  rintro ⟨r,q⟩ hx
  obtain ⟨hx,ho⟩ := mem_filter.mp hx
  have hb := (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨_,_,hu,hp⟩ := A93N10.facts hx
  refine mem_sdiff.mpr ⟨hb,fun hi ↦ ho ?_⟩
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hi).1
  change N-r*q ∈ badRows N
  rcases le_total r q with hl|hl
  · exact A93N01.inner_bad hn hr hq hl hu hp
  rw [Nat.mul_comm] at hu hp ⊢
  exact A93N01.inner_bad hn hq hr hl hu hp

theorem tag_card (hn : threshold ≤ N) : (tagged N).card = 2 * (hits N).card := by
  have h : (tagged N).card = ((univ : Finset Bool) ×ˢ hits N).card := by
    apply card_bij (fun x _ ↦ (decide (x.1 ≤ x.2),rem N x))
    · intro x hx
      obtain ⟨hx,ho⟩ := mem_filter.mp hx
      rw [A93N10.hits_eq]
      exact mem_product.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,ho⟩⟩
    · rintro ⟨r,q⟩ hx ⟨a,b⟩ hy he
      have hp : N-r*q = N-a*b := congrArg Prod.snd he
      have ha : decide (r ≤ q) = decide (a ≤ b) := congrArg Prod.fst he
      have hl : r ≤ q ↔ a ≤ b := by simpa using ha
      have := A93N10.same (mem_filter.mp hx).1 (mem_filter.mp hy).1 hp
      exact Prod.ext (show r = a by omega) (show q = b by omega)
    · rintro ⟨d,p⟩ hp
      rw [A93N10.hits_eq] at hp
      obtain ⟨hp,ho⟩ := mem_sdiff.mp (mem_product.mp hp).2
      obtain ⟨r,q,hx,hl,rfl⟩ := A93N10.sorted hp
      have hlt := hl.lt_of_ne (fun e ↦ ho (mem_sdiff.mp ((A93N10.left_iff hn hx hl).mpr e)).1)
      cases d
      · refine ⟨(q,r),mem_filter.mpr ⟨A93N10.flip hx,?_⟩,?_⟩
        · change N-q*r ∉ badRows N
          rwa [Nat.mul_comm]
        simp only [rem,Nat.mul_comm q r,decide_eq_false (not_le.mpr hlt)]
      exact ⟨(r,q),mem_filter.mpr ⟨hx,ho⟩,Prod.ext (decide_eq_true hl) rfl⟩
  rw [card_product,card_univ,Fintype.card_bool] at h
  exact h

/-- All payments on the annulus after deducting one per eligible orientation.
Contains failed pairs, live bad pairs, and any surplus on tagged pairs. -/
def bill (N : ℕ) : ℝ := ∑ x ∈ annulus N,
  (payment N (weight N) x - if x ∈ tagged N then 1 else 0)

theorem bill_nn (hn : threshold ≤ N) : 0 ≤ bill N := by
  refine sum_nonneg fun x hx ↦ sub_nonneg.mpr ?_
  have hb : x ∈ box N := (mem_sdiff.mp hx).1
  split
  · rename_i h
    have h1 : rough N x = 1 := (mem_filter.mp (mem_filter.mp h).1).2
    rw [← h1]
    exact A90N09.Joint.Flex.dominates _ _ hn hb
  exact A90N09.pay_nn hn hb

theorem bill_eq (hn : threshold ≤ N) :
    2 * ((hits N).card:ℝ) + bill N = ∑ x ∈ annulus N, payment N (weight N) x := by
  rw [bill,sum_sub_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (tag_sub hn),
    tag_card hn,Nat.cast_mul,Nat.cast_ofNat]
  ring

def adjustment (N : ℕ) :=
  retained (strip N) (band N) N + retained (core N) (strip N) N

lemma rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ band N) (ht : T ⊆ band N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, payment N (weight N) x) -
      (mass N * (region S T N).card + retained S T N)| ≤ H N / 10^241 := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have h := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := Subset.trans hs (A88N05.band_ready _ hn h).range
  have hc : A90N09.Joint.Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha (hs hm) h,
      fun _ hm ↦ A90N09.units hn ha (ht hm) h⟩
  rw [← A90N09.Joint.Flex.collect]
  unfold payment
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (A90N09.Joint.Flex.distribution S T hn hb hr hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP S T N q).card:ℝ) * weight N q -
    weight N q * A88N05.corrected S T N (exceptionSet N) q| ≤ _
  rw [mul_comm _ (weight N q),← mul_sub,abs_mul]

/-- Two switched rectangles, retaining the signed small-conductor terms. -/
theorem local_mass (hn : threshold ≤ N) (he : Even N) :
    |2 * ((hits N).card:ℝ) + bill N - (mass N * (annulus N).card + adjustment N)| ≤
      2 * (H N / 10^241) := by
  obtain ⟨hs,hd⟩ := A93N01.difference hn
  rw [bill_eq hn,annulus,hs,sum_union hd,card_union_of_disjoint hd,Nat.cast_add,adjustment]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have h1 := rectangle hn he (S:=strip N) (T:=band N) sdiff_subset (Subset.refl _) hb
  have h2 := rectangle hn he (A93N01.core_sub hn) (T:=strip N) sdiff_subset (A93N01.strip_band hn)
  unfold thin side
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

theorem adjustment_le (hn : threshold ≤ N) (he : Even N) :
    |adjustment N| ≤ 6.402e-61 * H N := by
  have hn' : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have ht := mul_le_mul_of_nonneg_left (A93N01.joint_volume hn)
    (by positivity : 0 ≤ 8.000000000000000015 * (1/10^40) * CN N / log N)
  rw [mul_add,show 8.000000000000000015 * (1/10^40) * CN N / log N *
    (8.00186487709965e-22 * ((N:ℝ)/log N)) =
    8.000000000000000015 * (1/10^40) * 8.00186487709965e-22 * H N by unfold H; ring] at ht
  refine (abs_add_le _ _).trans ((add_le_add
    (A93N19.small_cost (strip N) (band N) hn he)
    (A93N19.small_cost (core N) (strip N) hn he)).trans ?_)
  exact ht.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem hit_budget (hn : threshold ≤ N) (he : Even N) :
    ((hits N).card:ℝ) + bill N / 2 ≤ 3.20074595083986001e-21 * H N := by
  have hx := A90N09.Joint.mass_bound hn he
  have hn' : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hv : ((annulus N).card:ℝ) ≤ 8.00186487709965e-22 * ((N:ℝ)/log N) := by
    rw [annulus,(A93N01.difference hn).1,card_union_of_disjoint (A93N01.difference hn).2,Nat.cast_add]
    exact A93N01.joint_volume hn
  have ht := mul_le_mul hx hv (Nat.cast_nonneg _) (by positivity)
  rw [show 8.000000000000000015 * CN N / log N * (8.00186487709965e-22 * ((N:ℝ)/log N)) =
    8.000000000000000015 * 8.00186487709965e-22 * H N by unfold H; ring] at ht
  linarith only [ht,(abs_le.mp (local_mass hn he)).2,(abs_le.mp (adjustment_le hn he)).2,
    P13.hpos (above hn)]

theorem hit_bound (hn : threshold ≤ N) (he : Even N) :
    ((hits N).card:ℝ) ≤ 3.20074595083986001e-21 * H N := by
  linarith only [hit_budget hn he,bill_nn hn]

/-! A second, much finer annulus. On its low side the triangular estimate
is small even relative to H. The high side uses two sieve rectangles. -/
open A92N01 (cut)
open A88N05 (abovePrimes)
open A90N09 (rate rate_nn)

def near : ℝ := cut - 2.4e-238

lemma near_le : 0.41175 ≤ near := by norm_num [near,cut]

theorem window_near (hn : threshold ≤ N) :
    ((window N near).card:ℝ) ≤ H N / 10^240 := by
  have hb : coeff near ≤ 2 := by
    have h : 0.4117 ≤ lower near := by unfold lower; linarith only [near_le]
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2)
      (show 0 ≤ (s+1)*s by have := s_pos; positivity)
    have hp : 0 < (s+1)*s*(lower near)^2 :=
      lt_of_lt_of_le (by norm_num [s,b170]) hl
    rw [coeff,← le_sub_iff_add_le,div_le_iff₀ hp]
    unfold c
    unfold s b170 at hl ⊢
    linarith only [hl]
  have hN := zero_lt_one.trans (large hn)
  have hp : 0 < power N near := rpow_pos_of_pos hN _
  have hl : log 10 ≤ 2.33 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/2^3)
    rw [log_div (by norm_num) (by norm_num),log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,log_two_lt_d9]
  have hv : 4 * power N near * 10^240 ≤ (N:ℝ) := by
    rw [← log_le_log_iff (by positivity) hN,log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hp.ne',log_pow,power,log_rpow hN]
    norm_num only [Nat.cast_ofNat]
    unfold near cut b170
    linarith only [hl,K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (window_bound hn near_le).trans ((mul_le_mul_of_nonneg_right hb
    (scale_pos hn near).le).trans ?_)
  rw [scale,H,← mul_div_assoc,div_right_comm (CN N * N)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le,hN]

abbrev nearBand (N : ℕ) := abovePrimes N near
abbrev nearBox (N : ℕ) := region (nearBand N) (nearBand N) N
def rim (N : ℕ) := nearBand N \ core N
abbrev firstPart (N : ℕ) := region (rim N) (nearBand N) N
abbrev secondPart (N : ℕ) := region (core N) (rim N) N

lemma near_sub (hn : threshold ≤ N) : nearBand N ⊆ band N := by
  intro p hp
  obtain ⟨hu,hr,hp⟩ := mem_filter.mp hp
  have ht := rpow_le_rpow_of_exponent_le (large hn).le
    (by norm_num [edge,near,cut] : edge ≤ near)
  exact mem_filter.mpr ⟨hu,hr,ht.trans_lt hp⟩

lemma nested (hn : threshold ≤ N) : core N ⊆ nearBand N := by
  intro p hp
  obtain ⟨hu,hr,hp⟩ := mem_filter.mp hp
  have ht := rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega))
    (by norm_num [near,cut] : near ≤ cut)
  exact mem_filter.mpr ⟨hu,hr,ht.trans_lt hp⟩

lemma rim_band (hn : threshold ≤ N) : PrimeBand (rim N) N := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ near by norm_num [near,cut])
  refine ⟨fun t ht ↦ hb.point t (mem_sdiff.mp ht).1,?_⟩
  intro r hr s hs t ht h1 h2
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  refine mem_sdiff.mpr ⟨hb.between _ (mem_sdiff.mp hr).1 _ hs t ht h1 h2,?_⟩
  intro h
  obtain ⟨hs,hs',_⟩ := mem_filter.mp hs
  exact ho (mem_filter.mpr ⟨hs,hs',(mem_filter.mp h).2.2.trans_le (Nat.cast_le.mpr h2)⟩)

lemma rim_split (hn : threshold ≤ N) :
    nearBox N \ innerBox N = firstPart N ∪ secondPart N ∧ Disjoint (firstPart N) (secondPart N) := by
  have hs := nested hn
  constructor
  · ext x
    simp only [nearBox,innerBox,firstPart,secondPart,region,rim,mem_sdiff,mem_filter,mem_product,mem_union]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hm⟩,ho⟩
      by_cases hx : x.1 ∈ core N
      · exact Or.inr ⟨⟨hx,hb,fun hy ↦ ho ⟨⟨hx,hy⟩,hm⟩⟩,hm⟩
      exact Or.inl ⟨⟨⟨ha,hx⟩,hb⟩,hm⟩
    · rintro (⟨⟨⟨ha,hx⟩,hb⟩,hm⟩|⟨⟨ha,hb,hx⟩,hm⟩)
      · exact ⟨⟨⟨ha,hb⟩,hm⟩,fun h ↦ hx h.1.1⟩
      exact ⟨⟨⟨hs ha,hb⟩,hm⟩,fun h ↦ hx h.1.2⟩
  exact disjoint_left.mpr fun _ hx hy ↦
    (mem_sdiff.mp (mem_product.mp (mem_filter.mp hx).1).1).2
      (mem_product.mp (mem_filter.mp hy).1).1

lemma rim_volume (hn : threshold ≤ N) :
    ((firstPart N).card:ℝ) + (secondPart N).card ≤ 2.2e-237 * ((N:ℝ)/log N) := by
  have sub := nested hn
  have hsub : innerBox N ⊆ nearBox N :=
    filter_subset_filter _ (product_subset_product sub sub)
  have hc := card_sdiff_add_card_eq_card hsub
  rw [(rim_split hn).1,card_union_of_disjoint (rim_split hn).2] at hc
  have h := congrArg (Nat.cast (R:=ℝ)) hc
  push_cast at h
  have hlow := A86N05.band_lower hn (a:=cut) (by norm_num [cut]) (by norm_num [cut])
  rw [← C89N05.region_eq_band hn (by norm_num [cut] : 0.41175 ≤ cut)] at hlow
  have hu := C89N05.region_card hn (a:=near) (by norm_num [near,cut]) (by norm_num [near,cut])
  have hl : 210 / log N ≤ 210 / 10^240 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (K15.huge hn)
  have hg : log ((1-near)/near) - log ((1-cut)/cut) ≤ 9.94e-238 := by
    have hp : 0 < (1-near)/near := by norm_num [near,cut]
    have hq : 0 < (1-cut)/cut := by norm_num [cut]
    rw [← log_div hp.ne' hq.ne']
    exact (log_le_sub_one_of_pos (div_pos hp hq)).trans (by norm_num [near,cut])
  have hd : (2 * log ((1-near)/near) + 90 / log N) -
      (2 * log ((1-cut)/cut) - 120 / log N) ≤ 2.2e-237 := by
    rw [show 210 / log N = 90 / log N + 120 / log N by ring] at hl
    linarith only [hg,hl]
  have ht := mul_le_mul_of_nonneg_right hd
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [sub_mul] at ht
  change _ ≤ ((innerBox N).card:ℝ) at hlow
  change ((nearBox N).card:ℝ) ≤ _ at hu
  linarith only [ht,h,hlow,hu]

theorem rim_cap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ nearBox N \ innerBox N, rough N x) ≤ 1.761e-236 * H N := by
  rw [(rim_split hn).1,sum_union (rim_split hn).2]
  have hb := A88N05.band_above hn (show 0.166633 ≤ near by linarith only [near_le])
  have hr : rim N ⊆ band N := Subset.trans sdiff_subset (near_sub hn)
  have h1 := A93N01.rough_cap hn he hr (near_sub hn) hb
  have h2 := A93N01.rough_cap hn he (A93N01.core_sub hn) hr (rim_band hn)
  have ht := mul_le_mul_of_nonneg_left (rim_volume hn) (rate_nn N)
  rw [mul_add,show rate N * (2.2e-237 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 2.2e-237 * H N by unfold rate H; ring] at ht
  unfold firstPart secondPart at ht
  linarith only [h1,h2,ht,P13.hpos (above hn)]

open A93N10 (live)

/-- The annulus is measured in prime mass, without testing the target ratio. -/
def fringe (N : ℕ) := live N \ innerBox N
def rejected (N : ℕ) := fringe N \ tagged N
def innerMass (N : ℕ) : ℝ := ((live N ∩ innerBox N).card:ℝ)

lemma outside_window (hn : threshold ≤ N) {r q : ℕ}
    (hx : (r,q) ∈ rejected N \ nearBox N) : N-r*q ∈ window N near := by
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
  have hv := (mem_sdiff.mp hx).1
  have hb : N-r*q ∈ badRows N := by
    by_contra h
    exact hout (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨hp,a,b,ha,hb,hl,he,hbad⟩ := mem_filter.mp hb
  obtain ⟨hr,hq,hu,_⟩ := A93N10.facts hv
  rw [Nat.sub_sub_self hu] at he
  refine mem_filter.mpr ⟨hp,a,b,ha,hb,hl,(Nat.sub_sub_self hu).trans he,hbad,le_of_not_gt ?_⟩
  intro hc
  have hN := zero_lt_one.trans (large hn)
  have ha' : (N:ℝ)^near < a := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr ha.pos),log_rpow hN]
    exact hc
  have hq' : (N:ℝ)^near < b := ha'.trans_le (Nat.cast_le.mpr hl)
  have h : (N:ℝ)^near < r ∧ (N:ℝ)^near < q := by
    rcases A92N01.same_product (mem_filter.mp hr).2.1 (mem_filter.mp hq).2.1 ha hb he with e|e
    · rw [e.1,e.2]
      exact ⟨ha',hq'⟩
    rw [e.1,e.2]
    exact ⟨hq',ha'⟩
  exact ho (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1,h.1⟩,
      mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1,h.2⟩⟩,hu⟩)

lemma outside_cap (hn : threshold ≤ N) :
    (rejected N \ nearBox N).card ≤ 2 * (window N near).card := by
  have h : (rejected N \ nearBox N).card ≤ ((univ : Finset Bool) ×ˢ window N near).card := by
    apply card_le_card_of_injOn (fun x ↦ (decide (x.1 ≤ x.2),rem N x))
    · rintro ⟨r,q⟩ hx
      exact mem_product.mpr ⟨mem_univ _,outside_window hn hx⟩
    rintro ⟨r,q⟩ hx ⟨a,b⟩ hy he
    have hp : N-r*q = N-a*b := congrArg Prod.snd he
    have ha : decide (r ≤ q) = decide (a ≤ b) := congrArg Prod.fst he
    have hl : r ≤ q ↔ a ≤ b := by simpa using ha
    have := A93N10.same (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).1
      (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1 hp
    exact Prod.ext (show r = a by omega) (show q = b by omega)
  rw [card_product,card_univ,Fintype.card_bool] at h
  exact h

theorem rejected_bound (hn : threshold ≤ N) (he : Even N) :
    ((rejected N).card:ℝ) ≤ 1.7612e-236 * H N := by
  have hs : rejected N ∩ nearBox N ⊆ nearBox N \ innerBox N := by
    intro x hx
    obtain ⟨hx,hi⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hi,(mem_sdiff.mp (mem_sdiff.mp hx).1).2⟩
  have hw : ((rejected N ∩ nearBox N).card:ℝ) ≤ ∑ x ∈ nearBox N \ innerBox N, rough N x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ B90N09.rough_nn N x))
    rw [← mul_one ((rejected N ∩ nearBox N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    have hv := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1
    exact (mem_filter.mp hv).2.ge
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (rejected N) (nearBox N))
  have ho := Nat.cast_le (α:=ℝ) |>.mpr (outside_cap hn)
  push_cast at h ho
  linarith only [h,ho,hw,rim_cap hn he,window_near hn]

theorem fringe_eq (hn : threshold ≤ N) :
    ((fringe N).card:ℝ) = 2 * (hits N).card + ((rejected N).card:ℝ) := by
  have hs : tagged N ⊆ fringe N := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp (tag_sub hn hx)).2⟩
  have h := card_sdiff_add_card_eq_card hs
  rw [tag_card hn,add_comm] at h
  exact_mod_cast h.symm

/-- In the whole original annulus almost all the live orientations count for D. -/
theorem annulus_hits (hn : threshold ≤ N) (he : Even N) :
    ((fringe N).card:ℝ) / 2 - 8.806e-237 * H N ≤ (hits N).card ∧
    ((hits N).card:ℝ) ≤ ((fringe N).card:ℝ) / 2 := by
  constructor <;> linarith only [fringe_eq hn,rejected_bound hn he,
    Nat.cast_nonneg (α:=ℝ) (rejected N).card]

lemma tiny_defect (hn : threshold ≤ N) : defect N ≤ H N / 10^240 := by
  obtain ⟨h,h'⟩ := normalized hn
  refine (h.trans h').trans (div_le_div_of_nonneg_left (P13.hpos (above hn)).le
    (by positivity) ?_)
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem inner_exact (hn : threshold ≤ N) :
    (B b170 N:ℝ) = innerMass N / 2 + ((rejected N).card:ℝ) / 2 + defect N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (live N) (innerBox N))
  rw [Nat.cast_add,← A93N10.mass_card] at h
  change ((fringe N).card:ℝ) + innerMass N = _ at h
  linarith only [h,fringe_eq hn,A93N10.bad_exact hn]

theorem inner_approx (hn : threshold ≤ N) (he : Even N) :
    innerMass N / 2 ≤ (B b170 N:ℝ) ∧ (B b170 N:ℝ) ≤ innerMass N / 2 + 8.807e-237 * H N := by
  constructor
  · linarith only [inner_exact hn,Nat.cast_nonneg (α:=ℝ) (rejected N).card,
      Nat.cast_nonneg (α:=ℝ) (lost N).card,lost_le N]
  linarith only [inner_exact hn,tiny_defect hn,rejected_bound hn he]

theorem inner_margin (hn : threshold ≤ N) (he : Even N) :
    (0.76655270598552022697 - 8.807e-237) * H N + Best93.credit N - innerMass N / 2 <
      (D b170 N:ℝ) := by
  have h := Best93.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,(inner_approx hn he).2]

/-! Transfer the overlap bound to the ratio-free inner box. Neither the new
net charge nor its interval of validity uses the unknown number of hits. -/

def waste (N : ℕ) := (∑ x ∈ annulus N, payment N (weight N) x) - ((fringe N).card:ℝ)

theorem waste_nn (hn : threshold ≤ N) : 0 ≤ waste N := by
  have hs : fringe N ⊆ annulus N := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,ho⟩
  unfold waste
  rw [sub_nonneg]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun x hx _ ↦ A90N09.pay_nn hn (mem_sdiff.mp hx).1))
  rw [← mul_one ((fringe N).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  have hw : rough N x = 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
  rw [← hw]
  exact A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp (hs hx)).1

theorem local_profile (hn : threshold ≤ N) (he : Even N) :
    |2 * ((hits N).card:ℝ) + waste N - (mass N * (annulus N).card + adjustment N)| ≤
      1.76122e-236 * H N := by
  have h := local_mass hn he
  rw [bill_eq hn] at h
  unfold waste
  rw [fringe_eq hn,abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,rejected_bound hn he,
    Nat.cast_nonneg (α:=ℝ) (rejected N).card,P13.hpos (above hn)]

theorem profile_cap (hn : threshold ≤ N) (he : Even N) :
    ((hits N).card:ℝ) + waste N / 2 ≤ 3.20074595083986001e-21 * H N := by
  unfold waste
  linarith only [fringe_eq hn,bill_eq hn,hit_budget hn he,
    Nat.cast_nonneg (α:=ℝ) (rejected N).card]

lemma inner_sub (hn : threshold ≤ N) : innerBox N ⊆ box N :=
  filter_subset_filter _ (product_subset_product (A93N01.core_sub hn) (A93N01.core_sub hn))

def recover (N : ℕ) := max 0 (Overlap93.recovered N - waste N - H N / 10^99)

theorem subtract_once (hn : threshold ≤ N) (he : Even N) :
    innerMass N + recover N ≤ ∑ x ∈ innerBox N, payment N (weight N) x := by
  rw [recover,← le_sub_iff_add_le']
  apply max_le
  · rw [sub_nonneg,innerMass]
    have hs : live N ∩ innerBox N ⊆ innerBox N := inter_subset_right
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun x hx _ ↦ A90N09.pay_nn hn hx))
    rw [← mul_one ((live N ∩ innerBox N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    have hw : rough N x = 1 := (mem_filter.mp (mem_inter.mp hx).1).2
    rw [← hw]
    exact A90N09.Joint.Flex.dominates _ _ hn (mem_inter.mp hx).2
  have hv : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (live N) (innerBox N))
  rw [Nat.cast_add,← A93N10.mass_card] at h
  change ((fringe N).card:ℝ) + innerMass N = _ at h
  have hs : (∑ x ∈ annulus N, payment N (weight N) x) +
      (∑ x ∈ innerBox N, payment N (weight N) x) = ∑ x ∈ box N, payment N (weight N) x :=
    sum_sdiff (inner_sub hn)
  unfold waste Overlap93.recovered
  linarith only [h,hv,hs,Overlap93.combine hn he,A93N08.unused_le hn]

def net (N : ℕ) := mass N * (innerBox N).card + retained (core N) (core N) N - recover N

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    innerMass N ≤ net N + H N / 10^241 := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ cut by norm_num [cut])
  have h := (abs_le.mp (rectangle hn he (A93N01.core_sub hn) (A93N01.core_sub hn) hb)).2
  unfold net innerBox
  have hu := subtract_once hn he
  unfold innerBox at hu
  linarith only [hu,h]

def slack (N : ℕ) :=
  (1.53309853345504045394 - 1.76141e-236) * H N + 2 * Best93.credit N - net N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + slack N / 2 < (D b170 N:ℝ) := by
  unfold slack
  linarith only [inner_margin hn he,net_bound hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N) :
    0 ≤ slack N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  intro h
  linarith only [h,margin hn he]

lemma retained_upper (hn : threshold ≤ N) (he : Even N) :
    retained (core N) (core N) N ≤ 8.01e-40 * H N := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hv : ((innerBox N).card:ℝ) ≤ (N:ℝ) / log N := by
    have ht : 90/log N ≤ 90/10^40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
    refine (Nat.cast_le.mpr (card_le_card (inner_sub hn))).trans
      ((C89N05.region_card hn ha (by norm_num [edge])).trans ?_)
    exact mul_le_of_le_one_left (by positivity) (by linarith only [ht,A90N09.edge_log])
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hs := (A93N19.small_cost (core N) (core N) hn he).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show 8.000000000000000015 * (1/10^40) * CN N / log N * ((N:ℝ)/log N) =
    8.000000000000000015 * (1/10^40) * H N by unfold H; ring] at hs
  exact (abs_le.mp hs).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- The old overlap condition implies the new one with a strict quantitative gain. -/
theorem improvement (hn : threshold ≤ N) (he : Even N) :
    Overlap93.limit N - mass N * (box N).card + 1.919e-38 * H N ≤ slack N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (inner_sub hn))
  rw [Nat.cast_add] at hc
  change ((annulus N).card:ℝ) + (innerBox N).card = ((box N).card:ℝ) at hc
  have hm := congrArg (fun t ↦ mass N * t) hc
  change mass N * (_ + _) = _ at hm
  rw [mul_add] at hm
  have hr : Overlap93.recovered N - waste N - H N / 10^99 ≤ recover N := le_max_right _ _
  unfold Overlap93.limit slack net
  linarith only [hm,hr,(abs_le.mp (local_profile hn he)).2,(abs_le.mp (adjustment_le hn he)).2,
    retained_upper hn he,P13.hpos (above hn)]

#print axioms triangle
#print axioms window_bound
#print axioms off_bound
#print axioms defect_bound
#print axioms lost_bound
#print axioms normalized
#print axioms compatible
#print axioms hit_bound
#print axioms hit_budget
#print axioms local_mass
#print axioms window_near
#print axioms rim_cap
#print axioms rejected_bound
#print axioms annulus_hits
#print axioms inner_approx
#print axioms inner_margin
#print axioms waste_nn
#print axioms local_profile
#print axioms profile_cap
#print axioms subtract_once
#print axioms net_bound
#print axioms margin
#print axioms sufficient
#print axioms improvement
end Article169.A94N01
