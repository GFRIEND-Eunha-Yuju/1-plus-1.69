import Route60.Base60
import Route60.Gross60

/-! Isolate the logarithmic gap on clean single anchors. In the ordered pair subtraction,
the gap decreases in the first coordinate whereas the upper sieve majorant increases.
This allows the reciprocal-weighted mean gap on each of the three first-band intervals. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.BQ10
open Finset Real Sift Anchor57 Base60 Charge55
open private Article169.BN05.tile Article169.BN05.tile_band Article169.BN05.endpoints
  Article169.BN05.width Article169.BN05.edge Article169.BN05.tile_upper
  Article169.BN05.gap Article169.BN05.gap_bounds Article169.BN05.A Article169.BN05.B
  Article169.BN05.C Article169.BN05.D Article169.BN05.plane Article169.BN05.coeffs
  Article169.BN05.fee Article169.BN05.piece Article169.BN05.factor
  Article169.BN05.budget Article169.BN05.rectangle from Route58.N05
open private Article169.BP10.partition from Route59.P10
open private Article169.BM15.price_pair Article169.BM15.discrepancy from Route57.M15
attribute [local irreducible] Mertens52.eps

variable {N p q r i j : ℕ}

private theorem gap_range (hr : r ∈ J12a.band N 0) :
    0 ≤ BN15.gap N r ∧ BN15.gap N r ≤ 0.018 := by
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  unfold BN15.gap
  constructor <;> linarith only [hl,hu]

private theorem transpose (N : ℕ) :
    (∑ r ∈ J12a.band N 0, BN15.gap N r * S14.count N r) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, BN15.gap N r := by
  simp only [start,sum_filter]
  rw [sum_comm (s := V20.survivors N)]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- With an anchor r fixed, its multiplicity in the oriented pairs is exactly k-1. -/
private theorem ordered (N : ℕ) :
    (∑ z ∈ pairs N 0, BN15.gap N z.1 * actual N z) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ start N p,
        BN15.gap N r * (((start N p).erase r).card : ℝ) := by
  have h (z : ℕ × ℕ) (hz : z ∈ pairs N 0) :
      BN15.gap N z.1 * actual N z = ∑ p ∈ V20.survivors N,
        if z.1 ∣ N-p ∧ z.2 ∣ N-p then BN15.gap N z.1 else 0 := by
    rw [BM13.actual_of_pair hz,mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [pairs,sum_filter,sum_product,start,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∣ N-p
  · have he : ((J12a.band N 0).filter fun q => q ∣ N-p).erase r =
        (J12a.band N 0).filter fun q => r ≠ q ∧ q ∣ N-p := by
      ext q
      simp only [mem_filter,mem_erase,ne_comm (a := q) (b := r)]
      tauto
    rw [ite_eq_left hr,he]
    simp only [hr,true_and,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  · simp [hr]

private def one (N p : ℕ) :=
  if (start N p).card = 1 then ∑ r ∈ start N p, BN15.gap N r else 0

private theorem isolate (N : ℕ) :
    (∑ r ∈ J12a.band N 0, BN15.gap N r * S14.count N r) -
      (∑ z ∈ pairs N 0, BN15.gap N z.1 * actual N z) ≤
        ∑ p ∈ V20.survivors N, one N p := by
  rw [transpose,ordered,← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  unfold one
  by_cases hk : (start N p).card = 1
  · rw [ite_eq_left hk]
    exact sub_le_self _ (sum_nonneg fun r hr => mul_nonneg
      (gap_range (mem_filter.mp hr).1).1 (Nat.cast_nonneg _))
  rw [ite_eq_right hk,sub_nonpos]
  refine sum_le_sum fun r hr => ?_
  have hp : 0 < (start N p).card := card_pos.mpr ⟨r,hr⟩
  have hc : 1 ≤ (((start N p).erase r).card : ℝ) := by
    rw [card_erase_of_mem hr]
    exact_mod_cast (show 1 ≤ (start N p).card - 1 by omega)
  exact le_mul_of_one_le_right (gap_range (mem_filter.mp hr).1).1 hc

/-- Only the single-hit part of the exceptional set needs an allowance. -/
theorem single_reduction (hn : threshold ≤ N) :
    (∑ r ∈ J12a.band N 0, (0.105 - V04.size N r) * S14.count N r) -
      (∑ z ∈ pairs N 0, (0.105 - V04.size N z.1) * actual N z) ≤
        logGain N + 0.036 * (H N / 10^150) := by
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hclean : ∑ p ∈ Base57.clean N, one N p = logGain N := by
    rw [logGain,Base59.single,sum_filter]
    rfl
  have hu : ∀ p, one N p ≤ 0.018 := by
    intro p
    unfold one
    split
    · rename_i hk
      obtain ⟨r,hr⟩ := card_eq_one.mp hk
      have hm : r ∈ start N p := by simp [hr]
      rw [hr,sum_singleton]
      exact (gap_range (mem_filter.mp hm).1).2
    · norm_num
  have h : (∑ p ∈ V20.survivors N \ Base57.clean N, one N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (0.018 : ℝ) := sum_le_sum fun p _ => hu p
  rw [sum_sdiff_eq_sub hc,hclean,sum_const,nsmul_eq_mul] at h
  refine (isolate N).trans ?_
  linarith only [h,BN09.exceptional_card hn]

-- The three caps apply to the mean against 1/(r-1), not to individual primes.
private def cap (i : ℕ) : ℚ :=
  (([15016881,9031259,3029421] : List ℕ).getD i 0 : ℚ) / 10^9

private def cut (i : ℕ) : ℚ := 0.105 - cap i

private theorem certificate : ∀ i ∈ range 3, 0 ≤ cap i ∧ 0 ≤ cut i ∧
    Article169.BN05.edge i ≤ cut i ∧ cut i * Article169.BN05.width i ≤
      Article169.BN05.edge (i+1) - Article169.BN05.edge i - 1/10^12 := by
  decide +kernel

private theorem tilted_mean (hn : threshold ≤ N) (hi : i < 3) :
    (∑ r ∈ Article169.BN05.tile N i, (BN15.gap N r - (cap i:ℝ)) * Z13.a r) ≤ 0 := by
  have hi' : i < 9 := by omega
  obtain ⟨_,hp,_,hc⟩ := certificate i (mem_range.mpr hi)
  have ht := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at ht
  obtain ⟨ha,hb,_⟩ := Article169.BN05.endpoints hi'
  have hl : (Article169.BN05.edge (i+1):ℝ) - Article169.BN05.edge i - 1/10^12 ≤
      ∑ r ∈ Article169.BN05.tile N i, V04.size N r / ((r:ℝ)-1) := by
    have hN : 0 < log N := by linarith only [K15.huge hn]
    simp_rw [V04.size,div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ hN]
    unfold Article169.BN05.tile
    linarith only [BG03.interval_lower hn ha hb,K15.huge hn]
  have h := (mul_le_mul_of_nonneg_left (Article169.BN05.tile_upper hn hi')
    (Rat.cast_nonneg.mpr hp : (0:ℝ) ≤ cut i)).trans (ht.trans hl)
  have eq (r : ℕ) : BN15.gap N r - (cap i:ℝ) = (cut i:ℝ) - V04.size N r := by
    unfold BN15.gap cut
    push_cast
    ring
  simp only [eq,sub_mul,sum_sub_distrib,← mul_sum,sub_nonpos]
  simp only [Z13.a,mul_one_div]
  exact h

private theorem band (hn : threshold ≤ N) (hi : i < 3) (hr : r ∈ Article169.BN05.tile N i) :
    r ∈ J12a.band N 0 := by
  have h := Article169.BN05.tile_band hn (show i < 9 by omega) hr
  rwa [Nat.div_eq_of_lt hi] at h

private theorem reciprocal (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0) :
    0 ≤ Z13.a r :=
  div_nonneg zero_le_one (sub_nonneg.mpr
    (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.one_le))

/-- On each row the falling gap and the rising sieve price have nonpositive covariance.
The discarded term is a square times the nonnegative slope of the price. -/
private theorem row (hn : threshold ≤ N) (hi : i < 3) (hj : j < 3)
    (hq : q ∈ Article169.BN05.tile N j) :
    (∑ r ∈ Article169.BN05.tile N i, BN15.gap N r * Article169.BN05.piece N i j (r,q)) ≤
      (cap i:ℝ) * ∑ r ∈ Article169.BN05.tile N i, Article169.BN05.piece N i j (r,q) := by
  have hi' : i < 9 := by omega
  have hj' : j < 9 := by omega
  obtain ⟨hf,ha,hb,hc,hd⟩ := Article169.BN05.coeffs hi' hj'
  let y := Article169.BN05.gap N j q
  let t := (cut i:ℝ) - Article169.BN05.edge i
  let b := (Article169.BN05.B i j:ℝ) + (Article169.BN05.D i j:ℝ) * y
  let k := (Article169.BN05.fee i j:ℝ) * Article169.BN05.plane i j t y * Z13.a q
  have hy : 0 ≤ y := (Article169.BN05.gap_bounds hn hj' hq).1
  have ht : 0 ≤ t := sub_nonneg.mpr (Rat.cast_le.mpr (certificate i (mem_range.mpr hi)).2.2.1)
  have hq0 := reciprocal hn (band hn hj hq)
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hk : 0 ≤ k := by unfold k Article169.BN05.plane; positivity
  rw [← sub_nonpos,mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos hk (tilted_mean hn hi))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr0 := reciprocal hn (band hn hi hr)
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hf hb0) hq0) hr0)
    (sq_nonneg (BN15.gap N r - (cap i:ℝ)))
  have eq : Article169.BN05.gap N i r = t - (BN15.gap N r - (cap i:ℝ)) := by
    unfold Article169.BN05.gap t cut BN15.gap V04.size
    push_cast
    ring
  change BN15.gap N r * ((Article169.BN05.fee i j:ℝ) *
      Article169.BN05.plane i j (Article169.BN05.gap N i r) y * Z13.a r * Z13.a q) -
    (cap i:ℝ) * ((Article169.BN05.fee i j:ℝ) *
      Article169.BN05.plane i j (Article169.BN05.gap N i r) y * Z13.a r * Z13.a q) ≤ _
  rw [eq]
  unfold b at h
  unfold k Article169.BN05.plane
  linarith only [h]

private def main (N r q : ℕ) :=
  if r ≠ q then BN15.gap N r *
    Ideal53.price true N (modulus {r,q}) ordinary (BE07.radius N {r,q}) (T09.X N)
  else 0

private theorem point (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hr : r ∈ Article169.BN05.tile N i) (hq : q ∈ Article169.BN05.tile N j) :
    5.3207549 * main N r q ≤ 12.902353 * H N *
      (BN15.gap N r * Article169.BN05.piece N i j (r,q)) := by
  have hi' : i < 9 := by omega
  have hj' : j < 9 := by omega
  have h₁ := band hn hi hr
  have h₂ := band hn hj hq
  have hg := (gap_range h₁).1
  have hp := P13.hpos (above hn)
  have hr0 := reciprocal hn h₁
  have hq0 := reciprocal hn h₂
  have hu := (Article169.BN05.gap_bounds hn hi' hr).1
  have hv := (Article169.BN05.gap_bounds hn hj' hq).1
  obtain ⟨_,ha,hb,hc,hd⟩ := Article169.BN05.coeffs hi' hj'
  have hplane : 0 ≤ Article169.BN05.plane i j (Article169.BN05.gap N i r)
      (Article169.BN05.gap N j q) := by unfold Article169.BN05.plane; positivity
  have hfee : (Article169.BN05.fee i j:ℝ) = 5.3207549 := by
    rw [Article169.BN05.fee,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj]
    norm_num [Base58.tariff]
  unfold main Article169.BN05.piece
  simp only [hfee]
  split
  · rename_i hne
    have h := Article169.BM15.price_pair hn he (Prime55.facts hn (mem_filter.mp h₁).1).1
      (Prime55.facts hn (mem_filter.mp h₂).1).1 hne
      (Article169.BN05.factor hn hi' hj' hr hq hne) hplane
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hg)
      (by norm_num : (0:ℝ) ≤ 5.3207549)).trans_eq (by unfold Z13.a; ring)
  · rw [mul_zero]
    positivity

private theorem box (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3) :
    5.3207549 * (∑ q ∈ Article169.BN05.tile N j, ∑ r ∈ Article169.BN05.tile N i, main N r q) ≤
      12.902353 * H N * ((cap i * Article169.BN05.budget i j : ℚ):ℝ) := by
  have hc : (0:ℝ) ≤ cap i := Rat.cast_nonneg.mpr (certificate i (mem_range.mpr hi)).1
  have hp := P13.hpos (above hn)
  rw [Rat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Article169.BN05.rectangle hn (show i < 9 by omega) (show j < 9 by omega)) hc)
    (by positivity : 0 ≤ 12.902353 * H N))
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row hn hi hj hq) (by positivity))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun r hr => point hn he hi hj hr hq

private theorem strips (hn : threshold ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ J12a.band N 0, f r =
      ∑ i ∈ range 3, ∑ r ∈ Article169.BN05.tile N i, f r := by
  rw [Article169.BP10.partition hn]
  simp only [sum_range_succ,sum_range_zero,zero_add]

private theorem split_main (hn : threshold ≤ N) :
    ∑ z ∈ pairs N 0, BN15.gap N z.1 *
        Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) =
      ∑ j ∈ range 3, ∑ i ∈ range 3, ∑ q ∈ Article169.BN05.tile N j,
        ∑ r ∈ Article169.BN05.tile N i, main N r q := by
  rw [pairs,sum_filter,sum_product,sum_comm]
  change (∑ q ∈ J12a.band N 0, ∑ r ∈ J12a.band N 0, main N r q) = _
  rw [strips hn]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := range 3)]
  exact sum_congr rfl fun q _ => strips hn (fun r => main N r q)

private theorem numeric :
    (12.902353:ℝ) * (∑ j ∈ range 3, ∑ i ∈ range 3,
        ((cap i * Article169.BN05.budget i j : ℚ):ℝ)) ≤
      5.3207549 * 0.004449731566 := by
  have h : (12.902353:ℚ) * (∑ j ∈ range 3, ∑ i ∈ range 3,
      cap i * Article169.BN05.budget i j) ≤ 5.3207549 * 0.004449731566 := by
    decide +kernel
  have ht := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_ofScientific] at ht ⊢
  exact ht

private theorem integrated (hn : threshold ≤ N) (he : Even N) :
    (∑ z ∈ pairs N 0, BN15.gap N z.1 *
        Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N)) ≤
      0.004449731566 * H N := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5.3207549 by norm_num)
  rw [split_main hn]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right numeric
    (P13.hpos (above hn)).le).trans_eq (by ring))
  rw [mul_right_comm 12.902353,mul_sum,mul_sum]
  refine sum_le_sum fun _ hj => ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ hi => box hn he (mem_range.mp hi) (mem_range.mp hj)

/-- Bound the weighted ordered pairs, including the discrepancy for both orientations. -/
theorem pair_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ z ∈ pairs N 0, (0.105 - V04.size N z.1) * actual N z) ≤
      0.004449731566 * H N + 0.108 * totalErr N := by
  have hd : 0.018 * (∑ z ∈ pairs N 0, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      0.108 * totalErr N :=
    (mul_le_mul_of_nonneg_left (BM15.error hn he (by decide : 0 < 16))
      (by norm_num : (0:ℝ) ≤ 0.018)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add (integrated hn he) hd)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have hg := gap_range (mem_product.mp (mem_filter.mp hz).1).1
  have ha : actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left ha hg.1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hg.2 (abs_nonneg _))

/-- The clean single-anchor gain, with finite error terms still visible. -/
theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ J12a.band N 0, (0.105 - V04.size N r) * S14.count N r) -
        0.004449731566 * H N - 0.108 * totalErr N - 0.036 * (H N / 10^150) ≤
      logGain N := by
  linarith only [single_reduction hn,pair_upper hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.0178539966 * H N < Base60.logGain N := by
  linarith only [Gross60.gross hn he hb,explicit_error hn he,Band55.small_error hn hb,
    P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → 0.0178539966 * H N < Base60.logGain N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BQ10
