import Side75A03
import Route55.L15
import Route55.L14
import Route53.S14

/-! A two-form sieve on q and N-r*s*q, after the exact lower-edge switch.
The Selberg family stops below the anchor. No progression average is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Next75A03
open Finset Real Sift Selberg Y15
open J18a (harmonicPairs front pairs)
open BL15 (harmonic_upper loss mass kept_le)
open private Article169.BL15.front_primes from Route55.L15
open private Article169.R70A01.primes from R70A01
open private Article169.BL14.interval_upper from Route55.L14
variable {N p q : ℕ} {x : ℕ × ℕ}

/- Adapt Route55.L15's harmonic loss argument to the level remaining
after a modulus of exponent as large as 0.5525. -/
private def cut (N : ℕ) (a : ℝ) := (⌊exp (a * log N)⌋₊).primesLE
private theorem cut_mem {p : ℕ} {a : ℝ} (hp : p.Prime) :
    p ∈ cut N a ↔ log p ≤ a * log N := by
  rw [cut,Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (show (0:ℝ) < p by exact_mod_cast hp.pos)]

private abbrev d0 (N : ℕ) := Cut.z N 0.223698

private def tail (N : ℕ) (x : ℝ) :=
  ∑ p ∈ cut N 0.223699 \ cut N x, 2 * harmonicPairs (d0 N / p) / p

private theorem band (hn : threshold ≤ N) (x y : ℝ) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 0.223699) :
    tail N x ≤ ((0.223699-x)^2 / x * (y-x+0.000000001)) * (log N)^2 + tail N y := by
  have ht := K15.huge hn
  have hl : 0 < log N := by linarith only [ht]
  have mono : Monotone (cut N) := fun _ _ h => Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl.le)))
  have hΔ : 0 ≤ 0.223699-x := sub_nonneg.mpr (hxy.trans hy)
  rw [← sub_le_iff_le_add,tail,tail,sum_sdiff_eq_sub (mono (hxy.trans hy)),
    sum_sdiff_eq_sub (mono hy),sub_sub_sub_cancel_left,← sum_sdiff_eq_sub (mono hxy)]
  have hs : (∑ p ∈ cut N y \ cut N x, log p / (p:ℝ)) ≤ (y-x+0.000000001)*log N := by
    rw [sum_sdiff_eq_sub (mono hxy)]
    change M50.F (y*log N) - M50.F (x*log N) ≤ _
    have hy' := hx.trans_le hxy
    linarith only [ht, (M59.F_bounds_five (mul_pos hy' hl).le).2,
      (M59.F_bounds_five (mul_pos hx hl).le).1]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (0.223699-x)^2 / x * log N)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesLE hm
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hlp : x * log N < log p := lt_of_not_ge (mt (cut_mem hpr).mpr ho)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp'.le
  by_cases h : p ≤ d0 N
  · have hd : 0 < (d0 N:ℝ) := by exact_mod_cast hpr.pos.trans_le h
    have hh : 0 < (↑(d0 N / p) : ℝ) := by exact_mod_cast Nat.div_pos h hpr.pos
    have hq := log_le_log hh (Nat.cast_div_le (m := d0 N) (n := p) (α := ℝ))
    rw [log_div hd.ne' hp'.ne'] at hq
    have htop : log (d0 N / p : ℕ) + 2 ≤ (0.223699-x)*log N := by
      have hD : log (d0 N) ≤ 0.223698 * log N + 1 :=
        (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.223698)).2
      linarith only [hq,ht,hD,hlp]
    have h0 : 0 ≤ log (d0 N / p : ℕ) := log_nonneg (by exact_mod_cast Nat.div_pos h hpr.pos)
    refine (harmonic_upper _).trans ((pow_le_pow_left₀ (by positivity) htop 2).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlp.le (by positivity))
    apply le_of_eq
    field_simp
  · rw [Nat.div_eq_of_lt (lt_of_not_ge h), show harmonicPairs 0 = 0 by simp [harmonicPairs,pairs],
      mul_zero]
    have hlog := (mul_pos hx hl).trans hlp
    positivity


private theorem total_loss (hn : threshold ≤ N) :
    tail N 0.087032 ≤ 0.00779581 * (log N)^2 := by
  have h0 : tail N 0.223699 = 0 := by simp [tail]
  linarith only [h0,sq_nonneg (log N),
    band hn 0.08703200000 0.09130284375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.09130284375 0.09557368750 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.09557368750 0.09984453125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.09984453125 0.10411537500 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.10411537500 0.10838621875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.10838621875 0.11265706250 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.11265706250 0.11692790625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.11692790625 0.12119875000 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.12119875000 0.12546959375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.12546959375 0.12974043750 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.12974043750 0.13401128125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.13401128125 0.13828212500 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.13828212500 0.14255296875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.14255296875 0.14682381250 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.14682381250 0.15109465625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.15109465625 0.15536550000 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.15536550000 0.15963634375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.15963634375 0.16390718750 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.16390718750 0.16817803125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.16817803125 0.17244887500 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.17244887500 0.17671971875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.17671971875 0.18099056250 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.18099056250 0.18526140625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.18526140625 0.18953225000 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.18953225000 0.19380309375 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.19380309375 0.19807393750 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.19807393750 0.20234478125 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.20234478125 0.20661562500 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.20661562500 0.21088646875 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.21088646875 0.21515731250 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.21515731250 0.21942815625 (by norm_num) (by norm_num) (by norm_num),
    band hn 0.21942815625 0.22369900000 (by norm_num) (by norm_num) (by norm_num)]

theorem mass_lower (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 116.47 * CN N * G N (Cut.low N) (Cut.z N 0.2237) := by
  let d := d0 N
  let r := Cut.low N
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 3 ≤ d := R51.three_le_z hn (by norm_num)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0.223698 * log N ≤ log d ∧ log d ≤ 0.223698 * log N + 1 :=
    R51.log_z hn (by norm_num)
  have hl := K15.huge hn
  have hz : ordinary * log N ≤ log r :=
    (R51.log_z hn (by norm_num [ordinary] : (0.01:ℝ) ≤ ordinary)).1
  have hr : 3 ≤ r := R51.three_le_z hn (by norm_num [ordinary] : (0.01:ℝ) ≤ ordinary)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold ordinary at hz
  have hfront : front ⊆ primes r := by
    have h : 97 < r := by
      have hh : log (97 : ℝ) < log r := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 97), hz, hl]
      exact_mod_cast (log_lt_log_iff (by norm_num) hr').mp hh
    have hu : ∀ p ∈ front, p ≤ 97 := by decide +kernel
    exact fun p hp => mem_filter.mpr
      ⟨mem_range.mpr ((hu p hp).trans_lt h), (Article169.BL15.front_primes p hp).1⟩
  have hprod : modulus front * d ≤ Cut.z N 0.2237 := by
    have hm : 1 ≤ modulus front ∧ modulus front ≤ 10^40 := by decide +kernel
    have hm' : (0 : ℝ) < modulus front := by exact_mod_cast hm.1
    have hmu := log_le_sub_one_of_pos hm'
    have hmax : (modulus front : ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    refine Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (Nat.le_ceil ((N:ℝ)^(0.2237:ℝ))))
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm' hd') (rpow_pos_of_pos hN' _),
      log_mul hm'.ne' hd'.ne', log_rpow hN']
    linarith only [hl, hlog.2, hmu, hmax]
  have hpair : harmonicPairs d ≤ mass r d + tail N 0.087032 := by
    refine BL15.loss _ (fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1) ?_
    intro p hp h1 h2
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    refine mem_sdiff.mpr ⟨(cut_mem hp).mpr ?_, fun h => ?_⟩
    · linarith only [log_le_log hp' (Nat.cast_le.mpr h2), hlog.2, hl]
    · linarith only [log_le_log hr' (Nat.cast_le.mpr h1), hz, hl, (cut_mem hp).mp h]
  have hx : 0 ≤ 0.223698 * log N := by linarith only [hl]
  linarith only [hpair, total_loss hn, J18a.harmonic_lower (by omega : 1 ≤ d),
    kept_le hN.ne' he hfront hprod, pow_le_pow_left₀ hx hlog.1 2, sq_nonneg (log N)]

/-- Absorb the endpoint and square-norm errors for a composite slope.
The logarithmic estimate is the S14 endpoint argument with no primality
requirement on the slope. -/
private theorem endpoint (hn : threshold ≤ N) (he : Even N) {m : ℕ} (hm : 1 < m)
    {d : ℝ} (hd : 0.22 ≤ d) (hb' : log m / log N + 2*d ≤ 0.9999) :
    (m:ℝ) * (Cut.low N + Selberg.norm N (Cut.z N d) (Cut.low N)^2) ≤
      H N / 10^150 := by
  let D := Cut.z N d
  let z := Cut.low N
  have hq0 : (1:ℝ) < m := by exact_mod_cast hm
  have hq' := zero_lt_one.trans hq0
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hrow := (div_le_iff₀ hp).mp (le_sub_iff_add_le.mpr hb')
  have hd' : 0.01 ≤ d := by linarith
  have hD : 3 ≤ D := R51.three_le_z hn hd'
  have hD0 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog : d * log N ≤ log D ∧ log D ≤ d * log N + 1 := R51.log_z hn hd'
  have hlog' : log D ≤ log N := by linarith only [hrow,log_pos hq0,hlog.2,hl]
  have hnorm : Selberg.norm N D z ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hD0.le)
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family z D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num [ordinary])
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ ordinary * log N + 1 := (R51.log_z hn (by norm_num [ordinary])).2
  have hz' : (z:ℝ) ≤ ((D:ℝ) * (1 + log N))^2 := by
    apply (log_le_log_iff hz0 (by positivity)).mp
    rw [log_pow,log_mul hD0.ne' (by positivity),Nat.cast_ofNat]
    unfold ordinary at hzL
    linarith only [hzL,hlog.1,hl,mul_le_mul_of_nonneg_right hd hp.le,
      log_nonneg (show 1 ≤ 1 + log N by linarith)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hz'
    (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2)) hq'.le).trans ?_
  refine le_trans ?_ (Sector.tiny_bound hn)
  rw [← two_mul,Sector.tiny]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hq'.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_mul hD0.ne' (by positivity),log_div hN.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog.2,hrow,hl,Sector.log_cut hl,log_two_lt_d9]

open R70A01 (panel level)
open Side75A03 (qRows edge)
open Quadratic (Plan test hit)
open private Article169.F18.cut_iff from Article169.F18

private theorem panel_data (hx : x ∈ panel N) :
    x.1.Prime ∧ x.2.Prime ∧ Cut.low N ≤ x.1 ∧ Cut.low N ≤ x.2 := by
  obtain ⟨hr,hs,hu,_⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hN := hs.one_lt.trans hu
  refine ⟨hr,hs,(F18.mem_late.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.1,
    (Article169.F18.cut_iff hN hs ordinary).mpr ?_⟩
  exact le_trans (by norm_num [ordinary,shifted] : ordinary ≤ shifted) (V04.mem_band.mp hb).2.2.1

private theorem slope (hx : x ∈ panel N) :
    ∀ a ∈ primes (Cut.low N), ¬ a ∣ x.1*x.2 := by
  obtain ⟨hr,hs,ha,hb⟩ := panel_data hx
  intro a h hd
  obtain ⟨hu,hp⟩ := mem_filter.mp h
  rcases hp.dvd_mul.mp hd with h1|h2
  · exact ((mem_range.mp hu).trans_le ha).ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h1)
  · exact ((mem_range.mp hu).trans_le hb).ne ((Nat.prime_dvd_prime_iff_eq hp hs).mp h2)

private theorem test_eq (hx : x ∈ panel N) (hq : q ∈ qRows N x)
    (hp : Cut.low N ≤ N-x.1*x.2*q) (v : Plan (Cut.low N)) :
    test N (x.1*x.2) q v.family v.weight = 1 := by
  obtain ⟨hm,_,he,hprime⟩ := mem_filter.mp hq
  have hqp := (mem_filter.mp hm).2
  have hs : x.2 < q := by
    exact_mod_cast (max_lt_iff.mp ((Side75A03.edge_size_iff hx hqp).mp he)).1
  have hl := (panel_data hx).2.2.2.trans_lt hs
  have hlt : x.1*x.2*q ≤ N := by have := hprime.pos; omega
  rw [test,sum_eq_single_of_mem ∅ v.empty]
  · simp [hit,v.unit]
  intro t ht hne
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨ha',hap⟩ := mem_filter.mp (v.allowed t ht ha)
  have har := mem_range.mp ha'
  apply ite_eq_right
  intro h
  rcases h a ha with hd | hu
  · exact (har.trans hl).ne ((Nat.prime_dvd_prime_iff_eq hap hqp).mp hd)
  · exact (har.trans_le hp).ne
      ((Nat.prime_dvd_prime_iff_eq hap hprime).mp ((Q10.dvd_sub_iff_modEq hlt).mpr hu))

def left (N : ℕ) (x : ℕ × ℕ) := ⌊(N:ℝ) ^ edge N x⌋₊
def right (N : ℕ) (x : ℕ × ℕ) := (N - Cut.low N) / (x.1*x.2)
def width (N : ℕ) (x : ℕ × ℕ) : ℝ := ((right N x - left N x : ℕ) : ℝ)

/-- Direct two-form estimate on the exact switched interval. The end with
a small shifted prime costs at most one preimage per possible prime. -/
theorem row (he : Even N) (hx : x ∈ panel N) {D : ℕ} (hD : 1 ≤ D) :
    ((qRows N x).card : ℝ) ≤ width N x / G N (Cut.low N) D +
      (Cut.low N + Selberg.norm N D (Cut.low N)^2) := by
  obtain ⟨hr,hs,_,_⟩ := panel_data hx
  have hm := Nat.mul_pos hr.pos hs.pos
  let T := qRows N x
  let P := fun q => Cut.low N ≤ N-x.1*x.2*q
  have ht : (T.filter fun q => ¬ P q).card ≤ Cut.low N := by
    refine le_trans ?_ (card_range (Cut.low N)).le
    apply card_le_card_of_injOn (fun q => N-x.1*x.2*q)
    · exact fun q h => mem_range.mpr (not_le.mp (mem_filter.mp h).2)
    · intro q h q' h' eq
      have h1 := (mem_filter.mp (mem_filter.mp h).1).2.2.2.pos
      have h2 := (mem_filter.mp (mem_filter.mp h').1).2.2.2.pos
      exact Nat.eq_of_mul_eq_mul_left hm (by dsimp at eq; omega)
  have sub : T.filter P ⊆ Ioc (left N x) (right N x) := by
    intro q h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨hq,_,he,_⟩ := mem_filter.mp h
    have hpos := Nat.mul_pos hm (mem_filter.mp hq).2.pos
    have hlt := (mem_filter.mp h).2.2.2.pos
    unfold P at hp
    refine mem_Ioc.mpr ⟨Nat.floor_lt (by positivity) |>.mpr he,?_⟩
    rw [right,Nat.le_div_iff_mul_le hm,mul_comm]
    omega
  have hsieve : ((T.filter P).card : ℝ) ≤ width N x / G N (Cut.low N) D +
      Selberg.norm N D (Cut.low N)^2 := by
    refine le_trans ?_ (sub_le_iff_le_add'.mp (le_of_abs_le
      (G18.test_Ioc_error (x.1*x.2) he hD _ (left N x) (right N x) (slope hx))))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
    refine le_of_eq ?_
    symm
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun q h => ?_)]
    · simp
    · have htest := test_eq hx (mem_filter.mp h).1 (mem_filter.mp h).2
        (Selberg.plan he hD (Cut.low N))
      change test N (x.1*x.2) q (family _ D) (Selberg.weight N _ D) = 1 at htest
      rw [htest,one_pow]
  change (T.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P, Nat.cast_add]
  linarith only [hsieve,Nat.cast_le (α:=ℝ) |>.mpr ht]

/-- The part lost by extending the prime interval to the full real length.
Carry the exact interval saving through the numerical summation. -/
def rebate (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  ((N:ℝ) / ((x.1*x.2:ℕ):ℝ) - width N x) / G N (Cut.low N) (Cut.z N 0.2237)

theorem rebate_pos (hn : threshold ≤ N) (he : Even N) (hx : x ∈ panel N) :
    0 < rebate N x := by
  have hd : 1 ≤ Cut.z N 0.2237 := le_trans (by decide) (R51.three_le_z hn (by norm_num))
  obtain ⟨hr,hs,_,_⟩ := panel_data hx
  have hz : 0 < Cut.low N := lt_of_lt_of_le (by decide : 0 < 3)
    (R51.three_le_z hn (by norm_num [ordinary]))
  refine div_pos (sub_pos.mpr ?_) (Selberg.G_pos he hd _)
  have hm := Nat.mul_pos hr.pos hs.pos
  refine lt_of_le_of_lt (b := ((right N x):ℝ)) (Nat.cast_le.mpr (Nat.sub_le _ _)) ?_
  refine lt_of_le_of_lt Nat.cast_div_le (div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hm))
  exact Nat.cast_lt.mpr (Nat.sub_lt (zero_lt_one.trans (above hn)) hz)

theorem row_numeric (hn : threshold ≤ N) (he : Even N) (hx : x ∈ panel N) :
    ((qRows N x).card : ℝ) + rebate N x ≤ 116.4701 * H N * ((1 / (x.1:ℝ)) * (1 / (x.2:ℝ))) := by
  obtain ⟨hr,hs,_,_⟩ := panel_data hx
  let m := x.1*x.2
  let D := Cut.z N 0.2237
  have hm : 1 < m := one_lt_mul_of_lt_of_le hr.one_lt hs.one_le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm)
  have hd : 1 ≤ D := le_trans (by decide) (R51.three_le_z hn (by norm_num))
  have hsize : V04.size N m = level N x := by
    have ha : (0:ℝ) < x.1 := by exact_mod_cast hr.pos
    have hb : (0:ℝ) < x.2 := by exact_mod_cast hs.pos
    unfold V04.size level m
    rw [Nat.cast_mul,log_mul ha.ne' hb.ne',add_div]
    rfl
  have hrow : log m / log N + 2 * 0.2237 ≤ 0.9999 := by
    change V04.size N m + _ ≤ _
    rw [hsize]
    linarith only [R70A01.level_lt hx]
  have hg := R54.main_term hn he hd (mass_lower hn he)
  have hb : width N x / G N (Cut.low N) D + rebate N x =
      ((N:ℝ) / G N (Cut.low N) D) / m := by
    unfold rebate
    rw [sub_div,div_right_comm (N:ℝ)]
    unfold m D
    ring
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine (add_le_add (row he hx hd) (le_refl (rebate N x))).trans ?_
  rw [add_right_comm,hb,le_div_iff₀ hm0]
  have he' := endpoint hn he hm (by norm_num : (0.22:ℝ) ≤ 0.2237) hrow
  change (m:ℝ) * (Cut.low N + Selberg.norm N D (Cut.low N)^2) ≤ _ at he'
  rw [add_mul,div_mul_cancel₀ _ hm0.ne']
  linarith only [he',hg,P13.hpos (above hn)]

def interval (N : ℕ) (a b : ℝ) := primes (Cut.z N b) \ primes (Cut.z N a)

private theorem mem_interval (hn : threshold ≤ N) {a b : ℝ} (hp : p.Prime)
    (hl : a ≤ V04.size N p) (hu : V04.size N p < b) : p ∈ interval N a b := by
  have h := Article169.F18.cut_iff (above hn) hp
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge (mt (h b).mp hu.not_ge)),hp⟩,
    fun hx => ((h a).mpr hl).not_gt (mem_range.mp (mem_filter.mp hx).1)⟩

private theorem inv_mass (hn : threshold ≤ N) {a b c : ℝ}
    (ha : 0.01 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c)
    (ht : b < (a-1/10^15) * ∑ j ∈ range 7, c^j / (j.factorial : ℝ)) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤ c := by
  refine le_trans (sum_le_sum fun r hr => ?_)
    (Article169.BL14.interval_upper hn ha hb
      (ht.trans_le (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hc 7)
        (by linarith only [ha])))).le
  have h1 : (1:ℝ) < r := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hr).1).2.one_lt
  exact one_div_le_one_div_of_le (sub_pos.mpr h1) (sub_le_self _ zero_le_one)

def strip (N : ℕ) (a b : ℝ) :=
  (panel N).filter fun x => a ≤ V04.size N x.2 ∧ V04.size N x.2 < b

def count (N : ℕ) (a b : ℝ) := ∑ x ∈ strip N a b, (((qRows N x).card : ℝ) + rebate N x)

theorem rectangle (hn : threshold ≤ N) (he : Even N) {a b c A B : ℝ}
    (hu : 0.105 ≤ c ∨ 1-2*a ≤ c)
    (hr : (∑ r ∈ interval N ordinary c, 1/(r:ℝ)) ≤ A)
    (hs : (∑ s ∈ interval N a b, 1/(s:ℝ)) ≤ B) :
    count N a b ≤ 116.4701 * H N * (A * B) := by
  have hi : strip N a b ⊆ interval N ordinary c ×ˢ interval N a b := by
    intro x hx
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hx
    obtain ⟨pr,ps,_,_⟩ := panel_data hp
    have hh := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have ht := (mem_filter.mp hp).2
    unfold level at ht
    refine mem_product.mpr ⟨mem_interval hn pr hh.1 ?_,mem_interval hn ps ha hb⟩
    rcases hu with h|h
    · exact hh.2.trans_le h
    · linarith only [ht,ha,h]
  have h0 : 0 ≤ 116.4701 * H N := mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  have h1 : 0 ≤ A := le_trans (sum_nonneg fun _ _ => by positivity) hr
  refine le_trans (sum_le_sum fun x hx => row_numeric hn he (mem_filter.mp hx).1) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul hr hs
    (sum_nonneg fun _ _ => by positivity) h1)) h0
  refine (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans_eq ?_
  rw [sum_product,sum_mul]
  exact sum_congr rfl fun r _ => by rw [mul_sum]

/-- A suffix of ordered prime rows. The order in panel makes the
available anchor interval shrink at every step beyond 0.4475. -/
def suffix (N : ℕ) (a : ℝ) :=
  ∑ x ∈ panel N with a ≤ V04.size N x.2, (((qRows N x).card : ℝ) + rebate N x)

theorem split (N : ℕ) {a b : ℝ} (hab : a ≤ b) :
    suffix N a = count N a b + suffix N b := by
  unfold suffix count strip
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < b),
    filter_filter,filter_filter]
  refine congrArg₂ (· + ·) rfl (sum_congr ?_ (fun _ _ => rfl))
  ext x
  simp only [mem_filter,not_lt]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hab.trans h.2,h.2⟩⟩

private theorem last (N : ℕ) : suffix N 0.45649 ≤ 0 * H N := by
  rw [suffix,zero_mul]
  refine le_of_eq (sum_eq_zero fun x hx => ?_)
  obtain ⟨hp,hb⟩ := mem_filter.mp hx
  exact (hb.not_gt (V04.mem_band.mp
    (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).2.2.2).elim

private theorem step (hn : threshold ≤ N) (he : Even N)
    (a b c A B U V : ℝ) (hh : suffix N b ≤ V * H N)
    (h : 0.01 ≤ a ∧ a ≤ b ∧ ordinary ≤ c ∧ (0.105 ≤ c ∨ 1-2*a ≤ c) ∧
      0 ≤ A ∧ 0 ≤ B ∧
      c < (ordinary-1/10^15) * ∑ j ∈ range 7, A^j / (j.factorial:ℝ) ∧
      b < (a-1/10^15) * ∑ j ∈ range 7, B^j / (j.factorial:ℝ) ∧
      116.4701 * (A * B) + V ≤ U) :
    suffix N a ≤ U * H N := by
  obtain ⟨ha,hab,hc,hu,hA,hB,ha',hb',hcost⟩ := h
  rw [split N hab]
  have hsum := rectangle hn he hu (inv_mass hn (by norm_num [ordinary]) hc hA ha')
    (inv_mass hn ha hab hB hb')
  refine (add_le_add hsum hh).trans ?_
  rw [mul_right_comm,← add_mul]
  exact mul_le_mul_of_nonneg_right hcost (P13.hpos (above hn)).le

theorem suffix456 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.456 ≤ 0.00138332 * H N :=
  step hn he 0.456 0.45649 0.088 0.01105864 0.00107400 0.00138332 0
    (last N) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4555 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45550 ≤ 0.00424027 * H N :=
  step hn he 0.45550 0.456 0.089 0.02235820 0.00109711 0.00424027 0.00138332
    (suffix456 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix455 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.455 ≤ 0.00852963 * H N :=
  step hn he 0.455 0.45550 0.090 0.03353150 0.00109831 0.00852963 0.00424027
    (suffix4555 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4545 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45450 ≤ 0.01423877 * H N :=
  step hn he 0.45450 0.455 0.091 0.04458133 0.00109952 0.01423877 0.00852963
    (suffix455 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix454 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.454 ≤ 0.02135533 * H N :=
  step hn he 0.454 0.45450 0.092 0.05551040 0.00110073 0.02135533 0.01423877
    (suffix4545 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4535 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45350 ≤ 0.02986722 * H N :=
  step hn he 0.45350 0.454 0.093 0.06632132 0.00110194 0.02986722 0.02135533
    (suffix454 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix453 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45300 ≤ 0.03976272 * H N :=
  step hn he 0.45300 0.45350 0.094 0.07701661 0.00110316 0.03976272 0.02986722
    (suffix4535 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4525 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45250 ≤ 0.05103031 * H N :=
  step hn he 0.45250 0.45300 0.095 0.08759872 0.00110438 0.05103031 0.03976272
    (suffix453 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix452 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.452 ≤ 0.06365873 * H N :=
  step hn he 0.452 0.45250 0.096 0.09807002 0.00110560 0.06365873 0.05103031
    (suffix4525 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4515 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45150 ≤ 0.07763696 * H N :=
  step hn he 0.45150 0.452 0.097 0.10843281 0.00110682 0.07763696 0.06365873
    (suffix452 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix451 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45100 ≤ 0.09295438 * H N :=
  step hn he 0.45100 0.45150 0.098 0.11868931 0.00110805 0.09295438 0.07763696
    (suffix4515 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4505 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45050 ≤ 0.10960047 * H N :=
  step hn he 0.45050 0.45100 0.099 0.12884168 0.00110928 0.10960047 0.09295438
    (suffix451 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix45 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.45 ≤ 0.12756494 * H N :=
  step hn he 0.45 0.45050 0.100 0.13889201 0.00111051 0.12756494 0.10960047
    (suffix4505 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4495 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.44950 ≤ 0.14683772 * H N :=
  step hn he 0.44950 0.45 0.101 0.14884234 0.00111174 0.14683772 0.12756494
    (suffix45 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix449 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.44900 ≤ 0.16740914 * H N :=
  step hn he 0.44900 0.44950 0.102 0.15869464 0.00111298 0.16740914 0.14683772
    (suffix4495 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix4485 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.44850 ≤ 0.18926957 * H N :=
  step hn he 0.44850 0.44900 0.103 0.16845082 0.00111422 0.18926957 0.16740914
    (suffix449 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

private theorem suffix448 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.44800 ≤ 0.21240958 * H N :=
  step hn he 0.44800 0.44850 0.104 0.17811273 0.00111546 0.21240958 0.18926957
    (suffix4485 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix4475 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.4475 ≤ 0.23682015 * H N :=
  step hn he 0.4475 0.44800 0.105 0.18768218 0.00111671 0.23682015 0.21240958
    (suffix448 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix44 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.44 ≤ 0.60628338 * H N :=
  step hn he 0.44 0.4475 0.105 0.18768218 0.01690183 0.60628338 0.23682015
    (suffix4475 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

theorem suffix392 (hn : threshold ≤ N) (he : Even N) :
    suffix N 0.392 ≤ 3.13132171 * H N :=
  step hn he 0.392 0.44 0.105 0.18768218 0.11551290 3.13132171 0.60628338
    (suffix44 hn he) (by norm_num [ordinary,sum_range_succ,Nat.factorial])

/-- The exact cost left after removing the specified final side interval. -/
def below (N : ℕ) (a : ℝ) :=
  ∑ x ∈ strip N 0.1165 a, Panel74.residue N x * Side75A03.actual N x

def saving (N : ℕ) (a : ℝ) :=
  ∑ x ∈ panel N with a ≤ V04.size N x.2, rebate N x

theorem saving_nonneg (hn : threshold ≤ N) (he : Even N) (a : ℝ) :
    0 ≤ saving N a :=
  sum_nonneg fun _ h => (rebate_pos hn he (mem_filter.mp h).1).le

theorem tail_le (N : ℕ) {a : ℝ} (ha : 0.1165 ≤ a) :
    Side75A03.tail N + saving N a ≤ below N a + suffix N a := by
  unfold saving suffix
  rw [sum_add_distrib,← add_assoc]
  refine add_le_add ?_ le_rfl
  unfold Side75A03.tail below strip
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < a),
    filter_filter,filter_filter]
  simp only [not_lt]
  refine add_le_add le_rfl ?_
  have he : (panel N).filter (fun x => 0.1165 ≤ V04.size N x.2 ∧ a ≤ V04.size N x.2) =
      (panel N).filter (fun x => a ≤ V04.size N x.2) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans h.2,h.2⟩⟩
  rw [he]
  refine sum_le_sum fun x hx => ?_
  have hp := (mem_filter.mp hx).1
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  have hd : 0 < 0.178 + V04.size N x.1 := by unfold ordinary at hr; linarith only [hr]
  have hv : 0 ≤ R70A04.price N x := div_nonneg (le_max_left _ _) hd.le
  have h1 : Panel74.residue N x ≤ 1 := max_le zero_le_one
    ((sub_le_self _ hv).trans (R70A01.fee_bounds hp).2)
  rw [Side75A03.switch hp]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1

theorem tail392 (hn : threshold ≤ N) (he : Even N) :
    Side75A03.tail N + saving N 0.392 ≤ below N 0.392 + 3.13132171 * H N :=
  (tail_le N (by norm_num : (0.1165:ℝ) ≤ 0.392)).trans (add_le_add le_rfl (suffix392 hn he))

theorem tail4475 (hn : threshold ≤ N) (he : Even N) :
    Side75A03.tail N + saving N 0.4475 ≤ below N 0.4475 + 0.23682015 * H N :=
  (tail_le N (by norm_num : (0.1165:ℝ) ≤ 0.4475)).trans (add_le_add le_rfl (suffix4475 hn he))

theorem count4475 (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.381189788623125 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * Charge55.totalErr N -
      (R66A12.bill N (R70A04.price N) + below N 0.4475) + saving N 0.4475 < (D b N:ℝ) := by
  have h := Side75A03.lower hn he hb
  unfold Side75A03.cost at h
  linarith only [h,tail4475 hn he]

#print axioms rebate_pos
#print axioms saving_nonneg
#print axioms mass_lower
#print axioms row
#print axioms row_numeric
#print axioms suffix392
#print axioms suffix44
#print axioms suffix4475
#print axioms suffix45
#print axioms suffix452
#print axioms suffix454
#print axioms tail392
#print axioms tail4475
#print axioms count4475
end Article169.Next75A03
