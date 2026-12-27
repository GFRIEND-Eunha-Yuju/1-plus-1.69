import Bridge65
import Finish64

/-! The actual positive row [2,4]. Its entire rectangle fits the variable sieve level.
Integrate a bilinear minorant of the logarithmic branch using both first moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical

namespace Article169.R66A05
open Finset Filter Real Sift Tables Book52 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject from Route60.Q16
open private Article169.BN08.tangent from Route58.N08
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
attribute [local irreducible] Mertens52.eps

variable {N p q i : ℕ}

/-- Index 186 in the original table, including both price columns. -/
def row : Row := ⟨[2,4], 1, 11801081, 6286799844654700, 6286799844654700⟩

theorem marked_row : row ∈ marked := by
  refine List.mem_filter.mpr ⟨?_, by decide +kernel⟩
  exact List.getElem_mem (l := rows) (n := 186) (by decide +kernel)

def box (N : ℕ) := Article169.BQ16.keys N 2 4

private theorem apart24 (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) : p ≠ q :=
  Article169.BQ16.apart (by decide : 2 ≠ 4) hp hq

private theorem late (hn : threshold ≤ N) (hi : i < 16) (hp : p ∈ J12a.band N i) :
    p ∈ Core53.low N (primes N) ∧ ordinary ≤ V04.size N p ∧ N.Coprime p := by
  obtain ⟨hr,hc,_,hu⟩ := Prime55.facts hn (mem_filter.mp hp).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h : (p:ℝ) < N := hu.trans_le
    ((rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast h), hr⟩,
    (mem_filter.mp hp).2.trans_lt hi⟩,
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hp).1).1).1, hc.symm⟩

theorem eligible (hn : threshold ≤ N) : box N ⊆ Scheme53.eligible N [2,4] := by
  intro t ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have h := apart24 hp hq
  have he : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [h])).mpr ?_
    intro r
    simp
  have hl : (Core53.labels (Tables.level N) {p,q}).Perm [Tables.level N p, Tables.level N q] :=
    (List.perm_insertionSort (· ≤ ·) _).trans (he.map (Tables.level N))
  rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2] at hl
  have hf : ∀ r ∈ ({p,q} : Finset ℕ),
      r ∈ Core53.low N (primes N) ∧ ordinary ≤ V04.size N r ∧ N.Coprime r := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact late hn (by decide : 2 < 16) hp
    · exact late hn (by decide : 4 < 16) hq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (fun r hr ↦ (hf r hr).1), ?_⟩, fun r hr ↦ (hf r hr).2.1⟩,
    Nat.coprime_prod_right_iff.mpr (fun r hr ↦ (hf r hr).2.2)⟩
  exact hl.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by decide)

theorem box_le_obs (hn : threshold ≤ N) :
    (∑ t ∈ box N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)) ≤ obs N row := by
  rw [Marked53.exact_obs marked_row]
  change _ ≤ ((1:ℤ):ℝ) * Core53.obsSum N [2,4]
  rw [Int.cast_one, one_mul, Scheme53.restrict]
  refine sum_le_sum_of_subset_of_nonneg (eligible hn) fun t _ _ ↦ ?_
  rw [← Prime55.count_eq, S14.count]
  positivity

private theorem sizes (hn : threshold ≤ N) (hi : i < 16) (hp : p ∈ J12a.band N i) :
    Range52.edge i ≤ V04.size N p ∧ V04.size N p ≤ Range52.edge (i+1) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpr := (Prime55.facts hn (mem_filter.mp hp).1).1
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (BL09.band_subset hn hi hp)
  have hq : Cut.z N (Range52.edge i) ≤ p :=
    le_of_not_gt fun h ↦ ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  constructor
  · rw [V04.size, le_div_iff₀ (log_pos hN), ← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq)
  · rw [V04.size, div_le_iff₀ (log_pos hN), ← log_rpow h0]
    exact log_le_log (by exact_mod_cast hpr.pos)
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le

private theorem size2 (hn : threshold ≤ N) (hp : p ∈ J12a.band N 2) :
    0.1195 ≤ V04.size N p ∧ V04.size N p ≤ 0.1345 := by
  convert sizes hn (by decide : 2 < 16) hp using 2 <;>
    norm_num [Range52.edge, Tables.edges, List.getD]

private theorem size4 (hn : threshold ≤ N) (hq : q ∈ J12a.band N 4) :
    0.14275 ≤ V04.size N q ∧ V04.size N q ≤ 0.15175 := by
  convert sizes hn (by decide : 4 < 16) hq using 2 <;>
    norm_num [Range52.edge, Tables.edges, List.getD]

theorem modulus_bound (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ box N) :
    (modulus t : ℝ) ≤ (N:ℝ)^(0.28625:ℝ) := by
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h := add_le_add (size2 hn hp).2 (size4 hn hq).2
  rw [V04.size,V04.size,← add_div,div_le_iff₀ (log_pos hN)] at h
  have hp' : (0:ℝ) < p := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hp).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  change (modulus {p,q} : ℝ) ≤ _
  rw [modulus,prod_pair (apart24 hp hq),Nat.cast_mul,← log_le_log_iff (by positivity)
    (rpow_pos_of_pos (zero_lt_one.trans hN) _),log_mul hp'.ne' hq'.ne',
    log_rpow (zero_lt_one.trans hN)]
  linarith only [h]

theorem support (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ box N) :
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine max_le ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (modulus_bound hn ht)
      (show 0 ≤ Core53.z N ordinary by unfold Core53.z; positivity)).trans ?_
    rw [Core53.z,← rpow_add (zero_lt_one.trans hN)]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])
  · rw [BE07.radius,mul_div_cancel₀ _ (by
      obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hp,hq⟩ := mem_product.mp hx
      change (modulus {p,q}:ℝ) ≠ 0
      rw [modulus,prod_pair (apart24 hp hq)]
      exact_mod_cast mul_ne_zero (Prime55.facts hn (mem_filter.mp hp).1).1.ne_zero
        (Prime55.facts hn (mem_filter.mp hq).1).1.ne_zero)]

/-! A two-dimensional lower interpolation. The same argument works on either axis.
The corner values already include the finite sieve correction. -/

private def mix (a b u : ℝ) := b + (a-b)*u
private def good (s v : ℝ) := s * (v + 1/10^10) ≤ 3.5621447 * log (s-1)
private def arg (x y : ℝ) := (0.499899 - (x+y))*11.49
private def wx (x : ℝ) := (0.1345-x)/0.015
private def wy (y : ℝ) := (0.15175-y)/0.009
private def left (y : ℝ) := mix 0.715485804 0.660107062 (wy y)
private def right (y : ℝ) := mix 0.617615686 0.543990160 (wy y)
private def plane (x y : ℝ) := mix (left y) (right y) (wx x)

private theorem interpolate {a b u A B : ℝ} (hb : 1 < b) (hab : b ≤ a)
    (hAB : B ≤ A) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : good a A) (hc : good b B) :
    good (mix a b u) (mix A B u) := by
  have hz : 0 < mix a b u - 1 := by
    unfold mix
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hab) hu]
  have hv := sub_nonneg.mpr hu'
  have hl : u * log (a-1) + (1-u) * log (b-1) ≤ log (mix a b u - 1) := by
    apply le_of_mul_le_mul_left _ hz
    have hL := mul_le_mul_of_nonneg_left
      (Article169.BN08.tangent hz (sub_pos.mpr (hb.trans_le hab))) hu
    have hR := mul_le_mul_of_nonneg_left (Article169.BN08.tangent hz (sub_pos.mpr hb)) hv
    unfold mix at hL hR ⊢
    linarith only [hL,hR]
  unfold good at ha hc ⊢
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hAB))
    (mul_nonneg hu hv)
  unfold mix at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hc hv,hl,hn]

private theorem corner {s v : ℝ} (hs : 2 ≤ s)
    (h : s * (v + 1/10^10) ≤
      3.5621447 * (2 * ∑ j ∈ range 8, ((s-2)/s)^(2*j+1)/(2*(j:ℝ)+1))) : good s v := by
  have hp : 0 < s := by linarith
  have hx : 0 ≤ (s-2)/s := div_nonneg (sub_nonneg.mpr hs) hp.le
  have hh : (s-2)/s < 1 := (div_lt_one hp).mpr (by linarith)
  have ht := Real.sum_range_le_log_div hx hh 8
  rw [show (1+(s-2)/s)/(1-(s-2)/s) = s-1 by
    rw [div_eq_iff (sub_pos.mpr hh).ne']
    field_simp
    ring] at ht
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) (by norm_num))

private theorem corners :
    good 2.73058701 0.715485804 ∧ good 2.62717701 0.660107062 ∧
    good 2.55823701 0.617615686 ∧ good 2.45482701 0.543990160 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply corner <;> norm_num [sum_range_succ]

private theorem plane_good {x y : ℝ} (hx : 0.1195 ≤ x ∧ x ≤ 0.1345)
    (hy : 0.14275 ≤ y ∧ y ≤ 0.15175) : good (arg x y) (plane x y) := by
  obtain ⟨ha,hb,hc,hd⟩ := corners
  have hy0 : 0 ≤ wy y := div_nonneg (sub_nonneg.mpr hy.2) (by norm_num)
  have hy1 : wy y ≤ 1 :=
    (div_le_iff₀ (by norm_num : (0:ℝ) < 0.009)).mpr (by linarith only [hy.1])
  have hl : good (arg 0.1195 y) (left y) := by
    rw [show arg 0.1195 y = mix 2.73058701 2.62717701 (wy y) by unfold arg mix wy; ring]
    exact interpolate (by norm_num) (by norm_num) (by norm_num) hy0 hy1 ha hb
  have hr : good (arg 0.1345 y) (right y) := by
    rw [show arg 0.1345 y = mix 2.55823701 2.45482701 (wy y) by unfold arg mix wy; ring]
    exact interpolate (by norm_num) (by norm_num) (by norm_num) hy0 hy1 hc hd
  rw [show arg x y = mix (arg 0.1195 y) (arg 0.1345 y) (wx x) by unfold arg mix wx; ring]
  exact interpolate (by unfold arg; linarith) (by unfold arg; linarith)
    (by unfold left right mix; linarith only [hy1])
    (div_nonneg (sub_nonneg.mpr hx.2) (by norm_num))
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.015)).mpr (by linarith only [hx.1])) hl hr

private theorem factor (hn : threshold ≤ N) (hp : p ∈ J12a.band N 2)
    (hq : q ∈ J12a.band N 4) :
    plane (V04.size N p) (V04.size N q) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hp).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let s := arg (V04.size N p) (V04.size N q)
  have hl : 2 ≤ s := by unfold s arg; linarith only [(size2 hn hp).2,(size4 hn hq).2]
  have hu : s ≤ 4 := by unfold s arg; linarith only [(size2 hn hp).1,(size4 hn hq).1]
  have h0 : 0 < s := by linarith
  have hs : s ≤
      log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    have hr : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius,modulus,prod_pair (apart24 hp hq),Nat.cast_mul]
      positivity
    refine le_trans ?_ (log_le_log hr (le_max_right _ _))
    rw [BE07.radius,modulus,prod_pair (apart24 hp hq),Nat.cast_mul,
      log_div (by positivity) (by positivity), log_mul hp'.ne' hq'.ne',Core53.z,
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    unfold s arg V04.size ordinary
    exact le_of_eq (by field_simp [(log_pos hN).ne']; ring)
  refine le_trans ?_ (sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr h0)
    (Set.mem_Ioi.mpr (h0.trans_le hs)) hs) Article169.BP08.eps_le)
  rw [buchstabf_eq_on_2_4 _ hl hu,le_sub_iff_add_le,le_div_iff₀ h0,mul_comm]
  exact (plane_good (size2 hn hp) (size4 hn hq)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower
      (log_nonneg (by linarith only [hl] : 1 ≤ s-1)))

/-! Integrate successively.  Each coefficient of a lower mass estimate is nonnegative. -/

private theorem integrate {S : Finset ℕ} {M W u d A B : ℝ} (hd : 0 < d)
    (hu : 0 ≤ u) (hm : M ≤ ∑ p ∈ S, Z13.a p)
    (hw : W ≤ (u*M - (d + 1/10^12))/d)
    (ht : (∑ p ∈ S, (log p / log N) / ((p:ℝ)-1)) ≤ d + 1/10^12)
    (hb : 0 ≤ B) (ha : B ≤ A) :
    B*M + (A-B)*W ≤ ∑ p ∈ S, mix A B ((u - V04.size N p)/d) * Z13.a p := by
  have hw' : W ≤ ∑ p ∈ S, ((u - V04.size N p)/d) * Z13.a p := by
    refine hw.trans ((div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left hm hu) ht) hd.le).trans_eq ?_)
    rw [mul_sum,← sum_sub_distrib,Finset.sum_div]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold V04.size Z13.a
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left hm hb)
    (mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr ha))).trans_eq ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by unfold mix; ring

private def edgeL : ℝ := 0.07893218803145682414
private def edgeR : ℝ := 0.07132620708001427646

private theorem inner (hn : threshold ≤ N) (hq : q ∈ J12a.band N 4) :
    mix edgeL edgeR (wy (V04.size N q)) ≤ ∑ p ∈ J12a.band N 2,
      plane (V04.size N p) (V04.size N q) * Z13.a p := by
  have ht : (∑ p ∈ J12a.band N 2, (log p / log N) / ((p:ℝ)-1)) ≤ 0.015 + 1/10^12 := by
    refine (BE15.moment hn (by decide : 2 < 16)).trans ?_
    norm_num [Range52.edge,Tables.edges,List.getD]
  have hu : 0 ≤ wy (V04.size N q) :=
    div_nonneg (sub_nonneg.mpr (size4 hn hq).2) (by norm_num)
  have hv : wy (V04.size N q) ≤ 1 :=
    (div_le_iff₀ (by norm_num : (0:ℝ) < 0.009)).mpr (by linarith only [(size4 hn hq).1])
  refine le_trans ?_ (integrate (u := 0.1345) (W := 0.06028883973)
    (A := left (V04.size N q)) (B := right (V04.size N q)) (by norm_num) (by norm_num)
    (BD11.band2 hn) (by norm_num) ht ?_ ?_)
  · exact le_of_eq (by unfold edgeL edgeR left right mix; ring)
  · unfold right mix
    linarith only [hu]
  · unfold left right mix
    linarith only [hv]

private theorem integrated (hn : threshold ≤ N) :
    0.00459573655491 ≤ ∑ q ∈ J12a.band N 4, (∑ p ∈ J12a.band N 2,
      plane (V04.size N p) (V04.size N q) * Z13.a p) * Z13.a q := by
  have ht : (∑ q ∈ J12a.band N 4, (log q / log N) / ((q:ℝ)-1)) ≤ 0.009 + 1/10^12 := by
    refine (BE15.moment hn (by decide : 4 < 16)).trans ?_
    norm_num [Range52.edge,Tables.edges,List.getD]
  have hm : 0.061139580 ≤ ∑ q ∈ J12a.band N 4, Z13.a q := by
    refine le_trans ?_ (BD11.band_numeric hn (by decide : 4 < 16))
    norm_num [BL09.width,List.getD]
  have h := integrate (u := 0.15175) (W := 0.03088125155) (A := edgeL) (B := edgeR)
    (by norm_num) (by norm_num) hm (by norm_num) ht (by norm_num [edgeR])
    (by norm_num [edgeL,edgeR])
  refine le_trans (by norm_num [edgeL,edgeR]) (h.trans (sum_le_sum fun q hq ↦
    mul_le_mul_of_nonneg_right (inner hn hq) ?_))
  exact one_div_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le))

theorem weighted (hn : threshold ≤ N) :
    0.00459573655491 ≤ ∑ t ∈ box N, Kernel53.factor false N ordinary (BE07.radius N t) *
      (1 / ((modulus t).totient:ℝ)) := by
  rw [box,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 2 ≠ 4) N),
    sum_product,sum_comm]
  refine (integrated hn).trans (sum_le_sum fun q hq ↦ ?_)
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have pr := (Prime55.facts hn (mem_filter.mp hp).1).1
  have qr := (Prime55.facts hn (mem_filter.mp hq).1).1
  have ha : Z13.a p * Z13.a q = 1 / ((modulus {p,q}).totient : ℝ) := by
    rw [modulus,prod_pair (apart24 hp hq),
      Nat.totient_mul ((Nat.coprime_primes pr qr).mpr (apart24 hp hq)),Nat.totient_prime pr,
      Nat.totient_prime qr,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub qr.one_le,Nat.cast_one]
    rw [Z13.a,Z13.a,div_mul_div_comm,one_mul]
  rw [mul_assoc,ha]
  exact mul_le_mul_of_nonneg_right (factor hn hp hq) (by positivity)

/-! Localize the discrepancy to products with exactly these two non-sieving primes.
The correction at the base modulus only costs 2/10^10000 times the same sum. -/

/-- This is the part of the BV slice with a [2,4] base and a presieve divisor. -/
def slice24 (N : ℕ) := (Wider51.slice N).filter fun m ↦
  ∃ t ∈ box N, modulus t ∣ m ∧ m / modulus t ∣ modulus (small N ordinary)

def cost (N : ℕ) := ∑ m ∈ slice24 N, |Ux17.E N m|

theorem cost_le (N : ℕ) : cost N ≤ totalErr N :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)

private theorem in_slice (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ box N)
    {d : ℕ} (hd : d ∣ modulus (small N ordinary))
    (hu : (modulus t:ℝ) * d ≤ (N:ℝ)^(0.4999:ℝ)) :
    modulus t * d ∈ slice24 N := by
  have he := eligible hn ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos he hd,
    Nat.le_floor (by rw [Nat.cast_mul]; exact hu)⟩,(T02.coprime_mul he hd).symm⟩,
    t, ht, dvd_mul_right _ _, ?_⟩
  rwa [Nat.mul_div_cancel_left _ (T02.modulus_pos he)]

private theorem base_cost (hn : threshold ≤ N) :
    (∑ t ∈ box N, |Ux17.E N (modulus t)|) ≤ cost N := by
  have hi : Set.InjOn modulus ↑(box N) := (T02.modulus_injOn N [2,4]).mono (eligible hn)
  have hsub : (box N).image modulus ⊆ slice24 N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rw [← Nat.mul_one (modulus t)]
    apply in_slice hn ht (one_dvd _)
    rw [Nat.cast_one,mul_one]
    exact (modulus_bound hn ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
  exact (sum_image (f := fun m ↦ |Ux17.E N m|) hi).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _))

open Kernel53 Ideal53 in
private theorem centered_cost (hn : threshold ≤ N) :
    (∑ t ∈ box N, |test false N (modulus t) ordinary (BE07.radius N t) (realAP N) -
      Ux17.center false N (modulus t) ordinary (BE07.radius N t)|) ≤ cost N := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff false N ordinary (BE07.radius N x.1) x.2
  let F (x : Finset ℕ × ℕ) := Nat.lcm (modulus x.1) x.2
  let R := (box N ×ˢ P).filter fun x ↦ w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    apply (T02.lcm_injOn N [2,4]).mono
    intro x hx
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show x ∈ R from hx)).1
    exact mem_product.mpr ⟨eligible hn ht,hq⟩
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ slice24 N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hd := (Nat.mem_divisors.mp hq).1
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd (eligible hn ht) hd).lcm_eq_mul]
    have hu := (T17.coeff_bounds (D := BE07.radius N t) hn ho false hq).2 hw
    exact in_slice hn ht hd ((mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans
      (Ux17.width_le hn (support hn ht)))
  calc
    _ ≤ ∑ x ∈ box N ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht ↦ ?_
      rw [Ux17.test_eq (T02.eligible_separated (eligible hn ht))]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx ↦ ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne ↦ hx (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := BE07.radius N x.1) hn ho false
          (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ box N, BG08.loss N (BE07.radius N) t) ≤ (1 + 2/10^10000) * cost N := by
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (centered_cost hn)
    (mul_le_mul_of_nonneg_left (base_cost hn) (by positivity : (0:ℝ) ≤ 2/10^10000)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (Ux04.beta_small hn he le_rfl _) (abs_nonneg _)

/-- Explicit bound on the actual row. All discrepancy moduli are in slice24. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.059295750066 * H N - (1 + 2/10^10000) * cost N ≤ obs N row := by
  have hx := mul_le_mul (BG08.base_lower hn he) (weighted hn) (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : 0.059295750066 * H N ≤ ∑ t ∈ box N,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine le_trans ?_ (hx.trans_eq ?_)
    · linarith only [P13.hpos (above hn)]
    · rw [mul_sum]
      exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine le_trans (sub_le_sub hmain (loss_bound hn he)) (le_trans ?_ (box_le_obs hn))
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- No pointwise distribution assumption. The starting point is existential. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N → 0.059295750065 * H N < obs N row := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N h hn he
  have hcost : cost N ≤ H N / 10^149 := (cost_le N).trans h
  have hc : (1 + 2/10^10000) * cost N ≤ 3 * (H N / 10^149) := by
    apply mul_le_mul _ hcost (sum_nonneg (fun _ _ ↦ abs_nonneg _)) (by norm_num)
    have h1 : (2:ℝ) / 10^10000 ≤ 2 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    exact (add_le_add (le_refl (1:ℝ)) h1).trans (by norm_num)
  refine lt_of_lt_of_le ?_ ((sub_le_sub (le_refl (0.059295750066 * H N)) hc).trans
    (explicit_lower hn he))
  linarith only [P13.hpos (above hn)]

/-! Exact coverage, including the converse of the lower-bound inclusion. -/

theorem box_eq (hn : threshold ≤ N) : box N = Scheme53.eligible N [2,4] := by
  refine Subset.antisymm (eligible hn) ?_
  intro t ht
  obtain ⟨hh,hc⟩ := mem_filter.mp ht
  obtain ⟨hch,hs⟩ := mem_filter.mp hh
  have hl : Core53.labels (Tables.level N) t = [2,4] := (mem_filter.mp hch).2
  have pick (j : ℕ) (hj : j ∈ [2,4]) : ∃ p ∈ t, p ∈ J12a.band N j := by
    rw [← hl] at hj
    simp only [Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hj
    obtain ⟨p,hp,rfl⟩ := hj
    have pr := S06.prime hch hp
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hlow : Cut.low N ≤ p := by
      apply Nat.ceil_le.mpr
      rw [← log_le_log_iff (by positivity) (by exact_mod_cast pr.pos),log_rpow h0]
      exact (le_div_iff₀ (log_pos hN)).mp (hs p hp)
    have hcop : N.Coprime p := Nat.coprime_prod_right_iff.mp hc p hp
    exact ⟨p,hp,mem_filter.mpr ⟨mem_filter.mpr
      ⟨F18.mem_late.mpr ⟨pr,hlow,Nat.lt_ceil.mpr (S06.prime_lt hch hp)⟩,
        pr.coprime_iff_not_dvd.mp hcop.symm⟩,rfl⟩⟩
  obtain ⟨p,hpt,hp⟩ := pick 2 (by simp)
  obtain ⟨q,hqt,hq⟩ := pick 4 (by simp)
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
  change ({p,q} : Finset ℕ) = t
  apply eq_of_subset_of_card_le (insert_subset hpt (singleton_subset_iff.mpr hqt))
  rw [S06.card_choices hch,card_pair (apart24 hp hq)]
  exact le_rfl

theorem obs_eq (hn : threshold ≤ N) :
    obs N row = ∑ p ∈ J12a.band N 2, ∑ q ∈ J12a.band N 4, S14.count N (p*q) := by
  rw [Marked53.exact_obs marked_row]
  change ((1:ℤ):ℝ) * Core53.obsSum N [2,4] = _
  rw [Int.cast_one,one_mul,Scheme53.restrict,← box_eq hn,box,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject (by decide : 2 ≠ 4) N),sum_product]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
  dsimp only
  rw [modulus,prod_pair (apart24 hp hq),Prime55.count_eq]

/-- The two large prime labels can be read back from every charged modulus. -/
theorem recover (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ slice24 N) :
    Core53.labels (Tables.level N)
      (m.primeFactors.filter fun p ↦ ordinary ≤ V04.size N p) = [2,4] := by
  obtain ⟨t,ht,hd,hs⟩ := (mem_filter.mp hm).2
  have he := eligible hn ht
  have hr := T02.recover he hs
  rw [Nat.mul_div_cancel' hd] at hr
  rw [hr]
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2


/-! Both uses in the retained-row budget, with the original amplitudes. -/

open R64A15

private def hit24 (r : Row) : Bool :=
  decide (r.key = row.key ∧ r.sign = row.sign ∧ r.amp = row.amp ∧
    r.before = row.before ∧ r.price = row.price)

private theorem hit_eq {r : Row} (h : hit24 r = true) : r = row := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true h
  cases r
  simp only [row] at a b c d e ⊢
  congr

private def omit24 (f : Row → ℝ) (r : Row) := if hit24 r then 0 else f r

private def parts (coarseRow : Bool) (r : Row) :=
  if coarseRow then (if merged r then fine r else []) else [r]

private def piece (b : Bool) (f : Row → ℝ) (r : Row) := ((parts b r).map f).sum

private def copies (xs : List Row) : ℕ := (xs.filter hit24).length

private def units24 (b : Bool) (xs : List Row) : ℕ :=
  (xs.map fun r ↦ r.amp * copies (parts b r)).sum

set_option maxHeartbeats 12000000 in
private theorem coefficients (six : Bool) :
    units24 false (marked.filter (keep six)) = 11801081 ∧
    units24 true (dropped six) = 58387598 := by
  cases six <;> decide +kernel

private theorem split_sum (xs : List Row) (f : Row → ℝ) :
    (xs.map f).sum = (xs.map (omit24 f)).sum + (copies xs:ℝ)*f row := by
  induction xs with
  | nil => simp [copies]
  | cons r rs ih =>
    cases h : hit24 r
    · simp only [List.map_cons,List.sum_cons,ih,omit24,h,Bool.false_eq_true,ite_false,
        copies,List.filter_cons]
      ring
    · have h' : f r = f row := congrArg f (hit_eq h)
      simp only [List.map_cons,List.sum_cons,ih,omit24,h,ite_true,copies,List.filter_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one,h']
      ring

private theorem split_total (b : Bool) (xs : List Row) (f : Row → ℝ) :
    Book52.total (piece b f) xs = Book52.total (piece b (omit24 f)) xs +
      (units24 b xs:ℝ)*f row := by
  induction xs with
  | nil => simp [Book52.total,units24]
  | cons r rs ih =>
    change (r.amp:ℝ)*piece b f r + Book52.total (piece b f) rs =
      ((r.amp:ℝ)*piece b (omit24 f) r + Book52.total (piece b (omit24 f)) rs) +
        ((r.amp * copies (parts b r) + units24 b rs : ℕ):ℝ)*f row
    rw [ih,Nat.cast_add,Nat.cast_mul]
    rw [show piece b f r = piece b (omit24 f) r + (copies (parts b r):ℝ)*f row from
      split_sum (parts b r) f]
    ring

/-- Rows64.deficit with [2,4] omitted both directly and inside the coarse carry. -/
def rest (N : ℕ) (six : Bool) :=
  12.6792453 * ((Budget.mainPrice - Budget.toll)*H N - sift N ordinary) +
  5.3207547 * ((Budget.nextPrice - Budget.toll)*H N - sift N shifted) -
  (Book52.total (piece false (omit24 (marginAt N))) (marked.filter (keep six)) +
    Book52.total (piece true (omit24 (marginAt N))) (dropped six)) / 10^7

theorem accounting (N : ℕ) (six : Bool) :
    Rows64.deficit N six = rest N six - 7.0188679 * marginAt N row := by
  have h1 := split_total false (marked.filter (keep six)) (marginAt N)
  have h2 := split_total true (dropped six) (marginAt N)
  rw [(coefficients six).1,show piece false (marginAt N) = marginAt N by
    funext r; simp [piece,parts]] at h1
  rw [(coefficients six).2,show piece true (marginAt N) = carry N by
    funext r; by_cases h : merged r = true <;> simp [piece,parts,carry,h]] at h2
  unfold Rows64.deficit rest
  rw [h1,h2]
  push_cast
  ring

theorem balance : ∀ᶠ N : ℕ in atTop, Even N →
    -0.03051534628721 * H N < marginAt N row ∧
    ∀ six : Bool, Rows64.deficit N six < rest N six + 0.214183184513 * H N := by
  filter_upwards [main,eventually_ge_atTop threshold] with N hm hn he
  have ht : (basic row : ℝ) * (H N / Budget.den) = 0.08981109635221 * H N := by
    norm_num [basic,row,Budget.den]
    ring
  have h : -0.03051534628721 * H N < marginAt N row := by
    rw [marginAt,ht]
    linarith only [hm he]
  refine ⟨h,fun six ↦ ?_⟩
  rw [accounting]
  linarith only [h,P13.hpos (above hn)]

/-- Interface for a row obtained by traversing the marked list. -/
theorem key_lower : ∀ᶠ N : ℕ in atTop, Even N → ∀ r ∈ marked, r.key = [2,4] →
    0.059295750065 * H N < obs N r := by
  have cert : ∀ r ∈ marked, r.key = [2,4] → hit24 r = true := by decide +kernel
  filter_upwards [main] with N h he r hr hk
  rw [hit_eq (cert r hr hk)]
  exact h he

#print axioms obs_eq
#print axioms recover
#print axioms key_lower
#print axioms accounting
#print axioms balance
#print axioms explicit_lower
#print axioms main
end Article169.R66A05
