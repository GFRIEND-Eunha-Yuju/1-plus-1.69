import Close88
import A88N01
import A88N02
import A88N08
import A88N19

/-! Signed zero-side rows. Tilt the pair price against its total
exponent. All seven hits force the full complement into the band,
so the seventh hit cannot attain the same price as six small hits.
The unused part of each high-rank row remains available separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.B89N01
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u missed selected)
open C86N02 (row debit latePay)
open Unified77 (free)
open A88N02 (band hits pairs)
open private Article169.A88N02.facts Article169.A88N02.pos Article169.A88N02.axis
  Article169.A88N02.axis_lower Article169.A88N02.axis_moment
  Article169.A88N02.obs Article169.A88N02.main Article169.A88N02.err
  Article169.A88N02.seen Article169.A88N02.pair_info Article169.A88N02.range_pair
  Article169.A88N02.pair_kernel Article169.A88N02.tot2 Article169.A88N02.pair_err
  Article169.A88N02.tiny from A88N02
open private Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.free_sub
  Article169.A81N07.rad Article169.A81N07.mid_cnt from A81N07
open private Article169.BQ05.collect from Route60.Q05
open private Article169.C86N03.bound_b from C86N03
open private Article169.C86N02.rate_nn from C86N02
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ16.side_eq from Route60.Q16
local notation "X₀" => Article169.A81N07.X
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A88N02.facts
local notation "axis" => Article169.A88N02.axis
local notation "positive" => Article169.A88N02.pos
local notation "obs" => Article169.A88N02.obs
local notation "main" => Article169.A88N02.main
local notation "err" => Article169.A88N02.err
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {t : Finset ℕ}

def rate (N : ℕ) (t : Finset ℕ) := 0.05933 - 0.51*((∑ q ∈ t, size N q)-0.269)
def receipt (N p : ℕ) := ∑ t ∈ (hits N p).powersetCard 2, rate N t
def collected (N : ℕ) := ∑ p ∈ free N, receipt N p

theorem range_rate (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0 ≤ rate N t ∧ rate N t ≤ 0.05933 := by
  have h := Article169.A88N02.range_pair hn ht
  rw [(Article169.A88N02.pair_info hn ht).2.2.2] at h
  unfold rate
  constructor <;> linarith only [h.1,h.2]

theorem receipt_bounds (hn : threshold ≤ N) (p : ℕ) :
    0 ≤ receipt N p ∧ receipt N p ≤ 0.05933 * ((hits N p).card.choose 2:ℝ) := by
  have hr (t : Finset ℕ) (ht : t ∈ (hits N p).powersetCard 2) : t ∈ pairs N := by
    obtain ⟨h,h'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (filter_subset _ _),h'⟩
  refine ⟨sum_nonneg fun t ht => (range_rate hn (hr t ht)).1,?_⟩
  rw [← card_powersetCard, mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun t ht => (range_rate hn (hr t ht)).2

private theorem transpose (hn : threshold ≤ N) :
    (∑ p ∈ stage N, receipt N p) = ∑ t ∈ pairs N, rate N t * obs N (modulus t) := by
  simp only [Article169.A88N02.seen,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s:=pairs N)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,A88N02.incident_pairs hn]
  rfl

private def vertex (N p : ℕ) := (0.11360521 - 0.78501751 * size N p) * Z13.a p

private theorem diagonal (hn : threshold ≤ N) (hp : p ∈ band N) :
    vertex N p * Z13.a p ≤ (1/10^10) * Z13.a p := by
  have hl := (facts hn hp).2.2.1
  have hL := K15.huge hn
  have hlog := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (facts hn hp).1.pos)
  have ha : Z13.a p ≤ 1/10^11 := by
    unfold size at hl
    rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hl
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hl,hL])
  apply mul_le_mul_of_nonneg_right _ (positive hn hp)
  exact (mul_le_of_le_one_left (positive hn hp)
    (show 0.11360521 - 0.78501751 * size N p ≤ 1 by linarith only [hl])).trans
      (ha.trans (by norm_num))

private theorem vertex_lower (hn : threshold ≤ N) :
    0.0000256491 ≤ ∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q := by
  have hx : 0.0002590289 ≤ ∑ p ∈ band N, vertex N p := by
    simp only [vertex,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    linarith only [Article169.A88N02.axis_lower hn,Article169.A88N02.axis_moment hn]
  have hy := mul_le_mul hx (Article169.A88N02.axis_lower hn)
    (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.0002590289).trans hx)
  have hd := sum_le_sum fun p hp => diagonal hn (p:=p) hp
  rw [← mul_sum] at hd
  have eq : (∑ p ∈ band N, vertex N p) * (∑ q ∈ band N, Z13.a q) =
      (∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q) +
        ∑ p ∈ band N, vertex N p * Z13.a p := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum,sum_erase_add _ _ hp]
  linarith only [hy,hd,eq,axis hn]

private theorem price (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.22721042-0.78501751*(∑ q ∈ t, size N q) ≤
      rate N t * Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  have hl := (Article169.A88N02.range_pair hn ht).1
  have h := mul_le_mul_of_nonneg_left (Article169.A88N02.pair_kernel hn ht) (range_rate hn ht).1
  rw [(Article169.A88N02.pair_info hn ht).2.2.2] at h hl
  unfold rate at h ⊢
  linarith only [hl,h,sq_nonneg ((∑ q ∈ t, size N q)-0.28276)]

theorem stage_floor (hn : threshold ≤ N) (he : Even N) :
    0.000263208 * H N ≤ ∑ p ∈ stage N, receipt N p := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : 0.0000256491 * X₀ N ≤ ∑ t ∈ pairs N, rate N t * main false N (modulus t) := by
    refine (mul_le_mul_of_nonneg_right (vertex_lower hn) hX).trans ?_
    simp only [sum_mul,pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    have ht : ({p,q} : Finset ℕ) ∈ pairs N :=
      mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (price hn ht)
      (mul_nonneg (positive hn hp) (positive hn hq))) hX
    rw [sum_pair hne] at h
    rw [Article169.A88N02.main,Ideal53.price,div_eq_mul_one_div (T09.X N),
      Article169.A88N02.tot2 hn hp hq hne]
    unfold vertex Article169.A81N07.X at *
    linarith only [h]
  have h : (∑ t ∈ pairs N, rate N t * main false N (modulus t)) ≤
      (∑ p ∈ stage N, receipt N p) + 0.05933 * ∑ t ∈ pairs N, err false N (modulus t) := by
    rw [transpose hn,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).1
    have h0 : main false N (modulus t) ≤ obs N (modulus t) + err false N (modulus t) := by
      rw [Article169.A88N02.err,abs_sub_comm]
      exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
    refine (mul_le_mul_of_nonneg_left h0 (range_rate hn ht).1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (range_rate hn ht).2 (abs_nonneg _))
  linarith only [h,hm,Article169.A88N02.pair_err hn he,P13.hpos (above hn),
    Article169.A81N07.base_lower hn he]

#print axioms stage_floor

-- Exceptional and missed rows, as in A88N02.free_lower.
theorem free_floor (hn : threshold ≤ N) (he : Even N) :
    0.000263207 * H N ≤ collected N := by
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
    have hz := A88N02.hits_le hn p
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
      have hz := A88N02.hits_le hn p
      rw [show (hits N p).card = 2 by omega,Nat.choose_self,Nat.cast_one]
    · rw [Nat.choose_eq_zero_of_lt (show (hits N p).card < 2 by omega),Nat.cast_zero]
  have h := stage_floor hn he
  rw [← sum_sdiff hs,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  have hexc := sum_le_sum (s:=stage N \ selected N) fun p _ => (receipt_bounds hn p).2
  have hmiss := sum_le_sum (s:=missed N) fun p _ => (receipt_bounds hn p).2
  rw [← mul_sum] at hexc hmiss
  unfold missed at hsum hmiss
  unfold collected
  linarith only [h,hb,hsum,ht,hexc,hmiss,BN09.exceptional_card hn,P13.hpos (above hn)]

open private Article169.A88N02.hits_sub from A88N02

private theorem factor_floor (hn : threshold ≤ N) (hf : p ∈ free N)
    {r : ℕ} (h : r ∈ (N-p).primeFactors) : 0.105 ≤ size N r := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  by_contra! hbad
  have he : Tables.level N r = 0 := (Q01.level_zero_iff N r).mpr
    (show V04.size N r < 21/200 by linarith only [hbad])
  have hm : 0 ∈ V20.low N (N-p) := by
    rw [V20.low,List.mem_filter,Tables.marks,List.mem_insertionSort]
    exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
      (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
        Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
  have h0 : (V20.low N (N-p)).count 0 = 0 := (BN01.band_card hs (by decide : 0 < 16)).symm.trans hz
  exact (List.count_pos_iff.mpr hm).ne' h0

private theorem size_lt (hn : threshold ≤ N) (hf : p ∈ free N) :
    size N (N-p) < 1 := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hm := mem_filter.mp (mem_filter.mp hs).1
  have pp := (mem_filter.mp hm.1).2
  have hpn := mem_range.mp (mem_filter.mp hm.1).1
  have hh := Nat.sub_lt (pp.pos.trans hpn) pp.pos
  rw [size,div_lt_one (log_pos (by exact_mod_cast hm.2.1.trans hh))]
  exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hh)

theorem seven (hn : threshold ≤ N) (hf : p ∈ free N) (h7 : (hits N p).card = 7) :
    hits N p = (N-p).primeFactors := by
  have hc := Support77.clean hn hf
  have hsub := Article169.A88N02.hits_sub hn (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hmin : (∑ _ ∈ hits N p, (0.1345:ℝ)) ≤ ∑ q ∈ hits N p, size N q :=
    sum_le_sum fun _ h => (facts hn (mem_filter.mp h).1).2.2.1
  rw [sum_const,h7,nsmul_eq_mul,Nat.cast_ofNat] at hmin
  refine Subset.antisymm hsub ?_
  intro q hq
  by_contra hbad
  have h := single_le_sum (f:=size N) (fun r hr => le_trans (by norm_num : (0:ℝ) ≤ 0.105)
    (factor_floor hn hf (mem_sdiff.mp hr).1)) (mem_sdiff.mpr ⟨hq,hbad⟩)
  rw [sum_sdiff_eq_sub hsub,(BG19.clean_sizes hc).2] at h
  linarith only [h,hmin,size_lt hn hf,factor_floor hn hf hq]

private theorem seven_cap (hn : threshold ≤ N) (hf : p ∈ free N) (h7 : (hits N p).card = 7) :
    receipt N p ≤ 1.066921 := by
  have h := Article169.BQ05.collect (hits N p)
    (fun q _ => 0.51 * size N q - 0.09826) (fun t => -rate N t)
    (by intro q _ r _ hne; rw [rate,sum_pair hne]; exact le_of_eq (by ring))
  rw [sum_neg_distrib] at h
  have eq : (∑ q ∈ hits N p, ∑ _ ∈ (hits N p).erase q, (0.51*size N q - 0.09826)) =
      6 * (0.51 * (∑ q ∈ hits N p, size N q) - 0.09826 * 7) := by
    rw [show (0.09826:ℝ)*7 = ∑ _ ∈ hits N p, (0.09826:ℝ) by rw [sum_const,h7,nsmul_eq_mul]; norm_num,
      mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_const,card_erase_of_mem hq,h7,nsmul_eq_mul]
    norm_num
  rw [eq,seven hn hf h7,(BG19.clean_sizes (Support77.clean hn hf)).2] at h
  rw [receipt,seven hn hf h7]
  linarith only [h,Band59.cut hn (Support77.clean hn hf)]

theorem receipt_cap (hn : threshold ≤ N) (hf : p ∈ free N) (hu : 1 ≤ u N p) :
    receipt N p ≤ 0.178 * ((u N p:ℝ)-1) := by
  have h := A88N02.hits_le hn p
  have hb := A88N02.med_cap hn hf
  have hu' : (1:ℝ) ≤ u N p := by exact_mod_cast hu
  by_cases h7 : (hits N p).card = 7
  · rw [show u N p = 7 by omega]
    push_cast
    linarith only [seven_cap hn hf h7]
  have hh : (hits N p).card ≤ 6 := by omega
  have hc := (receipt_bounds hn p).2
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  interval_cases (hits N p).card <;> norm_num [Nat.choose] at hc <;> norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at h' <;> linarith only [hu',hc,h']

#print axioms free_floor
#print axioms receipt_cap

/- The part of the stage with no side mark has a simple signed
identity in every rank. No positivity test and no medium hit is
needed for the rank term. -/
def high (N : ℕ) := (free N).filter fun p =>
  Base60.b N p = 0 ∧ 4 ≤ (N-p).primeFactorsList.length
def dark (N : ℕ) := (high N).filter fun p => u N p = 0
def excess (N p : ℕ) := ∑ q ∈ (N-p).primeFactors, max (size N q - 0.2945) 0
def base (N p : ℕ) :=
  0.2945 * (((N-p).primeFactorsList.length:ℝ)-4) + (1-size N (N-p)) + excess N p
def rankReturn (N : ℕ) := ∑ p ∈ high N, (base N p + debit N p - receipt N p)
def darkReturn (N : ℕ) := ∑ p ∈ dark N, base N p
def weight (N p : ℕ) := 0.178 * max ((u N p:ℝ)-1) 0 - receipt N p
def unused (N : ℕ) := ∑ p ∈ free N, weight N p
def bonus (N : ℕ) := darkReturn N + unused N + A88N02.markedLate N + 0.178*A88N02.mixedPairs N

theorem high_identity (hn : threshold ≤ N) (hf : p ∈ free N) (hb : Base60.b N p = 0) :
    -row N p = base N p + debit N p := by
  have hc := Support77.clean hn hf
  obtain ⟨n,hsize⟩ := BG19.clean_sizes hc
  have hoff : Base60.off N p = ∅ :=
    card_eq_zero.mp ((BQ01.card (mem_inter.mp hc).1).symm.trans hb)
  have he : Exact78.raw N p = Base57.score N p := by
    rw [Exact78.raw,Article169.A79N07.off_pay,hoff,sum_empty,add_zero]
  have hq : Base57.cost N p =
      0.2945*((N-p).primeFactorsList.length:ℝ) - size N (N-p) + excess N p := by
    rw [← n,← hsize,mul_comm,← nsmul_eq_mul,← sum_const,excess,
      ← sum_sub_distrib,← sum_add_distrib,Base57.cost]
    refine sum_congr rfl fun q _ => ?_
    change max 0 (0.2945-size N q) = _
    rw [max_def,max_def]
    split_ifs <;> linarith
  have h := C86N02.raw_split hn hf
  rw [he,Base57.score,hq] at h
  have hs := Article169.BQ16.side_eq (mem_inter.mp hc).1
  have ht : countAt N p 2 = 0 := by omega
  norm_num [row,base,hb,ht,Nat.choose]
  linarith only [h]

private theorem late_nn (N p : ℕ) : 0 ≤ latePay N p :=
  sum_nonneg fun q _ => BG01.pay_nonneg N q

private theorem debit_zero (hn : threshold ≤ N) (hu : u N p = 0) : debit N p = 0 := by
  have hm : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [debit,card_eq_zero.mp (hm.trans hu),sum_empty]

private theorem receipt_zero (hn : threshold ≤ N) (hu : u N p = 0) : receipt N p = 0 := by
  obtain ⟨hl,hh⟩ := receipt_bounds hn p
  rw [Nat.choose_eq_zero_of_lt (show (hits N p).card < 2 by
    have h := A88N02.hits_le hn p; omega),Nat.cast_zero,mul_zero] at hh
  exact le_antisymm hh hl

theorem weight_nn (hn : threshold ≤ N) (hf : p ∈ free N) : 0 ≤ weight N p := by
  unfold weight
  by_cases hu : u N p = 0
  · rw [receipt_zero hn hu,sub_zero]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  exact sub_nonneg.mpr ((receipt_cap hn hf (by omega)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))

theorem high_floor (hn : threshold ≤ N) (hp : p ∈ high N) :
    0.2945 * (((N-p).primeFactorsList.length:ℝ)-4) + excess N p < base N p ∧
    0 ≤ base N p := by
  obtain ⟨hf,_,h4⟩ := mem_filter.mp hp
  have hr : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast h4
  have ht : 0 ≤ excess N p := sum_nonneg fun _ _ => le_max_right _ _
  unfold base
  constructor <;> linarith only [size_lt hn hf,hr,ht]

private theorem high_eq (hn : threshold ≤ N) (hp : p ∈ high N) :
    base N p + debit N p - receipt N p =
      (if u N p = 0 then base N p else 0) + weight N p +
        (if 1 ≤ u N p then latePay N p else 0) := by
  obtain ⟨hf,hb,_⟩ := mem_filter.mp hp
  by_cases h : u N p = 0
  · rw [debit_zero hn h]
    simp [weight,h,sub_eq_add_neg]
  have ht : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
  have hx := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have h' := high_identity hn hf hb
  norm_num [row,hb,show countAt N p 2 = 0 by omega,Nat.choose] at h'
  rw [weight,max_eq_left (sub_nonneg.mpr ht),ite_eq_right h,ite_eq_left (show 1 ≤ u N p by omega)]
  linarith only [h']

theorem rank_nn (hn : threshold ≤ N) : 0 ≤ rankReturn N := by
  refine sum_nonneg fun p hp => ?_
  rw [high_eq hn hp]
  exact add_nonneg (add_nonneg (ite_nonneg (high_floor hn hp).2 le_rfl)
    (weight_nn hn (mem_filter.mp hp).1)) (ite_nonneg (late_nn N p) le_rfl)

#print axioms high_identity
#print axioms rank_nn

private theorem dark_sub (N : ℕ) : dark N ⊆ free N :=
  Subset.trans (filter_subset _ _) (filter_subset _ _)

theorem dark_floor (hn : threshold ≤ N) :
    0.2945 * (∑ p ∈ dark N, (((N-p).primeFactorsList.length - 4:ℕ):ℝ)) +
      ∑ p ∈ dark N, excess N p ≤ darkReturn N := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hh := (mem_filter.mp hp).1
  rw [Nat.cast_sub (mem_filter.mp hh).2.2,Nat.cast_ofNat]
  exact (high_floor hn hh).1.le

theorem bonus_ge (hn : threshold ≤ N) :
    darkReturn N ≤ rankReturn N ∧ rankReturn N ≤ bonus N := by
  have eh : rankReturn N = darkReturn N + (∑ p ∈ high N, weight N p) +
      ∑ p ∈ high N with 1 ≤ u N p, latePay N p := by
    rw [rankReturn,darkReturn,dark,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ hp => high_eq hn hp
  have hi : high N ⊆ free N := filter_subset _ _
  have hw := sum_le_sum_of_subset_of_nonneg (f:=weight N) hi (fun _ h _ => weight_nn hn h)
  have hl := sum_le_sum_of_subset_of_nonneg (f:=latePay N)
    (filter_subset_filter (fun p => 1 ≤ u N p) hi) (fun _ _ _ => late_nn N _)
  have hnw : 0 ≤ ∑ p ∈ high N, weight N p := sum_nonneg fun _ h => weight_nn hn (hi h)
  have hnl : 0 ≤ ∑ p ∈ high N with 1 ≤ u N p, latePay N p := sum_nonneg fun _ _ => late_nn N _
  have hnp : 0 ≤ A88N02.mixedPairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold bonus unused A88N02.markedLate
  constructor <;> linarith only [hw,hl,hnw,hnl,hnp,eh]

private theorem row_earned (hn : threshold ≤ N) (hf : p ∈ free N) :
    receipt N p + (if p ∈ dark N then base N p else 0) + weight N p +
      (if 1 ≤ u N p then latePay N p else 0) +
      0.178 * (if 1 ≤ u N p then (((Base60.b N p).choose 2):ℝ) else 0) ≤ max 0 (-row N p) := by
  by_cases hu : 1 ≤ u N p
  · have h0 : p ∉ dark N := fun h => by have := (mem_filter.mp h).2; omega
    have h1 : (1:ℝ) ≤ u N p := by exact_mod_cast hu
    rw [ite_eq_right h0,weight,max_eq_left (sub_nonneg.mpr h1),ite_eq_left hu,ite_eq_left hu]
    refine le_trans ?_ (le_max_right _ _)
    unfold row
    linarith only [Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  have h0 : u N p = 0 := by omega
  by_cases hd : p ∈ dark N
  · obtain ⟨_,hb,_⟩ := mem_filter.mp (mem_filter.mp hd).1
    rw [ite_eq_left hd,ite_eq_right hu,ite_eq_right hu,high_identity hn hf hb,debit_zero hn h0]
    refine le_trans ?_ (le_max_right _ _)
    norm_num [weight,h0]
  rw [ite_eq_right hd,ite_eq_right hu,ite_eq_right hu]
  refine le_trans ?_ (le_max_left _ _)
  norm_num [weight,h0]

theorem negative_floor (hn : threshold ≤ N) (he : Even N) :
    0.000263207 * H N + bonus N ≤ A88N02.negative N := by
  have h := sum_le_sum (s:=free N) fun p hp => row_earned hn hp
  have hs : (free N).filter (· ∈ dark N) = dark N := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr (dark_sub N)]
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hs] at h
  change collected N + darkReturn N + unused N + A88N02.markedLate N +
    0.178*A88N02.mixedPairs N ≤ A88N02.negative N at h
  unfold bonus
  linarith only [h,free_floor hn he]

#print axioms dark_floor
#print axioms bonus_ge
#print axioms negative_floor

open private Article169.A81N07.facts from A81N07

private theorem debit_floor (hn : threshold ≤ N) (p : ℕ) :
    0.018 * u N p ≤ debit N p := by
  have hm : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [debit,← hm,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  unfold C86N02.rate
  linarith only [(Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1]

private theorem nonfull (hn : threshold ≤ N) (hf : p ∈ free N)
    (hk : (N-p).primeFactorsList.length ≤ 6) :
    (hits N p).card < (N-p).primeFactorsList.length := by
  have hc := Support77.clean hn hf
  obtain ⟨he,hs⟩ := BG19.clean_sizes hc
  have hp := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hsub := Article169.A88N02.hits_sub hn hp
  by_contra! h
  have hh := eq_of_subset_of_card_le hsub (he.le.trans h)
  have hh' : (∑ q ∈ hits N p, size N q) ≤ ∑ _ ∈ hits N p, (0.1485:ℝ) :=
    sum_le_sum fun q hq => (facts hn (mem_filter.mp hq).1).2.2.2.le
  rw [hh,hs,sum_const,nsmul_eq_mul,he] at hh'
  linarith only [hh',Band59.cut hn hc,show ((N-p).primeFactorsList.length:ℝ) ≤ 6 by exact_mod_cast hk]

def minimum (N p : ℕ) : ℝ :=
  if u N p = 0 then 0.2945 * (((N-p).primeFactorsList.length:ℝ) - 4) + excess N p
  else if (N-p).primeFactorsList.length = 4 then 0.018
  else if (N-p).primeFactorsList.length = 5 then 0.17801
  else if (N-p).primeFactorsList.length = 6 then 0.1187
  else 0.001079

private theorem numerical {v w : ℝ} {k j : ℕ}
    (hk : 4 ≤ k) (hj : j ≤ 6) (hl : k ≤ 6 → j < k)
    (hw : w ≤ 0.05933 * (j.choose 2:ℝ))
    (h1 : 0.2945 * ((k:ℝ)-4) + 0.018 ≤ v)
    (h2 : 0.2945 * ((k:ℝ)-4) + 0.018 * j ≤ v)
    (h3 : 0.178 * ((j:ℝ)-1) ≤ v) :
    (if k = 4 then (0.018:ℝ) else if k = 5 then 0.17801 else if k = 6 then 0.1187 else 0.001079)
      ≤ v - w := by
  by_cases ha : k ≤ 6
  · have := hl ha
    interval_cases k <;> interval_cases j <;> first
      | omega
      | norm_num [Nat.choose] at hw h1 h2 h3 ⊢; linarith only [hw,h1,h2,h3]
  have h7 : (7:ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  rw [ite_eq_right (by omega : k ≠ 4),ite_eq_right (by omega : k ≠ 5),ite_eq_right (by omega : k ≠ 6)]
  interval_cases j <;> norm_num [Nat.choose] at hw h2 <;> linarith only [hw,h2,h7]

theorem rank_point (hn : threshold ≤ N) (hp : p ∈ high N) :
    minimum N p ≤ base N p + debit N p - receipt N p := by
  obtain ⟨hf,hb,hk⟩ := mem_filter.mp hp
  obtain ⟨hf',_⟩ := high_floor hn hp
  unfold minimum
  split
  · rename_i hu
    rw [debit_zero hn hu,receipt_zero hn hu,add_zero,sub_zero]
    exact hf'.le
  rename_i hu
  have h0 : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
  have hd := debit_floor hn p
  have hs := A88N02.hits_le hn p
  have hcast : ((hits N p).card:ℝ) ≤ u N p := by exact_mod_cast hs
  have hx : 0 ≤ excess N p := sum_nonneg fun _ _ => le_max_right _ _
  have h3 : 0.178 * ((u N p:ℝ)-1) ≤ base N p + debit N p := by
    rw [← high_identity hn hf hb]
    unfold row
    linarith only [late_nn N p,Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  by_cases h7 : (hits N p).card = 7
  · have h := nonfull hn hf
    have ht : 6 < (N-p).primeFactorsList.length := by omega
    rw [ite_eq_right (by omega : (N-p).primeFactorsList.length ≠ 4),
      ite_eq_right (by omega : (N-p).primeFactorsList.length ≠ 5),
      ite_eq_right (by omega : (N-p).primeFactorsList.length ≠ 6)]
    have h7' : (7:ℝ) ≤ u N p := by exact_mod_cast (show 7 ≤ u N p by omega)
    linarith only [seven_cap hn hf h7,h3,h7']
  have hm := A88N02.med_cap hn hf
  exact numerical hk (by omega) (nonfull hn hf) (receipt_bounds hn p).2
    (by linarith only [h0,hd,hf',hx]) (by linarith only [hcast,hd,hf',hx])
    (by linarith only [hcast,h3])

def guaranteed (N : ℕ) := ∑ p ∈ high N, minimum N p

theorem rank_floor (hn : threshold ≤ N) : guaranteed N ≤ rankReturn N :=
  sum_le_sum fun _ hp => rank_point hn hp

#print axioms rank_floor

/- In the purely zero-side sum nothing is charged separately for
the medium pairs. This version keeps the entire rank contribution. -/
def fullRank (N : ℕ) := ∑ p ∈ high N, (base N p + debit N p)
def geometry (N p : ℕ) :=
  0.2945 * (((N-p).primeFactorsList.length-4:ℕ):ℝ) + excess N p + 0.018 * u N p

theorem full_floor (hn : threshold ≤ N) :
    (∑ p ∈ high N, geometry N p) ≤ fullRank N := by
  refine sum_le_sum fun p hp => ?_
  rw [geometry,Nat.cast_sub (mem_filter.mp hp).2.2,Nat.cast_ofNat]
  exact add_le_add (high_floor hn hp).1.le (debit_floor hn p)

private theorem zero_eq (hn : threshold ≤ N) (hp : p ∈ A88N08.zeros N) :
    row N p = A88N08.value N p ∧ A85N11.adjusted N p = row N p + debit N p := by
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  have h := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [A85N11.adjusted_eq hf hn,C86N02.raw_split hn hf]
  norm_num [row,A88N08.value,A81N07.hits,hb,show countAt N p 2 = 0 by omega,Nat.choose]

theorem reserve_rank (hn : threshold ≤ N) : fullRank N ≤ A88N08.reserve N := by
  have hs : high N ⊆ A88N08.zeros N := by
    intro p hp
    obtain ⟨h,b,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,b⟩
  have hnn (i : ℕ) : 0 ≤ A88N08.reserveAt N i := by
    unfold A88N08.reserveAt
    split
    · exact le_max_right _ _
    rename_i h
    have hu : (1:ℝ) ≤ u N i := by exact_mod_cast (show 1 ≤ u N i by omega)
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) (late_nn _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=A88N08.reserveAt N) hs
    (fun i _ _ => hnn i))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hf,hb,_⟩ := mem_filter.mp hp
  have hh := high_identity hn hf hb
  have hrow := A88N08.signed_row hn (hs hp)
  have hv : p ∉ C86N01.blank N := by
    intro h
    have ht := (mem_filter.mp h).1
    have h0 := (mem_filter.mp (mem_filter.mp ht).1).2
    linarith only [h0,hh,(zero_eq hn (hs hp)).2,(high_floor hn hp).2]
  rw [ite_eq_right hv] at hrow
  linarith only [hrow,hh,(zero_eq hn (hs hp)).2]

theorem signed_zero (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ A88N08.zeros N, row N p) + fullRank N ≤ 0.4625138978 * H N := by
  have eq := sum_congr (s₁:=A88N08.zeros N) rfl fun p hp => (zero_eq hn hp).1
  have hu : A88N08.clear N ≤ 0.4625138978 * H N := A88N11.bare hn he
  linarith only [eq,A88N08.zero_cancel hn,reserve_rank hn,hu]

theorem raw_zero (hn : threshold ≤ N) (he : Even N) :
    C86N08.zeroBill N + fullRank N + A88N08.unused N ≤ 0.5456538978 * H N := by
  have hu : A88N08.clear N ≤ 0.4625138978 * H N := A88N11.bare hn he
  linarith only [hu,reserve_rank hn,A88N08.zero_price hn he]

/- For the panel charge each pair at most once. The remaining credits
below are common to the two side classes and must not be applied twice. -/
def rest (N : ℕ) := A88N19.exterior N + A88N14.reserve N +
  0.178 * A79N13.anchorErr N + 0.00006244271969 * (H N / log N)

theorem rest_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rest N := by
  have hd : 0 ≤ ∑ p ∈ stage N \ free N, debit N p :=
    sum_nonneg fun p _ => le_trans (by positivity) (debit_floor hn p)
  unfold rest A88N19.exterior
  linarith only [hd,A78N17.plus_nonneg N,A88N14.reserve_nn hn he,A79N13.anchorErr_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.00045271635175 * H N + bonus N + rest N < Panel87.credit N := by
  rw [Panel87.credit,A88N02.credit_identity hn,rest]
  linarith only [negative_floor hn he,A88N19.outside_floor hn he,A88N14.credit hn]

def switchExtra (N : ℕ) := max 0 (A88N01.rebate N - 0.000328971 * H N)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (A88N01.zero N) - Panel87.credit N + bonus N + rest N + switchExtra N <
      0.39704848364825 * H N := by
  have h : Cut87.bill N (A88N01.zero N) ≤ 0.3975012 * H N := A88N10.zero_bill hn he
  unfold switchExtra
  rw [add_max]
  exact max_lt (by linarith only [h,credit_floor hn he])
    (by linarith only [A88N01.paid hn he,credit_floor hn he])

theorem zero_net (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (A88N01.zero N) - Panel87.credit N + rankReturn N <
      0.39704848364825 * H N := by
  have hs : 0 ≤ switchExtra N := le_max_left _ _
  linarith only [joint hn he,rest_nn hn he,hs,(bonus_ge hn).2]

def side (N : ℕ) := (Reduce88.survivor N).filter fun p => Base60.b N p ≠ 0

theorem residual (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + bonus N + rest N + switchExtra N +
      A88N14.unusedError N < Cut87.bill N (side N) + 0.39704848364825 * H N := by
  have hs : (Reduce88.survivor N).filter (fun p => Base60.b N p = 0) ⊆ A88N01.zero N := by
    intro p hp
    obtain ⟨hu,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1,hb⟩
  have hf := sum_le_sum_of_subset_of_nonneg (f:=A85N11.adjusted N) hs
    (fun p hp _ => (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le)
  have hsplit : Cut87.bill N (Reduce88.survivor N) ≤
      Cut87.bill N (A88N01.zero N) + Cut87.bill N (side N) := by
    unfold Cut87.bill side
    rw [← sum_filter_add_sum_filter_not (Reduce88.survivor N) (fun p => Base60.b N p = 0)]
    exact add_le_add hf le_rfl
  unfold Bill88.net Bill88.reserve
  linarith only [joint hn he,hsplit]

#print axioms full_floor
#print axioms signed_zero
#print axioms raw_zero
#print axioms credit_floor
#print axioms joint
#print axioms zero_net
#print axioms residual
end Article169.B89N01
