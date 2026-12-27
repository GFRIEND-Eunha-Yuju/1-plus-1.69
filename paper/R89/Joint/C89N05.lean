import Close88
import A88N05
import A86N05

/-!
R89. Balanced prime products with prime complement.

* `region_card` transfers A86N05.band_count to the strict power cutoff.
* `survivors_bound` counts both orders via A88N05.switch_pairs_rough.
* `badPairs_bound` counts each pair once and includes squares.
* `outputs_card_eq` identifies that count with the distinct prime complements.

The logarithmic bounds apply on [0.41175, 0.5]. The window versions on
[0.48, 0.5] use only rational operations on the cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.C89N05
open Finset Real
open A88N05 (abovePrimes region Rough survivors outputs)
open A76N09 (z)
variable {N : ℕ} {a : ℝ}

/-- Canonical order, with the square case retained. -/
def badPairs (N : ℕ) (a : ℝ) : Finset (ℕ × ℕ) :=
  (survivors (abovePrimes N a) (abovePrimes N a) N).filter fun x => x.1 ≤ x.2

/-- A weak lower cutoff followed by a strict step suffices. In particular
one may take a = 1/3 when the next prime t is strictly larger than s. -/
theorem mem_abovePrimes_of_lt {s t : ℕ} (ht : t.Prime) (hu : t ≤ N)
    (hs : (N:ℝ)^a ≤ (s:ℝ)) (hst : s < t) : t ∈ abovePrimes N a :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),ht,
    hs.trans_lt (Nat.cast_lt.mpr hst)⟩

/-- For a sorted prime pair the strict power cutoff only needs to be
checked at the smaller factor. -/
theorem mem_badPairs {p q : ℕ} :
    (p,q) ∈ badPairs N a ↔
      p.Prime ∧ q.Prime ∧ (N:ℝ)^a < (p:ℝ) ∧ p ≤ q ∧ p*q ≤ N ∧ (N-p*q).Prime := by
  constructor
  · intro h
    obtain ⟨hs,hle⟩ := mem_filter.mp h
    obtain ⟨hr,pr⟩ := mem_filter.mp hs
    obtain ⟨hpq,hm⟩ := mem_filter.mp hr
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨_,pp,hp'⟩ := mem_filter.mp hp
    exact ⟨pp,(mem_filter.mp hq).2.1,hp',hle,hm,pr⟩
  rintro ⟨hp,hq,hlo,hle,hm,pr⟩
  have hu : q ≤ N := (Nat.le_mul_of_pos_left _ hp.pos).trans hm
  have hq' : q ∈ abovePrimes N a :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),hq,
      hlo.trans_le (Nat.cast_le.mpr hle)⟩
  have hp' : p ∈ abovePrimes N a :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hu)),hp,hlo⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp',hq'⟩,hm⟩,
    pr⟩,hle⟩

private lemma one_lt_cast (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (above hn)

/-- The strict power cutoff translates to a strict logarithmic cutoff.
The product condition and primality force both coordinates below N,
even though abovePrimes alone allows N. -/
theorem region_eq_band (hn : threshold ≤ N) (ha : 0.41175 ≤ a) :
    region (abovePrimes N a) (abovePrimes N a) N = A86N05.band N a := by
  have hN := zero_lt_one.trans (one_lt_cast hn)
  have hL := log_pos (one_lt_cast hn)
  have cut {p : ℕ} (hp : p.Prime) : (N:ℝ)^a < (p:ℝ) ↔ a < z N p := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hp.pos),
      log_rpow hN, A76N09.z, lt_div_iff₀ hL]
  have lift {p q : ℕ} (hp : p ∈ abovePrimes N a) (hq : q ∈ abovePrimes N a)
      (h : p*q ≤ N) : p ∈ OffDiagonal.outer N ∧ a < z N p := by
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hp
    have hu : p < N := lt_of_lt_of_le
      (by simpa only [mul_one] using
        Nat.mul_lt_mul_of_pos_left (mem_filter.mp hq).2.1.one_lt pr.pos) h
    have hz := (cut pr).mp hl
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu,pr⟩,
      (lt_div_iff₀ hL).mp (ha.trans_lt hz)⟩,hz⟩
  have lower {p : ℕ} (hp : p ∈ OffDiagonal.outer N) (hl : a < z N p) :
      p ∈ abovePrimes N a := by
    obtain ⟨hu,pr⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hu)),
      pr,(cut pr).mpr hl⟩
  ext ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨hpq,hm⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hp',hz⟩ := lift hp hq hm
    obtain ⟨hq',hz'⟩ := lift hq hp ((Nat.mul_comm q p).trans_le hm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp',hq'⟩,hm⟩,hz,hz'⟩
  intro h
  obtain ⟨h,hp',hq'⟩ := mem_filter.mp h
  obtain ⟨hpq,hm⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨lower hp hp',lower hq hq'⟩,hm⟩

theorem region_card (hn : threshold ≤ N) (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((region (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      (2 * log ((1-a)/a) + 90 / log N) * ((N:ℝ) / log N) := by
  rw [region_eq_band hn ha]
  exact A86N05.band_count hn (by linarith only [ha]) hb

theorem rough_above (hn : threshold ≤ N) (ha : 0.166633 ≤ a) :
    Rough (abovePrimes N a) N := by
  intro m hm
  obtain ⟨_,pr,h⟩ := mem_filter.mp hm
  refine ⟨pr.one_lt,?_⟩
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp hd]
  exact (rpow_le_rpow_of_exponent_le (one_lt_cast hn).le ha).trans h.le

/-- Transfer a volume estimate to the count with labels, including collisions. -/
theorem survivors_of_volume (hn : threshold ≤ N) (he : Even N) (ha : 0.166633 ≤ a)
    {c : ℝ} (hv : ((region (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      c * ((N:ℝ) / log N)) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      (8.001617522 * c + 1/10^99) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (one_lt_cast hn)
  refine (A88N05.switch_pairs_rough _ _ hn he (rough_above hn ha)
    (A88N05.band_above hn ha)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8.001617522 * CN N / log N))
    (le_refl (H N / 10^99))).trans_eq ?_
  unfold H
  ring

theorem survivors_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      (8.001617522 * (2 * log ((1-a)/a) + 90 / log N) + 1/10^99) * H N :=
  survivors_of_volume hn he (by linarith only [ha]) (region_card hn ha hb)

/-- At the closed endpoint a = 1/2 the strict support is already empty. -/
theorem region_empty (hn : threshold ≤ N) (ha : 0.5 ≤ a) :
    region (abovePrimes N a) (abovePrimes N a) N = ∅ := by
  have hN := one_lt_cast hn
  have big {p : ℕ} (hp : p ∈ abovePrimes N a) : √(N:ℝ) < (p:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (rpow_le_rpow_of_exponent_le hN.le
      (show (1/2:ℝ) ≤ a by linarith only [ha])).trans_lt (mem_filter.mp hp).2.2
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,q⟩ h
  obtain ⟨hpq,hm⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have hu : (p:ℝ)*q ≤ N := by exact_mod_cast (show p*q ≤ N from hm)
  have hlt := mul_lt_mul_of_pos_left (big hq) (Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos)
  have lt := (mul_le_mul_of_nonneg_right (big hp).le (Real.sqrt_nonneg _)).trans_lt hlt
  rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at lt
  exact hu.not_gt lt

/-- A polynomial upper bound with a uniform finite-N error.
The variable d = 1/2 - a ranges from 0 to 1/50. -/
def volumeBound (a : ℝ) : ℝ :=
  8 * (0.5-a) + (32/3) * (0.5-a)^3 + 25.81 * (0.5-a)^5 + 1/10^200

private theorem log_window {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.04) :
    2 * log ((1+x)/(1-x)) ≤ 4*x + (4/3)*x^3 + 0.80644*x^5 := by
  have hx2 : x^2 ≤ 0.0016 := by
    calc
      x^2 ≤ (0.04:ℝ)^2 := pow_le_pow_left₀ hx hu _
      _ = _ := by norm_num
  have hr : x^7 / (1-x^2) ≤ 0.00161*x^5 := by
    apply (div_le_iff₀ (by linarith only [hx2] : 0 < 1-x^2)).mpr
    have h : x^2 ≤ 0.00161 * (1-x^2) := by linarith only [hx2]
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx 5)]
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le (x := x)
    (by rw [abs_of_nonneg hx]; linarith only [hu]) 3)).2
  rw [abs_of_nonneg hx] at h
  norm_num [sum_range_succ] at h
  linarith only [h,hr]

theorem coefficient_window (hn : threshold ≤ N) (ha : 0.48 ≤ a) (hb : a ≤ 0.5) :
    2 * log ((1-a)/a) + 90 / log N ≤ volumeBound a := by
  have hL := log_pos (one_lt_cast hn)
  have he : 90 / log N ≤ 1/10^200 :=
    (div_le_iff₀ hL).mpr (by linarith only [K15.huge hn])
  have hl := log_window (x:=1-2*a) (by linarith only [hb]) (by linarith only [ha])
  have eq : (1+(1-2*a))/(1-(1-2*a)) = (1-a)/a := by
    rw [show 1+(1-2*a) = 2*(1-a) by ring, show 1-(1-2*a) = 2*a by ring,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [eq] at hl
  unfold volumeBound
  linarith only [hl,he,pow_nonneg (sub_nonneg.mpr hb) 5]

theorem region_card_window (hn : threshold ≤ N) (ha : 0.48 ≤ a) (hb : a ≤ 0.5) :
    ((region (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      volumeBound a * ((N:ℝ) / log N) := by
  have hL := log_pos (one_lt_cast hn)
  exact (region_card hn (by linarith only [ha]) hb).trans
    (mul_le_mul_of_nonneg_right (coefficient_window hn ha hb) (by positivity))

theorem survivors_window (hn : threshold ≤ N) (he : Even N)
    (ha : 0.48 ≤ a) (hb : a ≤ 0.5) :
    ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      (8.001617522 * volumeBound a + 1/10^99) * H N :=
  survivors_of_volume hn he (by linarith only [ha]) (region_card_window hn ha hb)

theorem region_card_049_sharp (hn : threshold ≤ N) :
    ((region (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.08001067 * ((N:ℝ) / log N) := by
  have hL := log_pos (one_lt_cast hn)
  exact (region_card_window hn (by norm_num : (0.48:ℝ) ≤ 0.49) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [volumeBound]) (by positivity))

theorem region_card_049 (hn : threshold ≤ N) :
    ((region (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.081 * N / log N := by
  have hL := log_pos (one_lt_cast hn)
  rw [mul_div_assoc]
  exact (region_card_049_sharp hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem survivors_049_sharp (hn : threshold ≤ N) (he : Even N) :
    ((survivors (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.640215 * H N :=
  (survivors_of_volume hn he (by norm_num) (region_card_049_sharp hn)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem survivors_049 (hn : threshold ≤ N) (he : Even N) :
    ((survivors (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.65 * H N :=
  (survivors_049_sharp hn he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- The prime complement and the product constraint are symmetric. -/
theorem swap_mem {x : ℕ × ℕ}
    (hx : x ∈ survivors (abovePrimes N a) (abovePrimes N a) N) :
    x.swap ∈ survivors (abovePrimes N a) (abovePrimes N a) N := by
  obtain ⟨hr,pr⟩ := mem_filter.mp hx
  obtain ⟨hp,hm⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,
    (Nat.mul_comm x.2 x.1).trans_le hm⟩,?_⟩
  change (N - x.2*x.1).Prime
  rw [Nat.mul_comm]
  exact pr

/-- Two orders for distinct factors, with at most floor(sqrt N) fixed points. -/
theorem twice_badPairs (N : ℕ) (a : ℝ) :
    2 * (badPairs N a).card ≤
      (survivors (abovePrimes N a) (abovePrimes N a) N).card + Nat.sqrt N := by
  let T := badPairs N a
  let U := T.image Prod.swap
  let S := survivors (abovePrimes N a) (abovePrimes N a) N
  have hu : T ∪ U ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact swap_mem (mem_filter.mp hy).1
  have eq {x : ℕ × ℕ} (hx : x ∈ T ∩ U) : x.1 = x.2 := by
    obtain ⟨h,h'⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
    exact le_antisymm (mem_filter.mp h).2 (mem_filter.mp hy).2
  have hd : (T ∩ U).card ≤ (Icc 1 (Nat.sqrt N)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have h := (mem_filter.mp (mem_filter.mp (mem_inter.mp hx).1).1).1
      obtain ⟨hprod,hm⟩ := mem_filter.mp h
      have hp := (mem_filter.mp (mem_product.mp hprod).1).2.1
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt.mpr (by rw [← eq hx] at hm; exact hm)⟩
    intro x hx y hy h
    exact Prod.ext h ((eq hx).symm.trans (h.trans (eq hy)))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hd
  have ht := (card_union_add_card_inter T U).symm.trans_le
    (Nat.add_le_add (card_le_card hu) hd)
  have he : U.card = T.card := card_image_of_injective _ Prod.swap_injective
  rw [he,← two_mul] at ht
  exact ht

theorem badPairs_of_survivors (hn : threshold ≤ N) {c : ℝ}
    (hs : ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤ c * H N) :
    ((badPairs N a).card : ℝ) ≤ ((c + 1/10^100)/2) * H N := by
  have hsqrt : (Nat.sqrt N:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow (one_lt_cast hn).le (by norm_num : (0:ℝ) ≤ 1/4))).trans
        (X06.sqrt_mul_quarter hn)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (twice_badPairs N a)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at ht
  linarith only [ht,hs,hsqrt]

theorem badPairs_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((badPairs N a).card : ℝ) ≤
      ((8.001617522 * (2 * log ((1-a)/a) + 90 / log N) + 1/10^99 + 1/10^100)/2) *
        H N :=
  badPairs_of_survivors hn (survivors_bound hn he ha hb)

theorem badPairs_window (hn : threshold ≤ N) (he : Even N)
    (ha : 0.48 ≤ a) (hb : a ≤ 0.5) :
    ((badPairs N a).card : ℝ) ≤
      ((8.001617522 * volumeBound a + 1/10^99 + 1/10^100)/2) * H N :=
  badPairs_of_survivors hn (survivors_window hn he ha hb)

theorem badPairs_049_sharp (hn : threshold ≤ N) (he : Even N) :
    ((badPairs N 0.49).card : ℝ) ≤ 0.320108 * H N :=
  (badPairs_of_survivors hn (survivors_049_sharp hn he)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem badPairs_049 (hn : threshold ≤ N) (he : Even N) :
    ((badPairs N 0.49).card : ℝ) ≤ 0.325 * H N :=
  (badPairs_049_sharp hn he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Sorting the factors does not lose any prime complement. -/
theorem outputs_eq_image (N : ℕ) (a : ℝ) :
    outputs (abovePrimes N a) (abovePrimes N a) N =
      (badPairs N a).image (C86N05.rem N) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hs : x ∈ survivors (abovePrimes N a) (abovePrimes N a) N :=
      mem_filter.mpr ⟨hx,pr⟩
    rcases le_total x.1 x.2 with he|he
    · exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hs,he⟩,rfl⟩
    exact mem_image.mpr ⟨x.swap,mem_filter.mpr ⟨swap_mem hs,he⟩,by
      change N - x.2*x.1 = N - x.1*x.2
      rw [Nat.mul_comm]⟩
  intro hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,pr⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hr,rfl⟩,pr⟩

/-- Sorting gives one representation for each output, including squares. -/
theorem outputs_card_eq (N : ℕ) (a : ℝ) :
    (outputs (abovePrimes N a) (abovePrimes N a) N).card = (badPairs N a).card := by
  rw [outputs_eq_image]
  apply card_image_of_injOn
  rintro ⟨p,q⟩ hx ⟨r,t⟩ hy e
  obtain ⟨hp,hq,_,hpq,hm,_⟩ := mem_badPairs.mp hx
  obtain ⟨hr,ht,_,hrt,hn,_⟩ := mem_badPairs.mp hy
  change N-p*q = N-r*t at e
  have he : p*q = r*t := by omega
  have hpr : p = r := by
    apply le_antisymm
    · have hd : r ∣ p*q := he.symm ▸ dvd_mul_right r t
      rcases hr.dvd_mul.mp hd with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm.le
      exact hpq.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm.le
    have hd : p ∣ r*t := he ▸ dvd_mul_right p q
    rcases hp.dvd_mul.mp hd with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm.le
    exact hrt.trans ((Nat.prime_dvd_prime_iff_eq hp ht).mp h).symm.le
  subst r
  exact Prod.ext rfl (Nat.mul_left_cancel hp.pos he)

theorem outputs_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((outputs (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      ((8.001617522 * (2 * log ((1-a)/a) + 90 / log N) + 1/10^99 + 1/10^100)/2) *
        H N := by
  rw [outputs_card_eq]
  exact badPairs_bound hn he ha hb

theorem outputs_049_sharp (hn : threshold ≤ N) (he : Even N) :
    ((outputs (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.320108 * H N := by
  rw [outputs_card_eq]
  exact badPairs_049_sharp hn he

theorem outputs_window (hn : threshold ≤ N) (he : Even N)
    (ha : 0.48 ≤ a) (hb : a ≤ 0.5) :
    ((outputs (abovePrimes N a) (abovePrimes N a) N).card : ℝ) ≤
      ((8.001617522 * volumeBound a + 1/10^99 + 1/10^100)/2) * H N := by
  rw [outputs_card_eq]
  exact badPairs_window hn he ha hb

theorem outputs_049 (hn : threshold ≤ N) (he : Even N) :
    ((outputs (abovePrimes N 0.49) (abovePrimes N 0.49) N).card : ℝ) ≤
      0.325 * H N := by
  rw [outputs_card_eq]
  exact badPairs_049 hn he


#print axioms mem_abovePrimes_of_lt
#print axioms mem_badPairs
#print axioms region_eq_band
#print axioms region_card
#print axioms rough_above
#print axioms survivors_of_volume
#print axioms survivors_bound
#print axioms region_empty
#print axioms coefficient_window
#print axioms region_card_window
#print axioms survivors_window
#print axioms region_card_049_sharp
#print axioms region_card_049
#print axioms survivors_049_sharp
#print axioms survivors_049
#print axioms swap_mem
#print axioms twice_badPairs
#print axioms badPairs_of_survivors
#print axioms badPairs_bound
#print axioms badPairs_window
#print axioms badPairs_049_sharp
#print axioms badPairs_049
#print axioms outputs_eq_image
#print axioms outputs_card_eq
#print axioms outputs_bound
#print axioms outputs_049_sharp
#print axioms outputs_window
#print axioms outputs_049
end Article169.C89N05
