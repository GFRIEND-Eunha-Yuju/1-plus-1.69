import Narrow96

/-! Charge disjoint angular intervals of the actual ordered quadruples.
Use a single orientation up to the end of the shell. Short products,
repeated factors and gcd exceptions can be discarded simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N18
open Finset Real Annulus94
open A88N05 (region PrimeBand)
open A76N09 (z)
open A86N05 (kernel primitive)
open A93N11 (mid)
open A94N19 (screened live back)
open A95N11 (rate net)
open Square94 (part rest simple repeated)
open Distinct94 (outputs accepted)
open A96N18 (many)
open B95N17 (actual left)
open C86N05 (rem)
open private Article169.BE13.w Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
open private Article169.Wide94.lower_abel Article169.Wide94.decreasing
  Article169.Wide94.tangent from Wide94
local notation "ω" => Article169.BE13.w
variable {N m r : ℕ} {x a b c : ℝ} {S T : Finset ℕ}

def top : ℝ := 0.41176401384
def base (N : ℕ) := (support N).filter fun r => z N r ≤ top
def band (N : ℕ) (a b : ℝ) := (base N).filter fun r => a < z N r ∧ z N r ≤ b
def rect (N : ℕ) (S : Finset ℕ) := region S (mid N) N
def partners (N r : ℕ) := (mid N).filter fun q => r*q ≤ N

theorem facts (hn : threshold ≤ N) (hr : r ∈ base N) :
    r.Prime ∧ 1/6 < z N r ∧ z N r ≤ 0.41176401384 := by
  obtain ⟨hp,hu⟩ := mem_filter.mp hr
  obtain ⟨_,hp,h⟩ := mem_filter.mp hp
  have hN := Article169.BG06.large hn
  have he := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) h
  rw [log_rpow (zero_lt_one.trans hN)] at he
  exact ⟨hp,(lt_div_iff₀ (log_pos hN)).mpr he,hu⟩

/- Adapt the theta bound of Extent94 to the longer first coordinate
and the common second-coordinate cutoff N^0.41176401384. -/
theorem area (N : ℕ) (S : Finset ℕ) :
    ((rect N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ S, ((region {r} (mid N) N).card:ℝ) = ((rect N S).card:ℝ) := by
    simpa [rect] using Clip94.fibers N (S) (mid N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (mid N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem cutoff (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ base N) :
    1.5 * (N:ℝ)^(0.41176401384:ℝ) ≤ 1/log N * ((N:ℝ)/r) := by
  have hl := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hrp : (0:ℝ) < r := Nat.cast_pos.mpr (facts hn hr).1.pos
  have hv := (div_le_iff₀ hl).mp (facts hn hr).2.2
  have hs := log_le_sub_one_of_pos (by positivity : 0 < log N / 1000000)
  rw [log_div hl.ne' (by norm_num)] at hs
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_rpow hp,log_mul (by positivity) (by positivity),log_div one_ne_zero hl.ne',log_one,
    log_div hp.ne' hrp.ne']
  linarith only [hv,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.5),Grid80.tall hn]

private theorem theta_cover (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ base N)
    (hx : x = (N:ℝ)/r) (hxN : log N / 2 ≤ log x) :
    Chebyshev.theta x ≤ ((partners N r).card:ℝ) * log x + 1.5 * (N:ℝ)^(0.41176401384:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hr' := (facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hx' : 0 ≤ x := by rw [hx]; positivity
  let P := Nat.primesLE ⌊x⌋₊
  have hf (q : ℕ) (hq : q ∈ P) : (q:ℝ) ≤ x :=
    (Nat.le_floor_iff hx').mp (Nat.mem_primesLE.mp hq).1
  have hsub : (P.filter fun (q : ℕ) => (N:ℝ)^(0.41176401384:ℝ) < (q:ℝ)) ⊆ partners N r := by
    intro q hq
    obtain ⟨h,hgt⟩ := mem_filter.mp hq
    have hq' := Nat.prime_of_mem_primesLE h
    have he : (q:ℝ) ≤ (N:ℝ)/r := hx ▸ hf _ h
    have hqr : r*q ≤ N := by
      have h' := (le_div_iff₀ hr0).mp he
      rw [mul_comm] at h'; exact_mod_cast h'
    have hqn : q < N := (show q < r*q from by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr'.one_lt hq'.pos).trans_le hqr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hq',hgt⟩,hqr⟩
  have ht : (∑ q ∈ P.filter (fun (q : ℕ) => (N:ℝ)^(0.41176401384:ℝ) < (q:ℝ)), log q) ≤ ((partners N r).card:ℝ) * log x := by
    refine le_trans (sum_le_sum (g := fun _ => log x) (fun q hq => log_le_log
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)
      (hf q (mem_filter.mp hq).1))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (by linarith only [hxN,hL])
  rw [Chebyshev.theta_eq_sum_primesLE]
  rw [← sum_filter_add_sum_filter_not P (fun (q : ℕ) => (N:ℝ)^(0.41176401384:ℝ) < (q:ℝ))]
  exact add_le_add ht ((Article169.A86N05.logs_le (fun _ h =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,not_lt.mp (mem_filter.mp h).2⟩)).trans
      (Article169.A86N05.theta_short _ (by positivity)))

theorem row_lower (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ base N)
    (hz : z N r ≤ 0.5) :
    ((1 - 2/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) ≤
      ((partners N r).card:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (facts hn hr).1
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  let x := (N:ℝ)/r
  have hx : 0 < x := by unfold x; positivity
  have hlog : log x = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log x := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have he : (1 - 2/log N) * ((N:ℝ)/log N) * (ω N r * kernel (z N r)) =
      (1 - 2/log N) * x / log x := by
    have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
    rw [hlog]
    unfold Article169.BE13.w kernel z x
    rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
    field_simp
  rw [he,div_le_iff₀ (by linarith only [hxN,hL] : 0 < log x)]
  have hy : 10^38 ≤ log x := by linarith only [K15.huge hn,hxN]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hy' : 2*log N ≤ log x ^ 14 := by
    have h3 : log x ^ 2 ≤ log x ^ 14 :=
      pow_le_pow_right₀ (by linarith only [hy]) (by decide)
    linarith only [h3,hxN,mul_le_mul_of_nonneg_right hy (show 0 ≤ log x by linarith only [hy]),hy]
  have he' : 2 * x / log x ^ 14 ≤ 1 / log N * x := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith only [hy',hL]) hL]
    linarith only [mul_le_mul_of_nonneg_left hy' hx.le]
  have ht := theta_cover hn hr (x := x) rfl hxN
  have hc : 1.5 * (N:ℝ)^(0.41176401384:ℝ) ≤ 1/log N * x := cutoff hn hr
  rw [show (2:ℝ)/log N = 1/log N + 1/log N by ring]
  linarith only [(abs_le.mp (A81N11.theta_fourteen h2 hy)).1,he',hc,ht]

private theorem prefix_lower (hn : threshold ≤ N) {t : ℝ}
    (ha₀ : 1/6 ≤ a) (_hat : a ≤ t) (ht : t ≤ b) (hb : b ≤ top) :
    t-a-11/log N ≤ ∑ p ∈ band N a b with z N p < t, ω N p := by
  have ha : 0 < a := by linarith only [ha₀]
  change t-a-11/log N ≤ _
  have hL := log_pos (Article169.BG06.large hn)
  have hnn (p : ℕ) : 0 ≤ ω N p :=
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le
  let c := t-1/log N
  have hc : c * log N = t*log N - 1 := by
    unfold c
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  by_cases h : a ≤ c
  · have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N c :=
      Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL.le)))
    have hsub : Article169.BE13.cut N c \ Article169.BE13.cut N a ⊆
        (band N a b).filter fun p => z N p < t := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      have hp' := Nat.prime_of_mem_primesLE h1
      have hpa := lt_of_not_ge (mt (Article169.BE13.cut_mem hp').mpr h2)
      have hpc := (Article169.BE13.cut_mem hp').mp h1
      have hpt : log p < t * log N := by linarith only [hc,hpc]
      have hpN : p < N := by
        have hlog : log p < log N := by
          have htt : t ≤ 0.41176401384 := ht.trans hb
          linarith only [hpt,mul_le_mul_of_nonneg_right htt hL.le,hL]
        exact Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp'.pos)
          (lt_trans zero_lt_one (Article169.BG06.large hn))).mp hlog)
      have ho : p ∈ support N := by
        have hNp := zero_lt_one.trans (Article169.BG06.large hn)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),hp',?_⟩
        rw [← log_lt_log_iff (rpow_pos_of_pos hNp _) (Nat.cast_pos.mpr hp'.pos),log_rpow hNp]
        exact (mul_le_mul_of_nonneg_right ha₀ hL.le).trans_lt hpa
      have hzt : z N p < t := (div_lt_iff₀ hL).mpr hpt
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ho,(hzt.le.trans ht).trans hb⟩,(lt_div_iff₀ hL).mpr hpa,hzt.le.trans ht⟩,hzt⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p))
    rw [sum_sdiff_eq_sub hm]
    simp only [Article169.BE13.w,← sum_div,← sub_div]
    change _ ≤ (M50.F (c*log N) - M50.F (a*log N)) / log N
    rw [le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
    have h1 := h0.trans (mul_le_mul_of_nonneg_right h hL.le)
    linarith only [hc,(M59.F_bounds_five h1).1,(M59.F_bounds_five h0).2]
  · refine le_trans ?_ (sum_nonneg (fun p _ => hnn p))
    unfold c at h
    have hsm : 1/log N ≤ 11/log N := div_le_div_of_nonneg_right (by norm_num) hL.le
    linarith only [hsm,not_le.mp h]

def arc (a b : ℝ) := primitive b - primitive a

theorem weighted (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
    arc a b - 1/10^34 ≤ ∑ p ∈ band N a b, ω N p * kernel (z N p) := by
  have hl := A95N10.logpos hn
  have h5 := hb.trans (show top ≤ 0.5 by norm_num [top])
  have h := Article169.Wide94.lower_abel hn (s:=band N a b) ha hab h5
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
    (fun _ h k => prefix_lower hn ha h k hb)
  have hm : b-a-11/log N ≤ ∑ p ∈ band N a b, ω N p :=
    (prefix_lower hn ha hab le_rfl hb).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hl.le))
  have hk : 0 ≤ kernel b := by
    have ht : 0 < b := by linarith only [ha,hab]
    have h' : 0 < 1-b := by linarith only [h5]
    unfold kernel
    positivity
  have hd : 11/log N * kernel a ≤ 1/10^34 := by
    refine (mul_le_mul_of_nonneg_left (Article169.Wide94.decreasing le_rfl ha (hab.trans h5))
      (by positivity : 0 ≤ 11/log N)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  unfold arc
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hk,hd]

#print axioms weighted
#print axioms row_lower

theorem scale (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
    (arc a b - 1/10^33) * H N ≤ CN N / log N * (rect N (band N a b)).card := by
  have hl := A95N10.logpos hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hv : 2/log N ≤ 2/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have he := hb.trans (show top ≤ 0.5 by norm_num [top])
  have hu : arc a b ≤ 3 := by
    unfold arc
    have h := (Article169.Wide94.tangent ha hab he).2.trans
      (mul_le_mul_of_nonneg_right (Article169.Wide94.decreasing le_rfl ha (hab.trans he))
        (sub_nonneg.mpr hab))
    norm_num [kernel] at h
    linarith only [h,ha,he]
  have hh : arc a b - 1/10^33 ≤ (1-2/log N)*(arc a b - 1/10^34) := by
    linarith only [hv,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/log N)]
  have h := sum_le_sum (s:=band N a b) fun r hr =>
    row_lower hn (mem_filter.mp hr).1 ((mem_filter.mp hr).2.2.trans he)
  rw [← mul_sum,← area,mul_right_comm] at h
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (weighted hn ha hab hb) (by linarith only [hv]))
  have hm := (mul_le_mul_of_nonneg_right hh' (div_pos hp hl).le).trans h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (div_pos hc hl).le)
  unfold H
  ring

variable {y : ℕ × ℕ}
theorem data (hn : threshold ≤ N) (hs : S ⊆ base N) (hy : y ∈ rect N S) :
    y.1.Prime ∧ y.2.Prime ∧ y.1*y.2 ≤ N ∧ y.1 < y.2 ∧ (y.1:ℝ) ≤ (N:ℝ)^top := by
  obtain ⟨ha,hu⟩ := mem_filter.mp hy
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  obtain ⟨pr,_,hz⟩ := facts hn (hs hr)
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have he : (y.1:ℝ) ≤ (N:ℝ)^top := by
    rw [← log_le_log_iff (Nat.cast_pos.mpr pr.pos) (rpow_pos_of_pos hp _),log_rpow hp]
    exact (div_le_iff₀ (A95N10.logpos hn)).mp hz
  exact ⟨pr,(mem_filter.mp hq).2.1,hu,Nat.cast_lt (α:=ℝ) |>.mp
    (he.trans_lt (mem_filter.mp hq).2.2),he⟩

theorem inject (hn : threshold ≤ N) (hs : S ⊆ base N) :
    Set.InjOn (rem N) (rect N S : Set (ℕ × ℕ)) := by
  rintro x hx y hy h
  obtain ⟨pr,pq,hu,hr,_⟩ := data hn hs hx
  obtain ⟨ps,pt,hv,hs',_⟩ := data hn hs hy
  unfold rem at h
  obtain ⟨h₁,h₂⟩ := (A92N01.same_product pr pq ps pt (by omega)).resolve_right
    (by rintro ⟨e,f⟩; omega)
  exact Prod.ext h₁ h₂

def axis (N m : ℕ) := (N-m).minFac

theorem axis_eq (hn : threshold ≤ N) (hs : S ⊆ base N) (hy : y ∈ rect N S) :
    axis N (rem N y) = y.1 := by
  obtain ⟨pr,pq,hu,hr,_⟩ := data hn hs hy
  rw [axis,rem,Nat.sub_sub_self hu]
  have hp := Nat.minFac_prime (one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le).ne'
  have hl := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right y.1 y.2)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hp pr).mp h
  have := (Nat.prime_dvd_prime_iff_eq hp pq).mp h
  omega

def cells (N : ℕ) (S : Finset ℕ) := (rect N S).filter fun y => screened N y ∨ (rem N y).Prime
def space (N : ℕ) (S : Finset ℕ) := (cells N S).image (rem N)
def credit (N : ℕ) (S : Finset ℕ) :=
  (∑ y ∈ rect N S, back N y) + A96N11.offer N S (mid N)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) : 0 ≤ credit N S :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    ((A95N11.rebate_nn _ _ _).trans (A96N11.rebate_le hn he _ _))

theorem signed (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ base N) :
    rate * (CN N / log N * (rect N S).card) + credit N S ≤
      (space N S).card + 2 + H N / 10^98 := by
  have h := A96N11.offer_bound hn he (hs.trans (filter_subset _ _))
    ((A93N11.nested hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num))
  change (∑ y ∈ rect N S, net N y) + _ ≤ (∑ y ∈ rect N S, live N y) + _ at h
  have hi : ((rect N S).filter fun x => rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (inject hn hs).mono (filter_subset _ _)
  rw [card_range] at hi
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_ofNat] at hc
  have hl : (∑ x ∈ rect N S, live N x) + (∑ x ∈ rect N S, if screened N x then (1:ℝ) else 0) ≤
      (∑ x ∈ rect N S, if screened N x ∨ (rem N x).Prime then (1:ℝ) else 0) +
        ∑ x ∈ rect N S, if rem N x ≤ 1 then (1:ℝ) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold live
    by_cases hx : screened N x
    · simp [hx,hx.2.1,not_le.mpr hx.1]
    simp only [hx,false_or,ite_false,add_zero]
    by_cases hp : (rem N x).Prime
    · simp only [hp,true_or,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    simp [hp]
  rw [sum_boole,sum_boole,sum_boole] at hl
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  rw [space,card_image_of_injOn ((inject hn hs).mono
    (show cells N S ⊆ rect N S from filter_subset _ _))]
  unfold credit cells
  linarith only [hc,hl,h]

#print axioms scale
#print axioms axis_eq
#print axioms signed


def short (N : ℕ) := (range N).filter fun m => ((N-m:ℕ):ℝ) ≤ Sector.tiny N

theorem short_bound (hn : threshold ≤ N) : ((short N).card:ℝ) ≤ H N / 10^150 := by
  have h : (short N).card ≤ (Icc 1 ⌊Sector.tiny N⌋₊).card := by
    apply card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_range.mp hm),Nat.le_floor hu⟩
    intro m hm n hn' e
    have ha := mem_range.mp (mem_filter.mp hm).1
    have hb := mem_range.mp (mem_filter.mp hn').1
    change N-m = N-n at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le ht).trans (Sector.tiny_bound hn))

/-- At the original cut use the wide component, and beyond it orient
the shell with the smaller factor first. The thin lower corner is short. -/
theorem cover (hn : threshold ≤ N) (hs : S ⊆ base N) (hy : y ∈ cells N S) :
    rem N y ∈ outputs N ∪ short N := by
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  obtain ⟨pr,pq,hu,_,hmax⟩ := data hn hs hy
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hy).1
  have hpos := Nat.mul_pos pr.pos pq.pos
  have hl := (mem_filter.mp (hs hr)).1
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  by_cases hb : (N:ℝ)^(0.41175:ℝ) < (y.1:ℝ)
  · have ho : y.1 ∈ A93N11.outer N := mem_filter.mpr ⟨(mem_filter.mp hl).1,pr,hb⟩
    have hu' : y ∈ region (A93N11.outer N) (A93N11.outer N) N :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ho,A93N11.nested hn hq⟩,hu⟩
    have hv : y ∉ region (mid N) (mid N) N := fun h =>
      hmax.not_gt (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2.2
    refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _ ?_))
    rcases hk with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu',hv⟩,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu',h⟩,fun k => hv (mem_filter.mp k).1⟩)
  have h₁ := log_le_log (Nat.cast_pos.mpr pr.pos) (le_of_not_gt hb)
  rw [log_rpow hp] at h₁
  by_cases ht : (N:ℝ)^(0.58824:ℝ) < (y.2:ℝ)
  · have hsm : y.1 ∈ small N := mem_filter.mpr ⟨hl,(div_le_iff₀ (A95N10.logpos hn)).mpr h₁⟩
    have hta : y.2 ∈ tall N := mem_filter.mpr ⟨(mem_filter.mp hq).1,pq,ht⟩
    have hw : y ∈ Extent94.box N := mem_filter.mpr ⟨mem_product.mpr ⟨hsm,hta⟩,hu⟩
    refine mem_union_left _ (mem_image_of_mem _ (mem_union_left _ ?_))
    exact hk.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hw,h⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨hw,h⟩))
  refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.sub_lt
    (Nat.zero_lt_of_lt (above hn)) hpos),?_⟩)
  have h₂ := log_le_log (Nat.cast_pos.mpr pq.pos) (le_of_not_gt ht)
  rw [log_rpow hp] at h₂
  have ht' : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  rw [rem,Nat.sub_sub_self hu,← log_le_log_iff (Nat.cast_pos.mpr hpos) ht',
    Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr pq.pos).ne']
  linarith only [h₁,h₂,D89N06.tiny_log_fine hn,A95N10.logpos hn]

/-- Pay only the prime and higher-multiplicity remainders on these rows. -/
def bucket (N : ℕ) := simple N \ part N 2
def spent (N : ℕ) (S : Finset ℕ) := (bucket N).filter fun m => axis N m ∈ S
def quads (N : ℕ) (S : Finset ℕ) := (actual N).filter fun x => axis N (left x) ∈ S
def bad (N : ℕ) := B95N17.bad N ∪ (repeated N ∪ ((outputs N \ accepted N) ∪ short N))

theorem ledger (hn : threshold ≤ N) (hs : S ⊆ base N) :
    (space N S).card ≤ (spent N S).card + (quads N S).card + (bad N).card := by
  have h : space N S ⊆ (spent N S ∪ (quads N S).image left) ∪ bad N := by
    intro m hm
    have ho : m ∈ outputs N ∪ short N ∧ axis N m ∈ S := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
      refine ⟨cover hn hs hy,?_⟩
      rw [axis_eq hn hs (mem_filter.mp hy).1]
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
    obtain ⟨ho,hm⟩ := ho
    by_cases hb : m ∈ bad N
    · exact mem_union_right _ hb
    have h₁ : m ∉ B95N17.bad N := fun h => hb (mem_union_left _ h)
    have h₂ : m ∉ repeated N := fun h => hb (mem_union_right _ (mem_union_left _ h))
    have h₃ : m ∉ ((outputs N \ accepted N) ∪ short N) :=
      fun h => hb (mem_union_right _ (mem_union_right _ h))
    have hx := (mem_union.mp ho).resolve_right (fun h => h₃ (mem_union_right _ h))
    have ha : m ∈ accepted N := by
      by_contra h
      exact h₃ (mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have hf : Squarefree m := by
      by_contra h
      exact h₂ (mem_filter.mpr ⟨ha,h⟩)
    apply mem_union_left
    by_cases ht : m ∈ part N 2
    · have hne : ¬1 < m.gcd N := fun h => h₁ (mem_filter.mpr ⟨ht,h⟩)
      have hp := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn ht).1)
      have hg : m ∈ B95N17.good N :=
        mem_filter.mpr ⟨ht,Nat.coprime_iff_gcd_eq_one.mpr (by omega)⟩
      rw [← B95N17.image hn] at hg
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hu,hm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,hf⟩,ht⟩,hm⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) le_rfl))

theorem bad_le (hn : threshold ≤ N) : ((bad N).card:ℝ) ≤ 4 * (H N / 10^150) := by
  have h : (bad N).card ≤ (B95N17.bad N).card + ((repeated N).card +
      ((outputs N \ accepted N).card + (short N).card)) :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl (card_union_le _ _))))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hc
  linarith only [hc,B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,short_bound hn]

#print axioms ledger
#print axioms bad_le


/-- The first factor on the right is the angular coordinate. -/
theorem quads_eq (N : ℕ) (S : Finset ℕ) :
    quads N S = (actual N).filter fun x => x.2.1 ∈ S := by
  ext x
  simp only [quads,mem_filter]
  refine and_congr_right fun h => ?_
  have hf : B95N17.Four N x.1.1 x.1.2 x.2.1 x.2.2 := (mem_filter.mp (mem_filter.mp h).1).2
  obtain ⟨_,_,pr,pq,_,hr,_,he,_⟩ := hf
  have e : axis N (left x) = x.2.1 := by
    rw [axis,left,show N-x.1.1*x.1.2 = x.2.1*x.2.2 by omega]
    have hp := Nat.minFac_prime (one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le).ne'
    have hl := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right x.2.1 x.2.2)
    rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp pr).mp h
    have := (Nat.prime_dvd_prime_iff_eq hp pq).mp h
    omega
  rw [e]

def coeff : ℝ := 5.545177444479562475204999999999
def vol (N : ℕ) (S : Finset ℕ) : ℝ := CN N / log N * (rect N S).card
def retained (N : ℕ) (S : Finset ℕ) := credit N S - (coeff-rate) * vol N S

theorem retained_nn (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) : 0 ≤ retained N S := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have h : (coeff-rate) * (CN N / log N) ≤ A96N11.extra N :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num [coeff,rate] :
      coeff-rate ≤ 1/10^21-1/10^45) (by positivity)) (A96N11.extra_floor hn he)
  unfold retained credit vol rect
  rw [A96N11.offer_eq,sub_nonneg,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => le_max_left _ _)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _))

def common (N : ℕ) := B95N20.credit N + Risk96.premium N +
  (A93N10.hits N).card + (A95N18.supplement N).card
def goal (N : ℕ) := (3439258:ℝ)/10^12 * H N
def budget : ℝ := 6.074565010266271183993804346909

theorem common_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ common N :=
  add_nonneg (add_nonneg (add_nonneg (B95N20.credit_nn hn he)
    (Risk96.premium_nn hn)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem total (hn : threshold ≤ N) (he : Even N) :
    ((bucket N).card:ℝ) + common N + (goal N - (D b170 N:ℝ)) < budget * H N := by
  have hs : part N 2 ⊆ simple N := by
    intro m hm
    obtain ⟨hc,hf⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,hf⟩
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at ht
  unfold bucket common goal budget
  linarith only [h,ht,Risk96.high hn he]

def price (N : ℕ) (S : Finset ℕ) := rate * vol N S + credit N S
def deficit (N : ℕ) (S : Finset ℕ) := price N S - (quads N S).card
def reserve (N : ℕ) (S : Finset ℕ) := common N + ((bucket N \ spent N S).card:ℝ)

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) :
    0 ≤ reserve N S := add_nonneg (common_nn hn he) (Nat.cast_nonneg _)

theorem debit (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ base N) :
    deficit N S ≤ (spent N S).card + H N / 10^97 := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (ledger hn hs)
  push_cast at hc
  unfold deficit price vol
  linarith only [hc,signed hn he hs,bad_le hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem split (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ base N) :
    deficit N S + reserve N S + (goal N - (D b170 N:ℝ)) < (budget+1/10^97)*H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show spent N S ⊆ bucket N from filter_subset _ _))
  rw [Nat.cast_add] at h
  unfold reserve
  linarith only [total hn he,h,debit hn he hs]

def gain (N : ℕ) (S : Finset ℕ) := reserve N S + retained N S

theorem gain_nn (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) :
    0 ≤ gain N S := add_nonneg (reserve_nn hn he _) (retained_nn hn he _)

theorem band_margin (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ a)
    (hab : a ≤ b) (hb : b ≤ top) :
    goal N + ((coeff * arc a b - budget - 1/10^32) * H N +
      gain N (band N a b) - (quads N (band N a b)).card) < (D b170 N:ℝ) := by
  have h := split hn he (show band N a b ⊆ base N from filter_subset _ _)
  have hv := mul_le_mul_of_nonneg_left (scale hn ha hab hb) (by norm_num [coeff] : 0 ≤ coeff)
  unfold deficit price vol at h
  unfold gain retained vol
  unfold coeff at hv ⊢
  linarith only [h,hv,P13.hpos (above hn)]

#print axioms quads_eq
#print axioms gain_nn
#print axioms band_margin


/-- One signed balance for each first prime. The opposite ordered
representation of a quadruple does not occur in this fiber. -/
def atom (N p : ℕ) : ℝ :=
  rate * (CN N / log N) * (partners N p).card + A94N19.row N (mid N) (back N) p +
    A96N11.bid N (mid N) p - ((actual N).filter fun x => x.2.1 = p).card

theorem fiber_sum (N : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (((actual N).filter fun x => x.2.1 = p).card:ℝ)) = (quads N S).card := by
  rw [quads_eq]
  let q := (actual N).filter fun x => x.2.1 ∈ S
  have h : ∀ x ∈ q, x.2.1 ∈ S := fun _ hx => (mem_filter.mp hx).2
  have hf := sum_fiberwise_of_maps_to (g:=fun x : B95N17.Quad => x.2.1) h (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  refine Eq.trans ?_ hf
  refine sum_congr rfl fun p hp => ?_
  have he : (actual N).filter (fun x => x.2.1 = p) = q.filter fun x => x.2.1 = p := by
    ext x
    simp only [q,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hp⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]

theorem atom_sum (N : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, atom N p = deficit N S := by
  unfold atom deficit price vol credit A96N11.offer
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← area,
    A94N19.rows,fiber_sum,rect]
  ring

section Intervals
variable {ι : Type} {I : Finset ι} {F : ι → Finset ℕ}

/-- Pool just the intervals with a deficit and transfer exactly once,
even if the intervals were chosen after the counts were known. -/
def active (N : ℕ) (I : Finset ι) (F : ι → Finset ℕ) :=
  (I.filter fun i => 0 ≤ deficit N (F i)).biUnion F

theorem combine (N : ℕ) (hd : (I : Set ι).PairwiseDisjoint F) :
    (∑ i ∈ I, max 0 (deficit N (F i))) = deficit N (active N I F) := by
  have hd' : (↑(I.filter fun i => 0 ≤ deficit N (F i)) : Set ι).PairwiseDisjoint F :=
    fun _ hi _ hj hij => hd (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
  rw [active,← atom_sum N ((I.filter _).biUnion F),sum_biUnion hd',sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [atom_sum]
  exact max_def _ _

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (hs : ∀ i ∈ I, F i ⊆ base N) (hd : (I : Set ι).PairwiseDisjoint F) :
    (∑ i ∈ I, max 0 (deficit N (F i))) + reserve N (active N I F) +
      (goal N - (D b170 N:ℝ)) < (budget+1/10^97)*H N := by
  rw [combine N hd]
  apply split hn he
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact hs i (mem_filter.mp hi).1 hp

def demand (N : ℕ) (a b : ℝ) :=
  coeff * (arc a b - 1/10^33) * H N + retained N (band N a b) -
    (quads N (band N a b)).card

theorem demand_le (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
    demand N a b ≤ deficit N (band N a b) := by
  have hv := mul_le_mul_of_nonneg_left (scale hn ha hab hb) (by norm_num [coeff] : 0 ≤ coeff)
  unfold demand retained deficit price vol
  linarith only [hv]

theorem multiscale (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (l u : ι → ℝ)
    (hi : ∀ i ∈ I, 1/6 ≤ l i ∧ l i ≤ u i ∧ u i ≤ top)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → u i ≤ l j ∨ u j ≤ l i) :
    (∑ i ∈ I, max 0 (demand N (l i) (u i))) +
      reserve N (active N I (fun i => band N (l i) (u i))) + (goal N - (D b170 N:ℝ)) <
        (budget+1/10^97)*H N := by
  have hd' : (I : Set ι).PairwiseDisjoint (fun i => band N (l i) (u i)) := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun p h k => ?_
    obtain ⟨ha,hb⟩ := (mem_filter.mp h).2
    obtain ⟨hc,he⟩ := (mem_filter.mp k).2
    exact (hd i hi j hj hne).elim (fun e => hc.not_ge (hb.trans e))
      (fun e => ha.not_ge (he.trans e))
  refine lt_of_le_of_lt (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    (pooled hn he (fun _ _ => filter_subset _ _) hd')
  refine sum_le_sum fun i h => max_le_max le_rfl ?_
  obtain ⟨ha,hab,hb⟩ := hi i h
  exact demand_le hn ha hab hb

#print axioms pooled
#print axioms multiscale
end Intervals


/-- The analytic cells correspond to half-open intervals for the smaller
prime r in a*b + r*q = N. No sieve approximation appears here. -/
theorem exact_band (hn : threshold ≤ N) (_ha : 1/6 ≤ a) (hb : b ≤ top) :
    quads N (band N a b) = (actual N).filter fun x =>
      (N:ℝ)^a < (x.2.1:ℝ) ∧ (x.2.1:ℝ) ≤ (N:ℝ)^b := by
  rw [quads_eq]
  ext x
  rw [mem_filter,mem_filter]
  refine and_congr_right fun hx => ?_
  have hf : B95N17.Four N x.1.1 x.1.2 x.2.1 x.2.2 := (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨_,_,pr,pq,_,_,_,he,_,hr,_⟩ := hf
  have hrN : x.2.1 ≤ N := (Nat.le_mul_of_pos_right _ pq.pos).trans (by omega)
  have hs : x.2.1 ∈ support N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hrN),pr,hr⟩
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  rw [← log_lt_log_iff (rpow_pos_of_pos hN _) hp,
    ← log_le_log_iff hp (rpow_pos_of_pos hN _),log_rpow hN,log_rpow hN,
    ← lt_div_iff₀ (A95N10.logpos hn),← div_le_iff₀ (A95N10.logpos hn)]
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h.2.trans hb⟩,h⟩⟩

open private Article169.A96N18.exp_price Article169.A96N18.logtwo from A96N18

theorem wide_price : 1.252760111348361989433237 ≤ arc (1/6) top := by
  rw [arc,Article169.A96N18.exp_price (by norm_num [top]) (by norm_num [top])]
  have h := Real.sum_range_le_log_div
    (x:=(5*(top:ℝ)-2*(1-top))/(5*top+2*(1-top)))
    (by norm_num [top]) (by norm_num [top]) 23
  norm_num [top,sum_range_succ] at h ⊢
  linarith only [h,Article169.A96N18.logtwo]

theorem rim_price : 1.252743539890632633570204 ≤ arc (1/6) 0.41176 := by
  rw [arc,Article169.A96N18.exp_price (by norm_num) (by norm_num)]
  have h := Real.sum_range_le_log_div
    (x:=(5*(0.41176:ℝ)-2*(1-0.41176))/(5*0.41176+2*(1-0.41176)))
    (by norm_num) (by norm_num) 23
  norm_num [sum_range_succ] at h ⊢
  linarith only [h,Article169.A96N18.logtwo]

theorem inner_price : 1.203972804325935992622745 ≤ arc (1/6) 0.4 := by
  rw [arc,Article169.A96N18.exp_price (by norm_num) (by norm_num)]
  have h := Real.sum_range_le_log_div
    (x:=(5*(0.4:ℝ)-2*(1-0.4))/(5*0.4+2*(1-0.4)))
    (by norm_num) (by norm_num) 23
  norm_num [sum_range_succ] at h ⊢
  linarith only [h,Article169.A96N18.logtwo]

theorem start_price : arc (1/6) 0.18 ≤ 0.093090423066011953524488 := by
  have h := Real.sum_range_sub_log_div_le (x:=(2:ℝ)/43) (by norm_num) 11
  have he : arc (1/6) 0.18 = log (45/41) := by
    unfold arc primitive
    rw [← log_div (by norm_num : (0.18:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [he]
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem arc_split (a b c : ℝ) : arc a b + arc b c = arc a c := by unfold arc; ring

def mass (N : ℕ) (a b : ℝ) : ℝ := ((quads N (band N a b)).card:ℝ) - gain N (band N a b)

theorem floor (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ goal N) (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ top)
    {v : ℝ} (hv : v ≤ coeff * arc a b - budget - 1/10^32) :
    v * H N < mass N a b := by
  unfold mass
  linarith only [band_margin hn he ha hab hb,hd,mul_le_mul_of_nonneg_right hv (P13.hpos (above hn)).le]

/-- Four simultaneous, overlapping lower bounds. The middle interval
excludes the bottom primes as well as the entire upper end. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.87221210252637088599465 * H N < mass N (1/6) top ∧
    0.87212021085274791535703 * H N < mass N (1/6) 0.41176 ∧
    0.35591729657003843393524 * H N < mass N 0.18 0.41176 ∧
    0.08547491376600540318585 * H N < mass N 0.18 0.4 := by
  refine ⟨floor hn he hd le_rfl (by norm_num [top]) le_rfl ?_,
    floor hn he hd le_rfl (by norm_num) (by norm_num [top]) ?_,
    floor hn he hd (by norm_num) (by norm_num) (by norm_num [top]) ?_,
    floor hn he hd (by norm_num) (by norm_num) (by norm_num [top]) ?_⟩
  · unfold coeff budget
    linarith only [wide_price]
  · unfold coeff budget
    linarith only [rim_price]
  · unfold coeff budget
    linarith only [rim_price,start_price,arc_split (1/6) 0.18 0.41176]
  · unfold coeff budget
    linarith only [inner_price,start_price,arc_split (1/6) 0.18 0.4]

#print axioms exact_band
#print axioms forced


set_option maxHeartbeats 750000
/-- A truncated first moment of the distance from the upper endpoint.
Use a left Riemann sum so no rounding error is charged to the population. -/
def dist (x : ℝ) := max 0 (top - max 0.375 x)
def mesh : ℝ := 0.0003676401384
def node (i : ℕ) : ℝ := 0.375 + mesh * i
def moment (N : ℕ) := ∑ x ∈ actual N, dist (z N x.2.1)
def returns (N : ℕ) := mesh * ∑ i ∈ range 100, gain N (band N (1/6) (node i))

theorem mesh_pos : 0 < mesh := by norm_num [mesh]

theorem node_bound {i : ℕ} (hi : i ∈ range 100) :
    0.375 ≤ node i ∧ node i ≤ top := by
  have h : (i:ℝ) < 100 := by exact_mod_cast mem_range.mp hi
  unfold node mesh top
  constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]

theorem depth (x : ℝ) (s : Finset ℕ) (hs : s ⊆ range 100)
    (hx : ∀ i ∈ s, x ≤ node i) : mesh * s.card ≤ dist x := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,mul_zero]
    exact le_max_left _ _
  have hm := min'_mem s h
  have hl := mem_range.mp (hs hm)
  have hu : s ⊆ Ico (s.min' h) 100 :=
    fun i hi => mem_Ico.mpr ⟨min'_le _ _ hi,mem_range.mp (hs hi)⟩
  have hc := card_le_card hu
  rw [Nat.card_Ico] at hc
  have ht : (s.card:ℝ) + (s.min' h:ℝ) ≤ 100 := by
    exact_mod_cast (show s.card + s.min' h ≤ 100 by omega)
  have hk := max_le (node_bound (hs hm)).1 (hx _ hm)
  refine le_trans ?_ (le_max_right _ _)
  unfold top mesh
  unfold node mesh at hk
  linarith only [ht,hk]

theorem integrated (N : ℕ) :
    mesh * (∑ i ∈ range 100, ((quads N (band N (1/6) (node i))).card:ℝ)) ≤ moment N := by
  simp_rw [quads_eq,← sum_boole]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_boole]
  exact depth _ _ (filter_subset _ _) (fun i hi => (mem_filter.mp (mem_filter.mp hi).2).2.2)

theorem lower_node : 1.0986122886681 ≤ arc (1/6) 0.375 := by
  rw [arc,Article169.A96N18.exp_price (by norm_num) (by norm_num)]
  have h := Real.sum_range_le_log_div (x:=(1:ℝ)/5) (by norm_num) (by norm_num) 13
  norm_num [sum_range_succ] at h ⊢
  linarith only [h,Article169.A96N18.logtwo]

theorem linear {i : ℕ} (hi : i ∈ range 100) :
    0.0174350730841 + 22.8936727067 * mesh * i ≤
      coeff * arc (1/6) (node i) - budget - 1/10^32 := by
  obtain ⟨ha,hb⟩ := node_bound hi
  have h := (mul_le_mul_of_nonneg_right
    (Article169.Wide94.decreasing (by linarith only [ha] : 1/6 ≤ node i)
      hb (by norm_num [top])) (sub_nonneg.mpr ha)).trans
    (Article169.Wide94.tangent (by norm_num) ha (hb.trans (by norm_num [top]))).1
  have hs := arc_split (1/6) 0.375 (node i)
  change kernel top * (node i - 0.375) ≤ arc 0.375 (node i) at h
  unfold node at hs h ⊢
  unfold kernel top at h
  unfold coeff budget
  linarith only [h,hs,lower_node,mul_nonneg mesh_pos.le (Nat.cast_nonneg (α:=ℝ) i)]

theorem moment_forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ goal N) :
    0.015957729271 * H N + returns N < moment N := by
  have h := sum_lt_sum_of_nonempty (s:=range 100)
    (nonempty_range_iff.mpr (by decide)) (fun i hi =>
      floor hn he hd le_rfl (by linarith only [(node_bound hi).1]) (node_bound hi).2 (linear hi))
  unfold mass at h
  rw [sum_sub_distrib,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
    ← mul_sum,← Nat.cast_sum,Finset.sum_range_id] at h
  norm_num [mesh] at h
  have k := mul_lt_mul_of_pos_left h mesh_pos
  refine lt_of_lt_of_le ?_ (integrated N)
  unfold returns
  unfold mesh at k ⊢
  linarith only [k,P13.hpos (above hn)]

#print axioms integrated
#print axioms moment_forced

end Article169.A97N18
