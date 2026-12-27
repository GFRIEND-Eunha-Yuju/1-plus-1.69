import Positive76
import A76N01
import A76N02
import Route57.G11

/-! Two low labels: exact unordered pair price, shared first moment on active trios.
Variable radius transfer and rational partition adapted from A76N10. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
open scoped Classical
namespace Article169.B76N02
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve Base57 BG19
open private Article169.BG11.counted from Route57.G11
open private Article169.BG19.pair_eq Article169.BG19.transpose from Route57.G19
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b : ℝ}

private theorem facts {a u : ℝ} (h : q ∈ band N a u) :
    q.Prime ∧ q.Coprime N ∧ a ≤ size N q ∧ size N q < u := by
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp h
  have pr := (mem_filter.mp hp).2
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem cut {u : ℝ} (hn : threshold ≤ N) (hp : q.Prime) :
    (q:ℝ) < (N:ℝ)^u ↔ size N q < u := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (by exact_mod_cast hp.pos) (by positivity)]

private def width (a b : ℝ) := Real.log (b/a) + 1/10^12

private theorem reciprocal {a u : ℝ} (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hau : a ≤ u) :
    ∑ q ∈ band N a u, 1/((q:ℝ)-1) ≤ width a u := by
  refine le_trans ?_ (BL09.interval_sharp hn ha hau)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    obtain ⟨pr,_,l,h⟩ := facts hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
      ((cut hn pr).mpr h)),pr⟩,?_⟩
    exact fun e => l.not_gt ((cut hn pr).mp (Nat.lt_ceil.mp
      (mem_range.mp (mem_filter.mp e).1)))
  · intro q hq _
    have pr : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))


private def rad (N q : ℕ) := (N:ℝ) ^ (0.499899 - size N q)

def window (N : ℕ) := band N 0.2055 0.2945
def rate (N q : ℕ) := size N q - 0.2055
def mass (N : ℕ) := ∑ q ∈ window N, rate N q * restricted N 0.1165 (fun _ => 1) q

private theorem shared_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (L : ℕ → ℝ)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d 0.1165)
    (hs : ∀ d ∈ S, (d:ℝ) * Kernel53.level N 0.1165 (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |Kernel53.test true N d 0.1165 (L d) (Kernel53.realAP N) -
      Ideal53.price true N d 0.1165 (L d) (T09.X N)|) ≤ 1.000001 * totalErr N := by
  rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
  refine A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.1165)
    (by norm_num) S L ?_ hf hs
  intro d _
  refine (BL04.beta_small hn he (by norm_num [ordinary] : ordinary ≤ 0.1165) _).trans ?_
  have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)

private theorem density_product (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N 0.1165) ≤ 9.6388 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1165) (by norm_num))
  refine (mul_le_mul (BL01.mass_le hn) hd
    (positive_density he 0.1165).le (by positivity)).trans ?_
  rw [show 1.000001 * (N:ℝ) / log N * (1.12291902 / 0.1165 * CN N / log N) =
    (1.000001 * (1.12291902 / 0.1165)) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem rate_bounds (h : q ∈ window N) : 0 ≤ rate N q ∧ rate N q ≤ 0.089 := by
  obtain ⟨_,_,hl,hu⟩ := facts h
  unfold rate
  constructor <;> linarith only [hl,hu]

theorem support (hn : threshold ≤ N) (h : q ∈ window N) :
    (q : ℝ) * Kernel53.level N 0.1165 (rad N q) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨hp,_,_,hu⟩ := facts h
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hq : (N:ℝ)^size N q = q := by
    rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
      exp_log (by exact_mod_cast hp.pos)]
  rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.1165 ≤ 0.499899 - size N q by linarith only [hu]))]
  calc
    _ = (N:ℝ)^size N q * (N:ℝ)^(0.499899 - size N q) := by rw [hq]
    _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]

private def mainTerm (N q : ℕ) :=
  rate N q * Ideal53.price true N q 0.1165 (rad N q) (T09.X N)

private theorem transfer (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ (∑ q ∈ window N, mainTerm N q) + 0.089000089 * totalErr N := by
  have herr := shared_error hn he (window N) (rad N) (fun q h ↦ by
    obtain ⟨hp,hc,hl,_⟩ := facts h
    exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num :
      0.1165 ≤ (0.2055:ℝ)).trans hl)⟩) (fun _ h ↦ support hn h)
  refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left herr
    (by norm_num : (0:ℝ) ≤ 0.089)).trans_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.1165) q (rad N q)).2
  have ht := (sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.1165 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.1165 (rad N q) (T09.X N))))
  refine (mul_le_mul_of_nonneg_left (hi.trans ht) (rate_bounds hq).1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (rate_bounds hq).2 (abs_nonneg _))

private def scale (x : ℝ) := 9.6388 * (3.562588 / ((0.499899-x)/0.1165) + 1/10^6)
private theorem scale_pos (hu : b ≤ 0.2945) : 0 < scale b := by
  have : 0 < 0.499899-b := by linarith only [hu]
  unfold scale
  positivity

private theorem cell (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2055 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    (∑ q ∈ band N a b, mainTerm N q) ≤
      ((b-0.2055) * scale b * (b/a-1+1/10^12)) * H N := by
  have h0 : 0 < a := by linarith only [ha]
  have hw := (reciprocal hn (by linarith only [ha] : 0.01 ≤ a) hab).trans
    (add_le_add (log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)) le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hc := (scale_pos hb).le
  have hrate : 0 ≤ (b-0.2055) := by linarith only [ha,hab]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg hrate hc) hp)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hx : 0 < (0.499899-b)/0.1165 := div_pos (by linarith only [hb]) (by norm_num)
  have hf : Kernel53.factor true N 0.1165 (rad N q) ≤
      3.562588 / ((0.499899-b)/0.1165) + 1/10^6 := by
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hs : log (Kernel53.level N 0.1165 (rad N q)) / log (Core53.z N 0.1165) =
        (0.499899-size N q)/0.1165 := by
      rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show 0.1165 ≤ 0.499899-size N q by linarith only [hu,hb])),
        log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
      field_simp [(log_pos hN).ne']
    have hs' : (0.499899-b)/0.1165 ≤ (0.499899-size N q)/0.1165 := div_le_div_of_nonneg_right (sub_le_sub_left hu.le _) (by norm_num)
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (hx.trans_le hs') ((div_le_iff₀ (by norm_num)).mpr (by linarith only [ha,hl]))]
    exact add_le_add ((div_le_div_of_nonneg_right BD07.constant_upper (hx.le.trans hs')).trans
      (div_le_div_of_nonneg_left (by norm_num) hx hs')) Positive54.eps_small
  have hh := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.1165).le)).trans
    (mul_le_mul_of_nonneg_right (density_product hn he) (by positivity))
  have hq0 : 0 ≤ 1 / ((q:ℝ)-1) := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hr : 0 ≤ rate N q := by unfold rate; linarith only [hl,ha]
  have hr' : rate N q ≤ (b-0.2055) := by unfold rate; linarith only [hu]
  rw [mainTerm,Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  unfold scale at *
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hr) hq0).trans ?_)
  · ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr'
    (by positivity)) hq0).trans_eq (by ring)

-- Endpoints and upper sums are rational throughout.
private def edge (i : ℕ) : ℚ := 0.2055 + (0.2945-0.2055)*(i:ℚ)/2048
private def value (i : ℕ) : ℚ :=
  let a := edge i
  let b := edge (i+1)
  (b-0.2055) * (9.6388 * (3.562588 / ((0.499899-b)/0.1165) + 1/10^6)) *
    (b/a-1+1/10^12)

set_option maxHeartbeats 200000000 in
private theorem numeric : ∑ i ∈ range 2048, value i ≤ 0.256515 := by decide +kernel

private theorem partial_sum (hn : threshold ≤ N) (he : Even N) (n : ℕ) (h : n ≤ 2048) :
    (∑ q ∈ band N 0.2055 (edge n), mainTerm N q) ≤
      ((∑ i ∈ range n, value i : ℚ) : ℝ) * H N := by
  induction n with
  | zero =>
    have z : ((edge 0:ℚ):ℝ) = 0.2055 := by norm_num [edge]
    simp [z,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 2048 := by exact_mod_cast h
    have h0 : 0.2055 ≤ (edge n:ℝ) := by
      unfold edge; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (edge n:ℝ) ≤ (edge (n+1):ℝ) := by unfold edge; push_cast; linarith
    have h2 : (edge (n+1):ℝ) ≤ 0.2945 := by unfold edge; push_cast; linarith only [hh]
    have heq : band N 0.2055 (edge (n+1)) =
        band N 0.2055 (edge n) ∪ band N (edge n) (edge (n+1)) := by
      ext q
      simp only [mem_union,mem_band]
      constructor
      · rintro ⟨hp,hd,hl,hu⟩
        rcases lt_or_ge (size N q) (edge n:ℝ) with ht|ht
        · exact Or.inl ⟨hp,hd,hl,ht⟩
        · exact Or.inr ⟨hp,hd,ht,hu⟩
      · rintro (⟨hp,hd,hl,hu⟩|⟨hp,hd,hl,hu⟩)
        · exact ⟨hp,hd,hl,hu.trans_le h1⟩
        · exact ⟨hp,hd,h0.trans hl,hu⟩
    have dis : Disjoint (band N 0.2055 (edge n)) (band N (edge n) (edge (n+1))) :=
      disjoint_left.mpr fun q hq hr ↦ (mem_band.mp hq).2.2.2.not_ge (mem_band.mp hr).2.2.1
    rw [heq,sum_union dis,sum_range_succ,Rat.cast_add,add_mul]
    refine add_le_add (ih (by omega)) ?_
    have hh' := cell hn he h0 h1 h2
    unfold value
    dsimp only
    push_cast
    exact hh'

theorem mass_upper (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 0.256515 * H N + 0.089000089 * totalErr N := by
  have h := (partial_sum hn he 2048 le_rfl).trans
    (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr numeric) (P13.hpos (above hn)).le)
  rw [show ((edge 2048:ℚ):ℝ) = 0.2945 by norm_num [edge]] at h
  push_cast at h
  exact (transfer hn he).trans (add_le_add h le_rfl)

/-- The part of due with exactly k labels below level 16. -/
def piece (N k : ℕ) := ∑ p ∈ trios N with (lowFactors N p).card = k, max (score N p) 0

theorem due_split (hn : threshold ≤ N) :
    due N = piece N 0 + piece N 1 + piece N 2 := by
  simp only [due,piece,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := two_low hn hp
  interval_cases e : (lowFactors N p).card <;> simp

theorem score_eq (N p : ℕ) :
    score N p = (∑ q ∈ lowFactors N p, rate N q) +
      0.178 - (lowFactors N p).card * 0.089 := by
  have hw : ∀ q ∈ lowFactors N p, pay N q = 0.089 - rate N q := by
    intro q hq
    have h : size N q < 0.2945 := lt_of_not_ge fun h =>
      (mem_filter.mp hq).2.not_ge (V20.level_ge h)
    rw [pay,y,max_eq_right (sub_nonneg.mpr h.le),rate]
    ring
  rw [score,cost_low,sum_congr rfl hw,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

def pairFee (N : ℕ) (u : Finset ℕ) := max ((∑ q ∈ u, size N q) - 0.411) 0

theorem pair_exact (hn : threshold ≤ N) :
    piece N 2 = ∑ u ∈ (G19.late N).powersetCard 2, pairFee N u * trioCount N (modulus u) := by
  rw [piece,sum_filter,← Article169.BG19.transpose N _ modulus (pairFee N)]
  refine sum_congr rfl fun p hp => ?_
  rw [← Article169.BG19.pair_eq,← low_eq hn hp]
  by_cases h : (lowFactors N p).card = 2
  · rw [ite_eq_left h,← h,powersetCard_self,sum_singleton,pairFee,score_eq]
    unfold rate
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    exact False.elim (h (le_antisymm (two_low hn hp) (hc ▸ card_le_card hs)))

def traffic (N p : ℕ) := ∑ q ∈ window N with q ∣ N-p, rate N q

private theorem traffic_nonneg (N p : ℕ) : 0 ≤ traffic N p :=
  sum_nonneg fun _ h => (rate_bounds (mem_filter.mp h).1).1

theorem rate_le (hp : p ∈ trios N) :
    (∑ q ∈ lowFactors N p, rate N q) ≤ traffic N p := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hv : p ∈ V20.survivors N := F01.core_subset_survivors N (F01.live_subset_core N (mem_filter.mp hp).1)
  let T := (lowFactors N p).filter fun q => 0.2055 ≤ size N q
  have sub : T ⊆ (window N).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hl,hx⟩ := mem_filter.mp hq
    obtain ⟨hf,hi⟩ := mem_filter.mp hl
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hf
    have hu : size N q < 0.2945 := lt_of_not_ge fun h => hi.not_ge (V20.level_ge h)
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hm),pr⟩,
      F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd,hx,hu⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun q h _ =>
    (rate_bounds (mem_filter.mp h).1).1)
  unfold T
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · exact sub_nonpos.mpr (by order)

theorem project (N : ℕ) : (∑ p ∈ BG11.active N, traffic N p) ≤ mass N := by
  simp only [traffic,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have h := Article169.BG11.counted (N := N) (by norm_num : (0.1165:ℝ) ≤ 0.1165) q
  rw [sum_boole] at h
  exact mul_le_mul_of_nonneg_left h (rate_bounds hq).1

theorem length_eq (hn : threshold ≤ N) (hp : p ∈ trios N) :
    (V20.low N (N-p)).length = (lowFactors N p).card := by
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have h := (F09.low_perm hn hr).length_eq
  rw [List.length_map,length_toList] at h
  rw [h]
  apply congrArg Finset.card
  ext q
  simp only [lowFactors,mem_filter]
  exact and_congr_right fun hm => (F09.level_iff_late hn hr hm).symm

theorem as_labels (hn : threshold ≤ N) (k : ℕ) :
    piece N k = ∑ p ∈ trios N with (V20.low N (N-p)).length = k, max (score N p) 0 := by
  rw [piece,sum_filter,sum_filter]
  exact sum_congr rfl fun p hp => by rw [length_eq hn hp]

/-- The same budget also pays the part of a single-low row exceeding 0.089. -/
def saved (N : ℕ) :=
  ∑ p ∈ trios N with (lowFactors N p).card = 1, max (score N p - 0.089) 0

def rest (N : ℕ) :=
  ∑ p ∈ trios N with (lowFactors N p).card = 1, min (max (score N p) 0) 0.089

theorem one_split (N : ℕ) : piece N 1 = rest N + saved N := by
  rw [piece,rest,saved,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total (score N p) 0.089 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),add_zero,min_eq_left (max_le h (by norm_num))]
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (by linarith : 0 ≤ score N p),
      min_eq_right h]
    ring

theorem joint_moment (N : ℕ) : piece N 2 + saved N ≤ mass N := by
  refine le_trans ?_ (project N)
  simp only [piece,saved,BG11.active,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have ht := traffic_nonneg N p
  have hu := rate_le hp
  have hx := score_eq N p
  by_cases hs : 0 < score N p
  · rw [ite_eq_left hs]
    by_cases h2 : (lowFactors N p).card = 2
    · rw [ite_eq_left h2,ite_eq_right (show (lowFactors N p).card ≠ 1 by omega),add_zero,
        max_eq_left hs.le]
      rw [h2] at hx
      push_cast at hx
      linarith only [hu,hx]
    rw [ite_eq_right h2,zero_add]
    split
    · next h =>
        rw [h] at hx
        push_cast at hx
        exact max_le (by linarith only [hu,hx]) ht
    · exact ht
  · simp [hs,max_eq_right (le_of_not_gt hs),
      max_eq_right (show score N p - 0.089 ≤ 0 by linarith)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    piece N 2 + saved N ≤ 0.256515 * H N + 0.089000089 * totalErr N :=
  (joint_moment N).trans (mass_upper hn he)

theorem two_small (hn : threshold ≤ N) (he : Even N) :
    piece N 2 ≤ 0.256515 * H N + 0.089000089 * totalErr N :=
  (le_add_of_nonneg_right (show 0 ≤ saved N from sum_nonneg fun _ _ => le_max_right _ _)).trans
    (joint hn he)

theorem due_upper (hn : threshold ≤ N) (he : Even N) :
    due N ≤ piece N 0 + rest N + 0.256515 * H N + 0.089000089 * totalErr N := by
  rw [due_split hn,one_split]
  linarith only [joint hn he]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    piece N 2 + saved N < 0.256515001 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  linarith only [joint hn he,hb,P13.hpos (above hn)]

/-- Identify the remaining empty word with the first-wave account. -/
theorem zero_eq (hn : threshold ≤ N) :
    piece N 0 = 0.178 * ((A76N01.large N).card : ℝ) := by
  have heq : ((trios N).filter fun p => (lowFactors N p).card = 0) = A76N01.large N := by
    ext p
    simp only [A76N01.large,mem_filter]
    exact and_congr_right fun hp => by rw [← length_eq hn hp,List.length_eq_zero_iff]
  rw [piece,← heq,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  have h := card_eq_zero.mp (mem_filter.mp hp).2
  rw [score_eq,h]
  norm_num

/-- Effective balance after paying the two-low slice and the top of the
one-low slice. The other terms still include the dead sector. -/
theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.201444485797357109 * H N + 0.334818 * (H N / log N) +
        0.178 * R70A12.markedErr N - 9.997014089 * totalErr N <
      0.178 * (D b170 N : ℝ) + 0.178 * ((Cut.dead N).card : ℝ) +
        0.178 * ((A76N01.large N).card : ℝ) + rest N := by
  have h := Clip76.lower hn he
  unfold Clip76.mass at h
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)] at h
  have hu := due_upper hn he
  rw [zero_eq hn] at hu
  linarith only [h,hu,BG09.candidate_cost hn,P13.hpos (above hn)]

open Filter in
theorem balance_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.201444485797357108 * H N <
      0.178 * (D b170 N : ℝ) + 0.178 * ((Cut.dead N).card : ℝ) +
        0.178 * ((A76N01.large N).card : ℝ) + rest N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hp,hb,hm,div_nonneg hp.le (Real.log_natCast_nonneg N),balance hn he]

#print axioms pair_exact
#print axioms as_labels
#print axioms joint
#print axioms two_small
#print axioms eventual
#print axioms balance_eventual
end Article169.B76N02
