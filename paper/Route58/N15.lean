import Route58.Base58
import Route57.M15

/-! Gain from retaining the actual logarithmic size of the first prime.
The pair level and the absolute discrepancy estimate are those of BM15. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.BN15
open Finset Real Sift GoldbachBelowTwo.Sieve
open Base57 (pay)
open Anchor57 (pairs paid)
open BE07 (radius)
attribute [local irreducible] Mertens52.eps

variable {N i r q : ℕ}

private def edge (i : ℕ) := Tables.edges.getD i 0
private def baseline (i : ℕ) := (0.394899 - edge i) * 11.49
private def ceiling (i : ℕ) := (0.499899 - 100/1149 - edge i) * 11.49
private def endpoint (i : ℕ) := max 3 (ceiling i)
private def height (i : ℕ) : ℚ :=
  (([5560893, 4300859, 3153833, 1810162, 986157, 2320] : List ℕ).getD i 0 : ℚ) / 10^7
private def delay (i : ℕ) := 3.562588 * height i / (endpoint i - 1)
private def floorF (i : ℕ) := 3.56214 / baseline i

/-- Certified decrease per unit of logarithmic slack in the anchor. -/
def rate (i : ℕ) : ℚ :=
  (([87459, 151219, 222174, 322316, 393350, 488138, 552117, 640833,
     713989, 734573, 758402, 916564, 1025148, 1175713, 1418039, 1562779] : List ℕ).getD i 0 : ℚ) / 10^5

private def poly (x : ℚ) := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem cert : ∀ i ∈ range 16,
    0 ≤ rate i ∧ 0 ≤ height i ∧ endpoint i ≤ 5 ∧ endpoint i - 2 ≤ poly (height i) ∧
    0 < baseline i ∧ rate i * ceiling i ≤ 11.49 * (floorF i - delay i) := by
  decide +kernel

private theorem normalization : 3.56214 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 10).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ, Nat.factorial]

private theorem delay_le (hi : i < 16) {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ ceiling i) :
    buchstabf cBuchstab (t-1) ≤ (delay i:ℝ) := by
  obtain ⟨_,hy,he,hl,_⟩ := cert i (mem_range.mpr hi)
  have h3 : (3:ℝ) ≤ endpoint i := by exact_mod_cast (le_max_left 3 (ceiling i))
  have h5 : (endpoint i:ℝ) ≤ 5 := by exact_mod_cast he
  have hv : t ≤ (endpoint i:ℝ) := hu.trans (Rat.cast_le.mpr (le_max_right 3 (ceiling i)))
  have hz : (0:ℝ) ≤ height i := by exact_mod_cast hy
  have h := (Rat.cast_le (K := ℝ)).mpr hl
  unfold poly at h
  push_cast at h
  have hlog := (log_le_iff_le_exp (show (0:ℝ) < (endpoint i:ℝ)-2 by linarith)).mpr
    (h.trans (sum_le_exp_of_nonneg hz 10))
  refine (buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr (sub_nonneg.mpr ht))
    (Set.mem_Ici.mpr (sub_nonneg.mpr (ht.trans hv))) (sub_le_sub_right hv 1)).trans ?_
  rw [buchstabf_eq_on_2_4 _ (by linarith) (by linarith),
    show (endpoint i:ℝ)-1-1 = (endpoint i:ℝ)-2 by ring]
  unfold delay
  push_cast
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hlog cBuchstab_pos.le).trans
    (mul_le_mul_of_nonneg_right BD07.constant_upper hz)) (by linarith)

private theorem normalized_lower {s : ℝ} (hs : 1 ≤ s) :
    3.56214 ≤ s * buchstabF cBuchstab s := by
  refine normalization.trans ?_
  rcases le_total s 3 with h | h
  · have hp := zero_lt_one.trans_le hs
    rw [buchstabF_on_zero_three _ hp h, mul_div_cancel₀ _ hp.ne']
  · have h₁ := (buchstabF_sandwich cBuchstab_pos (by norm_num : (2:ℝ) ≤ 3) h).1
    rw [buchstabF_on_zero_three _ (by norm_num) le_rfl,
      mul_div_cancel₀ _ (by norm_num)] at h₁
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
      (buchstabf_nonneg cBuchstab_pos.le _))).trans h₁

/-- In the initial interval the numerator is constant. Above it the
delayed lower sieve function bounds the increase of the numerator. -/
theorem decrease (hi : i < 16) {s t d : ℝ} (hs : 1 ≤ s) (hs' : s ≤ baseline i)
    (ht : t ≤ ceiling i) (hd : 0 ≤ d) (hd' : d ≤ 0.018) (he : t = s + 11.49*d) :
    buchstabF cBuchstab t + (rate i:ℝ)*d ≤ buchstabF cBuchstab s := by
  obtain ⟨hk,_,_,_,hb,hc⟩ := cert i (mem_range.mpr hi)
  have hb' : (0:ℝ) < baseline i := by exact_mod_cast hb
  have hk' : (0:ℝ) ≤ rate i := by exact_mod_cast hk
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  have hst : s ≤ t := by linarith only [he,hd]
  have hs0 := zero_lt_one.trans_le hs
  have ht0 := hs0.trans_le hst
  have hf : 0 ≤ buchstabF cBuchstab s :=
    (buchstabf_nonneg cBuchstab_pos.le _).trans (buchstabf_lt_buchstabF cBuchstab_pos hs0).le
  have hf' : (floorF i:ℝ) ≤ buchstabF cBuchstab s := by
    unfold floorF
    push_cast
    rw [div_le_iff₀ hb', mul_comm]
    exact (normalized_lower hs).trans (mul_le_mul_of_nonneg_right hs' hf)
  have hdiff : t * buchstabF cBuchstab t ≤
      s * buchstabF cBuchstab s + (t-s)*(delay i:ℝ) := by
    have hf₀ := delay_le hi (hs.trans hst) ht
    rcases le_total t 3 with h | h
    · rw [buchstabF_on_zero_three _ ht0 h, buchstabF_on_zero_three _ hs0 (hst.trans h),
        mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ hs0.ne']
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst)
        ((buchstabf_nonneg cBuchstab_pos.le _).trans hf₀))
    have hs2 : 2 ≤ s := by linarith only [he,hd',h]
    exact (buchstabF_sandwich cBuchstab_pos hs2 hst).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf₀ (sub_nonneg.mpr hst)))
  have hk₁ : (rate i:ℝ)*t ≤ 11.49 * (buchstabF cBuchstab s - (delay i:ℝ)) := by
    linarith only [hc',mul_le_mul_of_nonneg_left ht hk',hf']
  apply le_of_mul_le_mul_left _ ht0
  have hgap := mul_le_mul_of_nonneg_right hk₁ hd
  rw [show t-s = 11.49*d by linarith only [he]] at hdiff
  linarith only [hdiff,hgap,congrArg (fun z : ℝ => z * buchstabF cBuchstab s) he]


def gap (N r : ℕ) := 0.105 - V04.size N r

private theorem gap_bounds (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0) :
    0 ≤ gap N r ∧ gap N r ≤ 0.018 := by
  have h := (I17.late_range hn (mem_filter.mp (mem_filter.mp hr).1).1).1
  have hx : r < Cut.z N (Range52.edge (0+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn (by decide : 0 < 16) hr)).1).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : log r/log N ≤ 0.105 := by
    rw [div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
    rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at hx
    have hr' := (Prime55.facts hn (mem_filter.mp hr).1).1.pos
    exact log_le_log (by positivity) (Nat.lt_ceil.mp hx).le
  unfold ordinary at h
  unfold gap V04.size
  exact ⟨sub_nonneg.mpr hu, by linarith only [h]⟩

private theorem param (hn : threshold ≤ N) {a : ℝ} (ha : ordinary ≤ a) :
    Kernel53.factor true N ordinary ((N:ℝ)^a) =
      buchstabF cBuchstab (a*11.49) + 25000 * Mertens52.eps := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have h : log (Kernel53.level N ordinary ((N:ℝ)^a)) / log (Core53.z N ordinary) =
      a * 11.49 := by
    rw [Kernel53.level, Core53.z, max_eq_right (rpow_le_rpow_of_exponent_le hN.le ha),
      log_rpow h0, log_rpow h0, ordinary]
    rw [div_eq_iff (by positivity : (100:ℝ)/1149 * log N ≠ 0)]
    ring
  simp only [Kernel53.factor,h,ite_true]

/-- Evaluate the actual quotient even on the diagonal. This makes the
rectangular majorant nonnegative before the diagonal is discarded. -/
def actual (N r q : ℕ) :=
  Kernel53.factor true N ordinary ((N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q))
private def old (N q : ℕ) := Kernel53.factor true N ordinary (BM15.partner N q)

theorem factor (hn : threshold ≤ N) (hi : i < 16) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N i) :
    0 ≤ actual N r q ∧ actual N r q + (rate i:ℝ) * gap N r ≤ old N q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hq' := (Prime55.facts hn (mem_filter.mp hq).1).1
  obtain ⟨hd,hd'⟩ := gap_bounds hn hr
  have hlow : (edge i:ℝ) ≤ V04.size N q := by
    have hc : Cut.z N (Range52.edge i) ≤ q := le_of_not_gt fun h =>
      (mem_sdiff.mp (BL09.band_subset hn hi hq)).2 (mem_filter.mpr ⟨mem_range.mpr h,hq'⟩)
    rw [V04.size,le_div_iff₀ hl,← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hc)
  have high : V04.size N q < 0.2945 :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).2
  have hlo : 100/1149 ≤ V04.size N r :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hr).1).1).1
  let v := 0.394899 - V04.size N q
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have he : u = v + gap N r := by unfold u v gap; ring
  have hv : ordinary ≤ v := by unfold ordinary v; linarith only [high]
  have hu := hv.trans (show v ≤ u by linarith only [he,hd])
  have hs : 1 ≤ v*11.49 := by unfold ordinary at hv; linarith only [hv]
  have hb : v * 11.49 ≤ (baseline i:ℝ) := by
    unfold baseline v
    push_cast
    linarith only [hlow]
  have hc : u * 11.49 ≤ (ceiling i:ℝ) := by
    unfold ceiling u
    push_cast
    linarith only [hlow,hlo]
  have h := decrease hi hs hb hc hd hd' (by rw [he]; ring)
  have hm : (N:ℝ) ^ u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (log r/log N + log q/log N) by rfl, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log r/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hr0,exp_log hq0]
  have hm' : (N:ℝ)^v = BM15.partner N q := by
    rw [show v = 0.394899 - log q/log N by rfl, rpow_sub h0,
      rpow_def_of_pos h0 (log q/log N), mul_div_cancel₀ _ hl.ne',exp_log hq0, BM15.partner]
  rw [actual,old,← hm,← hm',param hn hu,param hn hv]
  have hf := (buchstabf_nonneg cBuchstab_pos.le _).trans
    (buchstabf_lt_buchstabF cBuchstab_pos (by linarith only [he,hd,hs] : 0 < u*11.49)).le
  constructor
  · rw [S12.preGen_error]
    positivity
  · linarith only [h]


private def moment (i : ℕ) (a : ℚ) : ℚ :=
  a * (BL09.width i - 2/10^9) - (edge (i+1) - edge i + 1/10^12)

private theorem lower_moment (hn : threshold ≤ N) (hi : i < 16) {a : ℚ} (ha : 0 ≤ a) :
    (moment i a:ℝ) ≤ ∑ p ∈ J12a.band N i, ((a:ℝ)-V04.size N p)*Z13.a p := by
  have h := sub_le_sub (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hi)
    (Rat.cast_nonneg.mpr ha : (0:ℝ) ≤ a)) (BE15.moment hn hi)
  unfold moment
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,V04.size,mul_one_div]
  exact h

def saving (i : ℕ) : ℚ := moment 0 0.105 * (rate i * moment i 0.2945)

private theorem moments_pos : ∀ i ∈ range 16,
    0 ≤ moment 0 0.105 ∧ 0 ≤ moment i 0.2945 := by decide +kernel

theorem numeric : (0.00096328544:ℝ) ≤ ∑ i ∈ range 16, (saving i:ℝ) := by
  have h : (96328544/10^11 : ℚ) ≤ ∑ i ∈ range 16, saving i := by decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  exact le_trans (by norm_num) hh

def term (N : ℕ) (z : ℕ × ℕ) :=
  Z13.a z.1 * (pay N z.2 * (actual N z.1 z.2 / ((z.2:ℝ)-1)))

private theorem local_pos (hn : threshold ≤ N) (hq : q ∈ J12a.band N i) :
    0 ≤ Z13.a q := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le))

private theorem old_nonneg (hn : threshold ≤ N) (hq : q ∈ J12a.band N i) :
    0 ≤ pay N q * (old N q / ((q:ℝ)-1)) := by
  have ho : 0 ≤ old N q := by
    have hb : (0:ℝ) < Core53.z N ordinary := rpow_pos_of_pos
      (by exact_mod_cast zero_lt_one.trans (above hn)) _
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hz : 0 < log (Core53.z N ordinary) := by
      rw [Core53.z,log_rpow (zero_lt_one.trans hN)]
      exact mul_pos (by norm_num [ordinary]) (log_pos hN)
    have ht : 0 < log (Kernel53.level N ordinary (BM15.partner N q)) / log (Core53.z N ordinary) :=
      div_pos (hz.trans_le (log_le_log hb (le_max_left _ _))) hz
    have hf := (buchstabf_nonneg cBuchstab_pos.le _).trans
      (buchstabf_lt_buchstabF cBuchstab_pos ht).le
    unfold old
    simp only [Kernel53.factor,ite_true,S12.preGen_error]
    positivity
  have hq1 := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
  exact mul_nonneg (BG01.pay_nonneg _ _) (div_nonneg ho
    (sub_nonneg.mpr (by exact_mod_cast hq1)))

/-- Average the slack using a first moment in each coordinate. The extension
to the diagonal is used only for the nonnegative analytic summand. -/
theorem rectangle (hn : threshold ≤ N) (hi : i < 16) :
    (∑ z ∈ pairs N i, term N z) + (saving i:ℝ) ≤
      (BL09.width 0:ℝ) * (BM15.budget i:ℝ) := by
  let R := J12a.band N 0
  let Q := J12a.band N i
  have hk : (0:ℝ) ≤ rate i := by exact_mod_cast (cert i (mem_range.mpr hi)).1
  have hx : (moment 0 0.105:ℝ) ≤ ∑ r ∈ R, gap N r * Z13.a r := by
    have h := lower_moment hn (by decide : 0 < 16) (by norm_num : (0:ℚ) ≤ 0.105)
    rw [show ((0.105:ℚ):ℝ) = 0.105 by norm_num] at h
    exact h
  have hy : (moment i 0.2945:ℝ) ≤ ∑ q ∈ Q, pay N q * Z13.a q := by
    have h := lower_moment hn hi (by norm_num : (0:ℚ) ≤ 0.2945)
    rw [show ((0.2945:ℚ):ℝ) = 0.2945 by norm_num] at h
    refine h.trans_eq (sum_congr rfl fun q hq => ?_)
    rw [BG01.pay_eq hn (mem_filter.mp hq).1,Base57.y]
  obtain ⟨h₁,h₂⟩ := moments_pos i (mem_range.mpr hi)
  have h₁' := (Rat.cast_nonneg (K := ℝ)).mpr h₁
  have h₂' := (Rat.cast_nonneg (K := ℝ)).mpr h₂
  have hsave : (saving i:ℝ) ≤
      (∑ r ∈ R, gap N r * Z13.a r) * ((rate i:ℝ) * ∑ q ∈ Q, pay N q * Z13.a q) := by
    rw [saving,Rat.cast_mul,Rat.cast_mul]
    exact mul_le_mul hx (mul_le_mul_of_nonneg_left hy hk)
      (mul_nonneg hk h₂') (h₁'.trans hx)
  have hfull : (∑ z ∈ pairs N i, term N z) ≤ ∑ z ∈ R ×ˢ Q, term N z := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => ?_
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    have hq1 := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    exact mul_nonneg (local_pos hn hr) (mul_nonneg (BG01.pay_nonneg _ _)
      (div_nonneg (factor hn hi hr hq).1 (sub_nonneg.mpr (by exact_mod_cast hq1))))
  have h0 : (∑ r ∈ R, Z13.a r) ≤ (BL09.width 0:ℝ) :=
    BL09.band_numeric hn (by decide : 0 < 16)
  have hu : (∑ q ∈ Q, pay N q * (old N q / ((q:ℝ)-1))) ≤ (BM15.budget i:ℝ) :=
    BM15.integrated hn hi (D := BM15.partner N) (fun _ _ => le_rfl)
  refine (add_le_add hfull hsave).trans (le_trans ?_ (mul_le_mul h0 hu
    (sum_nonneg fun _ hq => old_nonneg hn hq)
    ((sum_nonneg fun _ hr => local_pos hn hr).trans h0)))
  rw [sum_product,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have k := mul_le_mul_of_nonneg_left (factor hn hi hr hq).2
    (mul_nonneg (local_pos hn hr) (mul_nonneg (BG01.pay_nonneg N q) (local_pos hn hq)))
  unfold term
  simp only [Z13.a,div_eq_mul_inv] at k ⊢
  linarith only [k]


theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, term N z) ≤
      0.187682164 * 0.195959328 - 0.00096328544 := by
  have h := sum_le_sum (s := range 16) (fun _ hi => rectangle hn (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum,
    show (BL09.width 0:ℝ) = 0.187682164 by norm_num [BL09.width,List.getD]] at h
  linarith only [h, numeric, BM15.budget_sum]

-- Same level and signed progression discrepancy as BM15.
private def err (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)|

private theorem point (hn : threshold ≤ N) (he : Even N) (hi : i < 16)
    {z : ℕ × ℕ} (hz : z ∈ pairs N i) :
    pay N z.2 * Anchor57.actual N z ≤
      12.902353 * H N * term N z + 0.207468 * err N {z.1,z.2} := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let t : Finset ℕ := {z.1,z.2}
  have hv : 1 / ((modulus t).totient:ℝ) = Z13.a z.1 * Z13.a z.2 := by
    have ht : ∀ p ∈ t, p.Prime := by
      intro p hp
      rcases mem_insert.mp hp with h | h
      · exact h.symm ▸ pr
      · exact (mem_singleton.mp h).symm ▸ pq
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hne]
  have hprice :
      Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N) =
        (T09.X N * Q11.density (small N ordinary)) *
          (Z13.a z.1 * (actual N z.1 z.2 / ((z.2:ℝ)-1))) := by
    have ht : Kernel53.factor true N ordinary (radius N t) = actual N z.1 z.2 := by
      rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
      rfl
    rw [Ideal53.price,ht,show Z13.a z.1 * (actual N z.1 z.2 / ((z.2:ℝ)-1)) =
      actual N z.1 z.2 * (Z13.a z.1 * Z13.a z.2) by unfold Z13.a; ring,← hv]
    ring
  have ht : Anchor57.actual N z ≤
      Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N) + err N t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (radius N t)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  rw [hprice] at ht
  have hpay : pay N z.2 ≤ 0.207468 := by
    rw [BG01.pay_eq hn (mem_filter.mp hq).1]
    have h := (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1
    unfold Base57.y V04.size
    unfold ordinary at h
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left ht (BG01.pay_nonneg _ _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hpay (abs_nonneg _))
  have h0 : 0 ≤ term N z := mul_nonneg (local_pos hn hr)
    (mul_nonneg (BG01.pay_nonneg _ _) (div_nonneg (factor hn hi hr hq).1
      (sub_nonneg.mpr (by exact_mod_cast pq.one_le))))
  exact le_trans (le_of_eq (by unfold term; ring))
    (mul_le_mul_of_nonneg_right (Integrated56.product hn he) h0)

theorem paid_le (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    paid N i ≤ 12.902353 * H N * (∑ z ∈ pairs N i, term N z) +
      1.244808 * Charge55.totalErr N := by
  have herr : (∑ z ∈ pairs N i, err N {z.1,z.2}) ≤ 6 * Charge55.totalErr N :=
    BM15.error hn he hi
  refine le_trans (sum_le_sum fun _ hz => point hn he hi hz) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left herr
    (by norm_num : (0:ℝ) ≤ 0.207468)).trans_eq (by ring))

/-- Actual anchor levels reduce the main charge. The same distribution
estimate is multiplied by the maximal payment on a late prime. -/
theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, Anchor57.paid N i) ≤
      0.462095003 * H N + 19.916928 * Charge55.totalErr N := by
  refine (sum_le_sum fun _ hi => paid_le hn he (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hp := P13.hpos (above hn)
  refine add_le_add ?_ (le_of_eq (by norm_num; ring))
  exact (mul_le_mul_of_nonneg_left (integrated hn)
    (by positivity : 0 ≤ 12.902353 * H N)).trans (by linarith only [hp])

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ i ∈ range 16, Anchor57.paid N i) < 0.462095004 * H N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.173751296 * H N < Anchor57.mass N := by
  rw [BM01.mass hn]
  linarith only [bound hn he hb, BE11.level0_numeric hn he hb]

theorem bonus (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.17382856 * H N < Base58.bonus N := by
  have h := BM19.mass_gain_lower N
  rw [← Band55.count_band] at h
  unfold Base58.bonus
  linarith only [h,lower hn he hb,BE11.level0_numeric hn he hb,P13.hpos (above hn)]


/-- Supply any anchor count and gain, without importing another estimate
from this batch. -/
theorem combine (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {c g : ℝ} (hc : c * H N ≤ J12a.bandCount N 0)
    (hg : Anchor57.mass N + g * H N ≤ Base58.bonus N) :
    (0.265 * c - 0.462095004 + g) * H N < Base58.bonus N := by
  linarith only [hc,hg,BM01.mass hn,bound hn he hb]

end Article169.BN15
