import Coupled69
import R66A17

/-! All nineteen angular tariffs. The three overlapping prefixes retain the
excluded survivor incidences with their actual multiplicities. The variable
radius is the same for every occurrence of a mark. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.R70A11
open Finset Real Filter Tables Pricing Angle Sift GoldbachBelowTwo.Sieve
open private Article169.R66A17.pool_of_live
  Article169.R66A17.bounds Article169.R66A17.subset_block Article169.R66A17.moment
  Article169.R66A17.reciprocal_lower Article169.R66A17.kernel Article169.R66A17.cost
  Article169.R66A17.split_cost from R66A17
open private Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
open R66A17
open BD15 (rate)
attribute [local irreducible] Mertens52.eps
variable {N q k : ℕ} {a b : ℝ}

/-- Rejected incidences, counted once per marked prime in the prefix. -/
def excluded (N k : ℕ) : ℝ :=
  ∑ q ∈ V04.band N lo (U18.endpoint k), (((V20.survivors N).filter fun p ↦
    q ∣ N-p ∧ (p ∉ Exceptions.clean N ∨ Two (N-p))).card : ℝ)

theorem excluded_nonneg (N k : ℕ) : 0 ≤ excluded N k :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem fibers (N k : ℕ) :
    V19.prefixAP N (U20.liveWeight N) k =
      ∑ q ∈ V04.band N lo (U18.endpoint k), ((U20.fiber N q).card : ℝ) := by
  have eq : V04.band N lo (U18.endpoint k) =
      (V19.interval N (primes N) 0 k).filter (fun q ↦ ¬ q ∣ N) := by
    have hl : U18.endpoint 0 = lo := by
      rw [U18.endpoint, show cuts.getD 0 0 = 483039600 from rfl, Nat.cast_ofNat]
      rfl
    ext q
    rw [V04.mem_band, mem_filter, V19.interval, mem_filter, hl, V04.size]
    tauto
  rw [V19.prefixAP_live, eq]
  symm
  refine sum_subset (filter_subset _ _) fun q hq h ↦ ?_
  have he : U20.fiber N q = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨hl, hd⟩ := mem_filter.mp hp
    exact h (mem_filter.mpr ⟨hq, F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hl)
      (mem_filter.mp (mem_filter.mp hq).1).2 hd⟩)
  rw [he, card_empty, Nat.cast_zero]

theorem exact_prefix (N k : ℕ) :
    V19.prefixAP N (U20.liveWeight N) k + excluded N k =
      ∑ q ∈ V04.band N lo (U18.endpoint k), S14.count N q := by
  rw [fibers, excluded, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  let s := (V20.survivors N).filter fun p ↦ q ∣ N-p
  have hs : U20.fiber N q ⊆ s := by
    intro p hp
    obtain ⟨hl, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl, (mem_filter.mp hl).2.1⟩, hd⟩
  have hd : s \ U20.fiber N q = (V20.survivors N).filter (fun p ↦
      q ∣ N-p ∧ (p ∉ Exceptions.clean N ∨ Two (N-p))) := by
    ext p
    constructor
    · intro h
      obtain ⟨h, hh⟩ := mem_sdiff.mp h
      obtain ⟨h, hq⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨h, hq, or_iff_not_imp_left.mpr fun hc ↦ ?_⟩
      by_contra ht
      exact hh (mem_filter.mpr ⟨mem_filter.mpr
        ⟨not_not.mp hc, (mem_filter.mp h).2, ht⟩, hq⟩)
    · intro h
      obtain ⟨h, hq, hf⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,hq⟩, fun e ↦ ?_⟩
      obtain ⟨hc, _, ht⟩ := mem_filter.mp (mem_filter.mp e).1
      exact hf.elim (fun hn ↦ hn hc) ht
  rw [← hd, add_comm, ← Nat.cast_add, card_sdiff_add_card_eq_card hs]
  rfl

private theorem late (hn : threshold ≤ N) (hb : b ≤ 0.281) :
    V04.band N lo b ⊆ G19.late N := by
  intro q hq
  obtain ⟨hp, hd, hl, hu⟩ := V04.mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨F18.mem_late.mpr ⟨pr, ?_, (F18.low_iff (above hn) pr).mp ?_⟩, hd⟩
  · by_contra! h
    have hm : q ∈ small N ordinary := by
      rw [R55.small_eq hn]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h, pr⟩, hd⟩
    exact (mem_filter.mp hm).2.1.not_ge (le_trans (by norm_num [ordinary,lo]) hl)
  · by_contra! h
    have ht := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ V04.size N q at ht
    push_cast at ht
    linarith only [ht, hu, hb]

private theorem panel (hn : threshold ≤ N) (ha : 0.262 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.281)
    (u : ℝ) (hu : 4.000506 / ((0.499899-a)*(0.499899-b)) *
      (b-a+1/10^12 - (a+b-0.499899) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ u) :
    Article169.R66A17.cost N a b ≤ u := by
  let c := a+b-0.499899
  let m := 4.000506 / ((0.499899-a)*(0.499899-b))
  have hc : 0 ≤ c := by unfold c; linarith
  have ha' : 0 < 0.499899-a := by linarith
  have hb' : 0 < 0.499899-b := by linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := Article169.R66A17.moment hn (by linarith : 0.01 ≤ a) hab
  have h2 := Article169.R66A17.reciprocal_lower hn (by linarith : 0.01 ≤ a) hab (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sub_le_sub h1
    (mul_le_mul_of_nonneg_left h2 hc)) hm).trans hu)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hp, hl, hr⟩ := Article169.R66A17.bounds hn hq
  have hx : 0 < 0.499899 - V04.size N q := by linarith
  rw [mul_one_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  unfold Article169.R66A17.kernel m c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]

private theorem scalar (hn : threshold ≤ N) (he : Even N) (hb : b ≤ 0.281)
    (hq : q ∈ V04.band N lo b) :
    Charge55.scalar N (BL18.radius N q) ≤ Article169.R66A17.kernel (V04.size N q) *
      (0.999998799 * H N) := by
  obtain ⟨hp, _, hq₀, hq₁⟩ := V04.mem_band.mp hq
  unfold lo at hq₀
  have hq₁ := hq₁.trans_le hb
  let x := V04.size N q
  let t := (0.499899 - x) * 1149 / 100
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hp).2.pos
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hx : 0 < 0.499899 - x := by unfold x; linarith only [hq₁]
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 3 := by unfold t x; linarith only [hq₀]
  have hd : (N:ℝ)^(0.499899 - x) ≤ BL18.radius N q := by
    rw [BL18.radius, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, V04.size, mul_div_cancel₀ _ hl.ne', exp_log hq']]
  have hF : buchstabF cBuchstab t ≤ 3.562588 / t := by
    rw [buchstabF_on_zero_three _ ht hu]
    exact div_le_div_of_nonneg_right BD07.constant_upper ht.le
  have hf : Kernel53.factor true N ordinary (BL18.radius N q) ≤ 3.562591 / t := by
    refine (BL07.ordinary_le hn hd ht (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ ht]
    linarith only [hu]
  have hdens := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hden0 := (positive_density he ordinary).le
  unfold Charge55.scalar
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hden0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (R66A03.mass_le hn) (mul_le_mul_of_nonneg_right hdens
    (by positivity : 0 ≤ 3.562591 / t)) (by positivity) (by positivity)).trans ?_
  calc
    _ = (1.000000000001 * 1.12291902 * 3.562591) / (0.499899-x) * H N := by
      unfold t ordinary H
      field_simp
    _ ≤ (4.000506 * 0.999998799) / (0.499899-x) * H N :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hx.le)
        (P13.hpos (above hn)).le
    _ = _ := by unfold Article169.R66A17.kernel x; ring

/-- Error on just the charged part of level 15. -/
def localErr (N : ℕ) :=
  ∑ q ∈ V04.band N lo (U18.endpoint 19), Charge55.excess N (BL18.radius N) q

private theorem last_cut : U18.endpoint 19 = 514960256 / 1838400000 := by
  rw [U18.endpoint, show cuts.getD 19 0 = 514960256 from rfl, Nat.cast_ofNat]

private theorem last_le : U18.endpoint 19 ≤ 0.281 := by rw [last_cut]; norm_num

theorem localErr_nonneg (N : ℕ) : 0 ≤ localErr N :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem localErr_le (hn : threshold ≤ N) (he : Even N) :
    localErr N ≤ 3 * Charge55.totalErr N :=
  (sum_le_sum_of_subset_of_nonneg (f := Charge55.excess N (BL18.radius N))
    (late hn last_le) (fun _ _ _ ↦ abs_nonneg _)).trans
      (Charge55.error hn he (BD19.admissible hn))

/-- Use one common local error for the three nested prefixes. -/
private theorem prefix_bound (hn : threshold ≤ N) (he : Even N) {u : ℝ}
    (hk : U18.endpoint k ≤ U18.endpoint 19)
    (hc : Article169.R66A17.cost N lo (U18.endpoint k) ≤ u) :
    V19.prefixAP N (U20.liveWeight N) k + excluded N k ≤
      u * (0.999998799 * H N) + localErr N := by
  have hb := hk.trans last_le
  have sub : V04.band N lo (U18.endpoint k) ⊆ V04.band N lo (U18.endpoint 19) := by
    intro q hq
    obtain ⟨hp, hd, hl, hu⟩ := V04.mem_band.mp hq
    exact V04.mem_band.mpr ⟨hp,hd,hl,hu.trans_le hk⟩
  have herr : (∑ q ∈ V04.band N lo (U18.endpoint k),
      Charge55.excess N (BL18.radius N) q) ≤ localErr N :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ abs_nonneg _
  have hH := P13.hpos (above hn)
  have hm : (∑ q ∈ V04.band N lo (U18.endpoint k),
      Article169.R66A17.kernel (V04.size N q) / ((q:ℝ)-1)) ≤ u := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.R66A17.subset_block hn) ?_) hc
    intro q hq _
    obtain ⟨hp, _, hu⟩ := Article169.R66A17.bounds hn hq
    have hpos : 0 < 0.499899 - V04.size N q := by linarith only [hu, hb]
    exact div_nonneg (div_nonneg (by norm_num) hpos.le)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [exact_prefix]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) herr)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦
    (Charge55.pointwise hn he (late hn hb hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (scalar hn he hb hq)
    (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le))

private theorem step (hn : threshold ≤ N) {u v : ℝ}
    (prev : Article169.R66A17.cost N lo a ≤ u)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ 0.281)
    (hu : 4.000506 / ((0.499899-a)*(0.499899-b)) *
      (b-a+1/10^12 - (a+b-0.499899) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ v-u) :
    Article169.R66A17.cost N lo b ≤ v := by
  rw [Article169.R66A17.split_cost hn ha hab]
  have h := panel hn (le_trans (by norm_num [lo]) ha) hab hb (v-u) hu
  linarith only [prev,h]

private theorem integral1 (hn : threshold ≤ N) :
    Article169.R66A17.cost N lo (498543918 / 1838400000) ≤ 0.54260592773 := by
  have p1 := panel hn (by norm_num [lo] : 0.262 ≤ lo)
    (by norm_num [lo] : lo ≤ 484977639 / 1838400000) (by norm_num)
    0.06769733302 (by norm_num [lo])
  have p2 : Article169.R66A17.cost N lo (486915679 / 1838400000) ≤ 0.13542646228 :=
    step hn p1 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p3 : Article169.R66A17.cost N lo (488853719 / 1838400000) ≤ 0.20318980268 :=
    step hn p2 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p4 : Article169.R66A17.cost N lo (490791759 / 1838400000) ≤ 0.27098981142 :=
    step hn p3 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p5 : Article169.R66A17.cost N lo (492729798 / 1838400000) ≤ 0.33882891862 :=
    step hn p4 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p6 : Article169.R66A17.cost N lo (494667838 / 1838400000) ≤ 0.40670966789 :=
    step hn p5 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p7 : Article169.R66A17.cost N lo (496605878 / 1838400000) ≤ 0.47463450686 :=
    step hn p6 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p8 : Article169.R66A17.cost N lo (498543918 / 1838400000) ≤ 0.54260592773 :=
    step hn p7 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact p8

theorem prefix1 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 1 + excluded N 1 ≤
      0.54260592773 * (0.999998799 * H N) + localErr N := by
  have hk : U18.endpoint 1 = 498543918 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 1 0 = 498543918 from rfl, Nat.cast_ofNat]
  exact prefix_bound hn he (by rw [hk,last_cut]; norm_num) (hk.symm ▸ integral1 hn)

private theorem integral5 (hn : threshold ≤ N) :
    Article169.R66A17.cost N lo (502191993 / 1838400000) ≤ 0.67068722634 := by
  have p8 := integral1 hn
  have p9 : Article169.R66A17.cost N lo (500367955 / 1838400000) ≤ 0.60662377252 :=
    step hn p8 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p10 : Article169.R66A17.cost N lo (502191993 / 1838400000) ≤ 0.67068722634 :=
    step hn p9 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact p10

theorem prefix5 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 5 + excluded N 5 ≤
      0.67068722634 * (0.999998799 * H N) + localErr N := by
  have hk : U18.endpoint 5 = 502191993 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 5 0 = 502191993 from rfl, Nat.cast_ofNat]
  exact prefix_bound hn he (by rw [hk,last_cut]; norm_num) (hk.symm ▸ integral5 hn)

private theorem integral19 (hn : threshold ≤ N) :
    Article169.R66A17.cost N lo (514960256 / 1838400000) ≤ 1.12058529889 := by
  have p10 := integral5 hn
  have p11 : Article169.R66A17.cost N lo (504016030 / 1838400000) ≤ 0.73479832265 :=
    step hn p10 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p12 : Article169.R66A17.cost N lo (505840068 / 1838400000) ≤ 0.79895924469 :=
    step hn p11 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p13 : Article169.R66A17.cost N lo (507664105 / 1838400000) ≤ 0.86317204474 :=
    step hn p12 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p14 : Article169.R66A17.cost N lo (509488143 / 1838400000) ≤ 0.92743892596 :=
    step hn p13 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p15 : Article169.R66A17.cost N lo (511312180 / 1838400000) ≤ 0.99176196121 :=
    step hn p14 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p16 : Article169.R66A17.cost N lo (513136218 / 1838400000) ≤ 1.05614337534 :=
    step hn p15 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have p17 : Article169.R66A17.cost N lo (514960256 / 1838400000) ≤ 1.12058529889 :=
    step hn p16 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact p17

theorem prefix19 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 19 + excluded N 19 ≤
      1.12058529889 * (0.999998799 * H N) + localErr N := by
  have hk : U18.endpoint 19 = 514960256 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 19 0 = 514960256 from rfl, Nat.cast_ofNat]
  exact prefix_bound hn he le_rfl (hk.symm ▸ integral19 hn)

/-- The three positive tariff differences give one weighted allowance
for incidences on survivors removed from the live set. -/
def refund (N : ℕ) : ℝ :=
  (excluded N 1 * 5660377 + excluded N 5 * 2264151 + excluded N 19 * 7924528) / 10^7

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N := by
  unfold refund
  have := excluded_nonneg N 1
  have := excluded_nonneg N 5
  have := excluded_nonneg N 19
  positivity

/-- All nineteen AP fees together, before applying the asymptotic BV estimate. -/
theorem all_fees_local (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + refund N ≤
      1.34699846677 * H N + 1.5849056 * localErr N := by
  simp only [Top.feeAP, ← U20.charge_ap]
  rw [V19.payment_eq_three, refund]
  linarith only [prefix1 hn he, prefix5 hn he, prefix19 hn he, P13.hpos (above hn)]

theorem all_fees (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + refund N ≤
      1.34699846677 * H N + 4.7547168 * Charge55.totalErr N := by
  linarith only [all_fees_local hn he, localErr_le hn he]

/-- Use the affordable amount on each live complement. The two credits
come from disjoint populations, excluded survivors and live overpayments. -/
theorem exchange (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ live N, min (V17.positive N (N-p)) (pay (charge N) (N-p))) - A * H N ≤
      0.20164591129 * H N + 4.7547168 * Charge55.totalErr N - refund N - V17.saving N := by
  have eq : (∑ p ∈ live N, min (V17.positive N (N-p)) (pay (charge N) (N-p))) +
      V17.saving N = ∑ i ∈ range 19, Top.feeAP N i := by
    rw [V17.sum_fees, V17.saving, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rcases le_total (V17.positive N (N-p)) (pay (charge N) (N-p)) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  unfold A
  linarith only [eq, all_fees hn he, P13.hpos (above hn)]

private theorem tag (h : q ∈ V04.band N lo (U18.endpoint 19)) : level N q = 15 := by
  obtain ⟨_, _, hl, hu⟩ := V04.mem_band.mp h
  have hlo : 15 ≤ level N q := by
    apply (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mpr
    change (((1051 : ℚ) / 4000 : ℚ) : ℝ) ≤ V04.size N q
    push_cast
    exact le_trans (by norm_num [lo]) hl
  have hhi : ¬16 ≤ level N q := by
    intro hg
    have ht := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp hg
    change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ V04.size N q at ht
    push_cast at ht
    linarith only [ht,hu,last_le]
  omega

/-- Only level 15 incurs the extra price. Its singleton debit is 3.1698113,
leaving 11.6603774 until the global maximum 14.8301887 is reached. -/
private theorem shared_error (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) * Charge55.excess N (BL18.radius N) q) +
      11.6603774 * localErr N ≤ 44.4905661 * Charge55.totalErr N := by
  let e := Charge55.excess N (BL18.radius N)
  have h : 11.6603774 * localErr N ≤
      ∑ q ∈ G19.late N, (14.8301887 - rate (level N q)) * e q := by
    unfold localErr
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (late hn last_le) fun q _ _ ↦
      mul_nonneg (sub_nonneg.mpr (Article169.BE15.rate_upper _)) (abs_nonneg _))
    have hr : rate 15 = 3.1698113 := by
      norm_num [BD15.rate, Duo55.fee, V20.debits, List.getD]
    refine sum_le_sum fun q hq ↦ ?_
    rw [tag hq,hr,show (14.8301887:ℝ) - 3.1698113 = 11.6603774 by norm_num]
  have htot := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
    (by norm_num : (0:ℝ) ≤ 14.8301887)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, e] at h
  linarith only [h, htot]

/-- Recover the full headroom of the charged subinterval in the existing
singleton estimate. The right hand side is unchanged from R66A03. -/
theorem singles_reserve (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + 11.6603774 * localErr N ≤
      176.434033051589 * H N + 44.4905661 * Charge55.totalErr N := by
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
    have h := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])
    norm_num [ordinary] at h ⊢
    exact h
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  have hm := (R66A03.main_upper hn he).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  have hmain : (∑ q ∈ G19.late N, rate (level N q) *
      (Charge55.scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      176.434033051589 * H N := by
    refine hm.trans ?_
    refine le_trans (b := (13.674576808893 * 1.000000000001 * 12.9023395398) * H N)
      (by unfold H; exact le_of_eq (by ring)) ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + _ ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  refine le_trans ?_ (add_le_add hmain (shared_error hn he))
  rw [← add_assoc, ← sum_add_distrib]
  refine add_le_add (sum_le_sum fun q hq ↦ ?_) le_rfl
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (BD19.rate_nonneg _)

/-- All nineteen tariffs can be included without increasing the original
singleton error coefficient. The multiplier may be chosen pointwise. -/
theorem shared (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0 ≤ t) (hu : t * 1.5849056 ≤ 11.6603774) :
    Duo55.singles N + t * ((∑ i ∈ range 19, Top.feeAP N i) + refund N) ≤
      (176.434033051589 + t * 1.34699846677) * H N + 44.4905661 * Charge55.totalErr N := by
  linarith only [singles_reserve hn he, mul_le_mul_of_nonneg_left (all_fees_local hn he) ht,
    mul_le_mul_of_nonneg_right hu (localErr_nonneg N)]

theorem excluded_first (N : ℕ) : excluded N 1 = R66A17.omitted N := by
  have heq : U18.endpoint 1 = hi := by
    rw [U18.endpoint, show cuts.getD 1 0 = 498543918 from rfl, Nat.cast_ofNat]
    rfl
  rw [excluded, heq]
  rfl

/-- The full weighted credit contains the complete first-slot credit. -/
theorem refund_first (N : ℕ) : 1.5849056 * R66A17.omitted N ≤ refund N := by
  have mono {k : ℕ} (hk : U18.endpoint 1 ≤ U18.endpoint k) :
      excluded N 1 ≤ excluded N k := by
    unfold excluded
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
    intro q hq
    obtain ⟨hp, hd, hl, hu⟩ := V04.mem_band.mp hq
    exact V04.mem_band.mpr ⟨hp,hd,hl,hu.trans_le hk⟩
  have h1 : U18.endpoint 1 = 498543918 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 1 0 = 498543918 from rfl, Nat.cast_ofNat]
  have h5 : U18.endpoint 5 = 502191993 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 5 0 = 502191993 from rfl, Nat.cast_ofNat]
  rw [← excluded_first, refund]
  linarith only [mono (k := 5) (by rw [h1,h5]; norm_num),
    mono (k := 19) (by rw [h1,last_cut]; norm_num)]

/-- A strict improvement of the earlier certified first-slot constant,
including all excluded incidences from that slot. -/
theorem first_fee (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 0 + 1.5849056 * R66A17.omitted N ≤
      0.859978141 * H N + 4.7547168 * Charge55.totalErr N := by
  have h := prefix1 hn he
  rw [excluded_first] at h
  rw [fee_eq_prefix]
  linarith only [h,localErr_le hn he,P13.hpos (above hn)]

/-- Integrate the reserve before eliminating the cubic moment. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) :
    63.890928803551 * H N + 232.190749692 * (H N / log N) +
      5.3207547 * Third58.refund N - 398.601336 * Charge55.totalErr N -
      16.4389292 * Base58.triples N + 11.6603774 * localErr N < Budget64.S N := by
  rw [Budget64.S, ← BP16.ledger hn]
  linarith only [R66A01.root_with_error hn he, singles_reserve hn he,
    Coupled69.net hn he, P13.hpos (above hn)]

/-- The coefficient of the surviving local error improves the coupled
pointwise bound without imposing a distribution hypothesis. -/
theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (48.26397524965460 * H N - Coupled69.cost N + 6.99622644 * localErr N) /
        27.2389292 < (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold Coupled69.cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,Coupled69.short_raw hn he,sieve hn he,
    mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),P13.hpos (above hn)]

/-- Settle the full AP component inside Coupled69.cost. The surviving cost
has the AP sum subtracted once, with the excluded incidences also refunded. -/
theorem settled (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (47.45577616959260 * H N -
        (Coupled69.cost N - 0.6 * ((∑ i ∈ range 19, Top.feeAP N i) + refund N)) +
        6.04528308 * localErr N) / 27.2389292 < (D b170 N:ℝ) := by
  refine lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (by norm_num : (0:ℝ) ≤ 27.2389292))) (balance hn he)
  linarith only [all_fees_local hn he]

/-- The alternative signed bound keeps the full local reserve before
the AP payment, with no use of the short-set estimate. -/
theorem strong_settled (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (62.202614744501 * H N -
        (Peak66.pending N - ((∑ i ∈ range 19, Top.feeAP N i) + refund N)) -
        447.9181236 * Charge55.totalErr N + 10.0754718 * localErr N) / 18 <
      (D b170 N:ℝ) := by
  have hs : 63.549675117916 * H N + 232.190749692 * (H N / log N) +
      5.3207547 * Third58.refund N - 447.9181236 * Charge55.totalErr N +
      11.6603774 * localErr N < sumAP N (small N ordinary) (Joint.combined N) := by
    rw [← BP16.ledger hn]
    linarith only [R66A01.root_with_error hn he, singles_reserve hn he, Strong66.net hn he,
      R66A10.explicit000 hn he, P13.hpos (above hn)]
  refine lt_of_lt_of_le ?_ (Sharp54.account hn)
  unfold Peak66.pending Sharp54.bill
  linarith only [hs, all_fees_local hn he, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ i ∈ range 19, Top.feeAP N i) + refund N ≤ 1.346998466771 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  linarith only [all_fees hn he, Band55.small_error hn hb, P13.hpos (above hn)]

#print axioms exact_prefix
#print axioms refund_first
#print axioms all_fees
#print axioms exchange
#print axioms singles_reserve
#print axioms shared
#print axioms first_fee
#print axioms balance
#print axioms settled
#print axioms strong_settled
#print axioms eventual
end Article169.R70A11
