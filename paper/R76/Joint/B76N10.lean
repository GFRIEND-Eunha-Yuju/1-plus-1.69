import A76N01
import A76N10
import TripleScale74
import Route59.P15

/-! Reprice the no-low-label component. The incidence and tangent arguments
are adapted from A76N01, with a new cut, scale, Buchstab cap and certificates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.B76N10
open Finset Filter Real Sift Angle Pricing Tables Charge55 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b : ℝ}

open A76N01 (large)
open private Article169.A76N01.shared_error_at from A76N01

def window (N : ℕ) := V04.band N 0.2945 0.36935
def wt (N q : ℕ) : ℝ := 0.36935 - V04.size N q
def major (N : ℕ) := ∑ q ∈ window N, wt N q * S14.count N q

private theorem clean (hp : p ∈ Base57.trios N) : p ∈ Base57.clean N := by
  have h := (mem_filter.mp hp).1
  exact mem_inter.mpr ⟨F01.core_subset_survivors N (F01.live_subset_core N h),
    (mem_filter.mp h).1⟩

private theorem facts (hq : q ∈ window N) :
    q.Prime ∧ q.Coprime N ∧ 0.2945 ≤ V04.size N q ∧ V04.size N q < 0.36935 := by
  obtain ⟨hm,hd,hl,hu⟩ := V04.mem_band.mp hq
  have h := (mem_filter.mp hm).2
  exact ⟨h,h.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem rows (hp : p ∈ large N) :
    0.10805 ≤ ∑ q ∈ window N with q ∣ N-p, wt N q := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean ht)
  have hr := (mem_filter.mp hv).2
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hb : V04.size N (N-p) < 1 := by
    rw [V04.size, div_lt_one (Real.log_pos (by exact_mod_cast hr.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  obtain ⟨hk,hs⟩ := BG19.clean_sizes (clean ht)
  rw [(mem_filter.mp ht).2] at hk
  have hsum : 0.10805 ≤ ∑ q ∈ (N-p).primeFactors, wt N q := by
    rw [show (∑ q ∈ (N-p).primeFactors, wt N q) =
        (∑ _q ∈ (N-p).primeFactors, (0.36935:ℝ)) - V04.size N (N-p) by
        unfold wt; rw [sum_sub_distrib,hs],sum_const,nsmul_eq_mul,hk]
    norm_num
    linarith only [hb]
  refine hsum.trans ?_
  let T := (N-p).primeFactors.filter fun q => V04.size N q < 0.36935
  have sub : T ⊆ (window N).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hq',hu⟩ := mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hq'
    have hd := Nat.dvd_of_mem_primeFactors hq'
    have hh : 16 ≤ level N q := by
      by_contra! h
      have hi : level N q ∈ V20.low N (N-p) := List.mem_filter.mpr ⟨by
        rw [marks,List.mem_insertionSort]
        exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq'),rfl⟩,decide_eq_true h⟩
      simp [hl] at hi
    have hx : 0.2945 ≤ V04.size N q := by
      have h := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp hh
      norm_num [edges,List.getD] at h
      unfold V04.size; linarith only [h]
    exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hm),pr⟩,
      F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd,hx,hu⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun q h _ =>
    sub_nonneg.mpr (facts (mem_filter.mp h).1).2.2.2.le)
  unfold T
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  split
  · exact le_rfl
  · exact sub_nonpos.mpr (by order)

-- Tighten both finite remainders from A76N01 and BL07.
private theorem precise_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (L : ℕ → ℝ)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary)
    (hs : ∀ d ∈ S, (d:ℝ) * Kernel53.level N ordinary (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, excess N L d) ≤ 1.000000000001 * totalErr N := by
  rw [show (1.000000000001:ℝ) = 1 + 0.000000000001 by norm_num]
  refine Article169.A76N01.shared_error_at hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num) S L ?_ hf hs
  intro d _
  refine (BL04.beta_small hn he le_rfl _).trans ?_
  have hpow : (10:ℝ)^15 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)


private theorem precise_cap {a s y : ℝ} {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  exact add_le_add (h.trans hF) he

private def cap (x : ℝ) := (3.5621452/11.49) / (0.499899-x) + 1/10^12
private def rate (x : ℝ) := (0.36935-x) * cap x
private def chargeAt (N q : ℕ) := rate (V04.size N q) / ((q:ℝ)-1)

private theorem scalar_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    scalar N (BL18.radius N q) ≤ 12.9023394390240012902339439024 * H N * cap (V04.size N q) := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hd : (N:ℝ)^(0.499899 - V04.size N q) ≤ BL18.radius N q := by
    rw [BL18.radius,rpow_sub h0,show (N:ℝ) ^ V04.size N q = q by
      rw [rpow_def_of_pos h0,V04.size,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]]
  have h : 0 < (0.499899-V04.size N q)*11.49 := by linarith only [hu]
  have hh : 0 < 0.499899 - V04.size N q := by linarith only [hu]
  unfold scalar
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
      (mul_le_mul_of_nonneg_right (Triples74.scale hn he) (by unfold cap; positivity))
  unfold cap
  rw [div_div, mul_comm (11.49:ℝ)]
  refine precise_cap hn hd h (by unfold ordinary; exact le_of_eq (by ring)) ?_
  rw [buchstabF_on_zero_three _ h (by linarith only [hl])]
  exact div_le_div_of_nonneg_right BP15.constant_upper h.le

private theorem progression (hn : threshold ≤ N) (he : Even N) (hq : q ∈ window N) :
    wt N q * S14.count N q ≤ 12.9023394390240012902339439024 * H N * chargeAt N q +
      0.07485 * excess N (BL18.radius N) q := by
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hh : S14.count N q ≤ scalar N (BL18.radius N q) / ((q:ℝ)-1) +
      excess N (BL18.radius N) q := by
    rw [Prime55.count_eq]
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (BL18.radius N q)).2.trans ?_
    have hv := (abs_le.mp (le_refl (excess N (BL18.radius N) q))).2
    unfold excess at *
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      div_mul_eq_mul_div] at hv ⊢
    unfold scalar
    linarith only [hv]
  have hw : 0 ≤ wt N q := sub_nonneg.mpr hu.le
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold wt; linarith only [hl]) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (scalar_le hn he hq)
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))) hw).trans_eq ?_
  unfold chargeAt rate wt
  ring

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    major N ≤ 12.9023394390240012902339439024 * H N * (∑ q ∈ window N, chargeAt N q) +
      0.07485 * (1.000000000001 * totalErr N) := by
  have h := precise_error hn he (window N) (BL18.radius N) (by
    intro q hq
    obtain ⟨hp,hc,hl,_⟩ := facts hq
    exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩)
    (by
      intro q hq
      exact BL18.fits_radius hn (facts hq).1.pos (by unfold ordinary; linarith only [(facts hq).2.2.2]))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.07485)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hq => progression hn he hq

-- A nonpositive discriminant verifies each affine majorant on the entire interval.
private def intercept (h : ℝ) := h - 0.36935/10^12
private def grad (m : ℝ) := m - 1/10^12
private def cert (h m : ℝ) : Prop :=
  (intercept h + grad m * 0.499899 - 3.5621452/11.49)^2 ≤
  4 * grad m * (intercept h * 0.499899 - (3.5621452/11.49)*0.36935)

private theorem tangent {x h m : ℝ} (hx : x < 0.36935) (hm : 1/10^12 < m)
    (hc : cert h m) : rate x ≤ h - m*x := by
  unfold rate cap
  rw [mul_add,← mul_div_assoc,← le_sub_iff_add_le,
    div_le_iff₀ (by linarith : 0 < 0.499899-x)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * grad m from mul_pos (by norm_num) (sub_pos.mpr hm))
  have hs := sq_nonneg (2 * grad m * x - (intercept h + grad m * 0.499899 - 3.5621452/11.49))
  unfold cert at hc
  unfold intercept grad at hs hc
  unfold grad
  linarith only [hs,hc]

private def block (N : ℕ) (a b : ℝ) := ∑ q ∈ V04.band N a b, chargeAt N q

private theorem split (N : ℕ) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    block N a c = block N a b + block N b c := by
  unfold block
  rw [← sum_filter_add_sum_filter_not _ (fun q => V04.size N q < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le hbc⟩,h.2.2.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter,V04.mem_band,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1,hab.trans h.2.2.1,h.2.2.2⟩,h.2.2.1⟩⟩

private theorem cell (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.36935)
    (h m w : ℝ) (hm : 1/10^12 < m) (hy : m*b ≤ h) (hc : cert h m)
    (hw : log (b/a) + 1/10^12 ≤ w) :
    block N a b ≤ h*w - m*(b-a-1/10^12) := by
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (t : ℝ) :
      q < Cut.z N t ↔ V04.size N q < t := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  have sub : V04.band N a b ⊆ T := by
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr b).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr a).mp (mem_range.mp (mem_filter.mp e).1))⟩
  have mp : 0 ≤ m := by linarith only [hm]
  have hh : 0 ≤ h := (mul_nonneg mp (by linarith only [ha,hab])).trans hy
  refine le_trans (b := ∑ q ∈ T, (h - m * V04.size N q)/((q:ℝ)-1)) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,_,_,hu⟩ := V04.mem_band.mp hq
      exact div_le_div_of_nonneg_right (tangent (hu.trans_le hb) hm hc)
        (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.one_le))
    · intro q hq _
      obtain ⟨hu,hp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
      exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
        ((cut q hp b).mp (mem_range.mp hu)).le mp).trans hy))
        (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left ((BL09.interval_sharp hn ha hab).trans hw) hh)
      (mul_le_mul_of_nonneg_left (BG10.moment_lower hn ha hab) mp))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun _ _ => le_of_eq ?_
    ring


private theorem log_cap {a b w : ℝ} (hp : 0 < b/a) (hw : 0 ≤ w-1/10^12)
    (ht : let t := w-1/10^12
          b/a ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120) :
    log (b/a) + 1/10^12 ≤ w := by
  rw [← le_sub_iff_add_le,log_le_iff_le_exp hp]
  refine ht.trans (le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg hw 6))
  norm_num [sum_range_succ,Nat.factorial]

private theorem panel0 (hn : threshold ≤ N) :
    block N 0.2945 0.29514542837 ≤ 0.000246648895470 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.396389054653848 0.962352663234541 0.002189209301103 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel1 (hn : threshold ≤ N) :
    block N 0.29514542837 0.29578882859 ≤ 0.000243982904581 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.398182552366727 0.968429320842961 0.002177570404687 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel2 (hn : threshold ≤ N) :
    block N 0.29578882859 0.29643020705 ≤ 0.000241336846720 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.399991309304366 0.974544348737194 0.002166018558869 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel3 (hn : threshold ≤ N) :
    block N 0.29643020705 0.29706957009 ≤ 0.000238710500924 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.401815434226827 0.980697989220142 0.002154552747130 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel4 (hn : threshold ≤ N) :
    block N 0.29706957009 0.29770692405 ≤ 0.000236103668013 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.403655036605731 0.986890486076504 0.002143172134522 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel5 (hn : threshold ≤ N) :
    block N 0.29770692405 0.29834227525 ≤ 0.000233516144037 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.405510226671927 0.993122084727109 0.002131875830646 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel6 (hn : threshold ≤ N) :
    block N 0.29834227525 0.29897562997 ≤ 0.000230947720583 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.407381115362403 0.999393032043972 0.002120662890313 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel7 (hn : threshold ≤ N) :
    block N 0.29897562997 0.2996069945 ≤ 0.000228398210288 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.409267814368151 1.005703576505143 0.002109532547812 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel8 (hn : threshold ≤ N) :
    block N 0.2996069945 0.30023637507 ≤ 0.000225867403043 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.411170436109247 1.012053968104955 0.002098483814916 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel9 (hn : threshold ≤ N) :
    block N 0.30023637507 0.30086377794 ≤ 0.000223355123880 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.413089093769277 1.018444458462972 0.002087516015414 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel10 (hn : threshold ≤ N) :
    block N 0.30086377794 0.30148920931 ≤ 0.000220861168074 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.415023901300823 1.024875300835549 0.002076628184132 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel11 (hn : threshold ≤ N) :
    block N 0.30148920931 0.30211267537 ≤ 0.000218385351487 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.416974973368145 1.031346749919249 0.002065819533875 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel12 (hn : threshold ≤ N) :
    block N 0.30211267537 0.30273418231 ≤ 0.000215927495821 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.418942425444486 1.037859062168048 0.002055089321041 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel13 (hn : threshold ≤ N) :
    block N 0.30273418231 0.30335373628 ≤ 0.000213487411254 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.420926373771218 1.044412495650825 0.002044436680214 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel14 (hn : threshold ≤ N) :
    block N 0.30335373628 0.30397134341 ≤ 0.000211064917500 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.422926935330017 1.051007309953566 0.002033860822998 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel15 (hn : threshold ≤ N) :
    block N 0.30397134341 0.30458700983 ≤ 0.000208659843425 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.424944227911503 1.057643766399904 0.002023361037018 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel16 (hn : threshold ≤ N) :
    block N 0.30458700983 0.30520074163 ≤ 0.000206272006590 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.426978370088546 1.064322127956367 0.002012936488370 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel17 (hn : threshold ≤ N) :
    block N 0.30520074163 0.30581254489 ≤ 0.000203901237121 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.429029481204179 1.071042659186669 0.002002586451933 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel18 (hn : threshold ≤ N) :
    block N 0.30581254489 0.30642242567 ≤ 0.000201547364001 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.431097681409443 1.077805626369750 0.001992310179478 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel19 (hn : threshold ≤ N) :
    block N 0.30642242567 0.30703039002 ≤ 0.000199210221726 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.433183091669113 1.084611297511794 0.001982106965042 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel20 (hn : threshold ≤ N) :
    block N 0.30703039002 0.30763644395 ≤ 0.000196889637166 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.435285833732643 1.091459942244978 0.001971976014354 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel21 (hn : threshold ≤ N) :
    block N 0.30763644395 0.30824059346 ≤ 0.000194585449267 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.437406030137985 1.098351831834300 0.001961916640489 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel22 (hn : threshold ≤ N) :
    block N 0.30824059346 0.30884284455 ≤ 0.000192297502162 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.439543804286679 1.105287239415384 0.001951928197804 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel23 (hn : threshold ≤ N) :
    block N 0.30884284455 0.30944320318 ≤ 0.000190025629211 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.441699280397648 1.112266439837219 0.001942009919830 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel24 (hn : threshold ≤ N) :
    block N 0.30944320318 0.31004167529 ≤ 0.000187769672378 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.443872583475612 1.119289709554044 0.001932161114166 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel25 (hn : threshold ≤ N) :
    block N 0.31004167529 0.31063826681 ≤ 0.000185529478765 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.446063839369225 1.126357326807651 0.001922381129378 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel26 (hn : threshold ≤ N) :
    block N 0.31063826681 0.31123298366 ≤ 0.000183304897350 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.448273174795640 1.133469571699716 0.001912669322360 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel27 (hn : threshold ≤ N) :
    block N 0.31123298366 0.31182583171 ≤ 0.000181095766791 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.450500717272079 1.140626725964879 0.001903024929922 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel28 (hn : threshold ≤ N) :
    block N 0.31182583171 0.31241681685 ≤ 0.000178901949204 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.452746595175876 1.147829073158090 0.001893447422215 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel29 (hn : threshold ≤ N) :
    block N 0.31241681685 0.31300594493 ≤ 0.000176723290157 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.455010937769774 1.155076898728831 0.001883936084710 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel30 (hn : threshold ≤ N) :
    block N 0.31300594493 0.31359322179 ≤ 0.000174559646262 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.457293875150528 1.162370489849772 0.001874490307250 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel31 (hn : threshold ≤ N) :
    block N 0.31359322179 0.31417865323 ≤ 0.000172410867058 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.459595538252802 1.169710135423604 0.001865109391859 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel32 (hn : threshold ≤ N) :
    block N 0.31417865323 0.31476224507 ≤ 0.000170276821620 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.461916058912932 1.177096126280252 0.001855792839618 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel33 (hn : threshold ≤ N) :
    block N 0.31476224507 0.31534400307 ≤ 0.000168157357262 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.464255569835788 1.184528755064420 0.001846539904452 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel34 (hn : threshold ≤ N) :
    block N 0.31534400307 0.31592393301 ≤ 0.000166052346421 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.466614204599820 1.192008316245405 0.001837350102284 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel35 (hn : threshold ≤ N) :
    block N 0.31592393301 0.31650204063 ≤ 0.000163961645806 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.468992097703393 1.199535106257521 0.001828222765777 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel36 (hn : threshold ≤ N) :
    block N 0.31650204063 0.31707833165 ≤ 0.000161885119711 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.471389384488649 1.207109423252418 0.001819157298612 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel37 (hn : threshold ≤ N) :
    block N 0.31707833165 0.31765281178 ≤ 0.000159822636898 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.473806201207613 1.214731567302410 0.001810153143196 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel38 (hn : threshold ≤ N) :
    block N 0.31765281178 0.31822548671 ≤ 0.000157774064926 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.476242685028450 1.222401840413449 0.001801209717357 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel39 (hn : threshold ≤ N) :
    block N 0.31822548671 0.31879636212 ≤ 0.000155739275716 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.478698974041776 1.230120546538187 0.001792326477317 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel40 (hn : threshold ≤ N) :
    block N 0.31879636212 0.31936544366 ≤ 0.000153718137303 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.481175207245158 1.237887991520665 0.001783502823307 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel41 (hn : threshold ≤ N) :
    block N 0.31936544366 0.31993273697 ≤ 0.000151710524781 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.483671524548278 1.245704483106306 0.001774738225161 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel42 (hn : threshold ≤ N) :
    block N 0.31993273697 0.32049824766 ≤ 0.000149716309413 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.486188066778096 1.253570330951896 0.001766032096734 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel43 (hn : threshold ≤ N) :
    block N 0.32049824766 0.32106198133 ≤ 0.000147735369369 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.488724975684024 1.261485846635571 0.001757383921053 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel44 (hn : threshold ≤ N) :
    block N 0.32106198133 0.32162394358 ≤ 0.000145767586794 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.491282394011640 1.269451343880072 0.001748793218460 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel45 (hn : threshold ≤ N) :
    block N 0.32162394358 0.32218413997 ≤ 0.000143812834859 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.493860465442408 1.277467138357519 0.001740259391006 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel46 (hn : threshold ≤ N) :
    block N 0.32218413997 0.32274257604 ≤ 0.000141870993545 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.496459334552219 1.285533547554651 0.001731781909558 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel47 (hn : threshold ≤ N) :
    block N 0.32274257604 0.32329925734 ≤ 0.000139941951799 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.499079146932156 1.293650891141783 0.001723360343983 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel48 (hn : threshold ≤ N) :
    block N 0.32329925734 0.32385418936 ≤ 0.000138025582295 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.501720049102125 1.301819490697876 0.001714994053319 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel49 (hn : threshold ≤ N) :
    block N 0.32385418936 0.32440737761 ≤ 0.000136121779245 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.504382188538967 1.310039669791747 0.001706682650294 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel50 (hn : threshold ≤ N) :
    block N 0.32440737761 0.32495882757 ≤ 0.000134230425625 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.507065713755020 1.318311754217879 0.001698425598646 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel51 (hn : threshold ≤ N) :
    block N 0.32495882757 0.3255085447 ≤ 0.000132351408326 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.509770774208683 1.326636071713396 0.001690222398946 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel52 (hn : threshold ≤ N) :
    block N 0.3255085447 0.32605653445 ≤ 0.000130484617970 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.512497520358343 1.335012952118068 0.001682072588194 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel53 (hn : threshold ≤ N) :
    block N 0.32605653445 0.32660280224 ≤ 0.000128629941709 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.515246103643846 1.343442727310726 0.001673975647569 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel54 (hn : threshold ≤ N) :
    block N 0.32660280224 0.32714735348 ≤ 0.000126787272785 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.518016676491851 1.351925731219488 0.001665931125231 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel55 (hn : threshold ≤ N) :
    block N 0.32714735348 0.32769019358 ≤ 0.000124956507906 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.520809392398658 1.360462300068587 0.001657938605108 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel56 (hn : threshold ≤ N) :
    block N 0.32769019358 0.3282313279 ≤ 0.000123137533492 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.523624405835429 1.369052772081280 0.001649997523718 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel57 (hn : threshold ≤ N) :
    block N 0.3282313279 0.3287707618 ≤ 0.000121330248814 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.526461872252170 1.377697487486436 0.001642107475765 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel58 (hn : threshold ≤ N) :
    block N 0.3287707618 0.32930850063 ≤ 0.000119534551923 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.529321948188456 1.386396788849564 0.001634268030352 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel59 (hn : threshold ≤ N) :
    block N 0.32930850063 0.32984454972 ≤ 0.000117750339796 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.532204791229273 1.395151020930704 0.001626478731210 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel60 (hn : threshold ≤ N) :
    block N 0.32984454972 0.33037891437 ≤ 0.000115977508471 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.535110559957382 1.403960530533292 0.001618739096922 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel61 (hn : threshold ≤ N) :
    block N 0.33037891437 0.33091159989 ≤ 0.000114215963850 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.538039414040080 1.412825666761057 0.001611048772237 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel62 (hn : threshold ≤ N) :
    block N 0.33091159989 0.33144261153 ≤ 0.000112465597893 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.540991514153996 1.421746780783440 0.001603407194946 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel63 (hn : threshold ≤ N) :
    block N 0.33144261153 0.33197195457 ≤ 0.000110726322968 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.543967022045475 1.430724226012135 0.001595814079815 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel64 (hn : threshold ≤ N) :
    block N 0.33197195457 0.33249963425 ≤ 0.000108998037575 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.546966100594668 1.439758358287169 0.001588268934708 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel65 (hn : threshold ≤ N) :
    block N 0.33249963425 0.33302565579 ≤ 0.000107280645674 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.549988913681530 1.448849535466023 0.001580771332787 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel66 (hn : threshold ≤ N) :
    block N 0.33302565579 0.3335500244 ≤ 0.000105574054348 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.553035626275695 1.457998117688462 0.001573320881883 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel67 (hn : threshold ≤ N) :
    block N 0.3335500244 0.33407274529 ≤ 0.000103878173642 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.556106404502577 1.467204467567701 0.001565917224154 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel68 (hn : threshold ≤ N) :
    block N 0.33407274529 0.33459382362 ≤ 0.000102192904690 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.559201415534516 1.476468949856633 0.001558559856413 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel69 (hn : threshold ≤ N) :
    block N 0.33459382362 0.33511326456 ≤ 0.000100518161638 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.562320827624897 1.485791931544181 0.001551248459713 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel70 (hn : threshold ≤ N) :
    block N 0.33511326456 0.33563107325 ≤ 0.000098853851725 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.565464810174668 1.495173782047490 0.001543982599667 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel71 (hn : threshold ≤ N) :
    block N 0.33563107325 0.33614725482 ≤ 0.000097199887115 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.568633533679634 1.504614873047459 0.001536761905985 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel72 (hn : threshold ≤ N) :
    block N 0.33614725482 0.33666181439 ≤ 0.000095556180885 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.571827169798376 1.514115578684458 0.001529586012460 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel73 (hn : threshold ≤ N) :
    block N 0.33666181439 0.33717475705 ≤ 0.000093922643374 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.575045891298289 1.523676275390585 0.001522454497590 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel74 (hn : threshold ≤ N) :
    block N 0.33717475705 0.33768608788 ≤ 0.000092299189653 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.578289872061235 1.533297341900230 0.001515367003518 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel75 (hn : threshold ≤ N) :
    block N 0.33768608788 0.33819581195 ≤ 0.000090685735664 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.581559287153568 1.542979159451118 0.001508323176292 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel76 (hn : threshold ≤ N) :
    block N 0.33819581195 0.33870393431 ≤ 0.000089082196471 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.584854312802756 1.552722111707623 0.001501322636290 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel77 (hn : threshold ≤ N) :
    block N 0.33870393431 0.33921045998 ≤ 0.000087488486400 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.588175126339024 1.562526584581717 0.001494364978431 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel78 (hn : threshold ≤ N) :
    block N 0.33921045998 0.33971539399 ≤ 0.000085904527628 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.591521906299054 1.572392966532969 0.001487449919559 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel79 (hn : threshold ≤ N) :
    block N 0.33971539399 0.34021874135 ≤ 0.000084330237908 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.594894832468916 1.582321648687218 0.001480577091597 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel80 (hn : threshold ≤ N) :
    block N 0.34021874135 0.34072050702 ≤ 0.000082765531028 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.598294085691266 1.592313024261935 0.001473746042274 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel81 (hn : threshold ≤ N) :
    block N 0.34072050702 0.34122069599 ≤ 0.000081210334978 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.601719848037434 1.602367489066875 0.001466956558226 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel82 (hn : threshold ≤ N) :
    block N 0.34122069599 0.34171931321 ≤ 0.000079664566930 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.605172302851596 1.612485441625823 0.001460208223917 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel83 (hn : threshold ≤ N) :
    block N 0.34171931321 0.34221636361 ≤ 0.000078128148337 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.608651634586510 1.622667282687864 0.001453500686385 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel84 (hn : threshold ≤ N) :
    block N 0.34221636361 0.34271185213 ≤ 0.000076601006152 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.612158028983078 1.632913415746951 0.001446833683855 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel85 (hn : threshold ≤ N) :
    block N 0.34271185213 0.34320578366 ≤ 0.000075083058781 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.615691672974138 1.643224246753002 0.001440206782700 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel86 (hn : threshold ≤ N) :
    block N 0.34320578366 0.34369816311 ≤ 0.000073574236265 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.619252754726559 1.653600184228248 0.001433619757143 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel87 (hn : threshold ≤ N) :
    block N 0.34369816311 0.34418899535 ≤ 0.000072074460261 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.622841463685688 1.664041639389523 0.001427072209758 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel88 (hn : threshold ≤ N) :
    block N 0.34418899535 0.34467828523 ≤ 0.000070583656397 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.626457990436738 1.674549025738117 0.001420563805019 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel89 (hn : threshold ≤ N) :
    block N 0.34467828523 0.34516603762 ≤ 0.000069101756764 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.630102526931593 1.685122759712654 0.001414094326698 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel90 (hn : threshold ≤ N) :
    block N 0.34516603762 0.34565225733 ≤ 0.000067628682748 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.633775266351064 1.695763260281069 0.001407663329670 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel91 (hn : threshold ≤ N) :
    block N 0.34565225733 0.34613694918 ≤ 0.000066164366542 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.637476403072409 1.706470948840509 0.001401270575184 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel92 (hn : threshold ≤ N) :
    block N 0.34613694918 0.34662011798 ≤ 0.000064708738115 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.641206132866799 1.717246249781981 0.001394915769457 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel93 (hn : threshold ≤ N) :
    block N 0.34662011798 0.34710176852 ≤ 0.000063261726813 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.644964652796005 1.728089590183242 0.001388598592933 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel94 (hn : threshold ≤ N) :
    block N 0.34710176852 0.34758190555 ≤ 0.000061823260233 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.648752161101637 1.739001399482905 0.001382318671716 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel95 (hn : threshold ≤ N) :
    block N 0.34758190555 0.34806053385 ≤ 0.000060393275759 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.652568857406859 1.749982110055713 0.001376075836569 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel96 (hn : threshold ≤ N) :
    block N 0.34806053385 0.34853765814 ≤ 0.000058971699903 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.656414942647769 1.761032157007006 0.001369869662158 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel97 (hn : threshold ≤ N) :
    block N 0.34853765814 0.34901328316 ≤ 0.000057558470041 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.660290619040567 1.772151978071587 0.001363699956226 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel98 (hn : threshold ≤ N) :
    block N 0.34901328316 0.34948741361 ≤ 0.000056153516770 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.664196090170125 1.783342013861101 0.001357566357084 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel99 (hn : threshold ≤ N) :
    block N 0.34948741361 0.3499600542 ≤ 0.000054756777423 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.668131560958517 1.794602707766271 0.001351468649299 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel100 (hn : threshold ≤ N) :
    block N 0.3499600542 0.3504312096 ≤ 0.000053368184098 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.672097237673176 1.805934505973173 0.001345406477130 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel101 (hn : threshold ≤ N) :
    block N 0.3504312096 0.35090088448 ≤ 0.000051987674259 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.676093327892375 1.817337857357783 0.001339379602130 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel102 (hn : threshold ≤ N) :
    block N 0.35090088448 0.3513690835 ≤ 0.000050615184777 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.680120040640626 1.828813213865361 0.001333387759885 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel103 (hn : threshold ≤ N) :
    block N 0.3513690835 0.35183581128 ≤ 0.000049250649990 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.684177586227012 1.840361030042019 0.001327430603372 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel104 (hn : threshold ≤ N) :
    block N 0.35183581128 0.35230107246 ≤ 0.000047894011302 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.688266176381097 1.851981763415331 0.001321507959053 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel105 (hn : threshold ≤ N) :
    block N 0.35230107246 0.35276487165 ≤ 0.000046545205359 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.692386024308138 1.863675874643129 0.001315619513677 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel106 (hn : threshold ≤ N) :
    block N 0.35276487165 0.35322721343 ≤ 0.000045204169633 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.696537344476897 1.875443826903689 0.001309764956914 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel107 (hn : threshold ≤ N) :
    block N 0.35322721343 0.35368810239 ≤ 0.000043870846172 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.700720352802991 1.887286086409870 0.001303944094413 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel108 (hn : threshold ≤ N) :
    block N 0.35368810239 0.35414754309 ≤ 0.000042545173669 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.704935266659664 1.899203122431712 0.001298156620987 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel109 (hn : threshold ≤ N) :
    block N 0.35414754309 0.35460554008 ≤ 0.000041227093398 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.709182304795587 1.911195407056573 0.001292402290670 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel110 (hn : threshold ≤ N) :
    block N 0.35460554008 0.3550620979 ≤ 0.000039916547174 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.713461687434893 1.923263415464840 0.001286680859909 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel111 (hn : threshold ≤ N) :
    block N 0.3550620979 0.35551722107 ≤ 0.000038613476510 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.717773636240604 1.935407625819081 0.001280992059412 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel112 (hn : threshold ≤ N) :
    block N 0.35551722107 0.3559709141 ≤ 0.000037317824386 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.722118374323140 1.947628519280889 0.001275335650513 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel113 (hn : threshold ≤ N) :
    block N 0.3559709141 0.35642318149 ≤ 0.000036029534300 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.726496126297430 1.959926580164145 0.001269711396871 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel114 (hn : threshold ≤ N) :
    block N 0.35642318149 0.35687402771 ≤ 0.000034748548754 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.730907118195873 1.972302295683024 0.001264119008401 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel115 (hn : threshold ≤ N) :
    block N 0.35687402771 0.35732345723 ≤ 0.000033474813205 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.735351577523956 1.984756156101501 0.001258558281590 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel116 (hn : threshold ≤ N) :
    block N 0.35732345723 0.3577714745 ≤ 0.000032208272073 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.739829733319008 1.997288654890610 0.001253028959085 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel117 (hn : threshold ≤ N) :
    block N 0.3577714745 0.35821808395 ≤ 0.000030948870404 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.744341816060103 2.009900288468796 0.001247530785918 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel118 (hn : threshold ≤ N) :
    block N 0.35821808395 0.35866329003 ≤ 0.000029696556474 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.748888057879011 2.022591556784238 0.001242063620994 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel119 (hn : threshold ≤ N) :
    block N 0.35866329003 0.35910709712 ≤ 0.000028451273005 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.753468692318107 2.035362962630516 0.001236627074234 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel120 (hn : threshold ≤ N) :
    block N 0.35910709712 0.35954950963 ≤ 0.000027212969991 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.758083954385985 2.048215011796036 0.001231221036840 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel121 (hn : threshold ≤ N) :
    block N 0.35954950963 0.35999053194 ≤ 0.000025981593923 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.762734080775069 2.061148213662646 0.001225845234755 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel122 (hn : threshold ≤ N) :
    block N 0.35999053194 0.36043016842 ≤ 0.000024757093114 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.767419309664863 2.074163080649679 0.001220499451820 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel123 (hn : threshold ≤ N) :
    block N 0.36043016842 0.36086842342 ≤ 0.000023539415815 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.772139880782026 2.087260128374259 0.001215183446214 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel124 (hn : threshold ≤ N) :
    block N 0.36086842342 0.36130530129 ≤ 0.000022328511856 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.776896035463845 2.100439875819954 0.001209897033655 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel125 (hn : threshold ≤ N) :
    block N 0.36130530129 0.36174080635 ≤ 0.000021124329966 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.781688016614782 2.113702845208543 0.001204639948754 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel126 (hn : threshold ≤ N) :
    block N 0.36174080635 0.36217494292 ≤ 0.000019926820920 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.786516068715395 2.127049562017506 0.001199412011260 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel127 (hn : threshold ≤ N) :
    block N 0.36217494292 0.36260771529 ≤ 0.000018735934536 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.791380437831267 2.140480554997511 0.001194212959964 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel128 (hn : threshold ≤ N) :
    block N 0.36260771529 0.36303912776 ≤ 0.000017551622900 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.796281371678960 2.153996356347047 0.001189042646084 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel129 (hn : threshold ≤ N) :
    block N 0.36303912776 0.36346918459 ≤ 0.000016373836430 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.801219119580391 2.167597501578742 0.001183900784848 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel130 (hn : threshold ≤ N) :
    block N 0.36346918459 0.36389789005 ≤ 0.000015202528058 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.806193932471852 2.181284529536997 0.001178787231242 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel131 (hn : threshold ≤ N) :
    block N 0.36389789005 0.36432524838 ≤ 0.000014037649617 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.811206062971900 2.195057982577266 0.001173701731987 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel132 (hn : threshold ≤ N) :
    block N 0.36432524838 0.36475126381 ≤ 0.000012879154185 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.816255765274558 2.208918406264976 0.001168644090783 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel133 (hn : threshold ≤ N) :
    block N 0.36475126381 0.36517594058 ≤ 0.000011726995779 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.821343295395737 2.222866350044487 0.001163614167902 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel134 (hn : threshold ≤ N) :
    block N 0.36517594058 0.36559928287 ≤ 0.000010581126893 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.826468910888082 2.236902366448649 0.001158611633613 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel135 (hn : threshold ≤ N) :
    block N 0.36559928287 0.36602129489 ≤ 0.000009441502974 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.831632870966564 2.251027011436811 0.001153636406625 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel136 (hn : threshold ≤ N) :
    block N 0.36602129489 0.36644198081 ≤ 0.000008308078041 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.836835436641734 2.265240844751487 0.001148688215725 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel137 (hn : threshold ≤ N) :
    block N 0.36644198081 0.36686134481 ≤ 0.000007180807691 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.842076870609993 2.279544429609986 0.001143766928181 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel138 (hn : threshold ≤ N) :
    block N 0.36686134481 0.36727939103 ≤ 0.000006059646979 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.847357437262858 2.293938332722404 0.001138872276509 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel139 (hn : threshold ≤ N) :
    block N 0.36727939103 0.36769612362 ≤ 0.000004944552264 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.852677402696210 2.308423124309599 0.001134004131348 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel140 (hn : threshold ≤ N) :
    block N 0.36769612362 0.3681115467 ≤ 0.000003835479697 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.858037034784307 2.322999378297129 0.001129162256018 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel141 (hn : threshold ≤ N) :
    block N 0.3681115467 0.36852566439 ≤ 0.000002732386226 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.863436603127041 2.337667672163864 0.001124346497190 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel142 (hn : threshold ≤ N) :
    block N 0.36852566439 0.3689384808 ≤ 0.000001635229000 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.868876379191524 2.352428587318732 0.001119556675888 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem panel143 (hn : threshold ≤ N) :
    block N 0.3689384808 0.36935 ≤ 5.43965538E-7 := by
  refine (cell hn (by norm_num) (by norm_num) (by norm_num)
    0.874356636061093 2.367282708411564 0.001114792533514 (by norm_num) (by norm_num)
    (by norm_num [cert,intercept,grad]) ?_).trans (by norm_num)
  exact log_cap (by norm_num) (by norm_num) (by norm_num)

private theorem group0 (hn : threshold ≤ N) : block N 0.2945 0.30211267537 ≤ 0.002788113937100 := by
  rw [split N (b := 0.29514542837) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29578882859) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29643020705) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29706957009) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29770692405) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29834227525) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.29897562997) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.2996069945) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30023637507) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30086377794) (c := 0.30211267537) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30148920931) (c := 0.30211267537) (by norm_num) (by norm_num)]
  linarith only [panel0 hn, panel1 hn, panel2 hn, panel3 hn, panel4 hn, panel5 hn, panel6 hn, panel7 hn, panel8 hn, panel9 hn, panel10 hn, panel11 hn]

private theorem group12 (hn : threshold ≤ N) : block N 0.30211267537 0.30944320318 ≤ 0.002433868715244 := by
  rw [split N (b := 0.30273418231) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30335373628) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30397134341) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30458700983) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30520074163) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30581254489) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30642242567) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30703039002) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30763644395) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30824059346) (c := 0.30944320318) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30884284455) (c := 0.30944320318) (by norm_num) (by norm_num)]
  linarith only [panel12 hn, panel13 hn, panel14 hn, panel15 hn, panel16 hn, panel17 hn, panel18 hn, panel19 hn, panel20 hn, panel21 hn, panel22 hn, panel23 hn]

private theorem group24 (hn : threshold ≤ N) : block N 0.30944320318 0.31650204063 ≤ 0.002108743739074 := by
  rw [split N (b := 0.31004167529) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31063826681) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31123298366) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31182583171) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31241681685) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31300594493) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31359322179) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31417865323) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31476224507) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31534400307) (c := 0.31650204063) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31592393301) (c := 0.31650204063) (by norm_num) (by norm_num)]
  linarith only [panel24 hn, panel25 hn, panel26 hn, panel27 hn, panel28 hn, panel29 hn, panel30 hn, panel31 hn, panel32 hn, panel33 hn, panel34 hn, panel35 hn]

private theorem group36 (hn : threshold ≤ N) : block N 0.31650204063 0.32329925734 ≤ 0.001809494805114 := by
  rw [split N (b := 0.31707833165) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31765281178) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31822548671) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31879636212) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31936544366) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31993273697) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32049824766) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32106198133) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32162394358) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32218413997) (c := 0.32329925734) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32274257604) (c := 0.32329925734) (by norm_num) (by norm_num)]
  linarith only [panel36 hn, panel37 hn, panel38 hn, panel39 hn, panel40 hn, panel41 hn, panel42 hn, panel43 hn, panel44 hn, panel45 hn, panel46 hn, panel47 hn]

private theorem group48 (hn : threshold ≤ N) : block N 0.32329925734 0.32984454972 ≤ 0.001533340209886 := by
  rw [split N (b := 0.32385418936) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32440737761) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32495882757) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3255085447) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32605653445) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32660280224) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32714735348) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32769019358) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3282313279) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3287707618) (c := 0.32984454972) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32930850063) (c := 0.32984454972) (by norm_num) (by norm_num)]
  linarith only [panel48 hn, panel49 hn, panel50 hn, panel51 hn, panel52 hn, panel53 hn, panel54 hn, panel55 hn, panel56 hn, panel57 hn, panel58 hn, panel59 hn]

private theorem group60 (hn : threshold ≤ N) : block N 0.32984454972 0.33614725482 ≤ 0.001277881109589 := by
  rw [split N (b := 0.33037891437) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33091159989) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33144261153) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33197195457) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33249963425) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33302565579) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3335500244) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33407274529) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33459382362) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33511326456) (c := 0.33614725482) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33563107325) (c := 0.33614725482) (by norm_num) (by norm_num)]
  linarith only [panel60 hn, panel61 hn, panel62 hn, panel63 hn, panel64 hn, panel65 hn, panel66 hn, panel67 hn, panel68 hn, panel69 hn, panel70 hn, panel71 hn]

private theorem group72 (hn : threshold ≤ N) : block N 0.33614725482 0.34221636361 ≤ 0.001041037779256 := by
  rw [split N (b := 0.33666181439) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33717475705) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33768608788) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33819581195) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33870393431) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33921045998) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33971539399) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34021874135) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34072050702) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34122069599) (c := 0.34221636361) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34171931321) (c := 0.34221636361) (by norm_num) (by norm_num)]
  linarith only [panel72 hn, panel73 hn, panel74 hn, panel75 hn, panel76 hn, panel77 hn, panel78 hn, panel79 hn, panel80 hn, panel81 hn, panel82 hn, panel83 hn]

private theorem group84 (hn : threshold ≤ N) : block N 0.34221636361 0.34806053385 ≤ 0.000820998224830 := by
  rw [split N (b := 0.34271185213) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34320578366) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34369816311) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34418899535) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34467828523) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34516603762) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34565225733) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34613694918) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34662011798) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34710176852) (c := 0.34806053385) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34758190555) (c := 0.34806053385) (by norm_num) (by norm_num)]
  linarith only [panel84 hn, panel85 hn, panel86 hn, panel87 hn, panel88 hn, panel89 hn, panel90 hn, panel91 hn, panel92 hn, panel93 hn, panel94 hn, panel95 hn]

private theorem group96 (hn : threshold ≤ N) : block N 0.34806053385 0.35368810239 ≤ 0.000616176389727 := by
  rw [split N (b := 0.34853765814) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34901328316) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34948741361) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3499600542) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3504312096) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35090088448) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3513690835) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35183581128) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35230107246) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35276487165) (c := 0.35368810239) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35322721343) (c := 0.35368810239) (by norm_num) (by norm_num)]
  linarith only [panel96 hn, panel97 hn, panel98 hn, panel99 hn, panel100 hn, panel101 hn, panel102 hn, panel103 hn, panel104 hn, panel105 hn, panel106 hn, panel107 hn]

private theorem group108 (hn : threshold ≤ N) : block N 0.35368810239 0.35910709712 ≤ 0.000425177983352 := by
  rw [split N (b := 0.35414754309) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35460554008) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3550620979) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35551722107) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3559709141) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35642318149) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35687402771) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35732345723) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3577714745) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35821808395) (c := 0.35910709712) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35866329003) (c := 0.35910709712) (by norm_num) (by norm_num)]
  linarith only [panel108 hn, panel109 hn, panel110 hn, panel111 hn, panel112 hn, panel113 hn, panel114 hn, panel115 hn, panel116 hn, panel117 hn, panel118 hn, panel119 hn]

private theorem group120 (hn : threshold ≤ N) : block N 0.35910709712 0.36432524838 ≤ 0.000246772307126 := by
  rw [split N (b := 0.35954950963) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35999053194) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36043016842) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36086842342) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36130530129) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36174080635) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36217494292) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36260771529) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36303912776) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36346918459) (c := 0.36432524838) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36389789005) (c := 0.36432524838) (by norm_num) (by norm_num)]
  linarith only [panel120 hn, panel121 hn, panel122 hn, panel123 hn, panel124 hn, panel125 hn, panel126 hn, panel127 hn, panel128 hn, panel129 hn, panel130 hn, panel131 hn]

private theorem group132 (hn : threshold ≤ N) : block N 0.36432524838 0.36935 ≤ 0.000079868925267 := by
  rw [split N (b := 0.36475126381) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36517594058) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36559928287) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36602129489) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36644198081) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36686134481) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36727939103) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36769612362) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3681115467) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36852566439) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.3689384808) (c := 0.36935) (by norm_num) (by norm_num)]
  linarith only [panel132 hn, panel133 hn, panel134 hn, panel135 hn, panel136 hn, panel137 hn, panel138 hn, panel139 hn, panel140 hn, panel141 hn, panel142 hn, panel143 hn]

private theorem integral (hn : threshold ≤ N) : block N 0.2945 0.36935 ≤ 0.015181474125565 := by
  rw [split N (b := 0.30211267537) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.30944320318) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.31650204063) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32329925734) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.32984454972) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.33614725482) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34221636361) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.34806053385) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35368810239) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.35910709712) (c := 0.36935) (by norm_num) (by norm_num)]
  rw [split N (b := 0.36432524838) (c := 0.36935) (by norm_num) (by norm_num)]
  linarith only [group0 hn, group12 hn, group24 hn, group36 hn, group48 hn, group60 hn, group72 hn, group84 hn, group96 hn, group108 hn, group120 hn, group132 hn]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (18 / 0.10805) * major N ≤ 32.630981790 * H N + 12.469227210 * totalErr N := by
  have hm : (∑ q ∈ window N, chargeAt N q) ≤ 0.015181474125565 := integral hn
  linarith only [sieve hn he,mul_le_mul_of_nonneg_right hm (P13.hpos (above hn)).le,
    P13.hpos (above hn),Band55.total_nonneg N]

open A76N10 (smallRanks emptyRows empty_price marked)

/-- In the absence of low labels the fourth factor is impossible. -/
theorem empty_eq (N : ℕ) : emptyRows N = large N := by
  ext p
  constructor
  · intro h
    obtain ⟨hs,h0⟩ := mem_filter.mp h
    obtain ⟨hl,hk⟩ := mem_filter.mp hs
    obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
    have hx := F04.rank_bound hc hr
    rw [Thin.rank,Thin.smallCount,h0,List.length_nil,Nat.cast_zero] at hx
    have hu : (N-p).primeFactorsList.length < 4 := by
      by_contra! hh
      have ht : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hh
      linarith only [hx,ht]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,le_antisymm (by omega) (mem_Ico.mp hk).1⟩,h0⟩
  · intro h
    obtain ⟨ht,h0⟩ := mem_filter.mp h
    obtain ⟨hl,hk⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by rw [hk]; decide⟩,h0⟩

def debit (N p : ℕ) : ℝ :=
  (18 / 0.10805) * ∑ q ∈ window N with q ∣ N-p, wt N q

/-- All of the unused incidences and the actual excess on covered triples. -/
def refund (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ emptyRows N, debit N p) +
  ∑ p ∈ emptyRows N, (debit N p - U20.residual N (N-p))

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N := by
  refine add_nonneg (sum_nonneg ?_) (sum_nonneg ?_)
  · intro p _
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ hq =>
      sub_nonneg.mpr (facts (mem_filter.mp hq).1).2.2.2.le)
  · intro p hp
    rw [empty_price hp,sub_nonneg]
    rw [empty_eq] at hp
    unfold debit
    linarith only [rows hp]

theorem balance (N : ℕ) :
    (∑ p ∈ emptyRows N, U20.residual N (N-p)) + refund N = (18 / 0.10805) * major N := by
  have hi : emptyRows N ⊆ V20.survivors N := by
    rw [empty_eq]
    exact fun _ hp => (mem_inter.mp (clean (mem_filter.mp hp).1)).1
  have h : (∑ p ∈ V20.survivors N, debit N p) = (18 / 0.10805) * major N := by
    unfold debit
    rw [← mul_sum]
    congr 1
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [← h,← sum_sdiff hi,refund,sum_sub_distrib]
  ring

theorem actual_residue (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ emptyRows N, U20.residual N (N-p)) + refund N ≤
      32.630981790 * H N + 12.469227210 * totalErr N := by
  rw [balance]
  exact budget hn he

theorem empty_upper (hn : threshold ≤ N) (he : Even N) :
    18 * ((emptyRows N).card : ℝ) ≤ 32.630981790 * H N + 12.469227210 * totalErr N - refund N := by
  have h := actual_residue hn he
  rw [sum_congr rfl (fun p hp ↦ empty_price (N := N) (p := p) hp),sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem after_empty (hn : threshold ≤ N) (he : Even N) :
    8.58167479718690195540 * H N + Pool75.correction N + Next75A10.credits N +
      J07a.credit N + V17.saving N + refund N - marked N - 18 * Count75.chart N -
      1058.703218110000351520237 * totalErr N < 18 * (D b170 N : ℝ) := by
  have h := Count75.low_count hn he
  rw [Count75.low,A76N10.split_low] at h
  linarith only [h,empty_upper hn he]


/-! A dual bound for the continuous one-mark problem. The triples here have
sum 0.999999996. This is a limitation of continuous majorization only. -/
open intervalIntegral

private def line (x : ℝ) := 66.1 + 97 * (x - 0.2945)

private theorem density_floor {x : ℝ} (hx : x ∈ Set.Icc (0.2945:ℝ) 0.372166664) :
    line x ≤ 4 / (x * (0.499899 - x)) := by
  have hp : 0 < x := by linarith only [hx.1]
  have hq : 0 < 0.499899 - x := by linarith only [hx.2]
  rw [le_div_iff₀ (mul_pos hp hq)]
  have hl : x * (0.499899-x) ≤ 0.0605 - 0.089*(x-0.2945) := by
    nlinarith only [hx.1,sq_nonneg (x-0.2945)]
  unfold line
  refine (mul_le_mul_of_nonneg_left hl (by linarith only [hx.1] :
    0 ≤ 66.1 + 97 * (x-0.2945))).trans ?_
  nlinarith only [hx.1,sq_nonneg (x-0.2945)]

private theorem integrate_line {a b c d : ℝ} :
    (∫ t in a..b, c + d*t) = c*(b-a) + d*((b^2-a^2)/2) := by
  rw [integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => d*t) by fun_prop).intervalIntegrable _ _), integral_const,
    integral_const_mul,integral_id,smul_eq_mul,mul_comm (b-a)]

private theorem transport (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ t in (0:ℝ)..0.038833332, g (0.2945+t) + g (0.333333332+t) +
      g (0.372166664-2*t)) = (3/2) * ∫ x in (0.2945:ℝ)..0.372166664, g x := by
  have ha : Continuous fun t : ℝ => g (0.2945+t) := by fun_prop
  have hb : Continuous fun t : ℝ => g (0.333333332+t) := by fun_prop
  have hc : Continuous fun t : ℝ => g (0.372166664-2*t) := by fun_prop
  rw [integral_add ((show Continuous (fun t : ℝ => g (0.2945+t) + g (0.333333332+t)) by fun_prop).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    integral_comp_add_left,integral_comp_add_left,
    integral_comp_sub_mul g (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul,
    add_zero,add_zero,show (0.2945:ℝ)+0.038833332 = 0.333333332 by norm_num,
    show (0.333333332:ℝ)+0.038833332 = 0.372166664 by norm_num,
    show (0.372166664:ℝ)-2*0.038833332 = 0.2945 by norm_num,mul_zero,sub_zero,
    integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- Even the relaxed kernel 4/(x*(0.499899-x)) forces a coefficient above 30
for every continuous nonnegative tariff covering the indicated test triples. -/
theorem tariff_floor (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hcover : ∀ t ∈ Set.Icc (0:ℝ) 0.038833332,
      18 ≤ f (0.2945+t) + f (0.333333332+t) + f (0.372166664-2*t)) :
    31.38771 ≤ ∫ x in (0.2945:ℝ)..0.372166664, 4 / (x * (0.499899-x)) * f x := by
  let g := fun x => line x * f x
  have hg : Continuous g := by unfold g line; fun_prop
  let r := fun t : ℝ => g (0.2945+t) + g (0.333333332+t) + g (0.372166664-2*t)
  have hr : Continuous r := by unfold r; fun_prop
  have aux (t y : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 0.038833332) (hy : 0 ≤ y)
      (hy₁ : y ≤ t) (hy₂ : y ≤ 0.077666664 - 2*t) :
      (66.1 + 97*y)*18 ≤ r t := by
    refine (mul_le_mul_of_nonneg_left (hcover t ht) (by positivity : 0 ≤ 66.1 + 97*y)).trans ?_
    unfold r g line
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hn _))
      (mul_le_mul_of_nonneg_right (by linarith) (hn _))) (mul_le_mul_of_nonneg_right
        (by linarith) (hn _))
  have le1 : (∫ t in (0:ℝ)..0.025888888, (66.1*18) + (97*18)*t) ≤
      ∫ t in (0:ℝ)..0.025888888, r t := by
    refine integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hr.intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨h1,h2⟩ := ht
    linarith only [aux t t ⟨h1,by linarith⟩ h1 le_rfl (by linarith)]
  have le2 : (∫ t in (0.025888888:ℝ)..0.038833332,
      ((66.1+97*0.077666664)*18) + (-194*18)*t) ≤
      ∫ t in (0.025888888:ℝ)..0.038833332, r t := by
    refine integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hr.intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨h1,h2⟩ := ht
    linarith only [aux t (0.077666664-2*t) ⟨by linarith,h2⟩ (by linarith) (by linarith) le_rfl]
  have htotal := add_le_add le1 le2
  rw [integrate_line,integrate_line,integral_add_adjacent_intervals (hr.intervalIntegrable _ _)
    (hr.intervalIntegrable _ _),show (∫ t in (0:ℝ)..0.038833332, r t) = _ from transport g hg] at htotal
  refine le_trans (b := ∫ x in (0.2945:ℝ)..0.372166664, g x) (by linarith only [htotal]) ?_
  refine integral_mono_on (by norm_num) (hg.intervalIntegrable _ _) ?_
    (fun x hx => mul_le_mul_of_nonneg_right (density_floor hx) (hn x))
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (ContinuousOn.mul ?_ hf.continuousOn)
  refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
  intro x hx
  exact (mul_pos (by linarith only [hx.1] : 0 < x)
    (by linarith only [hx.2] : 0 < 0.499899-x)).ne'

/-- No choice of cut above 1/3 gets the continuous kernel budget down to 30,
even restricted to this strip. The arithmetic refund remains available. -/
theorem cut_floor {u : ℝ} (hu : 1/3 < u) :
    31.38771 ≤ ∫ x in (0.2945:ℝ)..0.372166664,
      (12.9023394390240012902339439024 * ((3.5621452/11.49)/(0.499899-x) + 1/10^12) / x) *
        ((18 / (3*u-1)) * max (u-x) 0) := by
  let f := fun x : ℝ => (18 / (3*u-1)) * max (u-x) 0
  have hp : 0 < 3*u-1 := by linarith
  have hf : Continuous f := by unfold f; fun_prop
  have hpos : ∀ x, 0 ≤ f x := fun x => mul_nonneg (by positivity) (le_max_right _ _)
  have hc : ∀ t ∈ Set.Icc (0:ℝ) 0.038833332,
      18 ≤ f (0.2945+t) + f (0.333333332+t) + f (0.372166664-2*t) := by
    intro t _
    unfold f
    rw [← mul_add,← mul_add]
    conv_lhs => rw [← div_mul_cancel₀ (18:ℝ) hp.ne']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [le_max_left (u-(0.2945+t)) 0, le_max_left (u-(0.333333332+t)) 0,
      le_max_left (u-(0.372166664-2*t)) 0]
  refine (tariff_floor f hf hpos hc).trans ?_
  refine integral_mono_on (by norm_num) ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (ContinuousOn.mul ?_ hf.continuousOn)
    refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    intro x hx
    exact (mul_pos (by linarith only [hx.1] : 0 < x)
      (by linarith only [hx.2] : 0 < 0.499899-x)).ne'
  · refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (ContinuousOn.mul ?_ hf.continuousOn)
    refine (continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) ?_).add continuousOn_const)).div continuousOn_id ?_
    · intro x hx
      exact (show 0 < 0.499899-x by linarith only [hx.2]).ne'
    · intro x hx
      exact (show 0 < x by linarith only [hx.1]).ne'
  · intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (hpos x)
    have hx₁ : 0 < x := by linarith only [hx.1]
    have hx₂ : 0 < 0.499899-x := by linarith only [hx.2]
    rw [mul_comm x,← div_div]
    refine div_le_div_of_nonneg_right ?_ hx₁.le
    rw [mul_add,← mul_div_assoc]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (by norm_num) hx₂.le) (by norm_num)

end Article169.B76N10
