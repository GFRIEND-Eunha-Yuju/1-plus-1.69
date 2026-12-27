import Panel74

/-! The positive corner of the low-side rectangle. Each coordinate contributes
its own truncated first moment, with the sieve loss charged only once.

Write r,s for the two logarithmic sizes and h = 41/12000. On the strip,
the residue is the positive part of r+s-161/750 divided by 0.178+r.
The only contributing corner has r > 589/6000 and s > 329/3000.
Write U,V for the positive parts of the two excesses over these thresholds
and W,Z for the positive parts after subtracting one more h from each.
After scaling by h*(0.178+589/6000), the two-cell upper bound is
U*Z + (3314/3355)*W*(V-2*Z). The ratio is the quotient of the lower
denominators on the two anchor intervals. All four moments are estimated
on the original rectangle before applying the single progression bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Side75A04
open Finset Real Sift Charge55 R70A01
open private Article169.BP11.rect Article169.BP11.partners Article169.BP11.cut_iff
  Article169.BP11.rect_sub Article169.BP11.partner_iff from Route59.P11
open private Article169.R66A03.block Article169.R66A03.moment from R66A03
open private Article169.R70A01.injective_sieve Article169.R70A01.low_subset
  Article169.R70A01.rect_cap from R70A01
variable {N : ℕ} {a b : ℝ} {x : ℕ × ℕ}

def ramp (N : ℕ) (a : ℝ) (q : ℕ) := max 0 (V04.size N q - a) * Z13.a q

private theorem mean (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {S : Finset ℕ} (hs : ∀ q ∈ S, q ∈ G19.late N ∧ V04.size N q < b) :
    (∑ q ∈ S, ramp N a q) ≤ b - a + 1/10^12 - a * (log (b/a) - 2/10^12) := by
  let T := Article169.R66A03.block N a b
  have mem (q : ℕ) (hq : q ∈ T) : a ≤ V04.size N q ∧ 0 ≤ Z13.a q := by
    obtain ⟨hu,hl⟩ := mem_sdiff.mp (mem_filter.mp hq).1
    have hp := (mem_filter.mp hu).2
    refine ⟨le_of_not_gt fun h => hl (mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr h), hp⟩), ?_⟩
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  have sub : S.filter (fun q => a ≤ V04.size N q) ⊆ T := by
    intro q hq
    obtain ⟨hm,hl⟩ := mem_filter.mp hq
    obtain ⟨hd,hu⟩ := hs q hm
    have hp := (Prime55.facts hn hd).1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr hu),hp⟩,?_⟩,(mem_filter.mp hd).2⟩
    exact fun h => hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))
  calc
    _ = ∑ q ∈ S with a ≤ V04.size N q, ramp N a q := by
      symm
      refine sum_subset (filter_subset _ _) fun q hq h => ?_
      have hu := lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hq,h'⟩) : ¬ a ≤ V04.size N q)
      rw [ramp,max_eq_left (sub_nonpos.mpr hu.le),zero_mul]
    _ ≤ ∑ q ∈ T, ramp N a q :=
      sum_le_sum_of_subset_of_nonneg sub fun q h _ => mul_nonneg (le_max_left _ _) (mem q h).2
    _ = (∑ q ∈ T, (log q/log N)/((q:ℝ)-1)) - a * ∑ q ∈ T, 1/((q:ℝ)-1) := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun q h => ?_
      rw [ramp,max_eq_right (sub_nonneg.mpr (mem q h).1),sub_mul,Z13.a,V04.size,mul_one_div]
    _ ≤ _ := sub_le_sub (Article169.R66A03.moment hn ha hab)
      (mul_le_mul_of_nonneg_left (BD11.interval_lower hn ha hab hb) (by linarith only [ha]))

private theorem logs :
    0.0672936357 ≤ log (0.105 / (589/6000)) ∧
    0.0604458109 ≤ log (0.1165 / (329/3000)) := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]

private theorem pos_cross (r s : ℝ) :
    0 ≤ max 0 (r - 589/6000) * max 0 (s - 1357/12000) +
      (3314/3355) * (max 0 (r - 1219/12000) * max 0 (s - 329/3000)) -
      (6628/3355) * (max 0 (r - 1219/12000) * max 0 (s - 1357/12000)) := by
  have hr : max 0 (r - 1219/12000) ≤ max 0 (r - 589/6000) :=
    max_le_max le_rfl (by linarith)
  have hs : max 0 (s - 1357/12000) ≤ max 0 (s - 329/3000) :=
    max_le_max le_rfl (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hr (le_max_left 0 (s - 1357/12000)),
    mul_le_mul_of_nonneg_left hs (le_max_left 0 (r - 1219/12000)),
    mul_nonneg (le_max_left 0 (r - 1219/12000)) (le_max_left 0 (s - 1357/12000))]

/-- Interpolate on the two half intervals, subtracting their common corner. -/
private theorem point (hx : x ∈ panel N) (hs : V04.size N x.2 < 0.1165) :
    ((0.178 + 589/6000) * (41/12000)) * Panel74.residue N x ≤
      max 0 (V04.size N x.1 - 589/6000) * max 0 (V04.size N x.2 - 1357/12000) +
      (3314/3355) * (max 0 (V04.size N x.1 - 1219/12000) * max 0 (V04.size N x.2 - 329/3000)) -
      (6628/3355) * (max 0 (V04.size N x.1 - 1219/12000) * max 0 (V04.size N x.2 - 1357/12000)) := by
  have hu := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  by_cases h : level N x ≤ 161/750
  · rw [Panel74.zero hx h,mul_zero]
    exact pos_cross _ _
  unfold level at h
  have hr : 589/6000 ≤ V04.size N x.1 := by linarith only [hs,h]
  have ht : 329/3000 ≤ V04.size N x.2 := by linarith only [hu,h]
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hr]
  have hp : 0 ≤ V04.size N x.1 + V04.size N x.2 - 161/750 := by linarith only [h]
  have eq : Panel74.residue N x =
      (V04.size N x.1 + V04.size N x.2 - 161/750)/(0.178 + V04.size N x.1) := by
    rw [Panel74.residue,R70A01.fee,R70A04.price,← sub_div]
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
    rw [max_eq_right (by linarith only [hs] : 0 ≤ 0.2945 - V04.size N x.2),
      max_eq_left (by linarith only [hs] : V04.size N x.2 - 0.2945 ≤ 0),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    have heq : 0.178 + V04.size N x.1 - (0.2945 - V04.size N x.2) - (0.2945/3 - 0) =
        V04.size N x.1 + V04.size N x.2 - 161/750 := by ring
    rw [heq,max_eq_right (div_nonneg hp hd.le)]
  rw [eq,max_eq_right (sub_nonneg.mpr hr),max_eq_right (sub_nonneg.mpr ht)]
  rcases le_total (V04.size N x.1) (1219/12000) with hr' | hr'
  · have hs' : 1357/12000 ≤ V04.size N x.2 := by linarith only [hp,hr']
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hp (by norm_num : (0:ℝ) < 0.178 + 589/6000)
        (add_le_add le_rfl hr)) (by norm_num : (0:ℝ) ≤ (0.178 + 589/6000) * (41/12000))) ?_
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 0.178 + 589/6000)]
    rw [max_eq_left (sub_nonpos.mpr hr'),max_eq_right (sub_nonneg.mpr hs')]
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hs.le)]
  · rw [max_eq_right (sub_nonneg.mpr hr')]
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hp (by norm_num : (0:ℝ) < 0.178 + 1219/12000)
        (add_le_add le_rfl hr')) (by norm_num : (0:ℝ) ≤ (0.178 + 589/6000) * (41/12000))) ?_
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 0.178 + 1219/12000)]
    rcases le_total (V04.size N x.2) (1357/12000) with hs' | hs'
    · rw [max_eq_left (sub_nonpos.mpr hs')]
      linarith only [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hs')]
    · rw [max_eq_right (sub_nonneg.mpr hs')]
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs')]

private theorem weights (hn : threshold ≤ N) :
    (∑ r ∈ J12a.band N 0, ramp N (589/6000) r) ≤ 0.00022734143 ∧
    (∑ s ∈ Article169.BP11.partners N, ramp N (329/3000) s) ≤ 0.00020444274 := by
  constructor
  · have h := mean (S := J12a.band N 0) (a := 589/6000) (b := 0.105)
      hn (by norm_num) (by norm_num) (by norm_num)
      (fun _ h => ⟨(mem_filter.mp h).1,(BM19.band_size h).2⟩)
    linarith only [h,logs.1]
  · have h := mean (S := Article169.BP11.partners N) (a := 329/3000) (b := 0.1165)
      hn (by norm_num) (by norm_num) (by norm_num)
      (fun _ h => ⟨(mem_filter.mp ((Article169.BP11.partner_iff hn).mp h).1).1,
        ((Article169.BP11.partner_iff hn).mp h).2⟩)
    linarith only [h,logs.2]

private theorem midlogs :
    0.03308087046 ≤ log (0.105 / (1219/12000)) ∧
    0.02976626295 ≤ log (0.1165 / (1357/12000)) := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]

private theorem midweights (hn : threshold ≤ N) :
    (∑ r ∈ J12a.band N 0, ramp N (1219/12000) r) ≤ 0.00005620158 ∧
    (∑ s ∈ Article169.BP11.partners N, ramp N (1357/12000) s) ≤ 0.00005059844 := by
  constructor
  · have h := mean (S := J12a.band N 0) (a := 1219/12000) (b := 0.105)
      hn (by norm_num) (by norm_num) (by norm_num)
      (fun _ h => ⟨(mem_filter.mp h).1,(BM19.band_size h).2⟩)
    linarith only [h,midlogs.1]
  · have h := mean (S := Article169.BP11.partners N) (a := 1357/12000) (b := 0.1165)
      hn (by norm_num) (by norm_num) (by norm_num)
      (fun _ h => ⟨(mem_filter.mp ((Article169.BP11.partner_iff hn).mp h).1).1,
        ((Article169.BP11.partner_iff hn).mp h).2⟩)
    linarith only [h,midlogs.2]

/-- Substitute the two full ramp estimates first. The remaining expression
is increasing in both midpoint masses throughout their certified ranges. -/
private theorem cross {u v w z : ℝ} (hu : u ≤ 0.00022734143) (hv : v ≤ 0.00020444274)
    (hw : w ≤ 0.00005620158) (hz : z ≤ 0.00005059844) (hw0 : 0 ≤ w) (hz0 : 0 ≤ z) :
    u*z+(3314/3355)*(w*v)-(6628/3355)*(w*z) ≤ 0.00022734143 * 0.00005059844 + (3314/3355) * (0.00005620158 * 0.00020444274) -
      (6628/3355) * (0.00005620158 * 0.00005059844) := by
  have e : 0 ≤ 0.00020444274 - 2*z := by linarith only [hz]
  linarith only [mul_le_mul_of_nonneg_right hu hz0, mul_le_mul_of_nonneg_left hv hw0,
    mul_le_mul_of_nonneg_right hw e,hz]

private theorem ann (hn : threshold ≤ N) {q : ℕ} (h : q ∈ G19.late N) : 0 ≤ Z13.a q :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn h).1.one_le))

private theorem mass (hn : threshold ≤ N) :
    15.321936 * (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ 0.00027986321 := by
  have hh : (∑ x ∈ Article169.BP11.rect N,
      (ramp N (589/6000) x.1 * ramp N (1357/12000) x.2 +
       (3314/3355) * (ramp N (1219/12000) x.1 * ramp N (329/3000) x.2) -
       (6628/3355) * (ramp N (1219/12000) x.1 * ramp N (1357/12000) x.2))) ≤
      0.00022734143 * 0.00005059844 + (3314/3355) * (0.00005620158 * 0.00020444274) -
      (6628/3355) * (0.00005620158 * 0.00005059844) := by
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,Article169.BP11.rect,
      sum_product,sum_product,sum_product,← sum_mul_sum,← sum_mul_sum,← sum_mul_sum]
    exact cross (weights hn).1 (weights hn).2 (midweights hn).1 (midweights hn).2
      (sum_nonneg fun _ h => mul_nonneg (le_max_left _ _) (ann hn (mem_filter.mp h).1))
      (sum_nonneg fun _ h => mul_nonneg (le_max_left _ _)
        (ann hn (mem_filter.mp ((Article169.BP11.partner_iff hn).mp h).1).1))
  have v : ((0.178 + 589/6000) * (41/12000)) *
      (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
        Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤
      0.00022734143 * 0.00005059844 + (3314/3355) * (0.00005620158 * 0.00020444274) -
      (6628/3355) * (0.00005620158 * 0.00005059844) := by
    rw [mul_sum]
    refine le_trans ?_ hh
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Article169.R70A01.low_subset hn) ?_)
    · refine sum_le_sum fun x hx => ?_
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp
        (Article169.BP11.rect_sub hn (Article169.R70A01.low_subset hn hx))).1
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (point (mem_filter.mp hx).1 (mem_filter.mp hx).2) (ann hn (mem_filter.mp hr).1))
        (ann hn (mem_filter.mp hs).1)
      unfold ramp
      linarith only [hp]
    · intro x hx _
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (Article169.BP11.rect_sub hn hx)).1
      have hp := mul_nonneg (mul_nonneg (pos_cross (V04.size N x.1) (V04.size N x.2))
        (ann hn (mem_filter.mp hr).1)) (ann hn (mem_filter.mp hs).1)
      unfold ramp
      linarith only [hp]
  linarith only [v]

/-- Low-side cost with the original sharp supremum charge on totalErr. -/
theorem strip (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * BP03.orderedActual N x) ≤
      0.00027986321 * H N + (41/566) * totalErr N := by
  let T := (panel N).filter fun x => V04.size N x.2 < 0.1165
  have sub : T ⊆ Anchor57.pairs N 1 :=
    (Article169.R70A01.low_subset hn).trans (Article169.BP11.rect_sub hn)
  have hw : ∀ x ∈ T, 0 ≤ (1698/41) * Panel74.residue N x ∧
      (1698/41) * Panel74.residue N x ≤ 1 := by
    intro x hx
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    have hc := Article169.R70A01.rect_cap hn (Article169.R70A01.low_subset hn hx)
    linarith only [hc,Panel74.small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have h := Article169.R70A01.injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  refine le_trans (b := ∑ x ∈ T, Panel74.residue N x * Anchor57.actual N x) ?_ ?_
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)
  unfold T
  linarith only [h,hm]

/-- Drop-in version of Panel74.priced retaining its bill, surplus and tail. -/
theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N ≤
      R66A12.bill N (R70A04.price N) + 0.00027986321 * H N +
      (41/566) * totalErr N + Panel74.tail N := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Panel74.tail
  linarith only [h,strip hn he]

#print axioms strip
#print axioms priced
end Article169.Side75A04
