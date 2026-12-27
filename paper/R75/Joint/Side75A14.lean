import Reduction74
import Rank70
import R71A08
import R71A12
import R71A13
import QuarticEnvelope74

/-! Refine the three outer rows of R70A13 into 48 anchor intervals.
The numerator is still interpolated on the original BQ15 knots. A separate
tangent to the resulting linear fractional price on each subinterval
recovers the curvature lost by the single affine price on the coarse row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Side75A14
open Finset Filter Real Sift Anchor57 BM19 Charge55
open private Article169.BN05.edge from Route58.N05
open private Article169.BM17.in_early from Route57.M17
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BQ15.e Article169.BQ15.blend Article169.BQ15.t from Route60.Q15
open private Article169.R66A11.outer Article169.R66A11.column
  Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.R70A13.partition_tail Article169.R70A13.row_tail
  Article169.R70A13.model_zero Article169.R70A13.shared_error Article169.R70A13.compare_unit from R70A13
attribute [local irreducible] Mertens52.eps
variable {N i j p : ℕ}

private def edge (i : ℕ) : ℚ :=
  let j := i / 16
  Article169.BQ15.e j + (i % 16 : ℕ) * (Article169.BQ15.e (j+1) - Article169.BQ15.e j) / 16
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def width (i : ℕ) : ℚ :=
  (([42764678637,42582575346,42402016369,42222982144,42045453438,41869411341,41694837258,41521712902,
    41350020290,41179741733,41010859833,40843357479,40677217834,40512424337,40348960693,40186810868,
    40241503009,40080213987,39920212707,39761483808,39604012172,39447782922,39292781410,39138993223,
    38986404168,38835000275,38684767791,38535693171,38387763083,38240964396,38095284178,37950709697,
    37807228411,37664827966,37523496197,37383221118,37243990921,37105793977,36968618825,36832454174,
    36697288901,36563112043,36429912797,36297680517,36166404713,36036075044,35906681319,35778213490] : List ℕ).getD i 0 : ℚ) / 10^13
private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 48) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ edge i ∧ (edge (i+1) : ℝ) ≤ Range52.edge (0+1) := by
  have h : ∀ i ∈ range 48, (0.01:ℚ) ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 1 ∧
      Tables.edges.getD 0 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (0+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast t

private theorem tile_band (hn : threshold ≤ N) (hi : i < 48) :
    tile N i ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  obtain ⟨_,_,_,hl,hu⟩ := endpoints hi
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem tile_early (hn : threshold ≤ N) (hi : i < 48) :
    tile N i ⊆ Duo55.early N := by
  intro p hp
  exact Article169.BM17.in_early (tile_band hn hi hp)

private theorem covers (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    ∃ i ∈ range 48, p ∈ tile N i := by
  rw [BD11.band_eq hn (by decide)] at hp
  rw [show Range52.edge 0 = (edge 0:ℝ) by norm_num [Range52.edge,Tables.edges,edge,Article169.BQ15.e,Article169.BN05.edge,List.getD]] at hp
  obtain ⟨hh,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hh
  have aux (k : ℕ) (hk : p ∈ primes (Cut.z N (edge k))) : ∃ i ∈ range k, p ∈ tile N i := by
    induction k with
    | zero => exact (hl hk).elim
    | succ k ih =>
      by_cases h : p ∈ primes (Cut.z N (edge k))
      · obtain ⟨i,hi,hp'⟩ := ih h
        exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hp'⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,h⟩,hd⟩⟩
  rw [show Range52.edge (0+1) = (edge 48:ℝ) by
    norm_num [Range52.edge,Tables.edges,edge,Article169.BQ15.e,Article169.BN05.edge,List.getD]] at hu
  exact aux 48 hu

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 48) (hp : p ∈ tile N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := (BD05.early_prime N p (tile_early hn hi hp))
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N ((edge i)) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

/-- The first logarithmic moment has the length of the band as its main term. -/
private theorem moment (hn : threshold ≤ N) (hi : i < 48) :
    (∑ q ∈ tile N i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge (i+1) : ℝ) - edge i + 1/10^12 := by
  let a : ℝ := edge i
  let b : ℝ := edge (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints hi
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : tile N i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 48, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 48) :
    (∑ q ∈ tile N i, 1 / ((q : ℝ) - 1)) ≤ (width i : ℝ) := by
  obtain ⟨ha, hb,_⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith only [ha]
  obtain ⟨hx, hy⟩ := certified i (mem_range.mpr hi)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  unfold minor at hy'
  push_cast at hx' hy'
  refine le_trans ?_ ((BL09.interval_sharp hn ha hb).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
    have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)

-- On row j the fractional majorant equals b - d / (0.178+x).
-- The tangent at v leaves the explicit nonnegative remainder m*(x-v)^2
-- after the positive denominator has been cleared.
private def mid (i : ℕ) := (edge i + edge (i+1)) / 2
private def grad (j : ℕ) :=
  (Article169.R66A11.outer (j+1) - Article169.R66A11.outer j) /
    (Article169.BQ15.e (j+1) - Article169.BQ15.e j)
private def m (i : ℕ) : ℚ :=
  let j := i / 16
  (grad j * (0.178 + Article169.BQ15.e j) - Article169.R66A11.outer j) /
    (0.178 + mid i)^2
private def c (i : ℕ) : ℚ := grad (i/16) - m i * (0.178 + 2 * mid i)
private def tangentNum (i k : ℕ) :=
  let x := Article169.BQ15.e k
  (0.178 + x) * (c i + m i*x) - m i*(x-mid i)^2

private theorem mesh : ∀ i ∈ range 48,
    Article169.BQ15.e (i/16) ≤ edge i ∧ edge (i+1) ≤ Article169.BQ15.e (i/16+1) ∧
    0 ≤ c i ∧ 0 ≤ m i ∧
    Article169.R66A11.outer (i/16) = tangentNum i (i/16) ∧
    Article169.R66A11.outer (i/16+1) = tangentNum i (i/16+1) := by
  decide +kernel

private def costQ (i : ℕ) : ℚ := c i * width i + m i * (spanQ i + 1/10^12)

private theorem tail_numeric : (∑ i ∈ range 48, costQ i) ≤ 0.102667545636791 := by
  decide +kernel

private theorem tangent {l u x y z v a b t : ℝ} (hb : 0 ≤ b)
    (hx : 0 < 0.178+x) (he : t*l+(1-t)*u = x)
    (hy : y = (0.178+l)*(a+b*l)-b*(l-v)^2)
    (hz : z = (0.178+u)*(a+b*u)-b*(u-v)^2) :
    (t*y+(1-t)*z)/(0.178+x) ≤ a+b*x := by
  rw [div_le_iff₀ hx,hy,hz,← he]
  linarith only [mul_nonneg hb (sq_nonneg (t*l+(1-t)*u-v))]

private theorem partner (hn : threshold ≤ N) (hi : i < 48) {r : ℕ}
    (hr : r ∈ tile N i) :
    (∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (c i:ℝ) + (m i:ℝ) * V04.size N r := by
  let j := i / 16
  have hj : j < 3 := by unfold j; omega
  have h0 := tile_band hn hi hr
  obtain ⟨l,u,_,hm,hy,hz⟩ := mesh i (mem_range.mpr hi)
  obtain ⟨l',u'⟩ := gap_bounds hn hi hr
  unfold gap at l' u'
  unfold spanQ at u'
  rw [Rat.cast_sub] at u'
  have hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r :=
    ((Rat.cast_le (K := ℝ)).mpr l).trans (sub_nonneg.mp l')
  have hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ) :=
    (sub_le_sub_iff_right _ |>.mp u').trans ((Rat.cast_le (K := ℝ)).mpr u)
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hx : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size h0).1
  rw [Article169.R70A13.partition_tail hn (fun i q => Article169.R66A11.cost N i r q)]
  refine le_trans (sum_le_sum fun i hi => Article169.R66A11.column hn hj
    (show 3+i < 22 by have := mem_range.mp hi; omega) h0 hl hu) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Article169.R70A13.row_tail (show j < 4 by omega) hx) ht)
    (mul_le_mul_of_nonneg_left (Article169.R70A13.row_tail (show j+1 < 4 by omega) hx) (sub_nonneg.mpr hv))).trans ?_
  simp only [← mul_div_assoc,← add_div]
  have h₁ := congrArg (fun z : ℚ => (z : ℝ)) hy
  have h₂ := congrArg (fun z : ℚ => (z : ℝ)) hz
  simp only [tangentNum] at h₁ h₂
  push_cast at h₁ h₂
  exact tangent ((Rat.cast_le (K := ℝ)).mpr hm) (by positivity)
    (Article169.BQ15.blend hj hl hu).2.2 h₁ h₂

private theorem tile_price (hn : threshold ≤ N) (hi : i < 48) :
    (∑ r ∈ tile N i, Z13.a r *
      ∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (costQ i : ℝ) := by
  obtain ⟨_,_,hc,hm,_⟩ := mesh i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ c i := by exact_mod_cast hc
  have hm' : (0:ℝ) ≤ m i := by exact_mod_cast hm
  have h1 : (∑ r ∈ tile N i, V04.size N r * Z13.a r) ≤ (spanQ i:ℝ) + 1/10^12 := by
    simpa only [V04.size,Z13.a,mul_one_div,spanQ,Rat.cast_sub] using moment hn hi
  unfold costQ
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (tile_upper hn hi) hc')
    (mul_le_mul_of_nonneg_left h1 hm'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  refine (mul_le_mul_of_nonneg_left (partner hn hi hr)
    (Article169.BN15.local_pos hn (tile_band hn hi hr))).trans_eq ?_
  unfold Z13.a
  ring

private theorem model_tail (hn : threshold ≤ N) :
    (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤ 0.102667545636791 := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), Article169.R66A11.cost N (1+i) r q
  have hh : (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N (1+i), Article169.R66A11.model N (1+i) x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) x.2 hr).1
          (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hg (r : ℕ) (hr : r ∈ J12a.band N 0) : 0 ≤ G r := by
    refine mul_nonneg (Article169.BN15.local_pos hn hr) (sum_nonneg fun i hi =>
      sum_nonneg fun q hq => ?_)
    exact mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) q hr).1
      (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1)
      (Article169.BN15.local_pos hn hq)
  have hb := (Rat.cast_le (K := ℝ)).mpr tail_numeric
  rw [Rat.cast_ofScientific,Rat.cast_sum] at hb
  refine hh.trans (le_trans (b := ∑ i ∈ range 48, ∑ r ∈ tile N i, G r) ?_
    ((sum_le_sum fun _ hi => tile_price hn (mem_range.mp hi)).trans hb))
  have e (i : ℕ) (hi : i ∈ range 48) :
      ∑ p ∈ tile N i, G p =
        ∑ p ∈ J12a.band N 0, if p ∈ tile N i then G p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ tile N i) =
        tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ tile N i then G p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private theorem combined_model (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.R66A11.model N i z) ≤ 0.140015711042301 := by
  rw [show 16 = 1+15 by decide,sum_range_add,sum_range_one]
  exact (add_le_add (Article169.R70A13.model_zero hn) (model_tail hn)).trans (by norm_num)

theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.140015711042301 + 6 * totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.R70A13.compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (combined_model hn) hb) (Article169.R70A13.shared_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04682490503055351 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R70A14.anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.604150795148865 * H N + 0.604150795148261 * (H N / log N) -
      9 * totalErr N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.604150795148865 * H N + 0.604150795148261 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.604150795148865 * H N + 0.604150795148261 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    0.601529388358533 * H N + 0.604150795148261 * (H N / Real.log N) +
      3 * Base58.triples N - 25.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card:ℝ) := by
  unfold Rank70.debit
  linarith only [short_raw hn he, Spill70.mixed hn, R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he, P13.hpos (above hn)]

theorem rank_floor (hn : threshold ≤ N) (he : Even N) :
    0.624028960094703 * H N + 0.626650366884206 * (H N / Real.log N) -
      34.7307399 * totalErr N - Rank70.debit N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks hn he, R71A13.triples_with_log_finer hn he, hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618588940591416 * H N + 0.626650366884206 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [rank_floor hn he, Reduction74.price hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.658365995540646 * H N + 0.604150795148261 * (H N / Real.log N) -
      (16.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks hn he,hs,Reduction74.price hn he]

end Article169.Side75A14
