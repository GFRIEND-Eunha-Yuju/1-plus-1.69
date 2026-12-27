import Panel74

/-! Cut the positive residual along its zero line before using the injective
01 sieve. Measure each coordinate by its distance from the opposite intercept.
The product of these distances dominates the triangular residual. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Side75A01
open Finset Sift Base59 Charge55 R70A01 Real
open private Article169.R70A01.injective_sieve from R70A01
open private Article169.BP11.cut_iff from Route59.P11
variable {N p : ℕ} {x : ℕ × ℕ} {a b : ℝ}

private def box (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun q => ¬ q ∣ N)

private theorem mem_box (hn : threshold ≤ N) (hp : p.Prime) (hd : ¬ p ∣ N)
    (hl : a ≤ V04.size N p) (hu : V04.size N p < b) : p ∈ box N a b := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr hu),hp⟩,?_⟩,hd⟩
  intro h
  exact hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))

private def gap (N : ℕ) (c : ℝ) (p : ℕ) :=
  (V04.size N p - c) * Z13.a p

private theorem gap_nn (hn : threshold ≤ N) (hp : p ∈ box N a b) {c : ℝ} (hc : c ≤ a) :
    0 ≤ gap N c p := by
  obtain ⟨hm,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have h := (mem_filter.mp hm).2
  have hl : a ≤ V04.size N p := le_of_not_gt fun ht =>
    ho (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn h).mpr ht),h⟩)
  exact mul_nonneg (sub_nonneg.mpr (hc.trans hl)) (div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast h.one_le)))

-- Endpoint rounding as in R66A10.moment, now for the truncated supports.
private theorem moment (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ box N a b, (log q / log N) / ((q:ℝ)-1)) ≤ b - a + 1/10^12 := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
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
  have sub : box N a b ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ box N a b, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem gap_le (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {c t : ℝ} (hc : 0 ≤ c) (ht : t ≤ log (b / a)) :
    (∑ p ∈ box N a b, gap N c p) ≤ b - a + 1/10^12 - c * (t - 2/10^12) := by
  have h : t - 2/10^12 ≤ ∑ p ∈ box N a b, Z13.a p :=
    (sub_le_sub ht (le_refl _)).trans (BD11.interval_lower hn ha hab hb)
  simp only [gap,sub_mul,sum_sub_distrib,← mul_sum]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left h hc)
  simpa only [Z13.a,V04.size,mul_one_div] using moment hn ha hab

private theorem anchor (hn : threshold ≤ N) :
    (∑ p ∈ box N (571/6000) 0.105, gap N (571/6000) p) ≤ 0.00047554 := by
  refine (gap_le hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (t := 0.09833060) ?_).trans (by norm_num)
  rw [le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

private theorem side (hn : threshold ≤ N) :
    (∑ p ∈ box N 0.1165 0.1195, gap N (329/3000) p) ≤ 0.00021172 := by
  refine (gap_le hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (t := 0.02542509) ?_).trans (by norm_num)
  rw [le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

def strip (N : ℕ) := (panel N).filter fun x =>
  ¬ V04.size N x.2 < 0.1165 ∧ V04.size N x.2 < 0.1195

private def live (N : ℕ) := (strip N).filter fun x => 161/750 < level N x

-- R71A01.bandOne_subset with the side label deduced from the two cuts.
private theorem support (hn : threshold ≤ N) (hx : x ∈ live N) :
    x ∈ Anchor57.pairs N 1 ∧
    x ∈ box N (571/6000) 0.105 ×ˢ box N 0.1165 0.1195 := by
  obtain ⟨hm,hv⟩ := mem_filter.mp hx
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hm
  obtain ⟨hreg,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hr,hs⟩ := mem_product.mp hreg
  obtain ⟨hq,hd,_⟩ := V04.mem_band.mp hs
  have ps := (mem_filter.mp hq).2
  have h1 : x.2 ∈ J12a.band N 1 := by
    rw [BD11.band_eq hn (by decide : 1 < 16),
      show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
    exact mem_box hn ps hd (by linarith only [hl]) hu
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,h1⟩,hne⟩,mem_product.mpr
    ⟨?_,mem_box hn ps hd (le_of_not_gt hl) hu⟩⟩
  unfold level at hv
  exact mem_box hn (Prime55.facts hn (mem_filter.mp hr).1).1
    (mem_filter.mp (mem_filter.mp hr).1).2 (by linarith only [hv,hu]) (BM19.band_size hr).2

private theorem point (hx : x ∈ live N) :
    (1698/59) * Panel74.residue N x ≤ 1 ∧
    Panel74.residue N x ≤ 372.3 * ((V04.size N x.1 - 571/6000) *
      (V04.size N x.2 - 329/3000)) := by
  obtain ⟨hm,hv⟩ := mem_filter.mp hx
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hm
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2
  unfold level at hv
  have hd : 571/6000 ≤ V04.size N x.1 := by linarith only [hv,hu]
  have hd' : 0 < 0.178 + V04.size N x.1 := by linarith only [hd]
  have h : Panel74.residue N x ≤
      (V04.size N x.1 + V04.size N x.2 - 161/750) / (0.178 + V04.size N x.1) := by
    unfold Panel74.residue
    refine max_le (div_nonneg (sub_nonneg.mpr hv.le) hd'.le) ?_
    rw [R70A01.fee,R70A04.price,← sub_div]
    refine div_le_div_of_nonneg_right ?_ hd'.le
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
    rw [max_eq_left (by linarith only [hu] : V04.size N x.2 - 0.2945 ≤ 0),
        max_eq_right (by linarith only [hu] : 0 ≤ 0.2945 - V04.size N x.2),
        max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    exact le_of_eq (by ring)
  constructor
  · refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1698/59)).trans ?_
    rw [← mul_div_assoc,div_le_one hd']
    linarith only [hr,hu]
  · refine h.trans ((div_le_iff₀ hd').mpr ?_)
    have hprod := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hu.le)
    have hgap := mul_nonneg (sub_nonneg.mpr hd)
      (by linarith only [hl] : 0 ≤ V04.size N x.2 - 329/3000)
    linarith only [hprod,hgap,mul_nonneg hgap (sub_nonneg.mpr hd)]

private theorem mass (hn : threshold ≤ N) :
    15.321936 * (∑ x ∈ live N, Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤
    0.00057433 := by
  have h : (∑ x ∈ live N, Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤
      372.3 * (0.00047554 * 0.00021172) := by
    have hprod := mul_le_mul (anchor hn) (side hn)
      (sum_nonneg fun p hp => gap_nn hn hp (by norm_num)) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 372.3))
    have eq : (∑ x ∈ box N (571/6000) 0.105 ×ˢ box N 0.1165 0.1195,
        gap N (571/6000) x.1 * gap N (329/3000) x.2) =
        (∑ r ∈ box N (571/6000) 0.105, gap N (571/6000) r) *
          ∑ s ∈ box N 0.1165 0.1195, gap N (329/3000) s := by
      rw [sum_product,sum_mul_sum]
    rw [← eq,mul_sum]
    have sub : live N ⊆ box N (571/6000) 0.105 ×ˢ box N 0.1165 0.1195 :=
      fun _ hx => (support hn hx).2
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun x hx => ?_
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (support hn hx).1).1
      have nn {i p : ℕ} (hp : p ∈ J12a.band N i) : 0 ≤ Z13.a p :=
        div_nonneg zero_le_one (sub_nonneg.mpr
          (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hp).1).1.one_le))
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (point hx).2 (nn hr)) (nn hs)).trans_eq ?_
      unfold gap
      ring
    · intro x hx _
      obtain ⟨hr,hs⟩ := mem_product.mp hx
      exact mul_nonneg (by norm_num) (mul_nonneg (gap_nn hn hr le_rfl)
        (gap_nn hn hs (by norm_num)))
  linarith only [h]

/-- Direct upper sieve on the part of the ordered tail with side in [0.1165,0.1195). -/
theorem strip_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.00057433 * H N + (59/566) * totalErr N := by
  have hsub : live N ⊆ Anchor57.pairs N 1 := fun _ hx => (support hn hx).1
  have hs := Article169.R70A01.injective_sieve hn he hsub
    (fun x => (1698/59) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _), (point hx).1⟩)
  have eq : (∑ x ∈ live N, Panel74.residue N x * BP03.orderedActual N x) =
      ∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx ho
    have hv : level N x ≤ 161/750 := le_of_not_gt fun h => ho (mem_filter.mpr ⟨hx,h⟩)
    rw [Panel74.zero (mem_filter.mp hx).1 hv,zero_mul]
  rw [← eq]
  refine le_trans (b := ∑ x ∈ live N, Panel74.residue N x * Anchor57.actual N x)
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)) ?_
  have hm := mul_le_mul_of_nonneg_right (mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

/-- Remove the priced strip from Panel74.tail with its original strict endpoint. -/
theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N ≤ 0.00057433 * H N + (59/566) * totalErr N +
      ∑ x ∈ panel N with ¬ V04.size N x.2 < 0.1195,
        Panel74.residue N x * BP03.orderedActual N x := by
  unfold Panel74.tail
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1195),
    filter_filter,filter_filter]
  refine add_le_add (strip_upper hn he) (le_of_eq ?_)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · exact fun h => ⟨h.1,by linarith only [h.2],h.2⟩

#print axioms strip_upper
#print axioms tail_upper
end Article169.Side75A01
