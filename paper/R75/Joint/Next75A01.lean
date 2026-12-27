import Side75A01
import Route57.G10

/-! The 02 strip. Use a reciprocal tangent on the whole rectangle, then
correct the clipped negative triangle by a product of two reverse ramps.
Keep the cost of dropping the prime-cofactor test visible. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Next75A01
open Finset Real Sift Charge55 R70A01
open private Article169.Side75A01.box Article169.Side75A01.mem_box
  Article169.Side75A01.moment from Side75A01
open private Article169.BP11.cut_iff Article169.BP11.anchor_mass from Route59.P11
open private Article169.R70A01.tangent from R70A01
variable {N p : ℕ} {x : ℕ × ℕ} {a b u : ℝ}

private def band (N : ℕ) (u : ℝ) := Article169.Side75A01.box N 0.1195 u
private def rev (N : ℕ) (b : ℝ) (q : ℕ) := max 0 (b - V04.size N q) * Z13.a q

private theorem reverse (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime ∧ a ≤ V04.size N q) :
    (∑ q ∈ S, rev N b q) ≤ b * (log (b/a) + 1/10^12) - (b-a-1/10^12) := by
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have info (q : ℕ) (hq : q ∈ T) : V04.size N q < b ∧ 0 ≤ Z13.a q := by
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
    exact ⟨(Article169.BP11.cut_iff hn hp).mp (mem_range.mp hm),
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))⟩
  have sub : S.filter (fun q => V04.size N q < b) ⊆ T := by
    intro q hq
    obtain ⟨hm,hu⟩ := mem_filter.mp hq
    obtain ⟨hp,hl⟩ := hs q hm
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Article169.BP11.cut_iff hn hp).mpr hu),hp⟩, fun h =>
      hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))⟩
  have eq : (∑ q ∈ S with V04.size N q < b, rev N b q) = ∑ q ∈ S, rev N b q := by
    refine sum_subset (filter_subset _ _) fun q hq h => ?_
    have ht : b ≤ V04.size N q := le_of_not_gt fun h' => h (mem_filter.mpr ⟨hq,h'⟩)
    rw [rev,max_eq_left (sub_nonpos.mpr ht),zero_mul]
  rw [← eq]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun q h _ =>
    mul_nonneg (le_max_left _ _) (info q h).2)).trans ?_
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left (BL09.interval_sharp hn ha hab)
    (by linarith only [ha,hab] : 0 ≤ b)) (BG10.moment_lower hn ha hab))
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun q h => ?_
  simp only [max_eq_right (sub_nonneg.mpr (info q h).1.le),sub_div,Z13.a,mul_one_div,le_refl]

private theorem facts (hn : threshold ≤ N) (hp : p ∈ band N u) :
    p.Prime ∧ 0.1195 ≤ V04.size N p ∧ V04.size N p < u := by
  obtain ⟨hm,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  obtain ⟨ht,hq⟩ := mem_filter.mp hm
  exact ⟨hq,le_of_not_gt fun h => ho (mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hq).mpr h),hq⟩),
    (Article169.BP11.cut_iff hn hq).mp (mem_range.mp ht)⟩

private theorem corners (hn : threshold ≤ N) (u : ℝ) :
    (∑ r ∈ J12a.band N 0, rev N (571/6000) r) ≤ 0.000368826 ∧
    (∑ s ∈ band N u, rev N (161/750-100/1149) s) ≤ 0.000270785 := by
  have hl : log ((571/6000)/(100/1149)) ≤ 0.08935156 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  have hr : log ((161/750-100/1149)/0.1195) ≤ 0.06585407 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  constructor
  · refine (reverse hn (a := 100/1149) (by norm_num) (by norm_num)
      (fun _ h => ⟨(Prime55.facts hn (mem_filter.mp h).1).1,(BM19.band_size h).1⟩)).trans ?_
    linarith only [hl]
  · refine (reverse hn (a := 0.1195) (by norm_num) (by norm_num)
      (fun _ h => ⟨(facts hn h).1,(facts hn h).2.1⟩)).trans ?_
    linarith only [hr]
open private Article169.BM04.price_pair from Route57.M04

/- Adapt R70A01.injective_sieve to band 2 with the corresponding level and cap. -/
open Anchor57 in
private theorem injective_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 2) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.363 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        3 * Charge55.totalErr N := by
  have hi : 2 < 16 := by decide
  have hcap : (BM10.cap 2 : ℝ) ≤ 1.19071171 := by
    have h : BM10.cap 2 ≤ (1.19071171:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 2 : ℝ) ≤ 15.363 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := distinct_error hn he hi (by decide)
  have hsub : (∑ x ∈ T, err N 2 {x.1,x.2}) ≤ Anchor57.loss N 2 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (hsub.trans herr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 2) (T09.X N) +
      err N 2 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 2)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

private theorem clip {r s : ℝ} (hr : 100/1149 ≤ r) (hs : 0.1195 ≤ s)
    (hu : s ≤ 0.178+161/750) :
    max 0 ((r+s-161/750)/(0.178+r)) ≤
    1 - (0.36947-r)*(0.178+161/750-s)/0.273735^2 +
    464 * (max 0 (571/6000-r) * max 0 (161/750-100/1149-s)) := by
  have hd : 0 < 0.178+r := by linarith only [hr]
  have ht := Article169.R70A01.tangent hd (sub_nonneg.mpr hu)
  rw [show 0.178+r-(0.178+161/750-s) = r+s-161/750 by ring] at ht
  have hq : (r+s-161/750)/(0.178+r) ≤
      1 - (0.36947-r)*(0.178+161/750-s)/0.273735^2 := by
        rw [le_sub_comm,div_le_iff₀ (by norm_num : (0:ℝ) < 0.273735^2)]
        linarith only [ht]
  refine le_trans ?_ (add_le_add hq le_rfl)
  have hp := mul_nonneg (le_max_left (0:ℝ) (571/6000-r))
    (le_max_left (0:ℝ) (161/750-100/1149-s))
  refine max_le ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hp))
  by_cases hv : 161/750 ≤ r+s
  · exact add_nonneg (div_nonneg (sub_nonneg.mpr hv) hd.le) (mul_nonneg (by norm_num) hp)
  rw [max_eq_right (by linarith only [hv,hs] : 0 ≤ 571/6000-r),
    max_eq_right (by linarith only [hv,hr] : 0 ≤ 161/750-100/1149-s),
    ← neg_le_iff_add_nonneg,le_div_iff₀ hd]
  have hm := mul_nonneg (by linarith only [hv,hs] : 0 ≤ 571/6000-r)
    (by linarith only [hv,hr] : 0 ≤ 161/750-100/1149-s)
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),
    mul_nonneg hm (sub_nonneg.mpr hr),hm]

private def left (N r : ℕ) := (0.36947 - V04.size N r) * Z13.a r
private def right (N s : ℕ) := (0.178+161/750 - V04.size N s) * Z13.a s
private def rect (N : ℕ) (u : ℝ) := J12a.band N 0 ×ˢ band N u

private theorem point (hn : threshold ≤ N) (hu : u ≤ 0.1345) (hx : x ∈ rect N u) :
    (1698/149) * Panel74.residue N x ≤ 1 ∧
    Panel74.residue N x * Z13.a x.1 * Z13.a x.2 ≤ Z13.a x.1 * Z13.a x.2 -
      left N x.1 * right N x.2 / 0.273735^2 +
      464 * (rev N (571/6000) x.1 * rev N (161/750-100/1149) x.2) := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  unfold ordinary at ha
  obtain ⟨ps,hc,hd⟩ := facts hn hs
  have hpos : 0 < 0.178 + V04.size N x.1 := by linarith only [ha]
  rw [Panel74.residue,R70A01.fee,R70A04.price,← sub_div]
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  rw [max_eq_left (by linarith only [hd,hu] : V04.size N x.2 - 0.2945 ≤ 0),
    max_eq_right (by linarith only [hd,hu] : 0 ≤ 0.2945 - V04.size N x.2),
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
    show 0.178 + V04.size N x.1 - (0.2945 - V04.size N x.2) - (0.2945/3 - 0) =
      V04.size N x.1 + V04.size N x.2 - 161/750 by ring]
  constructor
  · rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1698/149),mul_zero,← mul_div_assoc]
    exact max_le zero_le_one ((div_le_one hpos).mpr (by linarith only [hb,hd,hu]))
  · have hh := clip ha hc (by linarith only [hd,hu])
    have nn {q : ℕ} (hq : q.Prime) : 0 ≤ Z13.a q :=
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hq.one_le))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (nn (Prime55.facts hn (mem_filter.mp hr).1).1)) (nn ps)).trans_eq ?_
    unfold left right rev
    ring

private theorem factor (N : ℕ) (u : ℝ) (f g : ℕ → ℝ) :
    (∑ x ∈ rect N u, f x.1 * g x.2) =
      (∑ r ∈ J12a.band N 0, f r) * ∑ s ∈ band N u, g s := by
  rw [rect,sum_product,sum_mul_sum]

private theorem mass (hn : threshold ≤ N) (hl : 0.1195 ≤ u) (hu : u ≤ 0.1345)
    {L U C : ℝ} (hL : L + 2/10^12 ≤ log (u/0.1195)) (hU : log (u/0.1195) + 1/10^12 ≤ U)
    (h0 : 0 ≤ (0.178+161/750)*L - (u-0.1195+1/10^12))
    (hC : 15.363 * (0.187682164*U -
      0.05137513030784*((0.178+161/750)*L - (u-0.1195+1/10^12)) / 0.273735^2 +
      464 * (0.000368826 * 0.000270785)) ≤ C) :
    15.363 * (∑ x ∈ rect N u, Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ C := by
  have hs : L ≤ ∑ s ∈ band N u, Z13.a s := (le_sub_iff_add_le.mpr hL).trans
    (BD11.interval_lower hn (by norm_num) hl (by linarith only [hu]))
  have hs' : (∑ s ∈ band N u, Z13.a s) ≤ U := by
    refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num) hl).trans hU)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro s h _
    have hp := (mem_filter.mp (mem_sdiff.mp h).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  have nn (p : ℕ) (hp : p ∈ band N u) : 0 ≤ Z13.a p :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (facts hn hp).1.one_le))
  have hm := mul_le_mul (Article169.BP11.anchor_mass hn) hs' (sum_nonneg nn) (by norm_num)
  have ha : 0.05137513030784 ≤ ∑ r ∈ J12a.band N 0, left N r := by
    have hr := BE15.moment hn (by decide : 0 < 16)
    rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD]] at hr
    simp only [left,sub_mul,sum_sub_distrib,← mul_sum]
    simp only [Z13.a,V04.size,mul_one_div]
    linarith only [hr,BD11.band0 hn]
  have hb : (0.178+161/750)*L - (u-0.1195+1/10^12) ≤ ∑ s ∈ band N u, right N s := by
    simp only [right,sub_mul,sum_sub_distrib,← mul_sum]
    refine sub_le_sub (mul_le_mul_of_nonneg_left hs (by norm_num)) ?_
    simpa only [band,Z13.a,V04.size,mul_one_div] using
      Article169.Side75A01.moment hn (by norm_num) hl
  have hprod := mul_le_mul ha hb h0 (le_trans (by norm_num) ha)
  have hc := mul_le_mul (corners hn u).1 (corners hn u).2
    (sum_nonneg fun s h => mul_nonneg (le_max_left _ _) (nn s h)) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := rect N u)
    fun _ h => (point hn hu h).2) (by norm_num : (0:ℝ) ≤ 15.363)) ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,
    factor N u Z13.a Z13.a,factor N u (left N) (right N),
    factor N u (rev N (571/6000)) (rev N (161/750-100/1149))]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (sub_le_sub hm (div_le_div_of_nonneg_right hprod (by norm_num)))
    (mul_le_mul_of_nonneg_left hc (by norm_num))) (by norm_num)) hC

def strip (N : ℕ) (u : ℝ) := (panel N).filter fun x =>
  ¬ V04.size N x.2 < 0.1195 ∧ V04.size N x.2 < u

def missed (N : ℕ) (u : ℝ) :=
  ∑ x ∈ strip N u, Panel74.residue N x * (Anchor57.actual N x - BP03.orderedActual N x)

theorem missed_nonneg (N : ℕ) (u : ℝ) : 0 ≤ missed N u :=
  sum_nonneg fun x _ => mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x)))

private theorem subset (hn : threshold ≤ N) (u : ℝ) : strip N u ⊆ rect N u := by
  intro x hx
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hq,hd,_⟩ := V04.mem_band.mp hs
  exact mem_product.mpr ⟨hr,Article169.Side75A01.mem_box hn
    (mem_filter.mp hq).2 hd (le_of_not_gt hl) hu⟩

private theorem pairs (hn : threshold ≤ N) (hu : u ≤ 0.1345) :
    rect N u ⊆ Anchor57.pairs N 2 := by
  intro x hx
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨ps,hl,ht⟩ := facts hn hs
  have h2 : x.2 ∈ J12a.band N 2 := by
    rw [BD11.band_eq hn (by decide : 2 < 16),
      show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
    exact Article169.Side75A01.mem_box hn ps (mem_filter.mp hs).2 hl (ht.trans_le hu)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hr,h2⟩,?_⟩
  intro he
  have h0 := (BM19.band_size hr).2
  rw [he] at h0
  linarith only [hl,h0]

private theorem bound (hn : threshold ≤ N) (he : Even N) (hu : u ≤ 0.1345)
    {C : ℝ} (hmass : 15.363 * (∑ x ∈ rect N u,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ C) :
    (∑ x ∈ strip N u, Panel74.residue N x * BP03.orderedActual N x) + missed N u ≤
      C * H N + (149/566) * totalErr N := by
  have hs := injective_sieve hn he (pairs hn hu)
    (fun x => (1698/149) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _),(point hn hu hx).1⟩)
  have hm := mul_le_mul_of_nonneg_right hmass (P13.hpos (above hn)).le
  unfold missed
  simp only [mul_sub,sum_sub_distrib]
  rw [add_comm,sub_add_cancel]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset hn u) ?_) ?_
  · exact fun x _ _ => mul_nonneg (le_max_left _ _)
      ((Nat.cast_nonneg _).trans (BP03.primeActual_le_actual N x))
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

theorem second_saved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) + missed N 0.1345 ≤
      0.01057771 * H N + (149/566) * totalErr N := by
  refine bound hn he (by norm_num) (mass hn (by norm_num) (by norm_num)
    (L := 0.118247827) (U := 0.118247828) ?_ ?_ (by norm_num) (by norm_num))
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]

private theorem short_saved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N 0.1283, Panel74.residue N x * BP03.orderedActual N x) + missed N 0.1283 ≤
      0.00439168 * H N + (149/566) * totalErr N := by
  refine bound hn he (by norm_num) (mass hn (by norm_num) (by norm_num)
    (L := 0.071054900) (U := 0.071054901) ?_ ?_ (by norm_num) (by norm_num))
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]

theorem second (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.01057771 * H N + (149/566) * totalErr N :=
  (le_add_of_nonneg_right (missed_nonneg _ _)).trans (second_saved hn he)

def joint (N : ℕ) (u : ℝ) := ∑ x ∈ panel N with
  ¬ V04.size N x.2 < 0.1165 ∧ V04.size N x.2 < u,
    Panel74.residue N x * BP03.orderedActual N x

private theorem split (N : ℕ) (hu : 0.1195 ≤ u) :
    joint N u = (∑ x ∈ Side75A01.strip N, Panel74.residue N x * BP03.orderedActual N x) +
      ∑ x ∈ strip N u, Panel74.residue N x * BP03.orderedActual N x := by
  unfold joint
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1195)]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Side75A01.strip,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans_le hu⟩,h.2.2⟩⟩
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [strip,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,
      fun h => ⟨⟨h.1,by linarith only [h.2.1],h.2.2⟩,h.2.1⟩⟩

theorem joint_saved (hn : threshold ≤ N) (he : Even N) :
    joint N 0.1345 + missed N 0.1345 ≤ 0.01115204 * H N + (104/283) * totalErr N := by
  rw [split N (by norm_num)]
  linarith only [Side75A01.strip_upper hn he,second_saved hn he]

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    joint N 0.1345 ≤ 0.01115204 * H N + (104/283) * totalErr N :=
  (le_add_of_nonneg_right (missed_nonneg _ _)).trans (joint_saved hn he)

theorem short_upper (hn : threshold ≤ N) (he : Even N) :
    joint N 0.1283 ≤ 0.00496601 * H N + (104/283) * totalErr N := by
  rw [split N (by norm_num)]
  linarith only [Side75A01.strip_upper hn he,short_saved hn he,missed_nonneg N 0.1283]

theorem tail_upper (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N ≤ 0.01115204 * H N + (104/283) * totalErr N +
      ∑ x ∈ panel N with ¬ V04.size N x.2 < 0.1345,
        Panel74.residue N x * BP03.orderedActual N x := by
  unfold Panel74.tail
  rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
    filter_filter,filter_filter]
  refine add_le_add (joint_upper hn he) (le_of_eq ?_)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

theorem eventual : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    joint N 0.1345 < 0.011152041 * H N ∧ joint N 0.1283 < 0.004966011 * H N := by
  filter_upwards [Ux17.bv_l1,Filter.eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  constructor
  · linarith only [joint_upper hn he,hb,P13.hpos (above hn)]
  · linarith only [short_upper hn he,hb,P13.hpos (above hn)]

private theorem strip_eq (hn : threshold ≤ N) : strip N 0.1345 = rect N 0.1345 := by
  refine Subset.antisymm (subset hn _) ?_
  intro x hx
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨ps,hl,hu⟩ := facts hn hs
  have ha := (BM19.band_size hr).2
  have ht : x.2 < N := by
    have h := (Article169.BP11.cut_iff hn ps).mpr (show V04.size N x.2 < 1 by linarith)
    simpa only [Cut.z,Real.rpow_one,Nat.ceil_natCast] using h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ht,ps⟩,(mem_filter.mp hs).2,
    by unfold shifted; linarith only [hl],by linarith only [hu]⟩⟩,
    (mem_filter.mp (pairs hn (le_refl 0.1345) hx)).2⟩,?_⟩,hl.not_gt,hu⟩
  unfold level
  linarith only [ha,hu]

private theorem minor (hn : threshold ≤ N) (hx : x ∈ rect N 0.1345) :
    (149/6000) * (Z13.a x.1 * Z13.a x.2) - rev N 0.105 x.1 * Z13.a x.2 -
      Z13.a x.1 * rev N 0.1345 x.2 ≤
    0.283 * (Panel74.residue N x * Z13.a x.1 * Z13.a x.2) := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  unfold ordinary at ha
  obtain ⟨ps,_,hd⟩ := facts hn hs
  have hpos : 0 < 0.178 + V04.size N x.1 := by linarith only [ha]
  have he : V04.size N x.1 + V04.size N x.2 - 161/750 ≤
      0.283 * Panel74.residue N x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith only [hb] :
      0.178 + V04.size N x.1 ≤ 0.283) (show 0 ≤ Panel74.residue N x from le_max_left _ _))
    rw [mul_comm,← div_le_iff₀ hpos]
    refine le_trans ?_ (le_max_right _ _)
    rw [R70A01.fee,R70A04.price,← sub_div]
    unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
    rw [max_eq_left (by linarith only [hd] : V04.size N x.2 - 0.2945 ≤ 0),
      max_eq_right (by linarith only [hd] : 0 ≤ 0.2945 - V04.size N x.2),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
    exact le_of_eq (by ring)
  have nn {q : ℕ} (hq : q.Prime) : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hq.one_le))
  unfold rev
  rw [max_eq_right (sub_nonneg.mpr hb.le),max_eq_right (sub_nonneg.mpr hd.le)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (nn (Prime55.facts hn (mem_filter.mp hr).1).1)) (nn ps)]

/-- A barrier for the constant-factor, unrestricted progression majorant.
The lower bound concerns the majorant alone. -/
theorem sieve_floor (hn : threshold ≤ N) :
    0.0095427 ≤ 15.363 * (∑ x ∈ strip N 0.1345,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) := by
  rw [strip_eq hn]
  have eq : J12a.band N 2 = band N 0.1345 := by
    rw [BD11.band_eq hn (by decide : 2 < 16),
      show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
    rfl
  have h0 : 0.187682162 ≤ ∑ r ∈ J12a.band N 0, Z13.a r := BD11.band0 hn
  have h2 : 0.118247826 ≤ ∑ s ∈ band N 0.1345, Z13.a s := by rw [← eq]; exact BD11.band2 hn
  have h2' : (∑ s ∈ band N 0.1345, Z13.a s) ≤ 0.118247828 := by
    rw [← eq]
    exact (BL09.band_numeric hn (by decide : 2 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hr : (∑ r ∈ J12a.band N 0, rev N 0.105 r) ≤ 0.001738830 := by
    have h := reverse (a := 100/1149) (b := 0.105) (S := J12a.band N 0)
      hn (by norm_num) (by norm_num)
      (fun _ h => ⟨(Prime55.facts hn (mem_filter.mp h).1).1,(BM19.band_size h).1⟩)
    have hl : log (0.105/(100/1149)) ≤ 0.187682164 := by
      rw [log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
      norm_num [sum_range_succ,Nat.factorial]
    linarith only [hl,h]
  have hs : (∑ s ∈ band N 0.1345, rev N 0.1345 s) ≤ 0.000904333 := by
    have h := reverse (a := 0.1195) (b := 0.1345) (S := band N 0.1345)
      hn (by norm_num) (by norm_num)
      (fun _ h => ⟨(facts hn h).1,(facts hn h).2.1⟩)
    have hl : log (0.1345/0.1195) ≤ 0.118247828 := by
      rw [log_le_iff_le_exp (by norm_num)]
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
      norm_num [sum_range_succ,Nat.factorial]
    linarith only [hl,h]
  have hp := mul_le_mul h0 h2 (by norm_num) (le_trans (by norm_num) h0)
  have hl := mul_le_mul hr h2' (le_trans (by norm_num) h2) (by norm_num)
  have hu := mul_le_mul_of_nonneg_left hs (le_trans (by norm_num) h0)
  have hv := hu.trans (mul_le_mul_of_nonneg_right (Article169.BP11.anchor_mass hn) (by norm_num))
  have h := sum_le_sum (s := rect N 0.1345) fun _ hx => minor hn hx
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    factor N _ Z13.a Z13.a,factor N _ (rev N 0.105) Z13.a,
    factor N _ Z13.a (rev N 0.1345)] at h
  linarith only [h,hp,hl,hv]

/-- The numerical condition is isolated here. No bound on the fraction of
ordered prime cofactors is assumed in the unconditional strip estimates. -/
def retention (N : ℕ) : Prop :=
    (∑ x ∈ strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.41839 * (∑ x ∈ strip N 0.1345, Panel74.residue N x * Anchor57.actual N x)

theorem of_retention (hn : threshold ≤ N) (he : Even N) (hr : retention N) :
    joint N 0.1345 ≤ 0.0049999380869 * H N +
      ((59 + 149 * 0.41839)/566) * totalErr N := by
  rw [split N (by norm_num)]
  have hs := second_saved hn he
  unfold missed at hs
  simp only [mul_sub,sum_sub_distrib] at hs
  unfold retention at hr
  linarith only [Side75A01.strip_upper hn he,hs,hr]

theorem eventual_of_retention : ∀ᶠ N : ℕ in Filter.atTop, Even N →
    retention N → joint N 0.1345 < 0.005 * H N := by
  filter_upwards [Ux17.bv_l1,Filter.eventually_ge_atTop threshold] with N hb hn he hr
  change totalErr N ≤ H N / 10^149 at hb
  linarith only [of_retention hn he hr,hb,P13.hpos (above hn)]

#print axioms second
#print axioms joint_saved
#print axioms joint_upper
#print axioms short_upper
#print axioms tail_upper
#print axioms eventual
#print axioms sieve_floor
#print axioms of_retention
#print axioms eventual_of_retention
end Article169.Next75A01
