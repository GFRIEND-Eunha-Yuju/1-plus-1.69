import Side75A02
import Side75A07
import Side75A05
import Side75A03

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 13000000
open scoped Classical
namespace Article169.Next75A07
open Finset Sift R70A01 Side75A05 Side75A07
open private Article169.Side75A05.forward from Side75A05
variable {N p r s q : ℕ} {x y : ℕ × ℕ} {u : ℝ}

/-- Switch at any level. The smaller side keeps its own lower cutoff. -/
def block (N : ℕ) (u a : ℝ) :=
  (high N u).filter fun x => a ≤ V04.size N x.2

def region (N : ℕ) (u a : ℝ) :=
  (sides N u).filter fun y => a ≤ V04.size N y.1

def weight (N : ℕ) (y : ℕ × ℕ) := max 0 (R70A04.signedPrice N y)

def bill (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, weight N y * ((primePairs N u y).card : ℝ)

def residual (N : ℕ) (u a : ℝ) := ∑ x ∈ block N u a,
  Panel74.residue N x * BP03.orderedActual N x

private theorem cap_strict (hx : (r,s) ∈ panel N)
    (hp : p ∈ BP03.orderedHits N (r,s)) :
    V04.size N r < R66A12.cap N (s,(N-p)/(r*s)) := by
  have h := (Side75A03.geometry hx hp).1
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  obtain ⟨hpool,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have pp := (mem_filter.mp (mem_filter.mp hpool).1).2
  have ht : V04.size N (N-p) < 1 := by
    have hn : 1 < N := (mem_filter.mp hpool).2.1.trans_le (Nat.sub_le N p)
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans (mem_filter.mp hpool).2.1)
      (by exact_mod_cast Nat.sub_lt (zero_lt_one.trans hn) pp.pos)
  refine lt_min hr ?_
  unfold level Side75A03.third at h
  dsimp only at h ⊢
  linarith only [h,ht]

/-- A clipped price admits enlargement of the set of prime anchors. -/
theorem point (hx : (r,s) ∈ panel N) (hp : p ∈ BP03.orderedHits N (r,s)) :
    Panel74.residue N (r,s) ≤ weight N (s,(N-p)/(r*s)) := by
  have hl : ordinary ≤ V04.size N r :=
    (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hl]
  have hle := add_le_add_right (cap_strict hx hp).le (0.178:ℝ)
  unfold Panel74.residue weight
  refine max_le_max le_rfl ?_
  rw [R70A04.ramp]
  unfold R70A01.fee BN11.price R70A04.price R70A04.sidePart R70A04.overlap
  dsimp only
  rw [sub_div,div_self hd.ne']
  apply sub_le_sub
  · exact sub_le_sub_left (div_le_div_of_nonneg_left (le_max_left _ _) hd hle) _
  · exact div_le_div_of_nonneg_left (le_max_left _ _) hd hle

abbrev Incidence := Σ _ : ℕ × ℕ, ℕ
private def turn (N : ℕ) (z : Incidence) : Incidence :=
  ⟨(z.1.2,(N-z.2)/(z.1.1*z.1.2)),z.1.1⟩
private def undo (N : ℕ) (z : Incidence) : Incidence :=
  ⟨(z.2,z.1.1),N-z.2*z.1.1*z.1.2⟩

theorem switch (N : ℕ) (u a : ℝ) : residual N u a ≤ bill N u a := by
  let S := (block N u a).sigma (BP03.orderedHits N)
  let T := (region N u a).sigma (primePairs N u)
  have hi (z : Incidence) (hz : z ∈ S) : undo N (turn N z) = z := by
    rcases z with ⟨⟨r,s⟩,p⟩
    obtain ⟨hx,hp⟩ := mem_sigma.mp hz
    exact congrArg (fun k => (⟨(r,s),k⟩ : Incidence))
      (Article169.Side75A05.forward (mem_filter.mp hx).1 hp).2.2
  have hm : S.image (turn N) ⊆ T := by
    intro z hz0
    obtain ⟨⟨⟨r,s⟩,p⟩,hz,rfl⟩ := mem_image.mp hz0
    obtain ⟨hx,hp⟩ := mem_sigma.mp hz
    obtain ⟨hy,hr,_⟩ := Article169.Side75A05.forward (mem_filter.mp hx).1 hp
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hy,(mem_filter.mp hx).2⟩,anchors_subset hy hr⟩
  have h : (∑ z ∈ S, Panel74.residue N z.1) ≤ ∑ z ∈ T, weight N z.1 := by
    refine sum_le_sum_of_injOn (turn N) (fun x hx y hy he =>
      (hi x hx).symm.trans ((congrArg (undo N) he).trans (hi y hy))) hm ?_ (fun _ _ _ => le_max_left _ _)
    rintro ⟨⟨r,s⟩,p⟩ hz
    obtain ⟨hx,hp⟩ := mem_sigma.mp hz
    exact point (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1 hp
  unfold S T at h
  rw [sum_sigma,sum_sigma] at h
  simpa only [residual,bill,BP03.orderedActual,sum_const,nsmul_eq_mul,mul_comm] using h

private theorem smaller (hv : p ∈ V20.survivors N) (hr : r ∈ J12a.band N 0)
    (ps : s.Prime) (pq : q.Prime) (hs : 0.2945 ≤ V04.size N s)
    (he : N-p = r*s*q) (ho : s < q) (hl : u ≤ level N (r,s)) :
    (r,s) ∈ block N u 0.2945 ∧ p ∈ BP03.orderedHits N (r,s) := by
  have hpool := (mem_filter.mp hv).1
  have pp := (mem_filter.mp (mem_filter.mp hpool).1).2
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  have hn : 1 < N := (mem_filter.mp hpool).2.1.trans_le (Nat.sub_le N p)
  have hlt : r*s*q < N := he.symm.trans_lt (Nat.sub_lt (zero_lt_one.trans hn) pp.pos)
  have hlog := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  have r0 : (0:ℝ) < r := by exact_mod_cast pr.pos
  have s0 : (0:ℝ) < s := by exact_mod_cast ps.pos
  have hsum : V04.size N r + V04.size N s + V04.size N s < 1 := by
    unfold V04.size
    rw [← add_div,← add_div,div_lt_one hlog,
      ← Real.log_mul r0.ne' s0.ne',← Real.log_mul (mul_pos r0 s0).ne' s0.ne']
    have hss := (Nat.mul_lt_mul_of_pos_left ho (Nat.mul_pos pr.pos ps.pos)).trans hlt
    exact Real.log_lt_log (by positivity) (by exact_mod_cast hss)
  obtain ⟨h1,h2⟩ := BM19.band_size hr
  unfold ordinary at h1
  have hne : r ≠ s := by rintro rfl; linarith only [h2,hs]
  have hd : s ∣ N-p := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu : s < N := ho.trans ((Nat.le_mul_of_pos_left q (Nat.mul_pos pr.pos ps.pos)).trans_lt hlt)
  have hx : (r,s) ∈ BM11.region N shifted 0.45649 := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hu,ps⟩,F11.not_dvd_of_hit hpool ps hd,?_,?_⟩⟩,hne⟩
    · unfold shifted; linarith only [hs]
    · linarith only [h1,hsum]
  have hq : (N-p)/(r*s) = q := by rw [he,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,?_⟩,?_⟩
    · rw [modulus,prod_pair hne,he]; exact dvd_mul_right _ _
    · exact hq.symm ▸ pq
    · exact hq.symm ▸ ho
  have ha : ¬ V04.size N s < 0.1165 := by linarith only [hs]
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ordered_support hx hit,ha⟩,
    not_lt.mpr hl⟩,hs⟩,hit⟩

/-- Sorting either exchanged witness gives a genuine ordered hit on the same
prime. The image is formed before summing, so the overlap is removed once. -/
theorem orient (N : ℕ) (u : ℝ) :
    (far N u).biUnion (both N u) ⊆ (block N u 0.2945).biUnion (BP03.orderedHits N) := by
  intro p hp
  obtain ⟨⟨r,s⟩,hx,hh⟩ := mem_biUnion.mp hp
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  obtain ⟨hprod,hne⟩ := mem_filter.mp hm
  obtain ⟨hr,hs⟩ := mem_product.mp hprod
  obtain ⟨hph,hsq,hl',hq,_⟩ := mem_filter.mp hh
  obtain ⟨hd,pq⟩ := mem_filter.mp hph
  obtain ⟨hv,hdv⟩ := mem_filter.mp hd
  have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
  let q := (N-p)/(r*s)
  have he : N-p = r*s*q := by
    change modulus {r,s} ∣ N-p at hdv
    rw [modulus,prod_pair hne] at hdv
    exact (Nat.mul_div_cancel' hdv).symm
  change s ≠ q at hsq
  apply mem_biUnion.mpr
  rcases lt_or_gt_of_ne hsq with h|h
  · exact ⟨(r,s),smaller hv hr ps pq (V04.mem_band.mp hs).2.2.1 he h hl⟩
  · have he' : N-p = r*q*s := by rw [he,mul_right_comm]
    exact ⟨(r,q),smaller hv hr pq ps hq he' h hl'⟩

theorem union_le (N : ℕ) (u v : ℝ) :
    unionCost N u v ≤ ∑ x ∈ block N u 0.2945, BP03.orderedActual N x := by
  rw [union_eq]
  unfold BP03.orderedActual
  exact_mod_cast (card_le_card (orient N u)).trans card_biUnion_le

def credit (N : ℕ) (u : ℝ) := ∑ x ∈ block N u 0.2945,
  min 1 (R70A04.price N x) * BP03.orderedActual N x

theorem split (N : ℕ) (u : ℝ) :
    (∑ x ∈ block N u 0.2945, BP03.orderedActual N x) =
      residual N u 0.2945 + credit N u := by
  rw [residual,credit,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hh,hs⟩ := mem_filter.mp hx
  have hm := (mem_filter.mp (mem_filter.mp hh).1).1
  rw [← add_mul,Panel74.residue,(cutoff hm).mpr hs]
  rcases le_total (R70A04.price N x) 1 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel,one_mul]
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,zero_add,one_mul]

/-- The credit is subtracted only from the same unit-fee block. -/
theorem union_weighted (N : ℕ) (u v : ℝ) :
    unionCost N u v - credit N u ≤ bill N u 0.2945 := by
  have h := union_le N u v
  rw [split] at h
  exact (sub_le_iff_le_add.mpr h).trans (switch N u 0.2945)

theorem full_weighted (hn : threshold ≤ N) (u v : ℝ) :
    ((full N).card : ℝ) - credit N u ≤ front N u +
      min (back N u / 2 - credit N u) (bill N u 0.2945) := by
  have h := inclusion_exclusion hn u v
  rw [add_min]
  exact le_min (by linarith only [h,min_le_left (back N u / 2) (unionCost N u v)])
    (by linarith only [h,min_le_right (back N u / 2) (unionCost N u v),union_weighted N u v])

/-- At this endpoint every unit-fee witness is counted on both sides. -/
def startLevel : ℝ := ordinary + 0.2945

theorem start_lt : startLevel < 0.381533 := by norm_num [startLevel,ordinary]

theorem front_zero (N : ℕ) : front N startLevel = 0 := by
  have he : near N startLevel = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hm,hs,hl⟩ := mem_filter.mp hx
    have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
    exact hl.not_ge (add_le_add hr hs)
  rw [front,he,sum_empty]

theorem full_pairs (hn : threshold ≤ N) :
    ((full N).card : ℝ) - credit N startLevel ≤ bill N startLevel 0.2945 := by
  have h := full_weighted hn startLevel 0.45
  rw [front_zero,zero_add] at h
  exact h.trans (min_le_right _ _)

/-- The full residual tail has a lower cutoff than the unweighted switch.
At equality the original residual is zero. -/
theorem tail_pairs (N : ℕ) : Panel74.tail N ≤ bill N (161/750) 0.1165 := by
  refine le_trans (le_of_eq ?_) (switch N (161/750) 0.1165)
  change (∑ x ∈ rows N, Panel74.residue N x * BP03.orderedActual N x) = _
  unfold residual
  symm
  refine sum_subset (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1) ?_
  intro x hx hn
  have h : level N x < 161/750 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hh⟩,le_of_not_gt (mem_filter.mp hx).2⟩)
  rw [Panel74.zero (mem_filter.mp hx).1 h.le,zero_mul]

private theorem denom (hy : y ∈ sides N u) : 0 < 0.178 + R66A12.cap N y := by
  have hh := (mem_filter.mp hy).2.2.2.2.1
  unfold ordinary at hh
  unfold R66A12.cap
  rcases le_total (0.105 : ℝ) (1 - V04.size N y.1 - V04.size N y.2) with h|h
  · rw [min_eq_left h]; norm_num
  · rw [min_eq_right h]; linarith only [hh]

theorem weight_le_one (hy : y ∈ sides N u) : weight N y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (le_max_left _ _) (denom hy).le))

private theorem saving (hy : y ∈ sides N u) {d : ℝ} (hd : d < 1)
    (he : d * (0.178 + R66A12.cap N y) < 589/1500 - V04.size N y.1) :
    weight N y + d < 1 := by
  have h : d < max 0 (589/1500 - V04.size N y.1) / (0.178 + R66A12.cap N y) :=
    (lt_div_iff₀ (denom hy)).mpr (he.trans_le (le_max_right _ _))
  rw [weight,R70A04.signedPrice,← lt_sub_iff_add_lt,max_lt_iff]
  constructor <;> linarith only [hd,h]

theorem unit_saving (hy : y ∈ sides N u) (hs : V04.size N y.1 ≤ 0.30) :
    weight N y + 0.327444 < 1 := by
  apply saving hy (by norm_num)
  linarith only [hs,show R66A12.cap N y ≤ 0.105 from min_le_left _ _]

theorem corner_saving (hy : y ∈ sides N u) (hs : V04.size N y.1 ≤ 0.30)
    (ht : 0.91 ≤ V04.size N y.1 + V04.size N y.2) :
    weight N y + 0.345771 < 1 := by
  apply saving hy (by norm_num)
  linarith only [hs,ht,show R66A12.cap N y ≤ 1 - V04.size N y.1 - V04.size N y.2
    from min_le_right _ _]

theorem thin_saving (hy : y ∈ sides N u) (hs : V04.size N y.1 ≤ 0.12) :
    weight N y + 0.963486 < 1 := by
  apply saving hy (by norm_num)
  linarith only [hs,show R66A12.cap N y ≤ 0.105 from min_le_left _ _]

def discount (N : ℕ) (y : ℕ × ℕ) : ℝ :=
  if V04.size N y.1 ≤ 0.12 then 0.963486 else
    if V04.size N y.1 ≤ 0.30 then
      if 0.91 ≤ V04.size N y.1 + V04.size N y.2 then 0.345771 else 0.327444
    else 0

theorem discounted (hy : y ∈ sides N u) (hs : V04.size N y.1 ≤ 0.30) :
    weight N y + discount N y < 1 := by
  unfold discount
  split
  · exact thin_saving hy ‹_›
  split
  · exact corner_saving hy hs ‹_›
  · exact unit_saving hy hs

def gross (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, ((primePairs N u y).card : ℝ)
def saved (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, discount N y * ((primePairs N u y).card : ℝ)

private theorem term (hy : y ∈ sides N u) (m : ℝ) (hm : 0 ≤ m) :
    weight N y * m + discount N y * m ≤ m := by
  rw [← add_mul]
  apply mul_le_of_le_one_left hm
  by_cases h : V04.size N y.1 ≤ 0.30
  · exact (discounted hy h).le
  rw [discount,ite_eq_right (by linarith only [h] : ¬ V04.size N y.1 ≤ 0.12),
    ite_eq_right h,add_zero]
  exact weight_le_one hy

theorem bill_discount (N : ℕ) (u a : ℝ) :
    bill N u a + saved N u a ≤ gross N u a := by
  unfold bill saved gross
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hy => term (mem_filter.mp hy).1 _ (Nat.cast_nonneg _)

theorem strict_bill {a : ℝ} (hy : y ∈ region N u a) (hs : V04.size N y.1 ≤ 0.30)
    (hr : (primePairs N u y).Nonempty) :
    bill N u a + saved N u a < gross N u a := by
  have hp : 0 < ((primePairs N u y).card : ℝ) := by exact_mod_cast card_pos.mpr hr
  unfold bill saved gross
  rw [← sum_add_distrib]
  refine sum_lt_sum (fun _ hz => term (mem_filter.mp hz).1 _ (Nat.cast_nonneg _)) ⟨y,hy,?_⟩
  rw [← add_mul]
  exact mul_lt_of_lt_one_left hp (discounted (mem_filter.mp hy).1 hs)

/-- A progression with only endpoint tests on N-p. In particular, this
version does not test whether the quotient (N-p)/(s*q) is prime. -/
def divisorHits (N : ℕ) (u : ℝ) (y : ℕ × ℕ) :=
  (primes N).filter fun p => R64A07.hit N y p ∧
    V04.size N y.1 + V04.size N y.2 + max ordinary (u - V04.size N y.1) ≤
      V04.size N (N-p)

def divisorSum (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, weight N y * ((divisorHits N u y).card : ℝ)

theorem progression (hy : y ∈ sides N u) :
    (primePairs N u y).card ≤ (divisorHits N u y).card := by
  obtain ⟨hs,hq⟩ := mem_product.mp (mem_filter.mp hy).1
  have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
  have pq := (mem_filter.mp hq).2
  have hpos := Nat.mul_pos ps.pos pq.pos
  have hn := pq.one_lt.trans (mem_range.mp (mem_filter.mp hq).1)
  have small (r : ℕ) (hr : r ∈ primePairs N u y) : y.1*y.2*r < N := by
    have he := (Nat.le_div_iff_mul_le hpos).mp (mem_Icc.mp (mem_filter.mp hr).1).2
    rw [mul_comm r] at he
    omega
  refine card_le_card_of_injOn (fun r => N-y.1*y.2*r) ?_ ?_
  · intro r hr
    obtain ⟨_,hl,hu,pr,pp⟩ := mem_filter.mp hr
    have he : N-(N-y.1*y.2*r) = y.1*y.2*r := Nat.sub_sub_self (small r hr).le
    have hlt : N-y.1*y.2*r < N := Nat.sub_lt (zero_lt_one.trans hn) (Nat.mul_pos hpos pr.pos)
    have h1 : (0:ℝ) < y.1 := by exact_mod_cast ps.pos
    have h2 : (0:ℝ) < y.2 := by exact_mod_cast pq.pos
    have h3 : (0:ℝ) < r := by exact_mod_cast pr.pos
    have heq : V04.size N (y.1*y.2*r) = V04.size N y.1 + V04.size N y.2 + V04.size N r := by
      unfold V04.size
      rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) h3.ne',
        Real.log_mul h1.ne' h2.ne',add_div,add_div]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pp⟩,?_⟩
    change R64A07.hit N y (N-y.1*y.2*r) ∧ _
    unfold R64A07.hit
    rw [he,heq]
    exact ⟨⟨dvd_mul_right _ _,add_lt_add_right (by unfold shifted; linarith only [hu]) _⟩,
      add_le_add le_rfl hl⟩
  · intro r hr t ht he
    have h1 := small r hr
    have h2 := small t ht
    change N-y.1*y.2*r = N-y.1*y.2*t at he
    exact Nat.eq_of_mul_eq_mul_left hpos (by omega)

theorem divisor_bound (N : ℕ) (u a : ℝ) : bill N u a ≤ divisorSum N u a :=
  sum_le_sum fun _ hy => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (progression (mem_filter.mp hy).1)) (le_max_left _ _)

theorem full_divisors (hn : threshold ≤ N) :
    ((full N).card : ℝ) - credit N startLevel ≤ divisorSum N startLevel 0.2945 :=
  (full_pairs hn).trans (divisor_bound _ _ _)

theorem tail_divisors (N : ℕ) :
    Panel74.tail N ≤ divisorSum N (161/750) 0.1165 :=
  (tail_pairs N).trans (divisor_bound _ _ _)

def divisorGross (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, ((divisorHits N u y).card : ℝ)

def divisorSaved (N : ℕ) (u a : ℝ) :=
  ∑ y ∈ region N u a, discount N y * ((divisorHits N u y).card : ℝ)

theorem divisor_discount (N : ℕ) (u a : ℝ) :
    divisorSum N u a + divisorSaved N u a ≤ divisorGross N u a := by
  unfold divisorSum divisorSaved divisorGross
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hy => term (mem_filter.mp hy).1 _ (Nat.cast_nonneg _)

theorem strict_divisor {a : ℝ} (hy : y ∈ region N u a)
    (hs : V04.size N y.1 ≤ 0.30) (hr : (divisorHits N u y).Nonempty) :
    divisorSum N u a + divisorSaved N u a < divisorGross N u a := by
  have hp : 0 < ((divisorHits N u y).card : ℝ) := by exact_mod_cast card_pos.mpr hr
  unfold divisorSum divisorSaved divisorGross
  rw [← sum_add_distrib]
  refine sum_lt_sum (fun _ hz => term (mem_filter.mp hz).1 _ (Nat.cast_nonneg _)) ⟨y,hy,?_⟩
  rw [← add_mul]
  exact mul_lt_of_lt_one_left hp (discounted (mem_filter.mp hy).1 hs)

theorem inclusion_divisors (N : ℕ) (u v : ℝ) :
    unionCost N u v - credit N u + divisorSaved N u 0.2945 ≤
      divisorGross N u 0.2945 :=
  (add_le_add ((union_weighted N u v).trans (divisor_bound _ _ _)) le_rfl).trans
    (divisor_discount _ _ _)

/-- The same tail can be bounded using just prime progressions, or with
the additional primality test on the first-band quotient. -/
theorem tail_discount (N : ℕ) :
    Panel74.tail N + divisorSaved N (161/750) 0.1165 ≤ divisorGross N (161/750) 0.1165 :=
  (add_le_add (tail_divisors N) le_rfl).trans (divisor_discount _ _ _)

theorem count_divisors (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.61983832830028747 * H N + 0.62664536575309 * (H N / Real.log N) -
      (35.2683730212 + 41/566) * Charge55.totalErr N -
      R66A12.bill N (R70A04.price N) - divisorGross N (161/750) 0.1165 +
      divisorSaved N (161/750) 0.1165 < (D b N:ℝ) := by
  have h := Side75A02.combined_floor hn he hb
  unfold Reduction74.cost at h
  linarith only [h,tail_discount N]

/-- Keep the low rows unchanged, and use the weighted pair projection on
the remainder. There is no lower bound on the switching parameter u. -/
theorem hybrid (N : ℕ) (u : ℝ) :
    Panel74.tail N + saved N u 0.1165 ≤
      (∑ x ∈ rows N with level N x < u, Panel74.residue N x * BP03.orderedActual N x) +
      gross N u 0.1165 := by
  have he : block N u 0.1165 = high N u := by
    exact filter_true_of_mem (fun x hx => le_of_not_gt (mem_filter.mp (mem_filter.mp hx).1).2)
  have h := switch N u 0.1165
  rw [residual,he] at h
  change (∑ x ∈ rows N, Panel74.residue N x * BP03.orderedActual N x) + _ ≤ _
  rw [← sum_filter_add_sum_filter_not (rows N) (fun x => level N x < u),add_assoc]
  exact add_le_add le_rfl ((add_le_add h le_rfl).trans (bill_discount N u 0.1165))

/-- The unit block can be handed off strictly below the previous level,
with a strict aggregate saving if at least one selected pair is occupied. -/
theorem strict_full (hn : threshold ≤ N) (hy : y ∈ region N startLevel 0.2945)
    (hs : V04.size N y.1 ≤ 0.30) (hr : (divisorHits N startLevel y).Nonempty) :
    ((full N).card : ℝ) - credit N startLevel + divisorSaved N startLevel 0.2945 <
      divisorGross N startLevel 0.2945 :=
  (add_le_add (full_divisors hn) le_rfl).trans_lt (strict_divisor hy hs hr)

#print axioms Article169.Next75A07.full_pairs
#print axioms Article169.Next75A07.tail_pairs
#print axioms Article169.Next75A07.union_weighted
#print axioms Article169.Next75A07.strict_bill
#print axioms Article169.Next75A07.full_divisors
#print axioms Article169.Next75A07.tail_divisors
#print axioms Article169.Next75A07.inclusion_divisors
#print axioms Article169.Next75A07.strict_divisor
#print axioms Article169.Next75A07.count_divisors
#print axioms Article169.Next75A07.hybrid
#print axioms Article169.Next75A07.strict_full
end Article169.Next75A07
