import Close78
import A78N01

/-! Positive rank-three rows only. Subtract the shared progression mark,
then recover the exact side-angle defect on the heavy part. -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A79N07
open Finset Sift Base57 BQ16 Charge55 Filter
open V04 (size)
open A78N01 (mark broad start)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A18.limits from Next75A18
open private Article169.A77N01.covered from A77N01
variable {N p q r : ℕ}

def triples (N : ℕ) := (Balance78.rows N).filter fun p => (N-p).primeFactorsList.length = 3
def bill (N : ℕ) := ∑ p ∈ triples N, Balance78.weight N p
def loss (N p : ℕ) := Balance78.weight N p - mark N p
def others (N p : ℕ) := (N-p).primeFactors \ Base60.off N p

private theorem survivor (hn : threshold ≤ N) (hp : p ∈ triples N) :
    p ∈ V20.survivors N :=
  (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1

theorem included (hn : threshold ≤ N) : triples N ⊆ broad N := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp (survivor hn hp)).1,
    (Cover78.geometry hn (mem_filter.mp hp).1).2.2.2.2.1⟩

private theorem sum_size (hn : threshold ≤ N) (hp : p ∈ triples N) :
    (N-p).primeFactors.card = 3 ∧
    ∑ q ∈ (N-p).primeFactors, size N q = size N (N-p) ∧ size N (N-p) < 1 := by
  obtain ⟨hrow,hk⟩ := mem_filter.mp hp
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (Support77.clean hn (mem_filter.mp hrow).1)
  refine ⟨hc.trans hk,hs,?_⟩
  have hm := mem_filter.mp (mem_filter.mp (included hn hp)).1
  have pr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := Nat.sub_lt (pr.pos.trans hlt) pr.pos
  rw [size,div_lt_one (Real.log_pos (by exact_mod_cast hm.2.1.trans hN))]
  exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)

private theorem off_sub (hn : threshold ≤ N) (hp : p ∈ triples N) :
    Base60.off N p ⊆ (N-p).primeFactors := by
  intro r hr
  obtain ⟨h,hd⟩ := mem_filter.mp hr
  rw [Article169.BQ01.other_eq] at h
  have hh (i : ℕ) (hi : r ∈ J12a.band N i) : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp hi).1).1,hd,
      (zero_lt_one.trans (mem_filter.mp (survivor hn hp)).2.1).ne'⟩
  exact (mem_union.mp h).elim (hh 1) (hh 2)

private theorem off_pay (N p : ℕ) : Exact78.side N p = ∑ q ∈ Base60.off N p, pay N q := by
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [Exact78.side_eq,Base60.off,Article169.BQ01.other_eq,filter_union,
    sum_union (disjoint_filter_filter hd)]

theorem exact_weight (hn : threshold ≤ N) (hp : p ∈ triples N) :
    Balance78.weight N p = 0.178 - Balance78.fee N p - ∑ q ∈ others N p, pay N q := by
  rw [Balance78.weight,Exact78.raw,score,cost,off_pay,others,sum_sdiff_eq_sub (off_sub hn hp)]
  ring

theorem plain (hn : threshold ≤ N) (hp : p ∈ triples N) (hb : Base60.b N p = 0) :
    loss N p ≤ 0 := by
  have hv := survivor hn hp
  have he : Base60.off N p = ∅ := card_eq_zero.mp ((BQ01.card hv).symm.trans hb)
  have hw : Balance78.weight N p ≤ score N p := by
    rw [Balance78.weight,Exact78.raw,off_pay,he,sum_empty,add_zero]
    exact sub_le_self _ (by unfold Balance78.fee; positivity)
  obtain ⟨hr,hk⟩ := mem_filter.mp hp
  obtain ⟨hf,hpos⟩ := mem_filter.mp hr
  have ha : p ∈ BG11.active N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_filter.mp hf).1,hk⟩,hpos.trans_le hw⟩
  have hu : p ∈ A77N01.roughPool N := mem_filter.mpr ⟨(mem_filter.mp hv).1,
    fun _ hq => BG11.least ha hq⟩
  rw [loss,mark,start,ite_eq_left hu]
  exact sub_nonpos.mpr (hw.trans (Article169.A77N01.covered ha))

theorem double (hn : threshold ≤ N) (hp : p ∈ triples N) (hb : Base60.b N p = 2) :
    loss N p ≤ 0.1225 := by
  have hfee : 0.0555 ≤ Balance78.fee N p := by
    rw [Article169.BQ16.side_eq (survivor hn hp)] at hb
    unfold Balance78.fee
    generalize countAt N p 1 = x, countAt N p 2 = y at *
    have hx : x ≤ 2 := by omega
    have hy : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]
  rw [loss,exact_weight hn hp]
  have hs : 0 ≤ ∑ q ∈ others N p, pay N q := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  linarith only [hs,hfee,A78N01.mark_nn N p]

private theorem one_fee (hn : threshold ≤ N) (hp : p ∈ triples N) (hb : Base60.b N p = 1) :
    Balance78.fee N p = 0 := by
  rw [Article169.BQ16.side_eq (survivor hn hp)] at hb
  unfold Balance78.fee
  generalize countAt N p 1 = x, countAt N p 2 = y at *
  have hx : x ≤ 1 := by omega
  have hy : y ≤ 1 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]


private theorem one (hn : threshold ≤ N) (hp : p ∈ triples N) (hu : 0.15 < loss N p) :
    Base60.b N p = 1 := by
  have hb := (Balance78.labels hn (mem_filter.mp hp).1).1
  interval_cases h : Base60.b N p
  · linarith only [hu,plain hn hp h]
  · rfl
  · linarith only [hu,double hn hp h]

private def tag (N p q : ℕ) :=
  if start N p ≤ size N q then B76N01.ticket 0.459 (size N q) else 0

private theorem tag_le (hq : q ∈ (N-p).primeFactors) : tag N p q ≤ mark N p := by
  change tag N p q ≤ ∑ q ∈ (N-p).primeFactors, tag N p q
  refine single_le_sum (f := tag N p) (fun r _ => ?_) hq
  unfold tag
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem angle (hn : threshold ≤ N) (hp : p ∈ triples N) (hu : 0.15 < loss N p)
    (hq : q ∈ others N p) :
    loss N p + 0.637/3 - 0.178 ≤ 0.459 * size N q ∧ 0.4015 < size N q := by
  have hw := exact_weight hn hp
  have hc := single_le_sum (f := pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
  have hl : loss N p + pay N q + tag N p q ≤ 0.178 := by
    rw [one_fee hn hp (one hn hp hu)] at hw
    unfold loss
    linarith only [hw,hc,tag_le (mem_sdiff.mp hq).1 (p:=p) (N:=N)]
  have ht : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
  have htag : 0 ≤ tag N p q := by
    unfold tag
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hs : start N p ≤ size N q := by
    have hc' : 0.2945 - size N q ≤ pay N q := le_max_right _ _
    linarith only [hc',ht,hu,hl,htag]
  have h : (0.178+0.459)/3 - 0.459*size N q - pay N q ≤ tag N p q := by
    rw [tag,ite_eq_left hs]
    exact le_max_right _ _
  constructor <;> linarith only [h,hl,hu]

private theorem side_case (hn : threshold ≤ N) (_hp : p ∈ triples N)
    (hr : r ∈ Base60.off N p) :
    (0.105 ≤ size N r ∧ size N r < 0.1195 ∧ 1 ≤ countAt N p 1) ∨
    (0.1195 ≤ size N r ∧ size N r < 0.1345 ∧ 1 ≤ countAt N p 2) := by
  obtain ⟨h,hd⟩ := mem_filter.mp hr
  rw [Article169.BQ01.other_eq] at h
  rcases mem_union.mp h with h|h
  · have hl := Article169.Next75A18.limits hn (by decide : 1 < 16) h
    norm_num [Range52.edge,Tables.edges,List.getD] at hl
    exact Or.inl ⟨by linarith only [hl],by linarith only [hl],
      card_pos.mpr ⟨r,mem_filter.mpr ⟨h,hd⟩⟩⟩
  · have hl := Article169.Next75A18.limits hn (by decide : 2 < 16) h
    norm_num [Range52.edge,Tables.edges,List.getD] at hl
    exact Or.inr ⟨by linarith only [hl],by linarith only [hl],
      card_pos.mpr ⟨r,mem_filter.mpr ⟨h,hd⟩⟩⟩

def defect (N p : ℕ) := 0.459 * (1 - size N (N-p)) +
  ∑ q ∈ others N p, max 0 (0.459 * size N q - 0.637/3)

theorem defect_pos (hn : threshold ≤ N) (hp : p ∈ triples N) : 0 < defect N p :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr (sum_size hn hp).2.2))
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem heavy_exact (hn : threshold ≤ N) (hp : p ∈ triples N) (hu : 0.15 < loss N p) :
    ∃ r, Base60.off N p = {r} ∧ (others N p).card = 2 ∧ Balance78.weight N p = 0.178 ∧
      loss N p + defect N p = 0.637/3 - 0.459 * size N r := by
  have hb := one hn hp hu
  have hc := (BQ01.card (survivor hn hp)).symm.trans hb
  obtain ⟨r,hr⟩ := card_eq_one.mp hc
  have ho : (others N p).card = 2 := by
    rw [others,card_sdiff_of_subset (off_sub hn hp),hc,(sum_size hn hp).1]
  have hg (q : ℕ) (hq : q ∈ others N p) : pay N q = 0 := by
    unfold pay y
    exact max_eq_left (by linarith only [(angle hn hp hu hq).2])
  have hw : Balance78.weight N p = 0.178 := by
    rw [exact_weight hn hp,one_fee hn hp hb,sum_eq_zero hg,sub_zero,sub_zero]
  refine ⟨r,hr,ho,hw,?_⟩
  have hs : (∑ q ∈ others N p, size N q) = size N (N-p) - size N r := by
    rw [others,sum_sdiff_eq_sub (off_sub hn hp),(sum_size hn hp).2.1,hr,sum_singleton]
  have ht : tag N p r = 0 := by
    have ha : 0.1345 < start N p := by unfold start; split <;> norm_num [A77N01.lo]
    unfold tag
    refine ite_eq_right ?_
    rcases side_case hn hp (show r ∈ Base60.off N p by rw [hr]; simp) with h|h <;>
      linarith only [h,ha]
  have hm : mark N p = ∑ q ∈ others N p,
      (0.637/3 - 0.459 * size N q + max 0 (0.459 * size N q - 0.637/3)) := by
    have he : (∑ q ∈ others N p, tag N p q) = mark N p := by
      rw [others,sum_sdiff_eq_sub (off_sub hn hp),hr,sum_singleton,ht,sub_zero]
      rfl
    rw [← he]
    refine sum_congr rfl fun q hq => ?_
    have ha : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
    have hl : start N p ≤ size N q := by linarith only [ha,(angle hn hp hu hq).2]
    rw [tag,ite_eq_left hl,B76N01.ticket,← show pay N q = max 0 (y-size N q) from rfl,hg q hq]
    rcases le_total (0.459 * size N q) (0.637/3) with h|h
    · rw [max_eq_right (by linarith only [h]),max_eq_left (by linarith only [h])]
      ring
    · rw [max_eq_left (by linarith only [h]),max_eq_right (by linarith only [h])]
      ring
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ho,← mul_sum,hs] at hm
  rw [loss,hw,hm,defect]
  push_cast
  ring

/-- Above 0.16 the only possible shape is a very short first-band side
and two large primes. Even the smallest pair misses level 0.4999. -/
theorem apex (hn : threshold ≤ N) (hp : p ∈ triples N) (hu : 0.16 < loss N p) :
    ∃ r a b : ℕ, Base60.off N p = {r} ∧ others N p = {a,b} ∧ a ≠ b ∧
      countAt N p 1 = 1 ∧ countAt N p 2 = 0 ∧
      0.105 ≤ size N r ∧ size N r < 0.114016 ∧
      0.423384 < size N a ∧ size N a < 0.471616 ∧
      0.423384 < size N b ∧ size N b < 0.471616 ∧
      0.528384 < size N r + size N a ∧ 0.528384 < size N r + size N b ∧
      0.990984 < size N (N-p) ∧ loss N p < 0.164139 := by
  have hu' : 0.15 < loss N p := by linarith only [hu]
  obtain ⟨r,hr,hc,_,he⟩ := heavy_exact hn hp hu'
  obtain ⟨a,b,hab,ho⟩ := card_eq_two.mp hc
  have h1 := one hn hp hu'
  rw [Article169.BQ16.side_eq (survivor hn hp)] at h1
  have h2 := defect_pos hn hp
  have ht : size N r < 0.114016 := by linarith only [h2,he,hu]
  have hh := side_case hn hp (show r ∈ Base60.off N p by rw [hr]; simp)
  rcases hh with ⟨hrl,_,hx⟩|⟨hh,_,_⟩
  · have hl (q : ℕ) (hq : q ∈ others N p) : 0.423384 < size N q := by
      linarith only [hu,(angle hn hp hu' hq).1]
    have ha := hl a (by rw [ho]; simp)
    have hb := hl b (by rw [ho]; simp)
    have hs : size N a + size N b = size N (N-p) - size N r := by
      rw [← sum_pair hab,← ho,others,sum_sdiff_eq_sub (off_sub hn hp),
        (sum_size hn hp).2.1,hr,sum_singleton]
    have hm := (sum_size hn hp).2.2
    have hd : 0.459 * (1 - size N (N-p)) ≤ defect N p :=
      le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)
    refine ⟨r,a,b,hr,ho,hab,by omega,by omega,hrl,ht,ha,?_,hb,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hrl,ha,hb,hs,hm,hd,he,hu]
  · linarith only [hh,ht]

/-- Linear endpoint cost plus actual displacement, never the whole width. -/
theorem single (hn : threshold ≤ N) (hp : p ∈ triples N) (hb : Base60.b N p = 1) :
    loss N p ≤ 0.157483 * countAt N p 1 + 0.150598 * countAt N p 2 +
      0.459 * Gap78.extra N p := by
  have hxy := hb
  rw [Article169.BQ16.side_eq (survivor hn hp)] at hxy
  have hc : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast hxy
  by_cases hu : 0.15 < loss N p
  · obtain ⟨r,hr,_,_,he⟩ := heavy_exact hn hp hu
    have hs := off_pay N p
    rw [hr,sum_singleton,Exact78.side,Unified77.side,pay,y] at hs
    have ht : size N r < 0.2945 := by
      rcases side_case hn hp (show r ∈ Base60.off N p by rw [hr]; simp) with h|h <;>
        linarith only [h]
    rw [max_eq_right (by linarith only [ht])] at hs
    linarith only [hs,he,hc,defect_pos hn hp]
  have hn' (i : ℕ) (hi : i < 16) : 0 ≤ Gap78.earn N p i := by
    refine sum_nonneg fun q hq => sub_nonneg.mpr ?_
    exact (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2.le
  unfold Gap78.extra
  linarith only [hu,hc,hn' 1 (by decide),hn' 2 (by decide),Nat.cast_nonneg (α:=ℝ) (countAt N p 1)]

open private Article169.A76N18.counts from A76N18
open private Article169.B76N18.band1 Article169.B76N18.band2 from B76N18

/-- Keep an additional diagonal discount on label one. The last two
moments repair that discount off the support of rank-three rows. -/
def poly (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  let x := countAt N p 1
  let y := countAt N p 2
  let b := Base60.b N p
  (0.157483 * x + 0.150598 * y) * (1 - (z:ℝ) + z.choose 2) -
    (0.178696 * b.choose 2 + 0.04277 * x.choose 2) * (1 - (z:ℝ)) +
    0.117446 * b.choose 3 + 0.074503 * x.choose 3 + 0.021385 * (y * (x.choose 2:ℝ))

private theorem table : ∀ x ∈ range 12, ∀ y ∈ range 12,
    178696 * (x+y).choose 2 + 42770 * x.choose 2 ≤
      157483 * x + 150598 * y + 117446 * (x+y).choose 3 + 74503 * x.choose 3 +
      21385 * (y * x.choose 2) := by decide +kernel

private theorem inclusion : ∀ z ∈ range 12, z ≤ 1 + z.choose 2 := by decide +kernel

theorem poly_nn (hp : p ∈ V20.survivors N) : 0 ≤ poly N p := by
  have h := Clip76.cap hp
  have hb := Article169.BQ16.side_eq hp
  by_cases hz : countAt N p 0 = 0
  · have hc := table (countAt N p 1) (mem_range.mpr (by omega))
      (countAt N p 2) (mem_range.mpr (by omega))
    have hd := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hd
    simp only [poly,hz,hb,Nat.choose,Nat.cast_zero]
    linarith only [hd]
  have ht := inclusion (countAt N p 0) (mem_range.mpr (by omega))
  have ht' := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast at ht'
  have hz' : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  unfold poly
  dsimp only
  refine add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr ?_) (by positivity))
    (by positivity)) (by positivity)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz'))
    (mul_nonneg (by positivity) (by linarith only [ht']))

theorem moments (N : ℕ) :
    (∑ p ∈ V20.survivors N, poly N p) =
    0.157483 * (J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
    0.150598 * (J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) -
    0.178696 * (Base60.sidePairs N - BQ14.sideTriples N) -
    0.04277 * (BQ16.diag N 1 - Fine66.tri N 0 1) +
    0.117446 * B76N18.cube N + 0.074503 * Fine66.cube N 1 + 0.021385 * Fine66.tri N 2 1 := by
  rw [Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [cross,Fine66.tri,Fine66.cube,BQ16.diag,Base60.sidePairs,BQ14.sideTriples,B76N18.cube,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : Base60.a N p = countAt N p 0 := rfl
  rw [h]
  unfold poly
  ring

theorem poly_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, poly N p) ≤ 0.403177023305 * H N + 6.870717 * totalErr N := by
  rw [moments]
  linarith only [Article169.B76N18.band1 hn he,Article169.B76N18.band2 hn he,
    R66A08.pair01 hn he,R66A08.pair02 hn he,R70A16.tri10 hn he,R70A16.tri20 hn he,
    B76N18.second_lower hn he,B76N18.cube_upper hn he,P13.hpos (above hn),
    Rect64.pair11 hn he,R70A16.tri01 hn he,R70A16.cube1 hn he,R70A16.tri21 hn he]

open private Article169.A78N17.net_band Article169.A78N17.topY
  Article169.A78N17.net_bound Article169.A78N17.per from A78N17

private theorem other_mass (hn : threshold ≤ N) :
    (∑ q ∈ Base60.other N, A78N17.net N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      0.001879861247 := by
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [Article169.BQ01.other_eq,sum_union hd]
  have h : Article169.A78N17.per 1 + Article169.A78N17.per 2 ≤ 0.001879861247 := by
    decide +kernel
  have ht := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at ht
  exact (add_le_add (Article169.A78N17.net_bound hn (by decide : 1 < 16))
    (Article169.A78N17.net_bound hn (by decide : 2 < 16))).trans ht

private theorem other_value (hn : threshold ≤ N) (hq : q ∈ Base60.other N) :
    q ∈ G19.late N ∧ 0 ≤ A78N17.net N q ∧ A78N17.net N q ≤ 0.015 := by
  rw [Article169.BQ01.other_eq] at hq
  rcases mem_union.mp hq with h|h
  · refine ⟨(mem_filter.mp h).1,?_⟩
    have hu := Article169.Next75A18.limits hn (by decide : 1 < 16) h
    rw [Article169.A78N17.net_band hn (by decide : 1 ≠ 0) h]
    norm_num [Range52.edge,Tables.edges,List.getD,Article169.A78N17.topY] at hu ⊢
    constructor <;> linarith only [hu]
  · refine ⟨(mem_filter.mp h).1,?_⟩
    have hu := Article169.Next75A18.limits hn (by decide : 2 < 16) h
    rw [Article169.A78N17.net_band hn (by decide : 2 ≠ 0) h]
    norm_num [Range52.edge,Tables.edges,List.getD,Article169.A78N17.topY] at hu ⊢
    constructor <;> linarith only [hu]

theorem gap_upper (hn : threshold ≤ N) (he : Even N) :
    Gap78.gross N ≤ 0.0242546334 * H N + 0.015001 * totalErr N := by
  have heq : Gap78.gross N = ∑ q ∈ Base60.other N, A78N17.net N q * S14.count N q := by
    have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
      refine disjoint_left.mpr fun q h₁ h₂ => ?_
      exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    simp only [Gap78.gross,Gap78.extra,sum_add_distrib,Gap78.swap,
      Article169.BQ01.other_eq,sum_union hd]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) (sum_congr rfl fun q hq => ?_)
    · rw [Article169.A78N17.net_band hn (by decide : 1 ≠ 0) hq]
      norm_num [Article169.A78N17.topY,Gap78.distance,Range52.edge,Tables.edges,List.getD]
    · rw [Article169.A78N17.net_band hn (by decide : 2 ≠ 0) hq]
      norm_num [Article169.A78N17.topY,Gap78.distance,Range52.edge,Tables.edges,List.getD]
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ha : Gap78.gross N ≤ 0.001879861247 * (T09.X N * Q11.density (small N ordinary)) +
      0.015 * ∑ q ∈ Base60.other N, excess N (BL18.radius N) q := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (other_mass hn) hm) le_rfl)
    rw [heq,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h,hl,hu⟩ := other_value hn hq
    refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he h (BL18.radius N)) hl).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    unfold Charge55.scalar BD19.multiplier
    ring
  have hs : Base60.other N ⊆ G19.late N := fun _ h => (other_value hn h).1
  have hk := (sum_le_sum_of_subset_of_nonneg (f:=excess N (BL18.radius N)) hs
    (fun _ _ _ => abs_nonneg _)).trans (R70A12.excess_le (radii:=BL18.radius N) hn he
      (fun _ hq => Ux17.width_le hn (BD19.admissible hn _ hq)))
  have hnum : (0.015:ℝ) * (1 + 2.9 / 10^10001) ≤ 0.015001 := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.9)
      (by positivity : (0:ℝ) < 10^6)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 10001))
    rw [mul_add]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.015))).trans (by norm_num)
  have hkc := mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 0.015)
  rw [← mul_assoc] at hkc
  have hkp := hkc.trans (mul_le_mul_of_nonneg_right hnum
    (show 0 ≤ R70A12.markedErr N from sum_nonneg fun _ _ => abs_nonneg _))
  linarith only [ha,hkp,R70A12.marked_le N,Integrated56.product hn he,P13.hpos (above hn)]

def tariff (N p : ℕ) := poly N p + 0.459 * Gap78.extra N p

private theorem extra_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ Gap78.extra N p := by
  have h (i : ℕ) (hi : i < 16) : 0 ≤ Gap78.earn N p i :=
    sum_nonneg fun _ hq => sub_nonneg.mpr
      (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2.le
  exact add_nonneg (h 1 (by decide)) (h 2 (by decide))

theorem tariff_nn (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : 0 ≤ tariff N p :=
  add_nonneg (poly_nn hp) (mul_nonneg (by norm_num) (extra_nn hn p))

theorem paid (hn : threshold ≤ N) (hp : p ∈ triples N) :
    loss N p ≤ tariff N p := by
  have hv := survivor hn hp
  have hr := (mem_filter.mp hp).1
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have hb := (Balance78.labels hn hr).1
  have he := Article169.BQ16.side_eq hv
  interval_cases hh : Base60.b N p
  · exact (plain hn hp hh).trans (tariff_nn hn hv)
  · refine (single hn hp hh).trans ?_
    apply le_of_eq
    unfold tariff poly
    rw [hz,hh]
    have hx : countAt N p 1 ≤ 1 := by omega
    interval_cases hx' : countAt N p 1 <;> norm_num [Nat.choose]
  · have hw := exact_weight hn hp
    have hs : 0 ≤ ∑ q ∈ others N p, pay N q := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have hu : 0.178 - Balance78.fee N p ≤ poly N p := by
      unfold Balance78.fee poly
      rw [hh,hz]
      generalize countAt N p 1 = x, countAt N p 2 = y at *
      have hx : x ≤ 2 := by omega
      have hy : y ≤ 2 := by omega
      interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]
    unfold loss tariff
    linarith only [hw,hs,hu,extra_nn hn p,A78N01.mark_nn N p]

/-- All off-support payments remain available for other rows. -/
def unused (N : ℕ) :=
  (∑ p ∈ broad N \ triples N, mark N p) +
    ∑ p ∈ V20.survivors N \ triples N, tariff N p
def slack (N : ℕ) := ∑ p ∈ triples N, (tariff N p - loss N p)
def refund (N : ℕ) := unused N + slack N

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => A78N01.mark_nn _ _)
    (sum_nonneg fun _ h => tariff_nn hn (mem_sdiff.mp h).1))
    (sum_nonneg fun _ h => sub_nonneg.mpr (paid hn h))

theorem account (hn : threshold ≤ N) :
    bill N + refund N = (∑ p ∈ broad N, mark N p) +
      (∑ p ∈ V20.survivors N, poly N p) + 0.459 * Gap78.gross N := by
  have hs : triples N ⊆ V20.survivors N := fun _ hp => survivor hn hp
  rw [bill,refund,unused,slack,sum_sdiff_eq_sub (included hn),sum_sdiff_eq_sub hs,
    sum_sub_distrib]
  simp only [loss,tariff,sum_sub_distrib,sum_add_distrib,← mul_sum,Gap78.gross]
  ring

theorem triple_upper (hn : threshold ≤ N) (he : Even N) :
    bill N + refund N ≤ 1.306997501 * H N + 7.097173 * totalErr N := by
  rw [account hn]
  linarith only [A78N01.sieve hn he,poly_upper hn he,gap_upper hn he,
    P13.hpos (above hn),Band55.total_nonneg N]

def outside (N : ℕ) := ∑ p ∈ Balance78.rows N \ triples N, Balance78.weight N p

theorem split : Balance78.charge N = outside N + bill N :=
  (sum_sdiff (show triples N ⊆ Balance78.rows N from filter_subset _ _)).symm

theorem window (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ Pair77.rest N + (500/89) *
      (outside N - Balance78.rebate N - refund N +
        1.306997501 * H N + 7.097173 * totalErr N) := by
  rw [Window78.cost,split]
  linarith only [triple_upper hn he]

#print axioms heavy_exact
#print axioms apex
#print axioms paid
#print axioms gap_upper
#print axioms triple_upper
#print axioms window

/-! A second envelope. Pay the full side rate to remove both side bands
completely before projecting the high primes on unlabelled rows. -/
def flat (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  let x := countAt N p 1
  let y := countAt N p 2
  let b := Base60.b N p
  (0.178000 * x + 0.178000 * y) * (1 - (z:ℝ) + z.choose 2) -
    (0.233500 * b.choose 2 + 0.02900 * x.choose 2) * (1 - (z:ℝ)) +
    0.172250 * b.choose 3 + 0.081250 * x.choose 3 + 0.023250 * (y * (x.choose 2:ℝ))

private theorem flatTable : ∀ x ∈ range 12, ∀ y ∈ range 12,
    233500 * (x+y).choose 2 + 29000 * x.choose 2 ≤
      178000 * x + 178000 * y + 172250 * (x+y).choose 3 + 81250 * x.choose 3 +
      23250 * (y * x.choose 2) := by decide +kernel


theorem flat_nn (hp : p ∈ V20.survivors N) : 0 ≤ flat N p := by
  have h := Clip76.cap hp
  have hb := Article169.BQ16.side_eq hp
  by_cases hz : countAt N p 0 = 0
  · have hc := flatTable (countAt N p 1) (mem_range.mpr (by omega))
      (countAt N p 2) (mem_range.mpr (by omega))
    have hd := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hd
    simp only [flat,hz,hb,Nat.choose,Nat.cast_zero]
    linarith only [hd]
  have ht := inclusion (countAt N p 0) (mem_range.mpr (by omega))
  have ht' := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast at ht'
  have hz' : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  unfold flat
  dsimp only
  refine add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr ?_) (by positivity))
    (by positivity)) (by positivity)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz'))
    (mul_nonneg (by positivity) (by linarith only [ht']))

theorem flat_moments (N : ℕ) :
    (∑ p ∈ V20.survivors N, flat N p) =
    0.178000 * (J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
    0.178000 * (J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) -
    0.233500 * (Base60.sidePairs N - BQ14.sideTriples N) -
    0.02900 * (BQ16.diag N 1 - Fine66.tri N 0 1) +
    0.172250 * B76N18.cube N + 0.081250 * Fine66.cube N 1 + 0.023250 * Fine66.tri N 2 1 := by
  rw [Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [cross,Fine66.tri,Fine66.cube,BQ16.diag,Base60.sidePairs,BQ14.sideTriples,B76N18.cube,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : Base60.a N p = countAt N p 0 := rfl
  rw [h]
  unfold flat
  ring

theorem flat_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, flat N p) ≤ 0.464247174465 * H N + 8.5605 * totalErr N := by
  rw [flat_moments]
  linarith only [Article169.B76N18.band1 hn he,Article169.B76N18.band2 hn he,
    R66A08.pair01 hn he,R66A08.pair02 hn he,R70A16.tri10 hn he,R70A16.tri20 hn he,
    B76N18.second_lower hn he,B76N18.cube_upper hn he,P13.hpos (above hn),
    Rect64.pair11 hn he,R70A16.tri01 hn he,R70A16.cube1 hn he,R70A16.tri21 hn he]

open private Article169.A77N01.peak_marks from A77N01

def bare (N : ℕ) := (triples N).filter fun p => Base60.b N p = 0
def high (N p : ℕ) := B76N01.paid N p 0.2945 (178/107)
def low (N p : ℕ) := (N-p).primeFactors.filter fun q => size N q < 0.2945
def shortfall (N p : ℕ) := Balance78.weight N p - high N p
def tail (N : ℕ) := (bare N).filter fun p => 0 < shortfall N p
def residual (N : ℕ) := ∑ p ∈ tail N, shortfall N p

theorem flat_paid (hn : threshold ≤ N) (hp : p ∈ triples N) (hb : Base60.b N p ≠ 0) :
    Balance78.weight N p ≤ flat N p := by
  have hr := (mem_filter.mp hp).1
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have hb' := (Balance78.labels hn hr).1
  have he := Article169.BQ16.side_eq (survivor hn hp)
  have hu : 0.178 - Balance78.fee N p ≤ flat N p := by
    unfold Balance78.fee flat
    rw [hz,he]
    generalize countAt N p 1 = x, countAt N p 2 = y at *
    have hx : x ≤ 2 := by omega
    have hy : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]
  rw [exact_weight hn hp]
  exact (sub_le_self _ (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)).trans hu

private theorem bare_le (hn : threshold ≤ N) (hp : p ∈ bare N) :
    Balance78.weight N p ≤ score N p := by
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  have he := card_eq_zero.mp ((BQ01.card (survivor hn ht)).symm.trans hb)
  rw [Balance78.weight,Exact78.raw,off_pay,he,sum_empty,add_zero]
  exact sub_le_self _ (by unfold Balance78.fee; positivity)

theorem bare_rough (hn : threshold ≤ N) : bare N ⊆ A77N01.roughPool N := by
  intro p hp
  obtain ⟨hr,hk⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hf,hpos⟩ := mem_filter.mp hr
  have ha : p ∈ BG11.active N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_filter.mp hf).1,hk⟩,hpos.trans_le (bare_le hn hp)⟩
  exact mem_filter.mpr ⟨(mem_filter.mp (survivor hn (mem_filter.mp hp).1)).1,
    fun _ hq => BG11.least ha hq⟩

private theorem high_nn (N p : ℕ) : 0 ≤ high N p := by
  unfold high B76N01.paid
  refine sum_nonneg fun q _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

def peakRefund (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ (triples N \ bare N), flat N p) +
  (∑ p ∈ A77N01.roughPool N \ bare N, high N p) +
  (∑ p ∈ triples N \ bare N, (flat N p - Balance78.weight N p)) +
  ∑ p ∈ bare N, max 0 (-shortfall N p)

theorem peakRefund_nn (hn : threshold ≤ N) : 0 ≤ peakRefund N := by
  refine add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun _ hp =>
    flat_nn (mem_sdiff.mp hp).1) (sum_nonneg fun _ _ => high_nn _ _))
      (sum_nonneg fun p hp => sub_nonneg.mpr ?_)) (sum_nonneg fun _ _ => le_max_left _ _)
  obtain ⟨ht,hb⟩ := mem_sdiff.mp hp
  exact flat_paid hn ht (fun h => hb (mem_filter.mpr ⟨ht,h⟩))

theorem peak_account (hn : threshold ≤ N) :
    bill N + peakRefund N = residual N + (∑ p ∈ V20.survivors N, flat N p) +
      ∑ p ∈ A77N01.roughPool N, high N p := by
  have hs : triples N \ bare N ⊆ V20.survivors N := fun _ h => survivor hn (mem_sdiff.mp h).1
  have hu : bare N ⊆ triples N := filter_subset _ _
  have h : (∑ p ∈ bare N, Balance78.weight N p) + (∑ p ∈ bare N, max 0 (-shortfall N p)) =
      residual N + ∑ p ∈ bare N, high N p := by
    rw [residual,tail,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold shortfall
    split
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  rw [bill,peakRefund,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub (bare_rough hn),
    sum_sub_distrib,sum_sdiff_eq_sub hu,sum_sdiff_eq_sub hu]
  linarith only [h]

theorem peak_upper (hn : threshold ≤ N) (he : Even N) :
    bill N + peakRefund N ≤ residual N + 0.786979604465 * H N + 8.684435 * totalErr N := by
  rw [peak_account hn]
  unfold high
  linarith only [flat_upper hn he,Article169.A77N01.peak_marks hn he]

def mass (N p : ℕ) := ∑ q ∈ low N p, size N q

/-- The sharp lines meet at x = .262 when there is just one low factor.
The second inequality is strict because p > 0. -/
theorem two_lines (hn : threshold ≤ N) (hp : p ∈ bare N) :
    shortfall N p ≤ 0.178 - 0.2945 * (low N p).card + mass N p ∧
    shortfall N p < ((0.178 + 178/107)/3 - 0.2945) * (low N p).card -
      (71/107) * mass N p := by
  let k : ℝ := 178/107
  let c : ℝ := (0.178+k)/3
  have hc : cost N p = 0.2945 * (low N p).card - mass N p := by
    have he : cost N p = ∑ q ∈ low N p, (0.2945 - size N q) := by
      rw [cost,low,sum_filter]
      refine sum_congr rfl fun q _ => ?_
      unfold pay y
      split
      · exact max_eq_right (by linarith)
      · exact max_eq_left (by linarith)
    rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm,mass]
  have h0 := bare_le hn hp
  rw [score,hc] at h0
  refine ⟨by unfold shortfall; linarith only [h0,high_nn N p],?_⟩
  have hs : (∑ q ∈ (N-p).primeFactors,
      (c - k*size N q - (if size N q < 0.2945 then c - k*size N q else 0))) ≤ high N p := by
    refine sum_le_sum fun q hq => ?_
    by_cases h : size N q < 0.2945
    · rw [ite_eq_left h,sub_self,ite_eq_right (not_le.mpr h)]
    rw [ite_eq_right h,sub_zero,ite_eq_left (le_of_not_gt h),B76N01.ticket,y,
      max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),sub_zero]
    exact le_max_right _ _
  obtain ⟨hcard,hsum,hu⟩ := sum_size hn (mem_filter.mp hp).1
  rw [sum_sub_distrib,← sum_filter,← low,sum_sub_distrib,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hcard,← mul_sum,← mul_sum,hsum,← mass] at hs
  unfold c k at hs
  push_cast at hs
  unfold shortfall
  linarith only [hs,h0,hu]

theorem tail_structure (hn : threshold ≤ N) (hp : p ∈ tail N) :
    Base60.b N p = 0 ∧ 1 ≤ (low N p).card ∧
    (∀ q ∈ (N-p).primeFactors, 0.1345 ≤ size N q ∧
      shortfall N p + 0.1165 ≤ size N q) ∧
    ((low N p).card = 1 → shortfall N p < 0.1455) := by
  obtain ⟨hp,hu⟩ := mem_filter.mp hp
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := two_lines hn hp
  refine ⟨hb,?_,?_,?_⟩
  · by_contra! he
    have hz := card_eq_zero.mp (show (low N p).card = 0 by omega)
    rw [mass,hz,sum_empty,card_empty,Nat.cast_zero] at hr
    linarith only [hr,hu]
  · intro q hq
    have hv := survivor hn ht
    constructor
    · have h1 : 1 ≤ Tables.level N q := by
        apply (V18.le_level_iff (by decide) (by decide)).mpr
        change (((21/200:ℚ):ℝ)) ≤ size N q
        norm_num
        linarith only [(mem_filter.mp (included hn ht)).2 q hq]
      have h3 : 3 ≤ Tables.level N q := by
        by_contra! h
        have he : Base60.off N p = ∅ := card_eq_zero.mp ((BQ01.card hv).symm.trans hb)
        obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
        obtain ⟨hpool,hrough⟩ := mem_filter.mp hv
        have hl : q ∈ G19.late N := mem_filter.mpr ⟨(F09.level_iff_late hn hrough hq).mp
          (by omega), F11.not_dvd_of_hit hpool pr hd⟩
        have hm : q ∈ Base60.off N p := by
          rw [Base60.off,Article169.BQ01.other_eq]
          refine mem_filter.mpr ⟨mem_union.mpr ?_,hd⟩
          rcases (show Tables.level N q = 1 ∨ Tables.level N q = 2 by omega) with ha|ha
          · exact Or.inl (mem_filter.mpr ⟨hl,ha⟩)
          · exact Or.inr (mem_filter.mpr ⟨hl,ha⟩)
        simp [he] at hm
      have hs := (V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mp h3
      change (((269/2000:ℚ):ℝ)) ≤ size N q at hs
      norm_num at hs
      linarith only [hs]
    · have ha : 0.2945 - size N q ≤ pay N q := le_max_right _ _
      have hq' : pay N q ≤ cost N p := single_le_sum (f:=pay N)
        (fun _ _ => BG01.pay_nonneg _ _) hq
      have hw := bare_le hn hp
      unfold score at hw
      unfold shortfall
      linarith only [ha,hq',hw,high_nn N p]
  · intro h
    rw [h,Nat.cast_one] at hl hr
    linarith only [hl,hr]

theorem tail_apex (hn : threshold ≤ N) (hp : p ∈ tail N) (hu : 0.1455 ≤ shortfall N p) :
    ∃ a ∈ (N-p).primeFactors, ∃ b ∈ (N-p).primeFactors, a ≠ b ∧
      0.262 < size N a ∧ size N a < 0.2945 ∧ 0.262 < size N b ∧ size N b < 0.2945 ∧
      0.5565 ≤ size N a + size N b := by
  obtain ⟨_,hk,_,hs⟩ := tail_structure hn hp
  have hk2 : 1 < (low N p).card := lt_of_le_of_ne hk (fun h => hu.not_gt (hs h.symm))
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hk2
  obtain ⟨ha,hla⟩ := mem_filter.mp ha
  obtain ⟨hb,hlb⟩ := mem_filter.mp hb
  have hsub : ({a,b} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have hc := sum_le_sum_of_subset_of_nonneg (f:=pay N) hsub (fun _ _ _ => BG01.pay_nonneg _ _)
  rw [sum_pair hab] at hc
  have hw := bare_le hn (mem_filter.mp hp).1
  unfold shortfall at hu
  unfold score cost at hw
  have hs' : 0.5565 ≤ size N a + size N b := by
    linarith only [hc,hw,hu,high_nn N p,
      show 0.2945 - size N a ≤ pay N a from le_max_right _ _,
      show 0.2945 - size N b ≤ pay N b from le_max_right _ _]
  exact ⟨a,ha,b,hb,hab,by linarith only [hs',hlb],hla,by linarith only [hs',hla],hlb,hs'⟩

/-- A low factor must avoid two forbidden angles, according to the
position of its partner relative to the Richert cutoff. -/
theorem wedge (hn : threshold ≤ N) (hp : p ∈ tail N)
    (hq : q ∈ low N p) (hr : r ∈ (N-p).primeFactors) (hne : q ≠ r) :
    shortfall N p + 0.411 ≤ size N q + size N r ∧
    (0.2945 ≤ size N r → shortfall N p + 0.1165 + (0.178 + 178/107)/3 ≤
      size N q + (178/107) * size N r) := by
  have hsub : ({q,r} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset (mem_filter.mp hq).1 (singleton_subset_iff.mpr hr)
  have hc := sum_le_sum_of_subset_of_nonneg (f:=pay N) hsub (fun _ _ _ => BG01.pay_nonneg _ _)
  rw [sum_pair hne] at hc
  have hw := bare_le hn (mem_filter.mp hp).1
  unfold score cost at hw
  have hq' : 0.2945 - size N q ≤ pay N q := le_max_right _ _
  have hr' : 0.2945 - size N r ≤ pay N r := le_max_right _ _
  unfold shortfall
  refine ⟨by linarith only [hq',hr',hw,hc,high_nn N p],?_⟩
  intro hlu
  let g := fun s => if 0.2945 ≤ size N s then B76N01.ticket (178/107) (size N s) else 0
  have hg (s : ℕ) (_hs : s ∈ (N-p).primeFactors) : 0 ≤ g s := by
    unfold g
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hh : g r ≤ high N p := single_le_sum (f:=g) hg hr
  have he : (0.178 + 178/107)/3 - (178/107)*size N r ≤ g r := by
    rw [show g r = B76N01.ticket (178/107) (size N r) from ite_eq_left hlu,
      B76N01.ticket,y,max_eq_left (sub_nonpos.mpr hlu),sub_zero]
    exact le_max_right _ _
  linarith only [hh,he,hq',hw,hc,BG01.pay_nonneg N r]

/-- Exclude semiprimes and enforce both angular cuts. A low divisor
is charged differently according to whether it is unique. -/
def eligible (N : ℕ) := (Sift.pool N).filter fun p =>
  Squarefree (N-p) ∧ ¬ Two (N-p) ∧
  (∀ q ∈ (N-p).primeFactors, 0.1345 ≤ size N q) ∧
  ∀ q ∈ low N p, ∀ r ∈ (N-p).primeFactors, q ≠ r →
    0.411 < size N q + size N r ∧ (0.2945 ≤ size N r →
      0.1165 + (0.178 + 178/107)/3 < size N q + (178/107) * size N r)
def divisors (N : ℕ) := (G19.late N).filter fun q => 0.1345 ≤ size N q
def firstRate (x : ℝ) := min (x - 0.1165) (((0.178 + 178/107)/3 - 0.2945) - 71/107 * x)
def secondRate (x : ℝ) := max 0 (x - 0.2055)
def firstHits (N q : ℕ) := (eligible N).filter fun p => q ∣ N-p ∧ (low N p).card = 1
def secondHits (N q : ℕ) := (eligible N).filter fun p => q ∣ N-p ∧ 2 ≤ (low N p).card
def projection (N : ℕ) :=
  ∑ q ∈ divisors N, (firstRate (size N q) * (firstHits N q).card +
      secondRate (size N q) * (secondHits N q).card)

private def price (N p q : ℕ) :=
  if (low N p).card = 1 then firstRate (size N q) else secondRate (size N q)

theorem projected_row (hn : threshold ≤ N) (hp : p ∈ tail N) :
    shortfall N p ≤ ∑ q ∈ low N p, price N p q := by
  have hk := (tail_structure hn hp).2.1
  obtain ⟨hl,hr⟩ := two_lines hn (mem_filter.mp hp).1
  by_cases ho : (low N p).card = 1
  · obtain ⟨r,he⟩ := card_eq_one.mp ho
    rw [mass,he,sum_singleton,card_singleton,Nat.cast_one] at hl hr
    rw [he,sum_singleton,price,ite_eq_left ho,firstRate]
    exact le_min (by linarith only [hl]) (by linarith only [hr])
  have hk' : (2:ℝ) ≤ (low N p).card := by
    exact_mod_cast (show 2 ≤ (low N p).card by omega)
  refine le_trans ?_ (sum_le_sum (s:=low N p) (f:=fun q => size N q - 0.2055)
    (g:=price N p) fun q _ => ?_)
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mass]
    linarith only [hl,hk']
  rw [price,ite_eq_right ho]
  exact le_max_right _ _

theorem eligible_sub (hn : threshold ≤ N) : tail N ⊆ eligible N := by
  intro p hp
  have hv := survivor hn (mem_filter.mp (mem_filter.mp hp).1).1
  have hh := Cover78.geometry hn (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  refine mem_filter.mpr ⟨(mem_filter.mp hv).1,hh.2.1,hh.2.2.1,
    fun _ hq => ((tail_structure hn hp).2.2.1 _ hq).1,?_⟩
  intro q hq r hr hne
  obtain ⟨ha,hb⟩ := wedge hn hp hq hr hne
  have hu := (mem_filter.mp hp).2
  exact ⟨by linarith only [hu,ha],fun h => by linarith only [hu,hb h]⟩

private theorem low_subset (hn : threshold ≤ N) (hp : p ∈ tail N) :
    low N p ⊆ divisors N := by
  intro q hq
  have hv := survivor hn (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hf,hl⟩ := mem_filter.mp hq
  have ht : q ∈ (N-p).primeFactors.filter fun q => 0 < pay N q := mem_filter.mpr
    ⟨hf,(BG01.pay_pos_iff hn).mpr ((BG01.size_lt_iff hn).mp hl)⟩
  rw [BG01.paid_factors hn hv] at ht
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1,((tail_structure hn hp).2.2.1 _ hf).1⟩

theorem rates (hn : threshold ≤ N) (hq : q ∈ divisors N) :
    0 ≤ firstRate (size N q) ∧ firstRate (size N q) ≤ 0.1455 ∧
    0 ≤ secondRate (size N q) ∧ secondRate (size N q) < 0.089 := by
  obtain ⟨h,hl⟩ := mem_filter.mp hq
  have hu : size N q < 0.2945 :=
    (BG01.size_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp h).1).2.2
  unfold firstRate secondRate
  refine ⟨le_min ?_ ?_,?_,le_max_left _ _,max_lt (by norm_num) ?_⟩
  · linarith only [hl]
  · linarith only [hu]
  · rcases le_total (size N q) 0.262 with ht|ht
    · exact min_le_of_left_le (by linarith only [ht])
    · exact min_le_of_right_le (by linarith only [ht])
  · linarith only [hu]

/-- Single-prime transposition. The second sum vanishes identically
for all q at or below the .2055 edge. -/
theorem projected (hn : threshold ≤ N) : residual N ≤ projection N := by
  refine le_trans (sum_le_sum fun p hp => projected_row hn hp) ?_
  have hh (p : ℕ) (hp : p ∈ tail N) :
      (∑ q ∈ low N p, price N p q) = ∑ q ∈ divisors N,
        if q ∈ low N p then price N p q else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (low_subset hn hp)]
  rw [sum_congr rfl hh,sum_comm,projection]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨h1,_,h2,_⟩ := rates hn hq
  have ht : tail N ⊆ eligible N := eligible_sub hn
  rw [firstHits,secondHits,mul_comm (firstRate _),mul_comm (secondRate _),
    ← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,sum_filter,sum_filter,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht ?_)
  · refine sum_le_sum fun p hp => ?_
    by_cases he : q ∈ low N p
    · have hd := (Nat.mem_primeFactors.mp (mem_filter.mp he).1).2.1
      have hk := (tail_structure hn hp).2.1
      by_cases hi : (low N p).card = 1
      · simp [he,price,hi,hd]
      · simp [he,price,hi,hd,show 2 ≤ (low N p).card by omega]
    · rw [ite_eq_right he]
      exact add_nonneg (ite_nonneg h1 le_rfl) (ite_nonneg h2 le_rfl)
  · exact fun _ _ _ => add_nonneg (ite_nonneg h1 le_rfl) (ite_nonneg h2 le_rfl)

/-- The disjoint sector which has already been fully priced. -/
theorem covered_sector (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ triples N \ tail N, Balance78.weight N p) + peakRefund N +
      (∑ p ∈ tail N, high N p) ≤ 0.786979604465 * H N + 8.684435 * totalErr N := by
  have hs : tail N ⊆ triples N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have h := peak_upper hn he
  rw [bill,residual] at h
  simp only [shortfall,sum_sub_distrib] at h
  rw [sum_sdiff_eq_sub hs]
  linarith only [h]

theorem window_peak (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ Pair77.rest N + (500/89) *
      (outside N - Balance78.rebate N - peakRefund N + residual N +
        0.786979604465 * H N + 8.684435 * totalErr N) := by
  rw [Window78.cost,split]
  linarith only [peak_upper hn he]

theorem window_projected (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ Pair77.rest N + (500/89) *
      (outside N - Balance78.rebate N - peakRefund N + projection N +
        0.786979604465 * H N + 8.684435 * totalErr N) := by
  linarith only [window_peak hn he,projected hn]

#print axioms peak_upper
#print axioms tail_structure
#print axioms tail_apex
#print axioms wedge
#print axioms projected
#print axioms covered_sector
#print axioms window_projected

/-- Exact support of the largest individual weight before either sieve. -/
theorem peak_iff (hn : threshold ≤ N) (hp : p ∈ triples N) :
    Balance78.weight N p = 0.178 ↔ Base60.b N p ≤ 1 ∧
      ∀ q ∈ others N p, 0.2945 ≤ size N q := by
  have he := Article169.BQ16.side_eq (survivor hn hp)
  have hb := (Balance78.labels hn (mem_filter.mp hp).1).1
  have hfee : Balance78.fee N p = 0 ↔ Base60.b N p ≤ 1 := by
    unfold Balance78.fee
    rw [he]
    generalize countAt N p 1 = x, countAt N p 2 = y at *
    have hx : x ≤ 2 := by omega
    have hy : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | norm_num [Balance78.units,Nat.choose]
  have hn' : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  have hh : 0 ≤ ∑ q ∈ others N p, pay N q := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  rw [exact_weight hn hp,← hfee]
  constructor
  · intro h
    refine ⟨by linarith only [h,hn',hh],fun q hq => ?_⟩
    have hle := single_le_sum (f:=pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
    have hu : 0.2945 - size N q ≤ pay N q := le_max_right _ _
    linarith only [hu,hle,h,hn']
  rintro ⟨hf,hs⟩
  have hpay : ∀ q ∈ others N p, pay N q = 0 := fun q hq => max_eq_left (sub_nonpos.mpr (hs q hq))
  rw [hf,sum_eq_zero hpay,sub_zero,sub_zero]

def peakSet (N : ℕ) := (triples N).filter fun p => Balance78.weight N p = 0.178

theorem peak_included (hn : threshold ≤ N) : peakSet N ⊆ triples N \ tail N := by
  intro p hp
  obtain ⟨ht,hw⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
  obtain ⟨hb,hk,_⟩ := tail_structure hn h
  obtain ⟨q,hq⟩ := card_pos.mp hk
  have he := card_eq_zero.mp ((BQ01.card (survivor hn ht)).symm.trans hb)
  have hm : q ∈ others N p := by
    rw [others,he,sdiff_empty]
    exact (mem_filter.mp hq).1
  exact (mem_filter.mp hq).2.not_ge (((peak_iff hn ht).mp hw).2 q hm)

theorem peak_count (hn : threshold ≤ N) (he : Even N) :
    0.178 * (peakSet N).card + peakRefund N + (∑ p ∈ tail N, high N p) ≤
      0.786979604465 * H N + 8.684435 * totalErr N := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=Balance78.weight N) (peak_included hn)
    (fun _ hp _ => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2.le)
  have heq : (∑ p ∈ peakSet N, Balance78.weight N p) = 0.178 * (peakSet N).card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hp => (mem_filter.mp hp).2
  rw [heq] at h
  exact (add_le_add (add_le_add h le_rfl) le_rfl).trans (covered_sector hn he)

/-- Window78 with the priced sector removed and the exact remainder.
Use projected to replace residual by the two progression sums. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    1.00704741436439 * H N + 6.16568954546229764 * (H N / Real.log N) -
      78.771961 * totalErr N - Pair77.rest N -
      (500/89) * (outside N - Balance78.rebate N - peakRefund N + residual N) +
      Window78.credit N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  linarith only [Window78.combined hn he,window_peak hn he,P13.hpos (above hn),
    Band55.total_nonneg N]

#print axioms peak_iff
#print axioms peak_count
#print axioms count
end Article169.A79N07
