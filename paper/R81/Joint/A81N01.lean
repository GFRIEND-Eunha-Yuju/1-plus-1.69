import Close80
import A80N01

/-! Cancellation on the low sides and on complements with a previously
sieved side. All charges are taken on the actual rows of the same N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A81N01
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open A80N01 (elsewhere hardRows secondary outside untouched balance)
open A79N01 (keys marked retained)
open private Article169.A79N01.factors Article169.A79N01.divisor
  Article169.A79N01.cofactor Article169.A79N01.misses from A79N01
open private Article169.B76N16.sides Article169.B76N16.bounds from B76N16
open private Article169.A76N16.sides Article169.A76N16.hit from A76N16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BP11.cut_iff from Route59.P11
local notation "sideSet" => Article169.B76N16.sides
variable {N p q i : ℕ} {z : ℕ × ℕ}

private theorem below (hz : z ∈ elsewhere N) : z ∈ keys N :=
  A79N01.outer_sub N (mem_sdiff.mp hz).1

private theorem side_mem (hn : threshold ≤ N) (hz : z ∈ keys N)
    (hd : modulus {z.1,z.2} ∣ N-p) (hu : V04.size N z.2 < 0.16675) :
    z ∈ start N p ×ˢ sideSet N p := by
  have hdv := Article169.A79N01.divisor hz hd
  refine mem_product.mpr ⟨mem_filter.mpr ⟨(Article169.A79N01.factors hz).1,
    dvd_trans (dvd_mul_right _ _) hdv⟩,?_⟩
  have hq : z.2 ∣ N-p := dvd_trans (dvd_mul_left _ _) hdv
  obtain ⟨hp,hdn,hl,_⟩ := V04.mem_band.mp
    (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  unfold shifted at hl
  have ps := (mem_filter.mp hp).2
  have mem (i : ℕ) (hi : i < 16) (ha : Range52.edge i ≤ V04.size N z.2)
      (hb : V04.size N z.2 < Range52.edge (i+1)) : z.2 ∈ J12a.band N i := by
    rw [BD11.band_eq hn hi]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn ps).mpr hb),ps⟩,?_⟩,hdn⟩
    intro h
    exact ha.not_gt ((Article169.BP11.cut_iff hn ps).mp (mem_range.mp (mem_filter.mp h).1))
  simp only [Article169.B76N16.sides,Article169.A76N16.sides,Base60.off,
    Article169.BQ01.other_eq,Article169.A76N16.hit,mem_union,mem_filter,hq,and_true]
  by_cases h1 : V04.size N z.2 < 0.1195
  · exact Or.inl (Or.inl (Or.inl (mem 1 (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD]; linarith)
      (by norm_num [Range52.edge,Tables.edges,List.getD]; linarith))))
  by_cases h2 : V04.size N z.2 < 0.1345
  · refine Or.inl (Or.inl (Or.inr (mem 2 (by decide) ?_ ?_))) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h3 : V04.size N z.2 < 0.14275
  · refine Or.inl (Or.inr (Or.inl (mem 3 (by decide) ?_ ?_))) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h4 : V04.size N z.2 < 0.15175
  · refine Or.inl (Or.inr (Or.inr (mem 4 (by decide) ?_ ?_))) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  refine Or.inr (mem 5 (by decide) ?_ ?_) <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith

def multi (N : ℕ) := Base57.clean N \ single N

private theorem multi_sub (N : ℕ) : multi N ⊆ V20.survivors N :=
  fun _ hp ↦ (mem_inter.mp (mem_sdiff.mp hp).1).1

private theorem inactive (hp : p ∈ multi N) : p ∉ R66A13.both N := by
  intro hb
  have h : p ∈ BQ19.positive N :=
    (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
  exact (mem_sdiff.mp hp).2 (mem_filter.mp h).1

theorem multi_price (hn : threshold ≤ N) (hp : p ∈ multi N) :
    secondary N p ≤ 0.370396 * (start N p).card * (sideSet N p).card := by
  let S := (elsewhere N).filter fun z ↦ p ∈ retained N z
  have hs : S ⊆ start N p ×ˢ sideSet N p := by
    intro z hz
    obtain ⟨hy,hm⟩ := mem_filter.mp hz
    exact side_mem hn (below hy) (mem_filter.mp hm).2.1
      (A79N01.multi_only (below hy) hm (inactive hp)).2.2
  rw [secondary,← sum_filter]
  have h (z : ℕ × ℕ) (hz : z ∈ S) : R70A04.price N z ≤ 0.370396 := by
    have hl := (BM19.start_size (mem_product.mp (hs hz)).1).1
    unfold ordinary at hl
    unfold R70A04.price R70A04.share R66A12.high
    rw [div_le_iff₀ (by linarith only [hl] : (0:ℝ) < 0.178 + V04.size N z.1)]
    have h0 := le_max_left (0:ℝ) (V04.size N z.2 - 0.2945)
    exact max_le (by linarith only [hl]) (by linarith only [hl,h0])
  refine (sum_le_sum h).trans ?_
  have hc := card_le_card hs
  rw [card_product] at hc
  have ht : (S.card:ℝ) ≤ (start N p).card * ((sideSet N p).card:ℝ) := by exact_mod_cast hc
  rw [sum_const,nsmul_eq_mul]
  linarith only [ht]

def pairHits (N p : ℕ) : ℝ :=
  if (start N p).card = 2 then (sideSet N p).card else 0

theorem tariff {k j v : ℕ} (hne : k ≠ 1) (hb : 100*k+120*j ≤ 1148) :
    0.370396 * k * (j:ℝ) + 0.319208 * (if k = 2 then (j:ℝ) else 0) ≤
      A78N16.refund k j v + 2.222376 * (k.choose 3:ℝ) ∧
    (k = 2 ∨ 6 ≤ k → 0.370396 * k * (j:ℝ) ≤ A78N16.refund k j v) := by
  have hk : k ≤ 11 := by omega
  have hv := Nat.cast_nonneg (α := ℝ) v
  have hj := Nat.cast_nonneg (α := ℝ) j
  have ht : (j:ℝ) ≤ ((1148-100*k)/120 : ℕ) := by exact_mod_cast (show j ≤ (1148-100*k)/120 by omega)
  have hh : k ≠ 1 → 0.370396 * k * (j:ℝ) + 0.319208 * (if k = 2 then (j:ℝ) else 0) ≤
      A78N16.refund k j v + 2.222376 * (k.choose 3:ℝ) := by
    interval_cases k <;> norm_num [A78N16.refund,Nat.choose] at ht ⊢ <;>
      (first | (rw [show j = 0 from ht]; norm_num)
             | (have hu : (j:ℝ) ≤ _ := Nat.cast_le.mpr ht; push_cast at hu; linarith))
  exact ⟨hh hne,by
    intro h
    interval_cases k <;> norm_num [A78N16.refund,Nat.choose] at h <;>
      norm_num [A78N16.refund,Nat.choose] at ht ⊢ <;>
      (first | (rw [show j = 0 from ht]; norm_num)
             | (have hu : (j:ℝ) ≤ _ := Nat.cast_le.mpr ht; push_cast at hu; linarith))⟩

def two (N : ℕ) := ∑ p ∈ multi N, pairHits N p

theorem negative (hn : threshold ≤ N) (hp : p ∈ multi N)
    (hk : (start N p).card = 2 ∨ 6 ≤ (start N p).card) :
    secondary N p + 0.319208 * pairHits N p ≤
      A78N16.refund (start N p).card (sideSet N p).card (BQ16.countAt N p 1) := by
  have ht := tariff (v := BQ16.countAt N p 1) (by omega)
    (Article169.B76N16.bounds hn (multi_sub N hp)).1
  unfold pairHits
  rcases hk with hk|hk
  · refine (add_le_add (multi_price hn hp) le_rfl).trans ?_
    simpa only [hk,show Nat.choose 2 3 = 0 by decide,Nat.cast_zero,mul_zero,add_zero] using ht.1
  rw [ite_eq_right (by omega : (start N p).card ≠ 2),mul_zero,add_zero]
  exact (multi_price hn hp).trans (ht.2 (Or.inr hk))

theorem all_multi (hn : threshold ≤ N) :
    (∑ p ∈ multi N, secondary N p) + 0.319208 * two N ≤
    A78N16.rebate N + 2.222376 * Base58.triples N := by
  have hs : (∑ p ∈ multi N, ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg (multi_sub N) (fun _ _ _ ↦ Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num)))
  change _ ≤ (∑ p ∈ multi N, A78N16.refund (start N p).card (sideSet N p).card
    (BQ16.countAt N p 1)) + _
  rw [two,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hne : (start N p).card ≠ 1 := fun h ↦
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  exact (add_le_add (multi_price hn hp) le_rfl).trans
    (tariff hne (Article169.B76N16.bounds hn (multi_sub N hp)).1).1

#print axioms negative
#print axioms all_multi

/-- Two previously priced strips, disjoint from the block and from elsewhere. -/
def bridge (N : ℕ) := B76N08.strip N ∪ A77N08.strip N 0.22808
def touched (N : ℕ) := (bridge N).biUnion (marked N 4) \ hardRows N

private theorem bridge_data (hz : z ∈ bridge N) :
    z ∈ R70A01.panel N ∧ 0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.22808 := by
  rcases mem_union.mp hz with h|h
  · obtain ⟨ha,hl,hu⟩ := mem_filter.mp h
    exact ⟨ha,hl,by linarith⟩
  obtain ⟨ha,hl,hu⟩ := mem_filter.mp h
  exact ⟨ha,by linarith,hu⟩

private theorem bridge_key (hz : z ∈ bridge N) : z ∈ keys N := by
  obtain ⟨ha,_,hu⟩ := bridge_data hz
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have h := (BM19.band_size hr).1
  unfold ordinary at h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨hp,hd,hl,by linarith only [hu]⟩⟩,hne⟩,?_⟩
  unfold R70A04.price R70A04.share R66A12.high
  rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hu])]
  exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)

private theorem away (hz : z ∈ elsewhere N) : z ∉ bridge N := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp (mem_sdiff.mp hz).1
  exact fun hb ↦ (mem_union.mp hb).elim (mem_sdiff.mp h).2 h'

open private Article169.A80N01.hit_anchor from A80N01
private theorem support (hz : z ∈ bridge N) (hp : p ∈ A79N01.marked N 4 z) :
    p ∈ active N 4 ∧ start N p = {z.1} ∧ z.2 ∈ rest N p := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  have hk := bridge_key hz
  exact ⟨ha,Article169.A80N01.hit_anchor hk ha hd,(Article169.A79N01.cofactor hk ha hd).1⟩

private theorem to_rest (hz : z ∈ bridge N) (hp : p ∈ A79N01.marked N 4 z) :
    secondary N p ≤ ∑ q ∈ (rest N p).erase z.2, R70A04.price N (z.1,q) := by
  obtain ⟨ha,hr,_⟩ := support hz hp
  let S := (elsewhere N).filter fun y ↦ p ∈ A79N01.retained N y
  have h (y : ℕ × ℕ) (hy : y ∈ S) : y.1 = z.1 ∧ y.2 ∈ (rest N p).erase z.2 := by
    obtain ⟨he,hm⟩ := mem_filter.mp hy
    have hk := A79N01.outer_sub N (mem_sdiff.mp he).1
    have hd := (mem_filter.mp hm).2.1
    have heq : y.1 = z.1 := singleton_inj.mp ((Article169.A80N01.hit_anchor hk ha hd).symm.trans hr)
    refine ⟨heq,mem_erase.mpr ⟨fun hq ↦ ?_,(Article169.A79N01.cofactor hk ha hd).1⟩⟩
    exact away he ((Prod.ext heq hq).symm ▸ hz)
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) :=
    fun x hx y hy he ↦ Prod.ext ((h x hx).1.trans (h y hy).1.symm) he
  have hsub : S.image Prod.snd ⊆ (rest N p).erase z.2 := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (h x hx).2
  rw [secondary,← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ ?_))
  · rw [sum_image hinj]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← (h x hx).1]
  exact div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

/-- One bridge incidence suffices to pay all secondary marks of the same
four-factor complement. This holds even if another side is below 0.2945. -/
theorem bridge_row (hz : z ∈ bridge N) (hp : p ∈ A79N01.marked N 4 z) :
    secondary N p ≤ Panel74.residue N z + R70A04.surplus N p := by
  obtain ⟨ha,hr,hl⟩ := support hz hp
  have hf := (BP18.mem_active.mp ha).1
  have hcount : ((rest N p).erase z.2).card = 2 := by
    rw [card_erase_of_mem hl,BP01.rest_card ha]
  have hsum := (BP18.sides hf).2
  rw [BN19.anchorSum,hr,sum_singleton,← sum_erase_add _ _ hl] at hsum
  have hh := (BM19.start_size (show z.1 ∈ start N p by simp [hr])).1
  unfold ordinary at hh
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith
  have he (q : ℕ) (_ : q ∈ (rest N p).erase z.2) :
      R70A04.share N q ≤ 589/1500 - V04.size N q +
        max 0 (R66A12.high N q - 0.2945/3) := by
    have h1 : V04.size N q - 0.2945 ≤ R66A12.high N q := le_max_right _ _
    have h2 := le_max_right (0:ℝ) (R66A12.high N q - 0.2945/3)
    have h3 := le_max_left (0:ℝ) (R66A12.high N q - 0.2945/3)
    exact max_le (by linarith only [h1,h2]) (by linarith only [h1,h3])
  have hs : (∑ q ∈ (rest N p).erase z.2, max 0 (R66A12.high N q - 0.2945/3)) ≤
      ∑ q ∈ rest N p, max 0 (R66A12.high N q - 0.2945/3) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ le_max_left _ _)
  have hz' := (bridge_data hz).2.2
  have hlower : (V04.size N z.1 + V04.size N z.2 - 161/750) /
      (0.178 + V04.size N z.1) ≤ Panel74.residue N z := by
    refine le_max_of_le_right ?_
    unfold R70A01.fee BN11.price Base57.pay Base57.y R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hz']),
      max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),
      max_eq_right (show (0:ℝ) ≤ 0.2945 - V04.size N z.2 by linarith only [hz']),← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine (to_rest hz hp).trans (le_trans ?_ (add_le_add hlower le_rfl))
  unfold R70A04.price R70A04.surplus R66A11.cap
  simp only [hr,sum_singleton,← sum_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hcount]
  norm_num
  linarith only [hs,hsum]
#print axioms bridge_row

private theorem touch_sub (N : ℕ) : touched N ⊆ active N 4 \ hardRows N := by
  intro p hp
  obtain ⟨hb,hh⟩ := mem_sdiff.mp hp
  obtain ⟨_,_,hm⟩ := mem_biUnion.mp hb
  exact mem_sdiff.mpr ⟨(mem_filter.mp hm).1,hh⟩

def untouchedRows (N : ℕ) := (active N 4 \ hardRows N) \ touched N

def bridgeRest (N : ℕ) := ∑ z ∈ bridge N, Panel74.residue N z *
  (Anchor57.actual N z - BP03.orderedActual N z -
    (((marked N 4 z \ hardRows N).card):ℝ))

theorem bridgeRest_nn (N : ℕ) : 0 ≤ bridgeRest N :=
  sum_nonneg fun _ hz ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    (le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (Article169.A79N01.misses (bridge_key hz))))

theorem pay_bridge (N : ℕ) :
    (∑ p ∈ touched N, secondary N p) + bridgeRest N +
      (∑ p ∈ untouchedRows N, R70A04.surplus N p) ≤
    untouched N + B76N08.missed N + A77N08.missed N 0.22808 := by
  let f (p : ℕ) (z : ℕ × ℕ) := if p ∈ marked N 4 z then Panel74.residue N z else 0
  have h : (∑ p ∈ touched N, secondary N p) ≤ ∑ p ∈ touched N,
      (R70A04.surplus N p + ∑ z ∈ bridge N, f p z) := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
    have hf := single_le_sum (f := f p)
      (fun _ _ ↦ ite_nonneg (le_max_left _ _) (le_refl _)) hz
    rw [show f p z = Panel74.residue N z from ite_eq_left hm] at hf
    exact (bridge_row hz hm).trans ((add_le_add hf le_rfl).trans_eq (add_comm _ _))
  rw [sum_add_distrib,sum_comm] at h
  have hd : Disjoint (B76N08.strip N) (A77N08.strip N 0.22808) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  have he : bridgeRest N + (∑ z ∈ bridge N, ∑ p ∈ touched N, f p z) =
      B76N08.missed N + A77N08.missed N 0.22808 := by
    rw [B76N08.missed,A77N08.missed,← sum_union hd,bridgeRest,← sum_add_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    have eq : ((touched N).filter fun p ↦ p ∈ marked N 4 z) =
        marked N 4 z \ hardRows N := by
      ext p
      exact ⟨fun hp ↦ mem_sdiff.mpr ⟨(mem_filter.mp hp).2,
          (mem_sdiff.mp (mem_filter.mp hp).1).2⟩,
        fun hp ↦ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr
          ⟨z,hz,(mem_sdiff.mp hp).1⟩,(mem_sdiff.mp hp).2⟩,(mem_sdiff.mp hp).1⟩⟩
    unfold f
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    ring
  rw [untouchedRows,sum_sdiff_eq_sub (touch_sub N),A80N01.untouched]
  linarith only [he,h]

#print axioms pay_bridge

def unpaid (N : ℕ) := active N 3 ∪ untouchedRows N

private theorem sub_rows (_hz : z ∈ elsewhere N) :
    retained N z \ hardRows N ⊆ multi N ∪ touched N ∪ unpaid N := by
  intro p hp
  obtain ⟨hr,hh⟩ := mem_sdiff.mp hp
  rcases (mem_filter.mp hr).2.2 with h|h
  · rcases mem_union.mp h with ha|ha
    · exact mem_union_right _ (mem_union_left _ ha)
    by_cases ht : p ∈ touched N
    · exact mem_union_left _ (mem_union_right _ ht)
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hh⟩,ht⟩))
  exact mem_union_left _ (mem_union_left _ h.1)

def base (N : ℕ) := ∑ z ∈ elsewhere N,
  R70A04.price N z * ((retained N z \ hardRows N).card:ℝ)

private theorem price_nn (hz : z ∈ elsewhere N) : 0 ≤ R70A04.price N z :=
  (mem_filter.mp (below hz)).2.le

theorem regroup (N : ℕ) :
    base N ≤ (∑ p ∈ multi N, secondary N p) + (∑ p ∈ touched N, secondary N p) +
      (∑ p ∈ unpaid N, secondary N p) := by
  let f (z : ℕ × ℕ) (p : ℕ) := if p ∈ retained N z then R70A04.price N z else 0
  have h (z : ℕ × ℕ) (hz : z ∈ elsewhere N) (p : ℕ) : 0 ≤ f z p :=
    ite_nonneg (price_nn hz) le_rfl
  have hs (z : ℕ × ℕ) (hz : z ∈ elsewhere N) (s t : Finset ℕ) :
      (∑ p ∈ s ∪ t, f z p) ≤ (∑ p ∈ s, f z p) + ∑ p ∈ t, f z p := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ h z hz p)
  unfold base A80N01.secondary
  rw [sum_comm (s := multi N),sum_comm (s := touched N),sum_comm (s := unpaid N),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  have hh := sum_le_sum_of_subset_of_nonneg (sub_rows hz) (f := f z) (fun p _ _ ↦ h z hz p)
  refine le_trans ?_ (hh.trans ((hs z hz _ _).trans (add_le_add (hs z hz _ _) le_rfl)))
  rw [sum_congr rfl (g := fun _ ↦ R70A04.price N z)
    (fun p hp ↦ show f z p = _ from ite_eq_left (mem_sdiff.mp hp).1),sum_const,nsmul_eq_mul,mul_comm]

#print axioms regroup

def singles (N : ℕ) := (∑ p ∈ active N 3, secondary N p) +
  ∑ p ∈ untouchedRows N, (secondary N p - R70A04.surplus N p)

private theorem rank4 (hp : p ∈ untouchedRows N) : p ∈ active N 4 :=
  (mem_sdiff.mp (mem_sdiff.mp hp).1).1

theorem disjoint (N : ℕ) : Disjoint (active N 3) (untouchedRows N) := by
  refine disjoint_left.mpr fun p h h' ↦ ?_
  have e := (mem_filter.mp (rank4 h')).2
  rw [(mem_filter.mp h).2] at e
  exact (by decide : (3:ℕ) ≠ 4) e

/-- Apart from the ordered tail only single-anchor rows remain.
The two-anchor term enters with a negative sign. -/
def tail (N : ℕ) := singles N +
    (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) -
    0.13074 * ((Side75A15.collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - bridgeRest N - 0.319208 * two N -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N -
    A78N16.saved N - A78N03.credit N 0.22808

/-- Unused part of the first incidence allocation. -/
def unspent (N : ℕ) := A78N16.rebate N + 2.222376 * Base58.triples N -
  ((∑ p ∈ multi N, secondary N p) + 0.319208 * two N)

theorem unspent_nn (hn : threshold ≤ N) : 0 ≤ unspent N :=
  sub_nonneg.mpr (all_multi hn)

theorem outside_bound (N : ℕ) :
    outside N - untouched N + A79N01.insideGain N + unspent N ≤ tail N + 2.222376 * Base58.triples N := by
  have h := regroup N
  rw [unpaid,sum_union (disjoint N)] at h
  unfold base at h
  unfold A80N01.outside tail singles Window78.shortCredit
  rw [sum_sub_distrib]
  unfold unspent
  linarith only [h,pay_bridge N]

theorem outside_numeric (hn : threshold ≤ N) (he : Even N) :
    outside N - untouched N + A79N01.insideGain N ≤ tail N +
      0.0461340268355308368 * H N + 2.22237600000002222376 * A79N16.fee N 3 := by
  linarith only [outside_bound N,unspent_nn hn,A80N16.upper000 hn he]

#print axioms outside_numeric

open private Article169.A80N01.settle from A80N01

def blockNet (N : ℕ) := (∑ z ∈ A79N01.block N, R70A04.price N z *
    ((retained N z).card:ℝ)) - A80N01.offRank N - 0.14758785 * A80N01.repeats N

theorem shortNet_bound (hn : threshold ≤ N) :
    Window78.shortNet N + unspent N ≤ tail N + blockNet N + A79N01.outsideGain N +
      2.222376 * Base58.triples N := by
  have he := A80N01.eliminate hn
  rw [A79N01.gain_split,A80N01.balance] at he
  unfold blockNet
  rw [A79N01.block_exact hn]
  linarith only [he,outside_bound N,Article169.A80N01.settle hn]

open A80N08 (tripleReturn shortReturn)
open private Article169.A80N08.payment Article169.A80N08.short_budget
  Article169.A80N08.restore_shared Article169.A80N08.translate
  Article169.A80N08.apply_price from A80N08

/-- The second branch of Close80.shortCost, before taking the minimum. -/
def near (N : ℕ) := A80N08.residual N 0.228218 + 4.00000000000004 * totalErr N -
    A79N16.fee N 1 - A79N16.fee N 2 - A80N08.unused N - shortReturn N +
    0.00185478794165 * H N

/-- Triple discrepancies are paid on the same slice as the three positive
triple counts. 0.777624 of the measured triple return is still available. -/
def cost (N : ℕ) := tail N + blockNet N + 4.00000000000004 * totalErr N -
    A79N16.fee N 1 - A79N16.fee N 2 - A80N08.unused N -
    A80N08.balance N - A80N08.recover N - A80N08.excess N 0.228218 -
    (1 - A77N08.jointFee 0.228218) * A79N08.err N 0.216 0.228218 -
    A79N08.bill N 0.22808 0.228218 -
    0.777624 * tripleReturn N - 2.22237600000002222376 * A79N16.fee N 3 +
    1.222376 * (A78N16.saved N / 1.3858) +
    0.01666750274558084664 * (H N + 0.99999999999 * (H N / Real.log N)) +
    0.00185478794165 * H N

theorem near_le (hn : threshold ≤ N) :
    near N + unspent N ≤ cost N + A79N01.outsideGain N := by
  have hs := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.22808)
    (by norm_num : (0.22808:ℝ) ≤ 0.228218)
  rw [A79N08.net_short hn,A80N08.net_eq hn (by norm_num)] at hs
  have h := shortNet_bound hn
  unfold Window78.shortNet at h
  unfold near A80N08.residual cost A80N08.shortReturn A80N08.tripleReturn
  linarith only [h,hs]

theorem shortCost (hn : threshold ≤ N) :
    Close80.shortCost N + unspent N ≤ cost N + A79N01.outsideGain N :=
  le_trans (add_le_add (min_le_right _ (near N)) le_rfl) (near_le hn)

#print axioms shortCost

/-! A second pass through the incidence argument. Instead of paying the
low part from a fixed rebate, first remove the price of each retained
multi-anchor hit. The original side payments alone remain in the budget. -/
section Refined
open A77N16 (incidence incidence_eq mixed gap)
open BQ16 (countAt)
open Base60 (b off)
open private Article169.B76N16.fee Article169.B76N16.paid Article169.B76N16.Y
  Article169.B76N16.js Article169.B76N16.limits from B76N16
open private Article169.A77N16.margin Article169.A77N16.w_max from A77N16
open private Article169.A76N16.choose_cap Article169.A76N16.pair11
  Article169.A76N16.kept11 from A76N16
local notation "Y" => Article169.B76N16.Y
local notation "sideFee" => Article169.B76N16.fee

private def spend (N p : ℕ) :=
  ∑ r ∈ start N p, ∑ q ∈ sideSet N p, sideFee N r q

private theorem spend_lower (N p : ℕ) :
    ((start N p).card:ℝ) * (0.2945*(sideSet N p).card - Y N p) ≤
      0.283 * spend N p := by
  have hy := sum_le_sum (s := sideSet N p) fun r hr ↦ (Article169.B76N16.limits hr).2.le
  rw [sum_const,nsmul_eq_mul] at hy
  change Y N p ≤ _ at hy
  let f := 0.2945*(sideSet N p).card - Y N p
  have h0 : 0 ≤ f := by
    unfold f
    linarith only [hy,Nat.cast_nonneg (α:=ℝ) (sideSet N p).card]
  have he (r : ℕ) : (∑ q ∈ sideSet N p, sideFee N r q) = f / (0.178 + V04.size N r) := by
    unfold f Article169.B76N16.Y Article169.B76N16.fee
    rw [← sum_div,mul_comm (0.2945:ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine congrArg (fun y : ℝ ↦ y / (0.178 + V04.size N r)) (sum_congr rfl fun q hq ↦ ?_)
    unfold Base57.pay Base57.y
    exact max_eq_right (by linarith only [(Article169.B76N16.limits hq).2])
  unfold spend
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨hl,hu⟩ := BM19.start_size hr
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hl]
  rw [he]
  have h := mul_le_mul_of_nonneg_right (by linarith only [hu] :
    0.178 + V04.size N r ≤ 0.283) (div_nonneg h0 hd.le)
  rw [mul_div_cancel₀ _ hd.ne'] at h
  exact h

def tripleHits (N p : ℕ) : ℝ :=
  if (start N p).card = 3 then (sideSet N p).card else 0

def three (N : ℕ) := ∑ p ∈ multi N, tripleHits N p

private def ask (k j v w u z : ℕ) (g : ℝ) :=
  (k.choose 2:ℝ) * (0.6186 * ((9773/16224)*((j:ℝ)-w-u-z) +
    (149150587/23862800000)*v + 0.38*g) + 0.565 *
      ((2999/5094)*w + (2891/5094)*u + (2711/5094)*z)) +
    0.00003*k*((v.choose 2):ℝ)

private theorem prices {k j v w u z : ℕ} {y g : ℝ} (hk : 2 ≤ k)
    (hc : v+w+u+z ≤ j) (hb : 100*k+120*j ≤ 1148) (hg : 0 ≤ g)
    (hu : g ≤ 0.0295*j - 0.015*v)
    (hy : y + g ≤ 0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z) :
    0.283 * ask k j v w u z g ≤ (k.choose 2:ℝ) * (2/3*(0.2945*j-y)) ∧
    0.283 * ask k j v w u z g ≤ (k.choose 2:ℝ) * (0.109*j) := by
  have h0 := Nat.cast_nonneg (α:=ℝ) v
  have h3 := Nat.cast_nonneg (α:=ℝ) w
  have h4 := Nat.cast_nonneg (α:=ℝ) u
  have h5 := Nat.cast_nonneg (α:=ℝ) z
  have h2 : (v:ℝ)+w+u+z ≤ j := by exact_mod_cast hc
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  have hh : (k:ℝ) ≤ 2 * (k.choose 2:ℝ) := by
    have hk' : k ≤ 11 := by omega
    interval_cases k <;> norm_num [Nat.choose]
  have hh' := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (v.choose 2))
  have hnn := Nat.cast_nonneg (α:=ℝ) (k.choose 2)
  let f := 0.6186 * ((9773/16224)*((j:ℝ)-w-u-z) +
    (149150587/23862800000)*v + 0.38*g) + 0.565 *
      ((2999/5094)*w + (2891/5094)*u + (2711/5094)*z) + 0.00006*(v.choose 2:ℝ)
  have h1 : 0.283*f ≤ 2/3*(0.2945*j-y) := by
    unfold f
    linarith only [h0,h3,h4,h5,h2,ht,hy,hg]
  have hl : 0.283*f ≤ 0.109*j := by
    unfold f
    linarith only [h0,h3,h4,h5,h2,ht,hu]
  have h : 0.283 * ask k j v w u z g ≤ (k.choose 2:ℝ) * (0.283*f) := by
    unfold ask f
    linarith only [hh']
  exact ⟨h.trans (mul_le_mul_of_nonneg_left h1 hnn),h.trans (mul_le_mul_of_nonneg_left hl hnn)⟩

private theorem tariff2 {k j : ℕ} {q y s : ℝ}
    (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148) (hz : y ≤ 0.16675*j)
    (h1 : 0.283*q ≤ (k.choose 2:ℝ) * (2/3*(0.2945*j-y)))
    (h2 : 0.283*q ≤ (k.choose 2:ℝ) * (0.109*j))
    (hs : (k:ℝ)*(0.2945*j-y) ≤ 0.283*s) :
    q + 3*(k.choose 3:ℝ) - 4*(k.choose 4:ℝ) - k*((k:ℝ)-2) +
      0.60188*(if k = 2 then (j:ℝ) else 0) +
      0.45141*(if k = 3 then (j:ℝ) else 0) ≤ s := by
  have hj := Nat.cast_nonneg (α:=ℝ) j
  by_cases hx : k ≤ 4
  · interval_cases k <;> norm_num [Nat.choose] at h1 hs ⊢ <;>
      linarith only [h1,hz,hj,hs]
  have h5 : 5 ≤ k := by omega
  have hu : k ≤ 11 := by omega
  have hd : (j:ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
  interval_cases k <;> norm_num [Nat.choose] at h1 h2 hs ⊢ <;>
    linarith only [h1,h2,hs,hd,hj]

theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (hk : 2 ≤ (start N p).card) :
    ask (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3)
      (countAt N p 4) (countAt N p 5) (gap N p) +
      3*((start N p).card.choose 3:ℝ) - 4*((start N p).card.choose 4:ℝ) -
      (start N p).card*(((start N p).card:ℝ)-2) +
      0.60188 * pairHits N p + 0.45141 * tripleHits N p ≤ spend N p := by
  obtain ⟨hb,_,_⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤
      (sideSet N p).card := by rw [Article169.B76N16.js hp]; omega
  obtain ⟨hg,hu⟩ := A77N16.gap_bounds hp
  obtain ⟨h1,h2⟩ := prices hk hc hb hg hu (Article169.A77N16.margin hp)
  have hy := sum_le_sum (s := sideSet N p) fun r hr ↦ (Article169.B76N16.limits hr).2.le
  rw [sum_const,nsmul_eq_mul] at hy
  change Y N p ≤ _ at hy
  exact tariff2 hk hb (by linarith only [hy]) h1 h2 (spend_lower N p)

#print axioms cover

open private Article169.A79N01.separate from A79N01
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.item from Incidence75
open private Article169.R70A15.budget from R70A15
open A79N01 (lowRow gain)
open Side75A15 (collisions)
open Duo55
local notation "item" => Article169.Incidence75.item
local notation "pair11" => Article169.A76N16.pair11

private theorem low_paid (hp : p ∈ multi N) : secondary N p ≤ lowRow N p := by
  have hs : elsewhere N ⊆ keys N := fun _ h ↦ below h
  have hh (z : ℕ × ℕ) (hz : z ∈ keys N) : 0 ≤ A79N01.part N p z :=
    ite_nonneg (A79N01.reserve_bounds p hz).1 le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun z hz _ ↦ hh z hz))
  refine sum_le_sum fun z hz ↦ ?_
  by_cases hm : p ∈ retained N z
  · have hu := (A79N01.multi_only (below hz) hm (inactive hp)).2.2
    rw [ite_eq_left hm,A79N01.part,ite_eq_left (mem_filter.mp hm).2.1,A79N01.reserve,
      ite_eq_right (mem_sdiff.mp hp).2,ite_eq_left ⟨(mem_sdiff.mp hp).1,hu⟩]
  rw [ite_eq_right hm]
  exact hh z (below hz)

/-- The charge on the multiple rows has no remaining panel price. -/
private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    0.6186 * incidence N p + (0.565*2999/5094) * item N p 3 +
      (0.565*2891/5094) * item N p 4 + (0.565*2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      0.60188 * pairHits N p + 0.45141 * tripleHits N p ≤ Recovery67.extra N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [Article169.B76N16.js hv,ask,spend] at hr
    push_cast at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h]
  have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
  have hz : (start N p).card = 0 := by omega
  norm_num [hz,Nat.choose,pairHits,tripleHits]
  exact Recovery67.nonnegative hn hc

def reprice (N : ℕ) := (∑ p ∈ multi N, secondary N p) + 0.60188 * two N +
  0.45141 * three N - A78N16.rebate N

theorem aggregate (hn : threshold ≤ N) :
    0.6186 * (mixed N - 1210 * (H N / 10^150)) +
      (0.565*2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (0.565*2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (0.565*2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + A78N16.rebate N + reprice N ≤
      Finish67.spill N + Panel74.unused N - gain N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.A79N01.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have ha := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦ low_paid hp
  unfold reprice two three multi
  have hs' := A76N16.single_refund hn
  unfold R70A15.outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hp,hv,ha,P13.hpos (above hn),Article169.A76N16.kept11 hn,hs']

#print axioms aggregate

open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.loss_nn from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A76N13.family from A76N13
open A79N16 (orient debit)
open private Article169.R71A12.family from R71A12

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60404168264932234 * H N + 0.61153696438485576 * (H N / log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N + gain N + reprice N <
      ((Band59.short N).card:ℝ) := by
  have ha := A79N16.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,aggregate hn,Article169.A77N16.loss_nn N (Article169.R71A12.family N),Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,A79N16.priced hn he,P13.hpos (above hn),hq]

/-- The new cost has no positive incidence term for multiple anchors. The
total deduction for k=2 is 0.60188 per side, including the 0.319208 in tail.
A three-anchor row gives 0.45141 per side. -/
def tightCost (N : ℕ) := tail N + blockNet N + 4.00000000000004 * totalErr N -
    A79N16.fee N 1 - A79N16.fee N 2 - A80N08.unused N -
    A80N08.balance N - A80N08.recover N - A80N08.excess N 0.228218 -
    (1 - A77N08.jointFee 0.228218) * A79N08.err N 0.216 0.228218 -
    A79N08.bill N 0.22808 0.228218 -
    3 * tripleReturn N -
    (A78N16.saved N / 1.3858) + 0.003413468 * (H N + H N / Real.log N) +
    0.00185478794165 * H N - 0.282672 * two N - 0.45141 * three N

theorem improvement (N : ℕ) : tightCost N +
    2.222376 * Base58.triples N + 0.282672 * two N + 0.45141 * three N = cost N +
      0.003413468 * (H N + H N / Real.log N) := by
  unfold tightCost cost A80N08.tripleReturn
  ring

private theorem tight_eq (N : ℕ) : tightCost N + unspent N + reprice N = cost N + 0.003413468 * (H N + H N / Real.log N) := by
  unfold unspent reprice
  linarith only [improvement N]

/-- Compare the allocations on the same even integer. Only the
third-order error enters the numerical comparison. -/
theorem saving (hn : threshold ≤ N) (he : Even N) :
    tightCost N + 0.0132540347454 * (H N + H N / Real.log N) +
      0.282672 * two N + 0.45141 * three N ≤
    cost N + 2.22237600000002222376 * A79N16.fee N 3 := by
  have h := A80N08.tripleReturn_nn hn he
  unfold A80N08.tripleReturn at h
  have hp := P13.hpos (above hn)
  linarith only [improvement N,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    div_nonneg (A78N16.saved_nonneg N) (by norm_num : (0:ℝ) ≤ 1.3858)]

theorem shortCost_repriced (hn : threshold ≤ N) :
    Close80.shortCost N + 0.003413468 * (H N + H N / Real.log N) ≤
      tightCost N + A79N01.outsideGain N + reprice N := by
  linarith only [shortCost hn,tight_eq N]

#print axioms shortCost_repriced
#print axioms improvement
#print axioms saving

private theorem short_repriced (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - Window78.shortNet N + A80N08.shortGain N +
      A79N01.gain N + reprice N - 0.003413468 * (H N + H N / Real.log N) < ((Band59.short N).card:ℝ) := by
  have h := Article169.A80N08.payment hn he 0.22808 0.165104694662
  rw [A79N08.net_short hn] at h
  unfold Window78.shortNet Window78.shortCredit A80N08.shortGain A80N08.shortReturn
    A80N08.tripleReturn A78N16.saved
  simp only [Article169.A80N08.restore_shared]
  linarith only [raw hn he,h,Article169.A80N08.short_budget N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem short_best (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      tightCost N + A79N01.insideGain N < ((Band59.short N).card:ℝ) := by
  have h := short_repriced hn he
  unfold Window78.shortNet A80N08.shortGain at h
  rw [A79N01.gain_split] at h
  have hx := Article169.A80N08.translate N 0.22808 0.228218 0.165104694662 0.167060164948
  rw [A79N08.net_short hn,A80N08.net_eq hn (by norm_num :
    (0.216:ℝ) ≤ 0.228218 ∧ (0.228218:ℝ) ≤ 0.2945)] at hx
  have hl := near_le hn
  unfold near A80N08.residual at hl
  linarith only [h,hx,hl,tight_eq N,Article169.A80N08.apply_price hn he (by norm_num)
    (by norm_num) (A80N08.bill_near hn he)]

theorem count_best (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      tightCost N + A79N01.insideGain N < (D b170 N:ℝ) :=
  (short_best hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))

#print axioms short_best
#print axioms count_best

theorem target (hn : threshold ≤ N) (he : Even N)
    (h : tightCost N ≤ Close80.shortLimit N + A79N01.insideGain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Close80.shortLimit at h
  linarith only [h,count_best hn he]

#print axioms target
end Refined
end Article169.A81N01
