import Close79
import A79N01
import A79N03
import A77N17

/-! A single isolated-anchor count for the high ordered window and the
four adjacent strips. A fourth-rank row with an early side cannot also
become an isolated triple. Its largest factor pays the marked low side. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A80N03
open Finset Sift Charge55 Anchor57 Base59 R70A01 Panel74
open A79N01 (keys inactive retained marked saved)
open A79N03 (occupied unoccupied)
open private Article169.A79N01.factors Article169.A79N01.divisor
  Article169.A79N01.cofactor from A79N01
open private Article169.BP03.shape from Route59.P03
variable {N p r q i : ℕ} {x : ℕ × ℕ}

def band (N : ℕ) := (panel N).filter fun x =>
  0.16675 ≤ V04.size N x.2 ∧ V04.size N x.2 < 0.22808

theorem band_sub (N : ℕ) : band N ⊆ keys N := by
  intro x hx
  obtain ⟨ha,_,hu⟩ := mem_filter.mp hx
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have h := (BM19.band_size hr).1
  unfold ordinary at h
  have hpos : 0 < R70A04.price N x := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith only [hu])]
    exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨hp,hd,hl,by linarith only [hu]⟩⟩,hne⟩,hpos⟩

private theorem upper (hx : x ∈ band N) : R70A04.price N x ≤ 0.3704 := by
  have hl := (BM19.band_size (Article169.A79N01.factors (band_sub N hx)).1).1
  unfold ordinary at hl
  have h0 : 0 ≤ R66A12.high N x.2 := le_max_left _ _
  rw [R70A04.price,div_le_iff₀ (by linarith only [hl]),R70A04.share]
  exact max_le (by linarith only [hl]) (by linarith only [hl,h0])

def hits (N p : ℕ) := (band N).filter fun x => modulus {x.1,x.2} ∣ N-p

private theorem anchor (hp : p ∈ active N 4) (hr : start N p = {r}) (hx : x ∈ hits N p) :
    x.1 = r ∧ x.2 ∈ BP18.low N p := by
  obtain ⟨hb,hd⟩ := mem_filter.mp hx
  have hk := band_sub N hb
  have hm : x.1 ∈ start N p := mem_filter.mpr
    ⟨(Article169.A79N01.factors hk).1,dvd_trans (dvd_mul_right _ _)
      (Article169.A79N01.divisor hk hd)⟩
  rw [hr,mem_singleton] at hm
  exact ⟨hm,mem_filter.mpr ⟨(Article169.A79N01.cofactor hk hp hd).1,
    by linarith only [(mem_filter.mp hb).2.2]⟩⟩

private theorem unclaimed (hp : p ∈ active N 4) (hb : Base60.b N p = 0) :
    p ∈ unoccupied N := by
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,(BP01.active_data hp).2.2,hb⟩,?_⟩
  intro h
  obtain ⟨x,hx,ho⟩ := mem_biUnion.mp h
  have he := (Article169.BP03.shape (mem_filter.mp (mem_filter.mp hx).1).1 ho).1
  have ht := (mem_filter.mp hp).2
  rw [he] at ht
  simp at ht

/-- Two different small sides force a third above 0.5324 in logarithmic
size, so 71 percent of the clipped surplus pays the entire middle mark. -/
theorem large_side (hn : threshold ≤ N) (hp : p ∈ active N 4)
    (hr : start N p = {r}) (hx : x ∈ hits N p) (hq : q ∈ Base60.off N p) :
    ∃ u ∈ rest N p, 0.53241994 < V04.size N u ∧
      R70A04.price N x ≤ 0.71 * R70A04.surplus N p := by
  have hf := (BP18.mem_active.mp hp).1
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have lo := BQ03.off_size hq
  have hq' : q ∈ BP18.low N p := mem_filter.mpr
    ⟨BQ03.off_subset_rest hv hq,by linarith only [lo]⟩
  obtain ⟨ha,hs⟩ := anchor hp hr hx
  obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
  have ne : q ≠ x.2 := by intro e; rw [e] at lo; linarith only [hl,lo]
  have eq : BP18.low N p = {q,x.2} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hq' (singleton_subset_iff.mpr hs))
      (by rw [card_pair ne]; exact BP18.at_most_two hn hf)
  obtain ⟨u,he⟩ := card_eq_one.mp (show (BP18.high N p).card = 1 by
    rw [BP18.high_card hf,eq,card_pair ne])
  have hm : u ∈ rest N p := (mem_sdiff.mp (show u ∈ BP18.high N p by simp [he])).1
  have h := BP18.budget hf
  rw [BP18.highSum,he,sum_singleton,BN19.anchorSum,hr,sum_singleton,BP18.lowSum,
    eq,sum_pair ne] at h
  have hcut := Band59.cut hn (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  obtain ⟨h1,h2⟩ := BM19.start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at h1
  have h3 : 0.53241994 < V04.size N u := by linarith only [h,hcut,lo,hu,h2]
  refine ⟨u,hm,h3,?_⟩
  have hs' := single_le_sum (f := fun v ↦ max 0 (R66A12.high N v - 0.2945 / 3))
    (fun _ _ ↦ le_max_left _ _) hm
  have hi : V04.size N u - 0.2945 ≤ R66A12.high N u := le_max_right _ _
  have hi' := le_max_right (0:ℝ) (R66A12.high N u - 0.2945/3)
  have hn1 : 0 ≤ R66A12.high N x.2 := le_max_left _ _
  rw [R70A04.price,ha,R70A04.surplus,R66A11.cap,hr,sum_singleton,← mul_div_assoc,
    div_le_div_iff_of_pos_right (by linarith only [h1]),R70A04.share]
  exact max_le (by linarith only [hs',hi,hi',h,lo,h2,hu])
    (by linarith only [hs',hi,hi',h,lo,h2,hu,hn1])

theorem four_row (hn : threshold ≤ N) (hp : p ∈ active N 4) :
    (∑ x ∈ hits N p, R70A04.price N x) ≤
      (if p ∈ unoccupied N then (0.7408:ℝ) else 0) + 0.71 * R70A04.surplus N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have ht := BP18.at_most_two hn (BP18.mem_active.mp hp).1
  have hf : Set.InjOn Prod.snd (↑(hits N p) : Set (ℕ × ℕ)) :=
    fun x hx y hy he => Prod.ext ((anchor hp hr hx).1.trans (anchor hp hr hy).1.symm) he
  have hs : (hits N p).image Prod.snd ⊆ BP18.low N p := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (anchor hp hr hx).2
  have hsp := R70A04.surplus_pos hp
  by_cases hb : Base60.b N p = 0
  · rw [ite_eq_left (unclaimed hp hb)]
    have hc := (card_le_card hs).trans ht
    rw [card_image_of_injOn hf] at hc
    have h := sum_le_sum (s := hits N p) fun _ hx => upper (mem_filter.mp hx).1
    rw [sum_const,nsmul_eq_mul] at h
    have h2 : ((hits N p).card : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith only [hsp,h,h2]
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  rw [BQ01.card hv] at hb
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  have hi : q ∈ BP18.low N p := mem_filter.mpr
    ⟨BQ03.off_subset_rest hv hq,by linarith only [BQ03.off_size hq]⟩
  have ne : q ∉ (hits N p).image Prod.snd := by
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    linarith only [BQ03.off_size hq,(mem_filter.mp (mem_filter.mp hx).1).2.1]
  have hc := (card_le_card (insert_subset hi hs)).trans ht
  rw [card_insert_of_notMem ne,card_image_of_injOn hf] at hc
  have h := sum_le_sum (s := hits N p) fun _ hx => (large_side hn hp hr hx hq).choose_spec.2.2
  rw [sum_const,nsmul_eq_mul] at h
  have h1 : ((hits N p).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (hits N p).card ≤ 1)
  have h2 := mul_le_of_le_one_left (show 0 ≤ 0.71 * R70A04.surplus N p by positivity) h1
  split <;> linarith only [h,h2]

#print axioms large_side
#print axioms four_row

def four (N : ℕ) := ∑ x ∈ band N, R70A04.price N x * ((marked N 4 x).card:ℝ)
def returned (N : ℕ) := ∑ x ∈ band N, ∑ p ∈ inactive N, saved N p x
def unusedGain (N : ℕ) := A79N01.gain N - returned N

theorem unusedGain_nn (N : ℕ) : 0 ≤ unusedGain N := by
  rw [unusedGain,sub_nonneg,A79N01.gain,sum_comm]
  exact sum_le_sum_of_subset_of_nonneg (band_sub N) fun _ hx _ =>
    sum_nonneg fun p _ => A79N01.saved_nonneg p hx

theorem four_bound (hn : threshold ≤ N) :
    four N ≤ 0.7408 * ((unoccupied N).card:ℝ) + 0.71 * Panel74.surplus N := by
  have h := sum_le_sum (s := active N 4) (fun _ hp => four_row hn hp)
  simp only [hits,sum_filter,sum_add_distrib,← mul_sum] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add ?_ le_rfl))
  · unfold four
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card fun _ hp => (mem_filter.mp hp).2)) (by norm_num)

open A79N08 (slice split_sum)
def bill (N : ℕ) (a b : ℝ) := ∑ x ∈ slice N a b,
  (R70A04.price N x + residue N x) * Anchor57.actual N x

private theorem missed (N : ℕ) :
    (∑ x ∈ band N, residue N x * (Anchor57.actual N x - BP03.orderedActual N x)) =
      A79N03.previous N := by
  have h : A76N11.strip N true = slice N 0.16675 0.18375 := by
    ext z
    simp [A76N11.strip,A79N08.slice]
  rw [show band N = slice N 0.16675 0.22808 from rfl,
    split_sum (b:=0.216) (by norm_num) (by norm_num),
    split_sum (b:=0.1953125) (by norm_num) (by norm_num),
    split_sum (b:=0.18375) (by norm_num) (by norm_num),
    A79N03.previous,A76N11.missed,h]
  rfl

open private Article169.A79N03.residue_cap from A79N03
private theorem charge_one (hn : threshold ≤ N) (hx : x ∈ band N) :
    (R70A04.price N x + residue N x) * Anchor57.actual N x ≤
      residue N x * (Anchor57.actual N x - BP03.orderedActual N x) +
      BP03.orderedActual N x + (∑ p ∈ inactive N, saved N p x) +
      R70A04.price N x * ((marked N 4 x).card:ℝ) := by
  have hk := band_sub N hx
  have hl := (mem_filter.mp hx).2.1
  have hh := A79N01.key_exact N x
  have hz : (∑ p ∈ single N \ R66A13.both N, A79N01.part N p x) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    simp [A79N01.part,A79N01.high_zero p hl]
  rw [hz,add_zero,A79N01.high_split hn hk hl] at hh
  have hc := (card_union_le (BP03.orderedHits N x ∩ active N 3) (marked N 4 x)).trans
    (Nat.add_le_add (card_le_card (show BP03.orderedHits N x ∩ active N 3 ⊆ BP03.orderedHits N x from inter_subset_left)) le_rfl)
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc) (mem_filter.mp hk).2.le
  rw [Nat.cast_add] at he
  have hcap := mul_le_mul_of_nonneg_right (Article169.A79N03.residue_cap (mem_filter.mp hx).1)
    (show 0 ≤ ((BP03.orderedHits N x).card:ℝ) from Nat.cast_nonneg _)
  unfold BP03.orderedActual
  linarith only [hh,he,hcap]

theorem separated (hn : threshold ≤ N) :
    bill N 0.16675 0.22808 ≤ A79N03.previous N + A79N03.offRegion N + returned N +
      0.7408 * ((unoccupied N).card:ℝ) + 0.71 * Panel74.surplus N := by
  have h := sum_le_sum (s := band N) (fun _ hx => charge_one hn hx)
  simp only [sum_add_distrib] at h
  rw [missed] at h
  have hs : band N ⊆ B76N11.window N \ A79N03.region N := by
    intro x hx
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,by linarith only [hl]⟩,fun hm =>
      (mem_filter.mp hm).2.1 hu⟩
  have ho : (∑ x ∈ band N, BP03.orderedActual N x) ≤ A79N03.offRegion N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _
  change bill N 0.16675 0.22808 ≤ A79N03.previous N + _ + returned N + four N at h
  linarith only [h,ho,four_bound hn]

#print axioms separated

section Short
open Real A79N16
open private Article169.A79N16.panel_strip from A79N16
open private Article169.A79N03.common from A79N03
open private Article169.A77N16.loss_nn Article169.A77N16.loss Article169.A77N16.shared
  Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A76N13.family from A76N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.BP11.rect_sub from Route59.P11
open private Article169.R70A01.low_subset Article169.R70A01.rect_cap from R70A01
open private Article169.A79N16.injective_sieve from A79N16

def before (N : ℕ) := (panel N).filter fun x => V04.size N x.2 < 0.1165
def losses (N : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ x ∈ S, Panel74.residue N x * (Anchor57.actual N x - BP03.orderedActual N x)

theorem losses_nn (N : ℕ) (S : Finset (ℕ × ℕ)) : 0 ≤ losses N S :=
  sum_nonneg fun x _ => mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x)))

private theorem first_actual (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * Anchor57.actual N x) ≤
      0.000244380801652 * H N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  let T := (panel N).filter fun x => V04.size N x.2 < 0.1165
  have sub : T ⊆ Anchor57.pairs N 1 :=
    (Article169.R70A01.low_subset hn).trans (Article169.BP11.rect_sub hn)
  have hw : ∀ x ∈ T, 0 ≤ (1698/41) * Panel74.residue N x ∧
      (1698/41) * Panel74.residue N x ≤ 1 := by
    intro x hx
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    have hc := Article169.R70A01.rect_cap hn (Article169.R70A01.low_subset hn hx)
    linarith only [hc,Panel74.small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have h := Article169.A79N16.injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (Next75A04.mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  linarith only [h,hm]

open private Article169.Side75A01.live Article169.Side75A01.support Article169.Side75A01.point Article169.Side75A01.mass from Side75A01
open Side75A01 (strip) in
private theorem second_actual (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N, Panel74.residue N x * Anchor57.actual N x) ≤
      0.00057433 * H N + (59/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  have hsub : Article169.Side75A01.live N ⊆ Anchor57.pairs N 1 := fun _ hx => (Article169.Side75A01.support hn hx).1
  have hs := Article169.A79N16.injective_sieve hn he hsub
    (fun x => (1698/59) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _), (Article169.Side75A01.point hx).1⟩)
  have eq : (∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * Anchor57.actual N x) =
      ∑ x ∈ strip N, Panel74.residue N x * Anchor57.actual N x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx ho
    have hv : level N x ≤ 161/750 := le_of_not_gt fun h => ho (mem_filter.mpr ⟨hx,h⟩)
    rw [Panel74.zero (mem_filter.mp hx).1 hv,zero_mul]
  rw [← eq]
  have hm := mul_le_mul_of_nonneg_right (Article169.Side75A01.mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

private theorem price_short (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N + A79N03.refund N + losses N (before N) ≤ Reduction74.cost N +
      0.000244380801652 * H N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  have h := Article169.A79N03.common hn
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Reduction74.cost Panel74.tail
  unfold losses before
  simp only [mul_sub,sum_sub_distrib]
  linarith only [h,first_actual hn he]

private theorem raw_paid (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N +
      A79N01.gain N + A79N03.refund N + losses N (before N) <
      ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he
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
  linarith only [ha,A79N01.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he,
    fourth hn he,price_short hn he,P13.hpos (above hn),hq]

open Window78 (shortNet shortCredit)
open Window79 (shortGain)
theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N + shortGain N +
      A79N01.gain N + A79N03.refund N + losses N (before N) <
      ((Band59.short N).card:ℝ) := by
  rw [shortGain,add_max,← max_add_add_right,← max_add_add_right,← max_add_add_right]
  apply max_lt
  · unfold shortNet shortCredit A78N16.saved
    linarith only [raw_paid hn he,Article169.A77N16.exact0 hn he,
      Article169.A77N16.shared_nn N,lower_error hn he,A79N16.strip_price hn he,A79N16.reserve N,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
  unfold shortNet shortCredit A78N16.saved
  linarith only [raw_paid hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,lower_error hn he,A79N08.strip_price hn he,A79N16.budget N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

end Short
#print axioms short

/- A second allocation also eliminates every high base key. In a fourth
rank with an early nonanchor, deduct both its side payment and its unused
price. Without such a mark this row belongs to the unused isolated set. -/
def high (N : ℕ) := (keys N).filter fun x => 0.16675 ≤ V04.size N x.2
def highHits (N p : ℕ) := (high N).filter fun x => modulus {x.1,x.2} ∣ N-p

private theorem all_sides (hp : p ∈ active N 4) (hr : start N p = {r}) :
    (∑ q ∈ rest N p, R70A04.price N (r,q)) +
      (∑ q ∈ rest N p, Base57.pay N q)/(0.178 + V04.size N r) =
      1 + R70A04.surplus N p := by
  have he (q : ℕ) : R70A04.share N q = 589/1500 - V04.size N q - Base57.pay N q +
      max 0 (R66A12.high N q - 0.2945/3) := by
    have h : R66A12.high N q = V04.size N q - 0.2945 + Base57.pay N q := by
      unfold R66A12.high Base57.pay Base57.y
      rcases le_total (V04.size N q) 0.2945 with h|h
      · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
        ring
      rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      ring
    unfold R70A04.share
    rcases le_total (R66A12.high N q) (0.2945/3) with hc|hc
    · rw [max_eq_right (sub_nonneg.mpr hc),max_eq_left (sub_nonpos.mpr hc)]
      linarith only [h]
    rw [max_eq_left (sub_nonpos.mpr hc),max_eq_right (sub_nonneg.mpr hc)]
    linarith only [h]
  have h := BP18.sides (BP18.mem_active.mp hp).1
  rw [BN19.anchorSum,hr,sum_singleton] at h
  have hl := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold ordinary at hl
  have hn : 0 < 0.178 + V04.size N r := by linarith only [hl]
  simp only [R70A04.price,← sum_div,he,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    h.1,h.2,R70A04.surplus,R66A11.cap,hr,sum_singleton]
  field_simp
  ring

open private Article169.Refund74.pair from Refund74
open private Article169.A79N01.misses from A79N01

def earlyKeys (N : ℕ) := (panel N).filter fun x => V04.size N x.2 < 0.1345
def lowRow (N p : ℕ) := ∑ x ∈ earlyKeys N,
  if modulus {x.1,x.2} ∣ N-p then Panel74.residue N x else 0

private theorem key_panel (hk : x ∈ keys N) : x ∈ panel N := by
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hk).1
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  obtain ⟨hp,hnd,hs,hu⟩ := V04.mem_band.mp hq
  have ht := (BM19.band_size hr).2
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr ⟨hp,hnd,hs,by linarith only [hu]⟩⟩,hne⟩,
     by unfold level; linarith only [hu,ht]⟩

theorem joint_row (hp : p ∈ active N 4) :
    (∑ x ∈ highHits N p, R70A04.price N x) ≤ R70A04.surplus N p +
      (if p ∈ unoccupied N then (1:ℝ) else 0) + min (0.087751 * ((Base60.a N p:ℝ) * Base60.b N p)) (lowRow N p) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have ha (x : ℕ × ℕ) (hx : x ∈ highHits N p) : x.1 = r ∧ x.2 ∈ rest N p := by
    obtain ⟨hk,hd⟩ := mem_filter.mp hx
    have h := (mem_filter.mp hk).1
    have hm : x.1 ∈ start N p := mem_filter.mpr
      ⟨(Article169.A79N01.factors h).1,dvd_trans (dvd_mul_right _ _)
        (Article169.A79N01.divisor h hd)⟩
    rw [hr,mem_singleton] at hm
    exact ⟨hm,(Article169.A79N01.cofactor h hp hd).1⟩
  have hf : Set.InjOn Prod.snd (↑(highHits N p) : Set (ℕ × ℕ)) :=
    fun x hx y hy he => Prod.ext ((ha x hx).1.trans (ha y hy).1.symm) he
  let S := (highHits N p).image Prod.snd
  have hs : S ⊆ rest N p := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (ha _ hx).2
  have he : (∑ x ∈ highHits N p, R70A04.price N x) =
      ∑ q ∈ S, R70A04.price N (r,q) := by
    unfold S
    rw [sum_image hf]
    refine sum_congr rfl fun x hx => ?_
    rw [← (ha x hx).1]
  have h0 (q : ℕ) : 0 ≤ R70A04.price N (r,q) :=
    div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  obtain ⟨h1,h2⟩ := BM19.start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at h1
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h1]
  have ht := all_sides hp hr
  rw [he,Base60.a,hr,card_singleton,Nat.cast_one,one_mul]
  by_cases hb : Base60.b N p = 0
  · rw [ite_eq_left (unclaimed hp hb),hb,Nat.cast_zero]
    have hu := sum_le_sum_of_subset_of_nonneg hs (f:=fun q => R70A04.price N (r,q))
      (fun q _ _ => h0 q)
    have hnn := div_nonneg (sum_nonneg (s := rest N p)
      (fun q _ => BG01.pay_nonneg N q)) hd.le
    have hnn' : 0 ≤ lowRow N p := sum_nonneg fun _ _ => ite_nonneg (le_max_left _ _) le_rfl
    rw [mul_zero,min_eq_left hnn']
    linarith only [ht,hu,hnn]
  have hb' : (1:ℝ) ≤ Base60.b N p := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [BQ01.card hv] at hb
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  have hm := BQ03.off_subset_rest hv hq
  have lo := BQ03.off_size hq
  have hnq : q ∉ S := by
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    linarith only [(mem_filter.mp (mem_filter.mp hx).1).2,lo]
  have hu := sum_le_sum_of_subset_of_nonneg (insert_subset hm hs)
    (f:=fun q => R70A04.price N (r,q)) (fun q _ _ => h0 q)
  rw [sum_insert hnq] at hu
  have hq' := div_le_div_of_nonneg_right (single_le_sum
    (f:=Base57.pay N) (fun s _ => BG01.pay_nonneg N s) hm) hd.le
  have hl : 0.912249 ≤ R70A04.price N (r,q) + Base57.pay N q / (0.178 + V04.size N r) := by
    unfold R70A04.price R70A04.share R66A12.high Base57.pay Base57.y
    dsimp only
    rw [← add_div,le_div_iff₀ hd,max_eq_left (show V04.size N q - 0.2945 ≤ 0 by linarith),
      max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),
      max_eq_right (show 0 ≤ 0.2945 - V04.size N q by linarith)]
    linarith only [h2,lo]
  have hrr : r ∈ start N p := by simp [hr]
  obtain ⟨hk,hdiv,_⟩ := Article169.Refund74.pair hv hrr hq
  have hx : (r,q) ∈ earlyKeys N := mem_filter.mpr ⟨key_panel hk,lo⟩
  have hlo : residue N (r,q) ≤ lowRow N p := by
    have h := single_le_sum (s:=earlyKeys N)
      (f:=fun x => if modulus {x.1,x.2} ∣ N-p then Panel74.residue N x else 0)
      (fun _ _ => ite_nonneg (le_max_left _ _) le_rfl) hx
    rw [ite_eq_left hdiv] at h
    exact h
  have hid : R70A01.fee N (r,q) + Base57.pay N q/(0.178+V04.size N r) = 1 := by
    unfold R70A01.fee BN11.price
    dsimp only
    rw [← add_div,sub_add_cancel,div_self hd.ne']
  have hcredit : R70A01.fee N (r,q) - R70A04.price N (r,q) ≤ lowRow N p :=
    (le_max_right _ _).trans hlo
  rw [← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · split <;> linarith only [hu,hq',ht,hb',hl]
  · split <;> linarith only [hu,hq',ht,hcredit,hid]

theorem high_four_row (hp : p ∈ active N 4) :
    (∑ x ∈ highHits N p, R70A04.price N x) ≤ R70A04.surplus N p +
      (if p ∈ unoccupied N then (1:ℝ) else 0) + 0.087751 * ((Base60.a N p:ℝ) * Base60.b N p) :=
  (joint_row hp).trans (add_le_add le_rfl (min_le_left _ _))

#print axioms high_four_row

/-- The two counts below are on disjoint supports. Every high key is
a legal ordered pair, regardless of whether the third factor is prime. -/
private theorem high_sub (N : ℕ) : high N ⊆ B76N11.window N := by
  intro x hx
  obtain ⟨hk,hl⟩ := mem_filter.mp hx
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hk).1
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  obtain ⟨hp,hnd,hs,hu⟩ := V04.mem_band.mp hq
  have ht := (BM19.band_size hr).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr ⟨hp,hnd,hs,by linarith only [hu]⟩⟩,hne⟩,
     by unfold level; linarith only [hu,ht]⟩, by linarith only [hl]⟩

def highBase (N : ℕ) := ∑ x ∈ high N, R70A04.price N x * ((retained N x).card:ℝ)
def highFour (N : ℕ) := ∑ x ∈ high N, R70A04.price N x * ((marked N 4 x).card:ℝ)
def cross (N : ℕ) := ∑ p ∈ active N 4, (Base60.a N p:ℝ) * Base60.b N p

theorem cross_le (N : ℕ) : cross N ≤ Base60.mixed N :=
  sum_le_sum_of_subset_of_nonneg (fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem high_four (N : ℕ) :
    highFour N ≤ Panel74.surplus N + ((unoccupied N).card:ℝ) + 0.087751 * cross N := by
  have h := sum_le_sum (s := active N 4) fun _ hp => high_four_row hp
  simp only [highHits,sum_filter,sum_add_distrib,← mul_sum] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add le_rfl ?_) le_rfl))
  · unfold highFour
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)

theorem high_three (hn : threshold ≤ N) :
    highBase N ≤ A79N03.discount N + highFour N := by
  have h : (∑ x ∈ high N, (1-residue N x) * BP03.orderedActual N x) ≤ A79N03.discount N := by
    refine sum_le_sum_of_subset_of_nonneg (high_sub N) fun x hx _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    have hn' : 0 ≤ R70A04.price N x := div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
    linarith only [Article169.A79N03.residue_cap (mem_filter.mp hx).1,hn']
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [highFour,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hk,hl⟩ := mem_filter.mp hx
  rw [A79N01.high_split hn hk hl]
  have hc := (card_union_le (BP03.orderedHits N x ∩ active N 3) (marked N 4 x)).trans
    (Nat.add_le_add (card_le_card (show BP03.orderedHits N x ∩ active N 3 ⊆ BP03.orderedHits N x
      from inter_subset_left)) le_rfl)
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc) (mem_filter.mp hk).2.le) ?_
  rw [Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by linarith only [Article169.A79N03.residue_cap (mem_filter.mp (high_sub N hx)).1])
    (Nat.cast_nonneg _)) le_rfl

/-- Elimination of all ordered terms and all retained high bases, including
those above the level of distribution. The four-rank mixed moment is
still restricted to active fourth ranks. -/
theorem eliminate (hn : threshold ≤ N) :
    highBase N + Next75A18.tailFrom N 0.1345 ≤
      ((B76N11.isolated N).card:ℝ) + Panel74.surplus N + 0.087751 * cross N := by
  linarith only [high_three hn,high_four N,A79N03.distribution N]

def smallBase (N : ℕ) := ∑ x ∈ keys N with V04.size N x.2 < 0.16675,
  R70A04.price N x * ((retained N x).card:ℝ)
def inside (N : ℕ) := slice N 0.1953125 0.22808
def innerBase (N : ℕ) := ∑ x ∈ inside N, R70A04.price N x * Anchor57.actual N x

private theorem sets (N : ℕ) :
    keys N \ A79N01.outer N = inside N := by
  ext x
  have hs : x ∈ inside N → x ∈ keys N := by
    intro h
    obtain ⟨hm,hl,hu⟩ := mem_filter.mp h
    exact band_sub N (mem_filter.mpr ⟨hm,by linarith only [hl],hu⟩)
  simp only [A79N01.outer,mem_sdiff,B76N08.strip,A77N08.strip,mem_filter,inside,A79N08.slice] at *
  constructor
  · rintro ⟨hk,h⟩
    by_cases h0 : x ∈ panel N
    · exact ⟨h0,by by_contra! e; exact h ⟨⟨hk,fun f => e.not_ge f.2.1⟩,
        fun f => by linarith only [e,f.2.1]⟩,
        by by_contra! e; exact h ⟨⟨hk,fun f => by linarith only [e,f.2.2]⟩,fun f => f.2.2.not_ge e⟩⟩
    exact (h ⟨⟨hk,fun f => h0 f.1⟩,fun f => h0 f.1⟩).elim
  · intro h
    refine ⟨hs h,fun f => ?_⟩
    rcases lt_or_ge (V04.size N x.2) 0.216 with h1|h1
    · exact f.1.2 ⟨h.1,h.2.1,h1⟩
    exact f.2 ⟨h.1,h1,h.2.2⟩

theorem base_identity (N : ℕ) :
    A79N01.reduced N + innerBase N = smallBase N + highBase N + A79N01.insideGain N := by
  let f := fun x : ℕ × ℕ => R70A04.price N x * ((retained N x).card:ℝ)
  have hs : (∑ x ∈ keys N, f x) = smallBase N + highBase N := by
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.16675)]
    simp only [not_lt]
    rfl
  have hi : innerBase N = (∑ x ∈ keys N \ A79N01.outer N, f x) + A79N01.insideGain N := by
    rw [innerBase,← sets,A79N01.insideGain,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hh : x ∈ inside N := sets N ▸ hx
    have hl : 0.16675 ≤ V04.size N x.2 := by linarith only [(mem_filter.mp hh).2.1]
    have hz : (∑ p ∈ single N \ R66A13.both N, A79N01.part N p x) = 0 := by
      refine sum_eq_zero fun p _ => ?_
      simp [A79N01.part,A79N01.high_zero p hl]
    rw [A79N01.key_exact,hz,add_zero]
  rw [hi,sum_sdiff_eq_sub (A79N01.outer_sub N),← hs]
  change (∑ x ∈ A79N01.outer N, f x) + _ = _
  ring

#print axioms eliminate
#print axioms base_identity

/- The labels 01,02 and 06,07 are charged on disjoint prime-mark
families. Only 0.912249 of the first two lower bounds is spent. -/
section Moments
open Next75A17 (pairErr tripleErr pureErr)
open private Article169.Next75A17.tag Article169.Next75A17.fee Article169.Next75A17.base
  Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.triple_loss from A79N03
open private Article169.Side75A17.side_explicit_local from Side75A17

private theorem pairs_shared (N : ℕ) :
    2 * Article169.Next75A17.fee N 0 + 0.912249 * Article169.Next75A17.fee N 1 +
      0.912249 * Article169.Next75A17.fee N 4 +
      0.1475872 * Article169.Next75A17.fee N 16 + 0.2117304 * Article169.Next75A17.fee N 17 ≤
      2 * pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have h : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

theorem isolated (hn : threshold ≤ N) (he : Even N) :
    ((B76N11.isolated N).card:ℝ) + 0.087751 * Base60.mixed N +
      BQ14.correction N + 4 * A78N17.plus00 N -
      0.1475872 * Anchor57.block N 6 - 0.2117304 * Anchor57.block N 7 +
      0.567072773043 * (H N / Real.log N) ≤
    1.865995888636 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h := B76N11.moments N
  rw [BQ16.mixed_eq] at h ⊢
  have hp := P13.hpos (above hn)
  have h0 := A78N17.price00 hn he
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) by rfl] at h0
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have he0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [Article169.Next75A17.base_id N,h,Article169.A79N03.first hn he,hp,h0,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,Article169.A77N17.new06 hn he,
    Article169.A77N17.new07 hn he,ht,he0,he1,pairs_shared N,Article169.A79N03.triple_loss N,
    B76N17.joint_error hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

end Moments
#print axioms isolated

def net (N : ℕ) := Window78.shortNet N - A79N01.gain N - A79N03.refund N - losses N (before N)

theorem net_le (N : ℕ) : net N ≤ Window78.shortNet N := by
  unfold net
  linarith only [A79N01.gain_nonneg N,A79N03.refund_nonneg N,losses_nn N (before N)]

def rest (N : ℕ) :=
  smallBase N - 0.13074 * ((Side75A15.collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
    (409/566) * B76N08.error N - Window78.shortCredit N - A79N03.refund N - losses N (before N) -
    Next75A18.mass N - A76N03.mass N - A78N05.corner N -
    BQ14.correction N - 4 * A78N17.plus00 N - 0.087751 * (Base60.mixed N - cross N)

private theorem inner_eq (N : ℕ) :
    A79N08.bill N 0.1953125 0.22808 = innerBase N +
      B76N08.amount N true + A77N08.amount N 0.22808 true + A78N03.credit N 0.22808 := by
  unfold A79N08.bill innerBase inside A78N03.credit
  rw [split_sum (a:=0.1953125) (b:=0.216) (d:=0.22808) (by norm_num) (by norm_num),
    split_sum (a:=0.1953125) (b:=0.216) (d:=0.22808) (by norm_num) (by norm_num)]
  have h (a b : ℝ) :
      (∑ z ∈ slice N a b, A79N08.weight N z * (Anchor57.actual N z + A78N03.gap N z)) =
        (∑ z ∈ slice N a b, R70A04.price N z * Anchor57.actual N z) +
        (∑ z ∈ slice N a b, Panel74.residue N z * Anchor57.actual N z) +
        A78N03.refund N (slice N a b) := by
    rw [A78N03.refund,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold A79N08.weight
    ring
  rw [h,h]
  change _ = _ + (∑ z ∈ slice N 0.1953125 0.216, Panel74.residue N z * Anchor57.actual N z) +
    (∑ z ∈ slice N 0.216 0.22808, Panel74.residue N z * Anchor57.actual N z) +
    (A78N03.refund N (slice N 0.1953125 0.216) + A78N03.refund N (slice N 0.216 0.22808))
  ring

/-- The entire ordered term and all base keys of side at least 0.16675
disappear from the remaining cost. The intermediate bill is a credit. -/
theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    net N + A79N08.bill N 0.1953125 0.22808 + 0.567072773043 * (H N / Real.log N) ≤
      rest N + 1.865995888636 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have hs : A78N05.ordered N 0.216 = A77N08.ordered N 0.22808 + A78N05.ordered N 0.22808 :=
    A77N08.split_ordered (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid]) N
  have h := eliminate hn
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split] at h
  rw [net,← A79N01.net_eq,inner_eq]
  unfold rest A79N01.net
  have ho : (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) =
      A78N05.ordered N 0.22808 := rfl
  rw [ho]
  linarith only [h,hs,B76N08.split_tail N,A78N05.exact_ordered N
    (show A77N08.Valid 0.216 by norm_num [A77N08.Valid]),A77N08.ordered_eq N 0.22808,
    A79N03.earlier hn,base_identity N,isolated hn he]

#print axioms net_bound

/- The first logarithmic moments give a tangent lower bound for the
paid middle rectangle. In coordinates u=0.499899-x-y, v=0.178+x the
kernel is 4(0.383399-u)/(uv). The remainder is positive on the box. -/
section Plane
open private Article169.A78N03.block Article169.A78N03.slab Article169.A78N03.contains from A78N03
open private Article169.A79N08.width Article169.A79N08.price_formula
  Article169.A79N08.qpos Article169.A79N08.subset from A79N08
open private Article169.BN15.local_pos from Route58.N15
local notation "blk" => Article169.A78N03.block
local notation "leftM" => (97.6995162:ℝ)
local notation "rightM" => (150.2608309:ℝ)
local notation "offsetM" => (26.66721233:ℝ)

private def tangent (x y : ℝ) := leftM*x + rightM*y - offsetM
private theorem plane {x y : ℝ} (hx : 0.087032 ≤ x) (hu : x < 0.105)
    (hy : 0.1953125 ≤ y) (hv : y < 0.22808) :
    tangent x y ≤ (x+y-0.1165)/(0.178+x) * (4/(0.499899-(x+y))) := by
  let u := 0.499899-(x+y)
  let v := 0.178+x
  let m : ℝ := 4*0.383399/(0.193^2*0.274)
  let n : ℝ := 4*(0.383399-0.193)/(0.193*0.274^2)
  let c : ℝ := 4*(0.383399-0.193)/(0.193*0.274)
  have hu' : 0.1668 ≤ u := by unfold u; linarith only [hu,hv]
  have hv' : 0.265 ≤ v := by unfold v; linarith only [hx]
  have hp : 0 < v*u := mul_pos (by linarith only [hv']) (by linarith only [hu'])
  have h0 : tangent x y ≤ c - m*(u-0.193) - n*(v-0.274) := by
    unfold tangent c m n u v
    linarith only [hx,hy]
  have hr : 0 ≤ m*v*(u-0.193)^2 + n*u*(v-0.274)^2 +
      (m*0.193)*(u-0.193)*(v-0.274) := by
    have h1 : 0 ≤ m*v-36 := by unfold m; linarith only [hv']
    have h2 : 0 ≤ n*u-(m*0.193/12)^2 := by unfold n m; linarith only [hu']
    linarith only [mul_nonneg h1 (sq_nonneg (u-0.193)),mul_nonneg h2 (sq_nonneg (v-0.274)),
      sq_nonneg (6*(u-0.193) + m*0.193/12*(v-0.274))]
  rw [div_mul_div_comm,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right h0 hp.le).trans ?_
  have hh : x+y-0.1165 = 0.383399-u := by unfold u; ring
  rw [hh]
  unfold c m n at *
  linarith only [hr]

private theorem moment (hn : threshold ≤ N) {a b : ℝ} (ha : 0.01 ≤ a) (hab : a ≤ b) :
    b-a-1/10^12 ≤ ∑ q ∈ blk N a b, V04.size N q * Z13.a q := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have h := BG03.interval_lower hn ha hab
  simp_rw [Z13.a,mul_one_div,V04.size,div_right_comm (Real.log _) (Real.log N) _]
  rw [← sum_div, le_div_iff₀ hl]
  unfold Article169.A78N03.block
  linarith only [K15.huge hn,h]

private theorem valid : A79N08.Valid 0.1953125 0.22808 := by norm_num [A79N08.Valid]

private theorem side_mass (hn : threshold ≤ N) :
    0.15509560466 ≤ ∑ q ∈ blk N 0.1953125 0.22808, Z13.a q ∧
    (∑ q ∈ blk N 0.1953125 0.22808, Z13.a q) ≤ 0.15509560469 := by
  constructor
  · refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
    let u : ℝ := (0.22808 - 0.1953125) / (0.22808 + 0.1953125)
    have hl := Real.sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 5
    rw [show (0.22808:ℝ)/0.1953125 = (1+u)/(1-u) by norm_num [u]]
    norm_num [sum_range_succ,u] at hl ⊢
    linarith only [hl]
  have hR := BD11.band0 hn
  obtain ⟨r,hr⟩ : (J12a.band N 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hR
    norm_num at hR
  have hs : blk N 0.1953125 0.22808 ⊆ A79N08.sides N 0.1953125 0.22808 := by
    intro q hq
    have hx : (r,q) ∈ A79N08.slice N 0.1953125 0.22808 :=
      Article169.A78N03.contains hn le_rfl le_rfl (mem_product.mpr ⟨hr,hq⟩)
    exact (mem_product.mp (Article169.A79N08.subset hn valid hx)).2
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hq _ => Article169.A79N08.qpos hn hq)) ((Article169.A79N08.width hn valid).trans ?_)
  rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [sum_range_succ,Nat.factorial]

private theorem integrate (hn : threshold ≤ N) :
    0.42009987966 ≤ ∑ z ∈ J12a.band N 0 ×ˢ blk N 0.1953125 0.22808,
      tangent (V04.size N z.1) (V04.size N z.2) * (Z13.a z.1 * Z13.a z.2) := by
  have hr : (∑ r ∈ J12a.band N 0, Z13.a r) ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq (by norm_num [BL09.width,List.getD])
  have hr' : 0.187682162 ≤ ∑ r ∈ J12a.band N 0, Z13.a r := BD11.band0 hn
  obtain ⟨hs',hs⟩ := side_mass hn
  have mr : 0.105 - 100/1149 - 1/10^12 ≤ ∑ r ∈ J12a.band N 0, V04.size N r * Z13.a r := by
    rw [BD11.band_eq hn (by decide : 0 < 16),
      show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
    exact moment hn (by norm_num) (by norm_num)
  have ms := moment hn (a:=0.1953125) (b:=0.22808) (by norm_num) (by norm_num)
  have h1 := mul_le_mul mr hs' (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.105 - 100/1149 - 1/10^12).trans mr)
  have h2 := mul_le_mul hr' ms ((by norm_num : (0:ℝ) ≤ 0.22808 - 0.1953125 - 1/10^12))
    ((by norm_num : (0:ℝ) ≤ 0.187682162).trans hr')
  have h3 := mul_le_mul hr hs ((by norm_num : (0:ℝ) ≤ 0.15509560466).trans hs') (by norm_num)
  have h := sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num : 0 ≤ leftM))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : 0 ≤ rightM)))
    (mul_le_mul_of_nonneg_left h3 (by norm_num : 0 ≤ offsetM))
  refine le_trans (by norm_num : (0.42009987966:ℝ) ≤ _) (h.trans_eq ?_)
  simp only [sum_mul_sum]
  simp only [← sum_product']
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold tangent
  ring

theorem bill_floor (hn : threshold ≤ N) :
    0.42009987966 * H N ≤ A79N08.bill N 0.1953125 0.22808 := by
  have hp := (P13.hpos (above hn)).le
  have hs : J12a.band N 0 ×ˢ blk N 0.1953125 0.22808 ⊆ slice N 0.1953125 0.22808 :=
    Article169.A78N03.contains hn le_rfl le_rfl
  refine (mul_le_mul_of_nonneg_right (integrate hn) hp).trans ?_
  rw [sum_mul,A79N08.bill]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun z hz => ?_
    have hh := Article169.A79N08.subset hn valid (hs hz)
    obtain ⟨hr,hq⟩ := mem_product.mp hh
    obtain ⟨hl,hu⟩ := BM19.band_size hr
    unfold ordinary at hl
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hq
    have h0 := plane (x := V04.size N z.1) (by linarith only [hl]) hu ha hb
    obtain ⟨hw,hnn,_⟩ := Article169.A79N08.price_formula valid hh
    rw [← hw] at h0
    have hw' : A78N03.quoted N z ≤ Anchor57.actual N z + A78N03.gap N z := by
      unfold A78N03.gap
      linarith only [le_max_right (0:ℝ) (A78N03.quoted N z - Anchor57.actual N z)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' hnn)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0
      (mul_nonneg (Article169.BN15.local_pos hn hr) (Article169.A79N08.qpos hn hq))) hp).trans_eq ?_
    unfold A78N03.quoted
    ring
  · intro z hz _
    have hh := Article169.A79N08.subset hn valid hz
    apply mul_nonneg (Article169.A79N08.price_formula valid hh).2.1
    refine add_nonneg ?_ (le_max_left _ _)
    rw [Anchor57.actual,← Prime55.count_eq]
    exact Nat.cast_nonneg _

end Plane

theorem numeric (hn : threshold ≤ N) (he : Even N) :
    net N + 0.567072773043 * (H N / Real.log N) ≤
      rest N + 1.445896008976 * H N + 3.00000000000003 * R70A12.markedErr N := by
  linarith only [bill_floor hn,net_bound hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - net N + Window79.shortGain N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  unfold net
  linarith only [short hn he]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (-1.44403372122758766) * H N + 1.20452277716380076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - 3.00000000000003 * R70A12.markedErr N -
      rest N + Window79.shortGain N < (D b170 N:ℝ) := by
  linarith only [count hn he,numeric hn he]

#print axioms bill_floor
#print axioms numeric
#print axioms count
#print axioms reduced

private theorem early_key (hx : x ∈ earlyKeys N) : x ∈ keys N := by
  obtain ⟨ha,hu⟩ := mem_filter.mp hx
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hs
  have h := (BM19.band_size hr).1
  unfold ordinary at h
  have hpos : 0 < R70A04.price N x := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N x.2 - 0.2945 ≤ 0 by linarith only [hu])]
    exact div_pos (lt_max_of_lt_right (by norm_num)) (by linarith)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨hp,hd,hl,by linarith only [hu]⟩⟩,hne⟩,hpos⟩

theorem disjoint_four (N : ℕ) :
    highFour N ≤ Panel74.surplus N + ((unoccupied N).card:ℝ) + losses N (earlyKeys N) := by
  have h := sum_le_sum (s := active N 4) fun _ hp =>
    (joint_row hp).trans (add_le_add le_rfl (min_le_right _ _))
  simp only [highHits,sum_filter,sum_add_distrib] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add le_rfl ?_) ?_))
  · unfold highFour
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)
  · unfold lowRow losses
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Article169.A79N01.misses (early_key hx)) (le_max_left _ _)

theorem losses_eq (N : ℕ) :
    losses N (earlyKeys N) = losses N (before N) + losses N (Side75A01.strip N) +
      Next75A01.missed N 0.1345 := by
  unfold losses earlyKeys before Side75A01.strip Next75A01.missed Next75A01.strip
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : V04.size N x.2 < 0.1165
  · simp [h1,show V04.size N x.2 < 0.1345 by linarith,show V04.size N x.2 < 0.1195 by linarith]
  by_cases h2 : V04.size N x.2 < 0.1195
  · simp [h1,h2,show V04.size N x.2 < 0.1345 by linarith]
  simp [h1,h2]

#print axioms disjoint_four
#print axioms losses_eq

theorem early_bound (hn : threshold ≤ N) (he : Even N) :
    losses N (Side75A01.strip N) ≤
      0.00057433 * H N + (59/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  refine le_trans ?_ (second_actual hn he)
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sub_le_self _ (show 0 ≤ BP03.orderedActual N x from Nat.cast_nonneg _)) (le_max_left _ _)

theorem exact_eliminate (hn : threshold ≤ N) :
    highBase N + Next75A18.tailFrom N 0.1345 ≤ ((B76N11.isolated N).card:ℝ) +
      Panel74.surplus N + losses N (earlyKeys N) := by
  linarith only [high_three hn,disjoint_four N,A79N03.distribution N]

def lowNet (N : ℕ) :=
  smallBase N - 0.13074 * ((Side75A15.collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
    (409/566) * B76N08.error N - Window78.shortCredit N - A79N03.refund N -
    Next75A18.mass N - A76N03.mass N - A78N05.corner N -
    BQ14.correction N - 4 * A78N17.plus00 N

theorem low_bound (hn : threshold ≤ N) (he : Even N) :
    net N + 0.61384652058 * (H N / Real.log N) ≤
      lowNet N + 1.399696591432 * H N + 3.00000000000003 * R70A12.markedErr N +
        (59/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  have hs : A78N05.ordered N 0.216 = A77N08.ordered N 0.22808 + A78N05.ordered N 0.22808 :=
    A77N08.split_ordered (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid]) N
  have h := exact_eliminate hn
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split,losses_eq] at h
  rw [net,← A79N01.net_eq]
  unfold lowNet A79N01.net
  have ho : (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) =
      A78N05.ordered N 0.22808 := rfl
  rw [ho]
  linarith only [h,hs,B76N08.split_tail N,A78N05.exact_ordered N
    (show A77N08.Valid 0.216 by norm_num [A77N08.Valid]),A77N08.ordered_eq N 0.22808,
    A79N03.earlier hn,base_identity N,A79N03.isolated_cost hn he,inner_eq N,bill_floor hn,early_bound hn he]

theorem low_count (hn : threshold ≤ N) (he : Even N) :
    (-1.39783430368358766) * H N + 1.25129652470080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - 3.00000000000003 * R70A12.markedErr N -
      (59/1698) * 1.00000000000001 * A79N16.fee N 2 -
      lowNet N + Window79.shortGain N < (D b170 N:ℝ) := by
  linarith only [count hn he,low_bound hn he]

#print axioms joint_row
#print axioms exact_eliminate
#print axioms low_bound
#print axioms low_count
end Article169.A80N03
