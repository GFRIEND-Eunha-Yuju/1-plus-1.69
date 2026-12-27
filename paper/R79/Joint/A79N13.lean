import Close78

/-!
A charge for the actual excess of the two side payments over 0.2945.
At three or more labels the entire positive part is covered by 0.178.
The pair majorant used in the sieve is distinct from this row charge.
The true side sizes enter the 11/12/22 weights. Mixed first moments handle
the clipping boundaries. We choose lower tests on 00 and upper tests on
the side pairs within one common error budget. Code 12 for 000 is disjoint
from the side triple codes. The final cover and window estimates retain
the original costs, choosing pointwise between the two charges.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A79N13
open Finset Real Sift Base57 Charge55 BQ16 Duo55
open private Article169.BQ16.acts Article169.BQ16.side_eq from Route60.Q16
open private Article169.BP12.sub Article169.BP12.apart from Route59.P12
open private Article169.BP15.location Article169.BP15.edge from Route59.P15
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.A78N13.nn Article169.A78N13.debit Article169.A78N13.joint
  Article169.A78N13.price_le Article169.A78N13.point Article169.A78N13.piece
  Article169.A78N13.rectangle Article169.A78N13.budget Article169.A78N13.splitBand from A78N13
variable {N p q i j : ℕ} {t : Finset ℕ}

def labels (N p : ℕ) := (BP12.middle N).filter (fun r ↦ r ∣ N-p)
def fee (N p : ℕ) : ℝ :=
  if 3 ≤ (labels N p).card then 0.178 else max 0 (Exact78.side N p - 0.2945)
def spent (N : ℕ) := ∑ p ∈ V20.survivors N, fee N p

theorem card_labels (N p : ℕ) :
    (labels N p).card = countAt N p 1 + countAt N p 2 := by
  rw [labels,BP12.middle,filter_union,card_union_of_disjoint
    ((Article169.BP12.apart N).mono (filter_subset _ _) (filter_subset _ _))]
  rfl

theorem fee_nonneg (N p : ℕ) : 0 ≤ fee N p := by
  unfold fee
  split
  · norm_num
  exact le_max_left _ _

theorem fee_le (hp : p ∈ V20.survivors N) : fee N p ≤ Balance78.fee N p := by
  have h := Clip76.cap hp
  have ht := Balance78.table (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega))
  rw [fee,card_labels,Balance78.fee]
  split
  · rename_i hb
    have hbig : (1780:ℝ) ≤ Balance78.units (countAt N p 1) (countAt N p 2) := by
      exact_mod_cast ht.1 hb
    linarith only [hbig]
  have hi : 1895*(countAt N p 1:ℝ) + 1750*(countAt N p 2:ℝ) ≤
      2945 + Balance78.units (countAt N p 1) (countAt N p 2) := by exact_mod_cast ht.2 (by omega)
  exact max_le (by positivity) (by linarith only [hi,Exact78.side_cap N p])

private theorem label_size (hn : threshold ≤ N) (hp : p ∈ BP12.middle N) :
    0.105 ≤ V04.size N p ∧ V04.size N p ≤ 0.1345 := by
  rcases mem_union.mp hp with h|h
  · have a := Article169.BP15.location hn (by decide : 1 < 16) h
    norm_num [Article169.BP15.edge,Tables.edges,List.getD] at a
    constructor <;> linarith only [a]
  · have a := Article169.BP15.location hn (by decide : 2 < 16) h
    norm_num [Article169.BP15.edge,Tables.edges,List.getD] at a
    constructor <;> linarith only [a]

/- The constant part distinguishes the 11, 12 and 22 pairs, at prices
   645, 550, 405 in units of 1/10000. The remaining deficits on triples
   are 0, 35, 275, 565 for 111, 112, 122, 222 respectively. -/
private def basePrice (N : ℕ) (t : Finset ℕ) : ℝ :=
  0.055 + (if t ⊆ J12a.band N 1 then 0.0095 else 0) -
    (if t ⊆ J12a.band N 2 then 0.0145 else 0)

private def tariff (N : ℕ) (s : Finset ℕ) : ℝ :=
  max (basePrice N s) (0.2945 - ∑ r ∈ s, V04.size N r)

private theorem nonneg (N : ℕ) (s : Finset ℕ) : 0 ≤ tariff N s := by
  refine le_trans ?_ (le_max_left _ _)
  unfold basePrice
  split_ifs <;> norm_num

private def extra (N p : ℕ) : ℝ :=
  0.0035 * (countAt N p 2 * (((countAt N p 1).choose 2):ℝ)) +
  0.0275 * (countAt N p 1 * (((countAt N p 2).choose 2):ℝ)) +
  0.0565 * ((countAt N p 2).choose 3:ℝ)

private theorem class_eq (N p i : ℕ) (hi : i = 1 ∨ i = 2) :
    (((labels N p).powersetCard 2).filter fun t ↦ t ⊆ J12a.band N i).card =
      (countAt N p i).choose 2 := by
  rw [countAt,← card_powersetCard]
  have hs : J12a.band N i ⊆ BP12.middle N := by
    rcases hi with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  congr 1
  ext t
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨h,hc⟩,hb⟩
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨hb hq,(mem_filter.mp (h hq)).2⟩,hc⟩
  rintro ⟨h,hc⟩
  exact ⟨⟨fun q hq ↦ mem_filter.mpr ⟨hs (mem_filter.mp (h hq)).1,(mem_filter.mp (h hq)).2⟩,hc⟩,
    fun q hq ↦ (mem_filter.mp (h hq)).1⟩

private theorem triple_cover (hp : p ∈ V20.survivors N) (hc : 3 ≤ (labels N p).card) :
    (0.178:ℝ) ≤ (∑ t ∈ (labels N p).powersetCard 2, basePrice N t) + extra N p := by
  have tab : ∀ x ∈ range 12, ∀ y ∈ range 12, 3 ≤ x+y →
      1780 + 145 * y.choose 2 ≤ 550 * (x+y).choose 2 + 95 * x.choose 2 +
      35 * (y * x.choose 2) + 275 * (x * y.choose 2) + 565 * y.choose 3 := by decide +kernel
  have hc' := Clip76.cap hp
  rw [card_labels] at hc
  have h := tab (countAt N p 1) (mem_range.mpr (by omega))
    (countAt N p 2) (mem_range.mpr (by omega)) hc
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  unfold basePrice extra
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    card_powersetCard,card_labels,class_eq N p 1 (Or.inl rfl),class_eq N p 2 (Or.inr rfl)]
  simp only [nsmul_eq_mul]
  linarith only [h']

private theorem tariff_le (hn : threshold ≤ N) (ht : t ∈ (BP12.middle N).powersetCard 2) :
    tariff N t ≤ 0.0845 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  rw [tariff,sum_pair hab]
  refine max_le (by unfold basePrice; split_ifs <;> norm_num) ?_
  linarith only [(label_size hn (hs (mem_insert_self _ _))).1,
    (label_size hn (hs (mem_insert_of_mem (mem_singleton_self _)))).1]

private theorem row_le (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    fee N p ≤ (∑ t ∈ (labels N p).powersetCard 2, tariff N t) + extra N p := by
  unfold fee
  split
  · rename_i h
    exact (triple_cover hp h).trans (add_le_add (sum_le_sum fun _ _ ↦ le_max_left _ _) le_rfl)
  rename_i h
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold extra; positivity))
  have hz := sum_nonneg (s := (labels N p).powersetCard 2) (fun t _ ↦ nonneg N t)
  refine max_le hz ?_
  by_cases hc : (labels N p).card = 2
  · have ht : labels N p ∈ (labels N p).powersetCard 2 := mem_powersetCard.mpr ⟨Subset.rfl,hc⟩
    refine le_trans ?_ (single_le_sum (fun t _ ↦ nonneg N t) ht)
    have hs : Exact78.side N p = ∑ r ∈ labels N p, (0.2945 - V04.size N r) := by
      have hh : Exact78.side N p = ∑ r ∈ labels N p, pay N r := by
        rw [Exact78.side_eq,labels,BP12.middle,filter_union,sum_union
          ((Article169.BP12.apart N).mono (filter_subset _ _) (filter_subset _ _))]
      rw [hh]
      refine sum_congr rfl fun r hr ↦ ?_
      exact max_eq_right (by unfold Base57.y; linarith only [(label_size hn (mem_filter.mp hr).1).2])
    rw [hs,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,tariff]
    refine le_trans ?_ (le_max_right _ _)
    push_cast
    linarith
  have hb : countAt N p 1 + countAt N p 2 ≤ 1 := by rw [← card_labels]; omega
  have hb' : (countAt N p 1:ℝ) + countAt N p 2 ≤ 1 := by exact_mod_cast hb
  linarith only [Exact78.side_cap N p,hb',Nat.cast_nonneg (α:=ℝ) (countAt N p 2),hz]

private def pairSum (N : ℕ) :=
  ∑ t ∈ (BP12.middle N).powersetCard 2, tariff N t * Article169.BQ16.acts N t

private theorem weighted_count (hn : threshold ≤ N) :
    spent N ≤ pairSum N + (0.0035 * Fine66.tri N 2 1 + 0.0275 * Fine66.tri N 1 2 +
      0.0565 * Fine66.cube N 2) := by
  have h : pairSum N = ∑ p ∈ V20.survivors N, ∑ t ∈ (labels N p).powersetCard 2, tariff N t := by
    simp only [pairSum,Article169.BQ16.acts,← Prime55.count_eq,S14.count,← sum_boole,mul_sum]
    rw [sum_comm (s := (BP12.middle N).powersetCard 2)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [labels,← Article169.Fine66.divisors (Article169.BP12.sub N),sum_filter]
    simp only [mul_ite,mul_one,mul_zero]
  rw [h]
  simp only [Fine66.tri,Fine66.cube,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun p hp ↦ row_le hn hp

private def marked (N : ℕ) (s : Finset ℕ) := tariff N s * BG17.main N s
private def item (N p q : ℕ) := if p = q then (0:ℝ) else marked N {p,q}

def sideErr (N : ℕ) := Article169.A78N13.debit N ((BP12.middle N).powersetCard 2)

theorem sideErr_nonneg (N : ℕ) : 0 ≤ sideErr N := Article169.A78N13.nn N _

private theorem side_le (N : ℕ) : sideErr N ≤ Article169.A78N13.debit N (duo N) := by
  unfold sideErr Article169.A78N13.debit
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
  intro t ht
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨ha.trans (Article169.BP12.sub N),hc⟩

private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    pairSum N ≤ (∑ t ∈ (BP12.middle N).powersetCard 2, marked N t) +
      0.0845 * sideErr N := by
  unfold pairSum sideErr
  rw [Article169.A78N13.debit,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have h : Article169.BQ16.acts N t ≤ BG17.main N t + BG17.err N t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left h (nonneg N t)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (tariff_le hn ht) (abs_nonneg _))

private theorem twice (N : ℕ) :
    (∑ q ∈ BP12.middle N, ∑ p ∈ BP12.middle N, item N p q) =
      2 * ∑ t ∈ (BP12.middle N).powersetCard 2, marked N t := by
  let S := BP12.middle N ×ˢ BP12.middle N
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (BP12.middle N).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  have ho : (∑ q ∈ BP12.middle N, ∑ p ∈ BP12.middle N, item N p q) =
      ∑ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), marked N (g z) := by
    rw [sum_comm,sum_filter,sum_product]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    simp [item,g,ite_not]
  rw [ho,← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_congr rfl ?_
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  have he : (S.filter (fun z ↦ z.1 ≠ z.2)).filter (fun z ↦ g z = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq,S,g]
    constructor
    · rintro ⟨⟨_,hne⟩,e⟩
      have ha : a ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_self _ _
      have hb : b ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at ha hb
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨⟨hp,hq⟩,hpq⟩,rfl⟩
      · exact ⟨⟨⟨hq,hp⟩,hpq.symm⟩,pair_comm _ _⟩
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
  simp only [g,pair_comm q p]

/- First moments supply a subtraction in every rectangle where the
   clipped price decreases. We use lower bounds for both moments here. -/
open private Article169.BN05.tile Article169.BN05.tile_early Article169.BN05.tile_band
  Article169.BN05.gap Article169.BN05.gap_bounds Article169.BN05.moments_bound
  Article169.BN05.first Article169.BN05.zero Article169.BN05.width
  Article169.BN05.spanQ Article169.BN05.limit Article169.BN05.edge Article169.BN05.tile_lower
  Article169.BN05.endpoints from Route58.N05
open private Article169.BQ15.moments Article169.BQ15.e Article169.BQ15.len
  Article169.BQ15.tile from Route60.Q15
open private Article169.BF15.local_nonneg from Route56.F15
open private Article169.A76N18.base_nn from A76N18

private def mass (i : ℕ) : ℚ := Article169.BN05.width i - 2/10^9
private def firstLo (i : ℕ) : ℚ :=
  Article169.BN05.spanQ i - 1/10^10 - Article169.BN05.edge i * Article169.BN05.width i

private theorem lower (hn : threshold ≤ N) (hi : i < 9) :
    0 ≤ (mass i:ℝ) ∧ (mass i:ℝ) ≤ Article169.BN05.zero N i ∧
    0 ≤ (firstLo i:ℝ) ∧ (firstLo i:ℝ) ≤ Article169.BN05.first N i := by
  have c : ∀ k ∈ range 9, 0 ≤ mass k ∧ 0 ≤ firstLo k := by decide +kernel
  have ca := c i (mem_range.mpr hi)
  refine ⟨Rat.cast_nonneg.mpr ca.1,?_,Rat.cast_nonneg.mpr ca.2,?_⟩
  · unfold mass
    push_cast
    exact Article169.BN05.tile_lower hn hi
  have eq : ∀ n ∈ range 10, Article169.BQ15.e n = Article169.BN05.edge n := by decide +kernel
  have h := (Article169.BQ15.moments hn (show i < 22 by omega)).2.1
  rw [Article169.BQ15.tile hi,Article169.BQ15.len,eq _ (mem_range.mpr (by omega)),
    eq _ (mem_range.mpr (by omega))] at h
  have hx : 0 ≤ (Article169.BN05.edge i:ℝ) := by
    linarith only [(Article169.BN05.endpoints hi).1]
  unfold firstLo Article169.BN05.spanQ Article169.BN05.first Article169.BN05.gap
  push_cast at h ⊢
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  exact sub_le_sub h (mul_le_mul_of_nonneg_left (Article169.BN05.moments_bound hn hi).2.1 hx)

private def minPrice (i j : ℕ) : ℚ :=
  0.055 + (if i/3 = 1 ∧ j/3 = 1 then 0.0095 else 0) -
    (if i/3 = 2 ∧ j/3 = 2 then 0.0145 else 0)

private theorem minPrice_eq (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ Article169.BN05.tile N i) (hq : q ∈ Article169.BN05.tile N j) :
    basePrice N {p,q} = (minPrice i j:ℝ) := by
  have e (k : ℕ) : ({p,q} : Finset ℕ) ⊆ J12a.band N k ↔ i/3 = k ∧ j/3 = k := by
    have a := Article169.BN05.tile_band hn hi hp
    have b := Article169.BN05.tile_band hn hj hq
    constructor
    · intro h
      exact ⟨(mem_filter.mp a).2.symm.trans (mem_filter.mp (h (mem_insert_self _ _))).2,
        (mem_filter.mp b).2.symm.trans (mem_filter.mp (h (mem_insert_of_mem (mem_singleton_self _)))).2⟩
    rintro ⟨ha,hb⟩ r hr
    rcases mem_insert.mp hr with h|h
    · rw [h,← ha]; exact a
    rw [mem_singleton.mp h,← hb]; exact b
  simp only [basePrice,minPrice,e,Rat.cast_sub,Rat.cast_add]
  split_ifs <;> norm_num

private def startPrice (i j : ℕ) : ℚ :=
  max (minPrice i j) (0.2945 - Article169.BN05.edge i - Article169.BN05.edge j)

/- On each tile the largest bilinear discount respecting the four corners
   is u x + v y - d x y. The mixed term has negative sign and must be
   integrated against upper moments, unlike the two linear terms. -/
private def excess (i j : ℕ) := startPrice i j - minPrice i j
private def sx (i j : ℕ) := min (Article169.BN05.spanQ i) (excess i j) / Article169.BN05.spanQ i
private def sy (i j : ℕ) := min (Article169.BN05.spanQ j) (excess i j) / Article169.BN05.spanQ j
private def mix (i j : ℕ) :=
  (min (Article169.BN05.spanQ i) (excess i j) + min (Article169.BN05.spanQ j) (excess i j) -
    min (Article169.BN05.spanQ i + Article169.BN05.spanQ j) (excess i j)) /
    (Article169.BN05.spanQ i * Article169.BN05.spanQ j)
private def discount (i j : ℕ) (x y : ℝ) :=
  (sx i j:ℝ)*x + (sy i j:ℝ)*y - (mix i j:ℝ)*x*y

private theorem certificate : ∀ i ∈ range 9, ∀ j ∈ range 9,
    0 ≤ sx i j ∧ 0 ≤ sy i j ∧ 0 ≤ mix i j ∧ sx i j ≤ 1 ∧ sy i j ≤ 1 ∧
    mix i j * Article169.BN05.spanQ i ≤ sy i j ∧
    mix i j * Article169.BN05.spanQ j ≤ sx i j ∧
    minPrice i j + (sx i j * Article169.BN05.spanQ i + sy i j * Article169.BN05.spanQ j -
        mix i j * Article169.BN05.spanQ i * Article169.BN05.spanQ j) ≤ startPrice i j ∧
    0.2945 - Article169.BN05.edge i - Article169.BN05.edge j ≤ startPrice i j := by
  decide +kernel

private theorem interp {a b c x y u v : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hu : c*u ≤ b) (hv : c*v ≤ a)
    (hx : 0 ≤ x) (hx' : x ≤ u) (hy : 0 ≤ y) (hy' : y ≤ v) :
    0 ≤ a*x+b*y-c*x*y ∧ a*x+b*y-c*x*y ≤ x+y ∧
    a*x+b*y-c*x*y ≤ a*u+b*v-c*u*v := by
  have bx : 0 ≤ b-c*x := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hx' hc).trans hu)
  refine ⟨by linarith only [mul_nonneg ha hx,mul_nonneg bx hy],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ha' hx,mul_le_mul_of_nonneg_right hb' hy,
      mul_nonneg (mul_nonneg hc hx) hy]
  linarith only [mul_le_mul_of_nonneg_left hy' bx,mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hv)]

private theorem chord (hi : i < 9) (hj : j < 9) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ Article169.BN05.spanQ i)
    (hy : 0 ≤ y) (hy' : y ≤ Article169.BN05.spanQ j) :
    max (minPrice i j:ℝ) (0.2945 - ((Article169.BN05.edge i:ℝ) + x + ((Article169.BN05.edge j:ℝ) + y)))
        * A78N13.Grid.plane i j x y ≤
      (startPrice i j:ℝ) * A78N13.Grid.plane i j x y - (A78N13.Grid.A i j:ℝ) * discount i j x y := by
  obtain ⟨a,_,c,d,e,f,g,k,l⟩ := certificate i (mem_range.mpr hi) j (mem_range.mpr hj)
  have ha := (Rat.cast_nonneg (K:=ℝ)).mpr a
  have hc := (Rat.cast_nonneg (K:=ℝ)).mpr c
  have hd := (Rat.cast_le (K:=ℝ)).mpr d
  have he := (Rat.cast_le (K:=ℝ)).mpr e
  have hf := (Rat.cast_le (K:=ℝ)).mpr f
  have hg := (Rat.cast_le (K:=ℝ)).mpr g
  have hk := (Rat.cast_le (K:=ℝ)).mpr k
  have hl := (Rat.cast_le (K:=ℝ)).mpr l
  push_cast at hd he hf hg hk hl
  obtain ⟨nn,ub,ab⟩ := interp ha hc hd he hf hg hx hx' hy hy'
  have h : max (minPrice i j:ℝ) (0.2945 - ((Article169.BN05.edge i:ℝ) + x +
      ((Article169.BN05.edge j:ℝ) + y))) ≤ (startPrice i j:ℝ) - discount i j x y := by
    unfold discount
    exact max_le (by linarith only [hk,ab]) (by linarith only [hl,ub])
  obtain ⟨_,ha',hb',hc',hd'⟩ := A78N13.Grid.coeffs hi hj
  have hmin : (A78N13.Grid.A i j:ℝ) ≤ A78N13.Grid.plane i j x y := by
    unfold A78N13.Grid.plane
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_right h (ha'.trans hmin)).trans ?_
  have hnn : 0 ≤ discount i j x y := nn
  linarith only [mul_le_mul_of_nonneg_right hmin hnn]

private def moment (N i j p q : ℕ) :=
  discount i j (Article169.BN05.gap N i p) (Article169.BN05.gap N j q) * Z13.a p * Z13.a q
private def lo (i j : ℕ) :=
  sx i j * (firstLo i * mass j) + sy i j * (mass i * firstLo j) -
    mix i j * (Article169.BN05.limit i * Article169.BN05.limit j)
private def budget (i j : ℕ) :=
  startPrice i j * Article169.A78N13.budget i j - A78N13.Grid.A i j * lo i j

private theorem moment_lower (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (lo i j:ℝ) ≤ ∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ Article169.BN05.tile N i, moment N i j p q := by
  obtain ⟨ai,bi,ci,di⟩ := lower hn hi
  obtain ⟨aj,bj,cj,dj⟩ := lower hn hj
  obtain ⟨_,_,ni,ui⟩ := Article169.BN05.moments_bound hn hi
  obtain ⟨_,_,nj,uj⟩ := Article169.BN05.moments_bound hn hj
  obtain ⟨a,b,c,_⟩ := certificate i (mem_range.mpr hi) j (mem_range.mpr hj)
  unfold lo
  push_cast
  refine (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul di bj aj (ci.trans di)) (Rat.cast_nonneg.mpr a))
    (mul_le_mul_of_nonneg_left (mul_le_mul bi dj cj (ai.trans bi)) (Rat.cast_nonneg.mpr b)))
    (mul_le_mul_of_nonneg_left (mul_le_mul ui uj nj (ni.trans ui)) (Rat.cast_nonneg.mpr c))).trans_eq ?_
  unfold Article169.BN05.zero Article169.BN05.first
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold moment discount
  ring

private theorem item_le (hn : threshold ≤ N) (he : Even N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ Article169.BN05.tile N i) (hq : q ∈ Article169.BN05.tile N j) :
    item N p q ≤ BE11.base N * ((startPrice i j:ℝ) * Article169.A78N13.piece N i j (p,q) -
      (A78N13.Grid.A i j:ℝ) * moment N i j p q) := by
  let w := max (minPrice i j:ℝ) (0.2945 - (V04.size N p + V04.size N q))
  have hmp := minPrice_eq hn hi hj hp hq
  have hw : 0 ≤ w := by
    refine le_trans ?_ (le_max_left _ _)
    rw [← hmp]
    unfold basePrice
    split_ifs <;> norm_num
  have eq : item N p q = w * Article169.A78N13.point N p q := by
    by_cases h : p = q
    · simp [item,Article169.A78N13.point,h]
    rw [item,Article169.A78N13.point,ite_eq_right h,ite_eq_right h,marked,tariff,sum_pair h,hmp]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (Article169.A78N13.price_le hn he hi hj hp hq) hw).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Article169.A76N18.base_nn N he)
  obtain ⟨x,x'⟩ := Article169.BN05.gap_bounds hn hi hp
  obtain ⟨y,y'⟩ := Article169.BN05.gap_bounds hn hj hq
  have h := chord hi hj x x' y y'
  have hp0 := Article169.BF15.local_nonneg (Article169.BN05.tile_early hn hi hp)
  have hq0 := Article169.BF15.local_nonneg (Article169.BN05.tile_early hn hj hq)
  have eq' (r k : ℕ) : (Article169.BN05.edge k:ℝ) + Article169.BN05.gap N k r = V04.size N r := by
    unfold Article169.BN05.gap V04.size
    ring
  rw [eq',eq'] at h
  simp only [Article169.A78N13.piece,moment,w]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hp0) hq0]

private theorem one (hn : threshold ≤ N) (he : Even N) (hi : i < 9) (hj : j < 9) :
    (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ Article169.BN05.tile N i, item N p q) ≤
      BE11.base N * (budget i j:ℝ) := by
  have hs : 0 ≤ (startPrice i j:ℝ) :=
    Rat.cast_nonneg.mpr (le_trans (by unfold minPrice; split_ifs <;> norm_num : (0:ℚ) ≤ minPrice i j) (le_max_left _ _))
  have hr := (A78N13.Grid.coeffs hi hj).2.1
  unfold budget
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (Article169.A78N13.rectangle hn hi hj) hs)
    (mul_le_mul_of_nonneg_left (moment_lower hn hi hj) hr)) (Article169.A76N18.base_nn N he))
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hq ↦ sum_le_sum fun _ hp ↦ item_le hn he hi hj hp hq

private def column (i j : ℕ) := budget (3*i) j + budget (3*i+1) j + budget (3*i+2) j
private def pairCost (i j : ℕ) := column i (3*j) + column i (3*j+1) + column i (3*j+2)

private theorem col (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 9) :
    (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ J12a.band N i, item N p q) ≤
      BE11.base N * (column i j:ℝ) := by
  simp_rw [Article169.A78N13.splitBand hn hi]
  unfold column
  push_cast
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
  exact add_le_add (add_le_add (one hn he (by omega) hj) (one hn he (by omega) hj))
    (one hn he (by omega) hj)

private theorem ordered (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, item N p q) ≤
      BE11.base N * (pairCost i j:ℝ) := by
  rw [Article169.A78N13.splitBand hn hj]
  unfold pairCost
  push_cast
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (col hn he hi (by omega)) (col hn he hi (by omega)))
    (col hn he hi (by omega))

private def half : ℚ := (pairCost 1 1 + pairCost 1 2 + pairCost 2 1 + pairCost 2 2)/2

private theorem numeric : 0 ≤ half ∧ 12.902339539813 * half ≤ 0.027182235037297214 := by
  decide +kernel

private theorem main_price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (BP12.middle N).powersetCard 2, marked N t) ≤ 0.027182235037297214 * H N := by
  have h : (∑ t ∈ (BP12.middle N).powersetCard 2, marked N t) ≤ (half:ℝ) * BE11.base N := by
    have h2 := twice N
    rw [BP12.middle,sum_union (Article169.BP12.apart N)] at h2
    simp_rw [sum_union (Article169.BP12.apart N),sum_add_distrib] at h2
    rw [BP12.middle,half]
    push_cast
    have ho := fun (i j : ℕ) (hi : i < 3) (hj : j < 3) ↦ ordered hn he hi hj
    linarith only [h2,ho 1 1 (by decide) (by decide),ho 1 2 (by decide) (by decide),
      ho 2 1 (by decide) (by decide),ho 2 2 (by decide) (by decide)]
  have c := (Rat.cast_le (K:=ℝ)).mpr numeric.2
  push_cast at c
  have hh : 0 ≤ (half:ℝ) := Rat.cast_nonneg.mpr numeric.1
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  exact h.trans ((mul_le_mul_of_nonneg_left hs hh).trans (by
    rw [← mul_assoc,mul_comm (half:ℝ)]
    exact mul_le_mul_of_nonneg_right c (P13.hpos (above hn)).le))

open private Article169.A78N13.cube2_local Article169.A78N13.triple_debits
  Article169.A78N13.codeErr Article169.A78N13.code_nn from A78N13
open private Article169.R70A16.tri21_local Article169.R70A16.tri12_local from R70A16

theorem upper (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.028543568599625837 * H N + 0.084500000000000845 * R70A12.markedErr N := by
  have ht := Article169.A78N13.triple_debits N
  have ha := Article169.A78N13.code_nn N 3
  have hb := Article169.A78N13.code_nn N 2
  have hc := Article169.A78N13.code_nn N 1
  have hd := Article169.A78N13.code_nn N 0
  unfold Article169.A78N13.codeErr at ht ha hb hc hd
  linarith only [weighted_count hn,sieve hn he,main_price hn he,
    Article169.R70A16.tri21_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.A78N13.cube2_local hn he,Article169.A78N13.joint hn he,
    ht,ha,hb,hc,hd,side_le N,P13.hpos (above hn)]

#print axioms upper

/- The cost changes with the charging rule. Keep both signs, and identify the
   modification to each R78 ledger explicitly. -/
open Tables
open private Article169.BQ12.incl from Route60.Q12
open private Article169.A78N16.raw from A78N16
open private Article169.A77N16.shared_nn Article169.A77N16.shared Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04
def weight (N p : ℕ) := Exact78.raw N p - fee N p
def rows (N : ℕ) := (Unified77.free N).filter fun p ↦ 0 < weight N p
def charge (N : ℕ) := ∑ p ∈ rows N, weight N p
def rebate (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p) +
  ∑ p ∈ Unified77.free N, max (-weight N p) 0

theorem rebate_nonneg (N : ℕ) : 0 ≤ rebate N :=
  add_nonneg (sum_nonneg fun p _ ↦ fee_nonneg N p)
    (sum_nonneg fun _ _ ↦ le_max_right _ _)

theorem separate (hn : threshold ≤ N) :
    Exact78.signed N + rebate N = charge N + spent N := by
  have hsub : Unified77.free N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (Support77.clean hn hp)).1
  unfold Exact78.signed rebate charge rows spent
  rw [← sum_sdiff hsub, sum_filter]
  rw [add_left_comm,← sum_add_distrib,add_left_comm (∑ p ∈ Unified77.free N, _)
    (∑ p ∈ V20.survivors N \ Unified77.free N, fee N p),← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun p _ ↦ ?_)
  by_cases hw : 0 < weight N p
  · rw [ite_eq_left hw, max_eq_right (by linarith only [hw])]
    unfold weight
    ring
  rw [ite_eq_right hw, max_eq_left (by linarith only [hw])]
  unfold weight
  ring

theorem rank (hn : threshold ≤ N) (hp : p ∈ rows N) :
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 4 := by
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hu := Exact78.cap hn hs
  rw [Exact78.zero (mem_filter.mp hf).2] at hu
  unfold weight fee at hw
  split at hw
  · linarith only [hu,hw]
  rename_i hc
  rw [Article169.BQ16.side_eq hs,← card_labels]
  refine ⟨by omega,?_⟩
  by_contra! hk
  have hk' : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
  unfold Exact78.raw at hw
  linarith only [hw,hk',BG09.score_rank (Support77.clean hn hf),
    le_max_right (0:ℝ) (Exact78.side N p - 0.2945)]

theorem geometry (hn : threshold ≤ N) (hp : p ∈ rows N) :
    p ∈ primes N ∧ Squarefree (N-p) ∧ ¬ Two (N-p) ∧
    ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) ∧
    (∀ r ∈ (N-p).primeFactors, 0.105 ≤ V04.size N r) ∧
    Base60.b N p ≤ 2 ∧ (N-p).primeFactorsList.length ≤ 3 + Base60.b N p ∧
    countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤ 1 := by
  have ⟨hb,hk⟩ := rank hn hp
  obtain ⟨hf,ht⟩ := mem_filter.mp hp
  have hcap := Balance78.raw_cap hn hf
  have hfee : 0 ≤ fee N p := fee_nonneg N p
  unfold weight at ht
  have hr := BG09.score_rank (Support77.clean hn hf)
  obtain ⟨hl,hz⟩ := mem_filter.mp hf
  obtain ⟨hc,hrough,hn2⟩ := mem_filter.mp hl
  have hs := Article169.BQ12.incl hn hl
  have hlow := (Pricing.live_rank hn hl).1
  refine ⟨(mem_sdiff.mp hc).1,(Exceptions.conditions hc hrough).2.2.2.2,hn2,
      by omega,?_,hb,?_,?_⟩
  · intro r h
    by_contra! hbad
    have he : level N r = 0 := (Q01.level_zero_iff N r).mpr
      (show V04.size N r < 21/200 by linarith only [hbad])
    have hm : 0 ∈ V20.low N (N-p) := by
      rw [V20.low,List.mem_filter,marks,List.mem_insertionSort]
      exact ⟨List.mem_map.mpr ⟨r,List.mem_dedup.mpr ((Nat.mem_primeFactorsList
        (Nat.mem_primeFactors.mp h).2.2).mpr ⟨Nat.prime_of_mem_primeFactors h,
          Nat.dvd_of_mem_primeFactors h⟩),he⟩,by decide⟩
    have h0 : (V20.low N (N-p)).count 0 = 0 := (BN01.band_card hs (by decide : 0 < 16)).symm.trans hz
    exact (List.count_pos_iff.mpr hm).ne' h0
  · by_contra! ha
    have h4 : (4:ℝ) ≤ (N-p).primeFactorsList.length := by
      exact_mod_cast (show 4 ≤ (N-p).primeFactorsList.length by omega)
    rw [Article169.BQ16.side_eq hs] at ha
    have hu := Exact78.side_cap N p
    rw [show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega] at hu
    unfold Exact78.raw at ht
    push_cast at hu
    linarith only [hr,hu,h4,ht,hfee]
  · by_contra! ha
    have hi : (2:ℝ) ≤ (countAt N p 3:ℝ) + countAt N p 4 + countAt N p 5 +
        countAt N p 6 + countAt N p 7 := by
      exact_mod_cast (show 2 ≤ countAt N p 3 + countAt N p 4 + countAt N p 5 +
        countAt N p 6 + countAt N p 7 by omega)
    unfold Clip76.tail at hcap
    linarith only [hi,hcap,ht,hfee,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 6)]

theorem disjoint (hn : threshold ≤ N) : Disjoint (Reduced77.target N) (rows N) := by
  refine disjoint_left.mpr fun p hp hu ↦ ?_
  have h := (geometry hn hu).2.2.1
  rcases (mem_filter.mp hp).2 with hpr|⟨r,q,hr,hq,ho,he,_⟩
  · exact h (Or.inl hpr)
  exact h (Or.inr ⟨r,q,hr,hq,ho,he⟩)

/- The lower test on 00 and upper tests on 11, 12, 22 have disjoint
   pair supports. Choose the test direction before summing absolute errors.
   The whole 000 error is reserved for the off-diagonal estimate below. -/
open private Article169.BN17.first_sub from Route58.N17
open private Article169.BQ16.diag_eq from Route60.Q16
open A78N17 (plus00 singleCost)
private def pure00 (N : ℕ) :=
  ∑ t ∈ (J12a.band N 0).powersetCard 2, BG08.loss N (BE07.radius N) t

open private Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "indices79" => Article169.R66A14.ids

private def levy (N : ℕ) (s : Finset ℕ) :=
  if s ∈ (BP12.middle N).powersetCard 2 then BG17.err N s else Article169.A77N04.levy N s

private theorem inner (N : ℕ) :
    pure00 N + sideErr N ≤ ∑ t ∈ duo N, levy N t := by
  have dis : Disjoint ((J12a.band N 0).powersetCard 2) ((BP12.middle N).powersetCard 2) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hc
    have hz := (mem_filter.mp (hs (mem_insert_self _ _))).2
    rcases mem_union.mp ((mem_powersetCard.mp hb).1 (mem_insert_self _ _)) with h|h <;>
      have := (mem_filter.mp h).2 <;> omega
  have sub : (J12a.band N 0).powersetCard 2 ∪ (BP12.middle N).powersetCard 2 ⊆ duo N := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BP12.sub N),hc⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ ↦ ?_))
  · rw [sum_union dis]
    unfold pure00 sideErr Article169.A78N13.debit
    refine add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
    · rw [levy,ite_eq_right (disjoint_left.mp dis ht),Article169.A77N04.levy,
        show Article169.A77N04.up t = false by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
      exact le_rfl
    rw [levy,ite_eq_left ht]
  unfold levy
  split <;> exact abs_nonneg _

private theorem joint (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N) ≤ 1.00000000000001 * R70A12.markedErr N := by
  let U := Article169.A77N04.innerRows N ∪ (indices79).biUnion (Article169.A77N04.cell N)
  have hd : Disjoint (Article169.A77N04.innerRows N) ((indices79).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑indices79 : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else if t ∈ (BP12.middle N).powersetCard 2 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (flag t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.Next75A17.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn (fun t ht ↦ (jointInfo t ht).1)
    (fun t ht ↦ (jointInfo t ht).2.1) (fun t ht ↦ (jointInfo t ht).2.2) flag (by norm_num) hb
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, levy N t) ≤
      1.00000000000001 * R70A12.markedErr N := by
    refine le_trans ?_ (h.trans_eq ?_)
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · simp only [flag,ite_eq_right (nd t ht),levy]
        split <;> exact le_rfl
    · unfold R70A12.markedErr
      ring
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U at h
  rw [sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add (inner N) ?_) ?_)) h
  · refine sum_le_sum fun t ht ↦ ?_
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp h2).2
      omega
    rw [levy,ite_eq_right hn2,Article169.A77N04.levy,
      show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
    exact le_rfl
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (le_of_eq (Article169.A77N04.cell_sum N hi).symm) (sum_le_sum fun t ht ↦ ?_)
  have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp hearly).2)
  rw [levy,ite_eq_right hn2]

end Joint

private theorem price00 (hn : threshold ≤ N) (he : Even N) :
    0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N - pure00 N ≤
      BQ16.diag N 0 := by
  rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
  let S := (J12a.band N 0).powersetCard 2
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (R70A08.factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  unfold pure00
  refine (sub_le_sub (add_le_add hm le_rfl) le_rfl).trans ?_
  unfold plus00
  unfold S
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold BG08.loss
  rcases max_choice (0:ℝ) (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
    (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))
    with h|h
  · rw [h]
    linarith only [neg_le_abs (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
      (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))]
  · rw [h]
    linarith only [le_abs_self (Kernel53.test false N (modulus t) ordinary (BE07.radius N t)
      (Kernel53.realAP N) - Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N))]

open Anchor57 (start)
private theorem lower_joint (hn : threshold ≤ N) (he : Even N) :
    0.9853616129494378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N -
      0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Exact78.total N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := price00 hn he
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    joint hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

open private Article169.R70A16.local_sieve Article169.R70A16.code_band
  Article169.R70A16.code Article169.R70A16.loss from R70A16
def anchorErr (N : ℕ) := Article169.R70A16.loss N (fun k ↦ k = 12)

theorem anchorErr_nonneg (N : ℕ) : 0 ≤ anchorErr N := Article169.A78N13.code_nn N 12

private theorem anchor_upper (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.0207588755618 * H N + anchorErr N := by
  rw [Base58.triples,BM17.anchor_eq]
  have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N),hc⟩
  have hk : ∀ t ∈ (J12a.band N 0).powersetCard 3, Article169.R70A16.code N t = 12 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he hs (P := fun k ↦ k = 12) hk).trans (add_le_add ?_ le_rfl)
  refine (R66A10.main000 hn he).trans ?_
  have hs' := R71A10.scale_sharp hn he
  linarith only [hs',P13.hpos (above hn)]

private theorem codes (N : ℕ) :
    Article169.A78N13.codeErr N 2 + Article169.A78N13.codeErr N 1 +
      Article169.A78N13.codeErr N 0 + anchorErr N ≤ Next75A17.tripleErr N := by
  simp only [Article169.A78N13.codeErr,anchorErr,Article169.R70A16.loss,
    Next75A17.tripleErr,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  generalize Article169.R70A16.code N t = k
  split_ifs <;> first | omega | norm_num
  exact abs_nonneg _

theorem upper_fine (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.028543568599625837 * H N + 0.0845 * sideErr N +
      0.0565 * (Next75A17.tripleErr N - anchorErr N) := by
  have ht := codes N
  have hb := Article169.A78N13.code_nn N 2
  have hc := Article169.A78N13.code_nn N 1
  have hd := Article169.A78N13.code_nn N 0
  unfold Article169.A78N13.codeErr at ht hb hc hd
  linarith only [weighted_count hn,sieve hn he,main_price hn he,
    Article169.R70A16.tri21_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.A78N13.cube2_local hn he,ht,hb,hc,hd,P13.hpos (above hn)]

/-- Unused portions of the common absolute error budget. -/
def returned (N : ℕ) := (500/89) *
  (0.0935 * sideErr N + 0.1215 * (Next75A17.tripleErr N - anchorErr N) +
    0.018 * Article169.A77N04.tailFee N)

theorem returned_nonneg (N : ℕ) : 0 ≤ returned N := by
  unfold returned
  linarith only [codes N,Article169.A78N13.code_nn N 2,Article169.A78N13.code_nn N 1,
    Article169.A78N13.code_nn N 0,sideErr_nonneg N,Article169.A77N04.tail_nn N]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9568180443498120396 * H N + 0.98536161294845251498 * (H N / Real.log N) +
    0.356 * A78N17.plus00 N + 0.178 * (returned N + anchorErr N) -
    0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Exact78.total N - spent N := by
  unfold returned
  linarith only [lower_joint hn he,upper_fine hn he,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms balance
def net (N : ℕ) := (500/89) * (charge N - rebate N) - 2 * A78N17.plus00 N

theorem other (hn : threshold ≤ N) (he : Even N) :
    5.35462339606635752 * H N + 5.53573939858681188 * (H N / Real.log N) -
      1.00000000000002 * totalErr N - net N + returned N - (OffDiagonal.count N:ℝ) <
      ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold net
  linarith only [Reduced77.split hn,Exact78.book hn,balance hn he,anchor_upper hn he,
    separate hn,hp,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def cost (N : ℕ) := Pair77.rest N + (500/89) * (charge N - rebate N)
def shift (N : ℕ) := (500/89) * (Balance78.spent N - spent N)

theorem shift_nonneg (N : ℕ) : 0 ≤ shift N :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (sum_le_sum fun _ hp ↦ fee_le hp))

theorem reconcile (hn : threshold ≤ N) :
    cost N = Window78.cost N + shift N ∧ net N = Cover78.net N + shift N := by
  unfold cost Window78.cost net Cover78.net shift
  constructor <;> linarith only [separate hn,Balance78.separate hn]

open Window78 (credit shortCredit)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45436248276294986 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.50752816254421 * totalErr N - cost N + returned N + anchorErr N + credit N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold cost credit shortCredit A78N16.saved
  linarith only [balance hn he,Exact78.book hn,separate hn,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,hp,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.20092407407758055 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.50752816254421 * totalErr N - cost N + returned N + anchorErr N + credit N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) := by
  linarith only [combined hn he,A78N09.optimized hn he,P13.hpos (above hn)]

theorem finite_support (hn : threshold ≤ N) (he : Even N) :
    0.10118498738098821 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - net N + returned N <
      ((Reduced77.other N).card:ℝ) := by
  linarith only [other hn he,A78N09.optimized hn he,P13.hpos (above hn)]

/- Keep R78's two left-hand costs verbatim. Use the better price pointwise,
   so an unusually large difference in the two row charges cannot reduce
   the guarantee. The disjoint common error estimate applies to both. -/
open private Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.main_bounds from A78N13
open private Article169.BQ16.apart from Route60.Q16

private theorem local_debits (N : ℕ) :
    Article169.A78N13.debit N (Article169.A78N13.same N 1) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) +
      Article169.A78N13.debit N (Article169.A78N13.same N 2) ≤ sideErr N := by
  have diff {p : ℕ} (h : p ∈ J12a.band N 1) (g : p ∈ J12a.band N 2) : False :=
    Article169.BQ16.apart (by decide : 1 ≠ 2) h g rfl
  have h1 : Disjoint (Article169.A78N13.same N 1) (Article169.A78N13.mixed N) := by
    refine disjoint_left.mpr fun t ht hm ↦ ?_
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hm
    exact diff ((mem_powersetCard.mp ht).1 (mem_insert_of_mem (mem_singleton_self _)))
      (mem_product.mp hpq).2
  have h2 : Disjoint (Article169.A78N13.same N 1 ∪ Article169.A78N13.mixed N) (Article169.A78N13.same N 2) := by
    refine disjoint_left.mpr fun t ht ht' ↦ ?_
    rcases mem_union.mp ht with h|h
    · obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hc
      exact diff (hs (mem_insert_self _ _)) ((mem_powersetCard.mp ht').1 (mem_insert_self _ _))
    · obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
      exact diff (mem_product.mp hpq).1 ((mem_powersetCard.mp ht').1 (mem_insert_self _ _))
  have sub (i : ℕ) (hi : i = 1 ∨ i = 2) : Article169.A78N13.same N i ⊆ (BP12.middle N).powersetCard 2 := by
    intro t ht
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ht
    refine mem_powersetCard.mpr ⟨ha.trans ?_,hc⟩
    rcases hi with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have hx : Article169.A78N13.mixed N ⊆ (BP12.middle N).powersetCard 2 := by
    intro t ht
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact mem_union_left _ hp
    · rw [mem_singleton.mp h]; exact mem_union_right _ hq
  unfold sideErr Article169.A78N13.debit
  rw [← sum_union h1,← sum_union h2]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (sub 1 (by decide)) hx) (sub 2 (by decide)))
    (fun _ _ _ ↦ abs_nonneg _)

theorem original_fine (hn : threshold ≤ N) (he : Even N) :
    Balance78.spent N ≤ 0.033186046309568886 * H N + 0.0845 * sideErr N +
      0.0115 * (Next75A17.tripleErr N - anchorErr N) := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have ht := codes N
  have hb := Article169.A78N13.code_nn N 2
  have hc := Article169.A78N13.code_nn N 1
  unfold Article169.A78N13.codeErr at ht hb hc
  rw [Balance78.spent_eq]
  linarith only [h1,h2,h3,local_debits N,Article169.A78N13.cube2_local hn he,
    ht,hb,hc,P13.hpos (above hn),Article169.A78N13.nn N (Article169.A78N13.mixed N),
    Article169.A78N13.nn N (Article169.A78N13.same N 2)]

def gain (N : ℕ) : ℝ := max ((500/89) * (0.045 * (Next75A17.tripleErr N - anchorErr N)))
    (0.02608133544911825 * H N - shift N)

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N := by
  unfold gain
  refine le_trans ?_ (le_max_left _ _)
  linarith only [codes N,Article169.A78N13.code_nn N 2,Article169.A78N13.code_nn N 1,
    Article169.A78N13.code_nn N 0]

theorem joint_balance (hn : threshold ≤ N) (he : Even N) :
    0.9521755666398689906 * H N + 0.98536161294845251498 * (H N / Real.log N) +
    0.356 * A78N17.plus00 N + 0.178 * (returned N + anchorErr N + gain N) -
    0.17800000000000356 * totalErr N - 0.178 * Base58.triples N ≤ Exact78.total N - Balance78.spent N := by
  unfold gain
  rcases max_choice ((500/89) * (0.045 * (Next75A17.tripleErr N - anchorErr N)))
    (0.02608133544911825 * H N - shift N) with h|h <;> rw [h]
  · unfold returned
    linarith only [lower_joint hn he,original_fine hn he,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
  unfold shift
  linarith only [balance hn he,P13.hpos (above hn)]

theorem cover (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - Cover78.net N +
      returned N + gain N < ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Cover78.net
  linarith only [Reduced77.split hn,Exact78.book hn,joint_balance hn he,anchor_upper hn he,
    Balance78.separate hn,hp,A78N09.optimized hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem window (hn : threshold ≤ N) (he : Even N) :
    0.17484273862846230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.50752816254421 * totalErr N - Window78.cost N + returned N + anchorErr N + gain N +
      Window78.credit N + A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Window78.cost Window78.credit Window78.shortCredit A78N16.saved
  linarith only [joint_balance hn he,Exact78.book hn,Balance78.separate hn,A78N09.optimized hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    A78N03.pair_price hn he,hp,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- Direct pointwise count retaining the entire short interval. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / Real.log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - Cover78.net N +
      returned N + gain N + (Band59.short N).card < (D b170 N:ℝ) := by
  rw [Reduced77.split hn]
  linarith only [cover hn he]

#print axioms count
#print axioms geometry
#print axioms reconcile
#print axioms upper_fine
#print axioms effective
#print axioms finite_support
#print axioms returned_nonneg
#print axioms gain_nonneg
#print axioms cover
#print axioms window
end Article169.A79N13
