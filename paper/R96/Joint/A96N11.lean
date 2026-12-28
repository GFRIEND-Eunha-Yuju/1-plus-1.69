import Refined95

/-! Lower sieve on disjoint prime rectangles. The exact lower mass is
retained on each row where it beats both clipped prices. A partition
can change the orientation from one rectangle to another. The additional
distribution error is paid once for each extra rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A96N11
open Finset Real
open A90N09.Joint (payment moduli)
open B90N03.Lower (mass lw)
open Product86 (exceptionSet)
open Annulus94 (small tall support)
open A88N05 (region PrimeBand)
open A94N19 (back screened live row tight)
open A95N11 (net rate rebate)
open Clip94 (choose kept)
open C86N05 (rem)
open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open B95N11 (bonus)
open Square94 (simple repeated rest part)
variable {N : ℕ} {S T : Finset ℕ}

def extra (N : ℕ) := mass N - 1/10^45 * CN N / log N - rate * (CN N / log N)

theorem extra_floor (hn : threshold ≤ N) (he : Even N) :
    (1/10^21 - 1/10^45) * (CN N / log N) ≤ extra N := by
  have hm := A95N11.lower_mass hn he
  unfold extra rate
  rw [mul_div_assoc] at hm ⊢
  linarith only [hm]

theorem extra_pos (hn : threshold ≤ N) (he : Even N) : 0 < extra N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  exact lt_of_lt_of_le (mul_pos (by norm_num) (div_pos hc hl)) (extra_floor hn he)

def adjusted (N : ℕ) (x : ℕ × ℕ) := net N x + extra N

theorem transfer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, adjusted N x) ≤
      (∑ x ∈ region S T N, live N x) + H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (B90N03.Lower.distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [B90N03.Lower.collect] at h
  have h' := sum_le_sum (s:=region S T N) fun x hx ↦ A94N19.pointwise hn hx
  have h₂ := (abs_le.mp (A94N11.exceptional_cost S T hn he)).1
  unfold adjusted net extra
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h' ⊢
  linarith only [h,h',h₂]

def bid (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  max (row N T (adjusted N) r) (choose N T r) - row N T (net N) r

def offer (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, bid N T r

theorem offer_eq (N : ℕ) (S T : Finset ℕ) :
    offer N S T = extra N * (region S T N).card +
      ∑ r ∈ S, max 0 (choose N T r - row N T (adjusted N) r) := by
  have h : extra N * (region S T N).card =
      ∑ r ∈ S, (row N T (adjusted N) r - row N T (net N) r) := by
    rw [sum_sub_distrib,A94N19.rows,A94N19.rows]
    unfold adjusted
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [offer,h,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  unfold bid
  rcases le_total (row N T (adjusted N) r) (choose N T r) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]

theorem rebate_le (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    rebate N S T ≤ offer N S T := by
  refine sum_le_sum fun r _ ↦ max_le (sub_nonneg.mpr ?_) (sub_le_sub (le_max_right _ _) le_rfl)
  exact le_trans (sum_le_sum (s:=region {r} T N) fun _ _ ↦
    le_add_of_nonneg_right (extra_pos hn he).le) (le_max_left _ _)

theorem offer_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + offer N S T ≤
      (∑ x ∈ region S T N, live N x) + H N / 10^98 := by
  let p := fun r ↦ row N T (adjusted N) r ≤ choose N T r
  have hc := A95N11.clipped hn he ((filter_subset p S).trans hs) ht hb
  have hu := transfer hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb
  have eq : (∑ x ∈ region S T N, net N x) + offer N S T =
      kept N (S.filter p) T + ∑ x ∈ region (S.filter fun r ↦ ¬p r) T N, adjusted N x := by
    unfold offer kept
    rw [← A94N19.rows,← sum_add_distrib,← sum_filter_add_sum_filter_not S p,← A94N19.rows]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [bid,max_eq_right (show row N T (adjusted N) r ≤ choose N T r from (mem_filter.mp hr).2)]
      ring
    refine sum_congr rfl fun r hr ↦ ?_
    rw [bid,max_eq_left (le_of_not_ge (show ¬ row N T (adjusted N) r ≤ choose N T r
      from (mem_filter.mp hr).2))]
    ring
  rw [eq,← A94N19.rows N S T (live N),← sum_filter_add_sum_filter_not S p,A94N19.rows,A94N19.rows]
  linarith only [hc,hu,P13.hpos (above hn)]

#print axioms extra_pos
#print axioms transfer
#print axioms offer_bound

abbrev Block := Finset ℕ × Finset ℕ

def cell (N : ℕ) (b : Block) := region b.1 b.2 N

def score (N : ℕ) (b : Block) := max (offer N b.1 b.2) (offer N b.2 b.1)

theorem block_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N)
    (ha : PrimeBand S N) (hb : PrimeBand T N) :
    (∑ x ∈ cell N (S,T), net N x) + score N (S,T) ≤
      (∑ x ∈ cell N (S,T), live N x) + H N / 10^98 := by
  have h := offer_bound hn he ht hs ha
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  rw [score,add_max,max_le_iff]
  exact ⟨offer_bound hn he hs ht hb,h⟩

/-- Disjointness and coverage are required only on the truncated products.
No restriction is imposed on the number or relative sizes of the cells. -/
def partitions (N : ℕ) :=
  ((small N).powerset ×ˢ (tall N).powerset).powerset.filter fun P : Finset Block ↦
    (↑P : Set Block).PairwiseDisjoint (cell N) ∧
    P.biUnion (cell N) = Extent94.box N ∧
    ∀ b ∈ P, PrimeBand b.1 N ∧ PrimeBand b.2 N

def value (N : ℕ) (P : Finset Block) :=
  (∑ b ∈ P, score N b) - ((P.card:ℝ) - 1) * (H N / 10^98)

def full (N : ℕ) : Finset Block := {(small N,tall N)}

theorem full_mem (hn : threshold ≤ N) : full N ∈ partitions N := by
  rw [partitions,mem_filter,mem_powerset,full,singleton_subset_iff,mem_product,coe_singleton]
  exact ⟨⟨mem_powerset.mpr (Subset.refl _),mem_powerset.mpr (Subset.refl _)⟩,
    Set.pairwiseDisjoint_singleton _ _,by simp [cell,Extent94.box],by
      intro b hb
      rcases mem_singleton.mp hb with rfl
      exact ⟨A95N11.small_band hn,A88N05.band_above hn (by norm_num)⟩⟩

theorem full_value (N : ℕ) : value N (full N) =
    max (offer N (small N) (tall N)) (offer N (tall N) (small N)) := by
  simp [value,full,score]

variable {P : Finset Block}

theorem cell_sum (hp : P ∈ partitions N) (f : ℕ × ℕ → ℝ) :
    (∑ b ∈ P, ∑ x ∈ cell N b, f x) = ∑ x ∈ Extent94.box N, f x := by
  obtain ⟨_,hd,hc,_⟩ := mem_filter.mp hp
  rw [← sum_biUnion hd,hc]

theorem valid_block (hn : threshold ≤ N) (hp : P ∈ partitions N) {b : Block} (h : b ∈ P) :
    b.1 ⊆ support N ∧ b.2 ⊆ support N ∧ PrimeBand b.1 N ∧ PrimeBand b.2 N := by
  obtain ⟨hs,_,_,ha⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_powerset.mp hs h)
  exact ⟨(mem_powerset.mp hx).trans (filter_subset _ _),
    (mem_powerset.mp hy).trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)),ha b h⟩

theorem partition_bound (hn : threshold ≤ N) (he : Even N) (hp : P ∈ partitions N) :
    (∑ x ∈ Extent94.box N, net N x) + value N P ≤ (∑ x ∈ Extent94.box N, live N x) + H N / 10^98 := by
  have h := sum_le_sum (s:=P) fun b hb ↦
    let hv := valid_block hn hp hb
    block_bound hn he hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  change (∑ b ∈ P, ((∑ x ∈ cell N b, net N x) + score N b)) ≤
    ∑ b ∈ P, ((∑ x ∈ cell N b, live N x) + H N / 10^98) at h
  rw [sum_add_distrib,sum_add_distrib,cell_sum hp,cell_sum hp,sum_const,nsmul_eq_mul] at h
  unfold value
  linarith only [h]

def best (N : ℕ) :=
  (insert (A95N11.gain N) ((partitions N).image (value N))).max' (insert_nonempty _ _)

theorem value_le (hp : P ∈ partitions N) : value N P ≤ best N :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

def supplement (N : ℕ) := best N - A95N11.gain N

theorem supplement_nn (N : ℕ) : 0 ≤ supplement N :=
  sub_nonneg.mpr (le_max' _ _ (mem_insert_self _ _))

theorem improved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ Extent94.box N, net N x) + best N ≤ (∑ x ∈ Extent94.box N, live N x) + H N / 10^98 := by
  have h : best N ∈ insert (A95N11.gain N) ((partitions N).image (value N)) :=
    max'_mem _ _
  rcases mem_insert.mp h with h|h
  · rw [h]
    exact A95N11.wide_live hn he
  obtain ⟨P,hp,h⟩ := mem_image.mp h
  rw [← h]
  exact partition_bound hn he hp

theorem floor (hn : threshold ≤ N) (he : Even N) :
    1.2527022538843782146e-21 * H N ≤ best N := by
  have h := mul_le_mul_of_nonneg_right (extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (Extent94.box N).card)
  refine le_trans ?_ (value_le (full_mem hn))
  rw [full_value]
  refine le_trans ?_ (le_max_left _ _)
  rw [offer_eq]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _))
  change _ ≤ extra N * (Extent94.box N).card
  linarith only [h,B95N11.scale hn,P13.hpos (above hn)]

#print axioms block_bound
#print axioms improved
#print axioms floor

open private Article169.BG06.large from Route57.G06

theorem scale (hn : threshold ≤ N) :
    1.25270225388437821464530966599 * H N < CN N / log N * (Extent94.box N).card := by
  have hl := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hv : 2/log N ≤ 2/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hc : 1.25270225388437821464530966599 <
      (1-2/log N)*1.252702253884378214645309666 := by linarith only [hv]
  have h := sum_le_sum (s:=small N) fun r hr ↦
    Extent94.row_lower hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← Extent94.area,mul_right_comm] at h
  have h' := (mul_lt_mul_of_pos_right (hc.trans_le
    (mul_le_mul_of_nonneg_left (B95N11.weighted hn) (by linarith only [hv]))) (div_pos hp hl)).trans_le h
  have hc' : 0 < CN N := by linarith only [Sector.cn N]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left h' (div_pos hc' hl))
  unfold H
  ring

theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.9464562828883644533825836604 * H N + saved N + best N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h := improved hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  unfold rate at h
  linarith only [h,Composite94.wide_live hn,scale hn,A92N20.four_small hn,P13.hpos (above hn)]

open Distinct94 (W outputs accepted orientations W_sub separate)

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.893554225585284139974441643 * H N + 2 * saved N + 2 * best N + bonus N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,wide_bound hn he,B95N11.narrow_bound hn he,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069987220821 * H N + saved N + best N + bonus N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,Distinct94.tail hn,P13.hpos (above hn)]

theorem count_best (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998722082 * H N + saved N + best N + bonus N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,many hn he,Square94.tiny hn,P13.hpos (above hn)]


theorem count (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998722082 * H N + saved N + A95N11.gain N +
      bonus N / 2 + supplement N < ((simple N).card:ℝ) := by
  unfold supplement
  linarith only [count_best hn he]

theorem count_plain (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069988473522 * H N < ((simple N).card:ℝ) := by
  linarith only [count_best hn he,floor hn he,Composite94.saved_nn N,
    B95N11.bonus_nn N,P13.hpos (above hn)]

#print axioms scale
#print axioms count
#print axioms count_plain

def limit (N : ℕ) := 0.87181155277768672342988082 * H N + Pair95.retained N + supplement N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (part N 2).card) < (D b170 N:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  unfold limit Pair95.retained
  linarith only [h,Pair95.high hn he,count hn he]

theorem strict (hn : threshold ≤ N) : Pair95.limit N < limit N := by
  unfold Pair95.limit limit
  linarith only [supplement_nn N,P13.hpos (above hn)]

theorem quadMargin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (limit N - H N / 10^150 - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  rw [B95N17.exact_count hn,Nat.cast_add] at h
  linarith only [h,B95N17.bad_tiny hn]

#print axioms strict
#print axioms quadMargin

/- Apply the lower sieve inside the desired angle itself. This avoids
subtracting an upper sieve count for the complementary sector. -/
section Prefix
open A76N09 (z)
open A86N05 (kernel primitive)
open private Article169.BE13.w from Route56.E13
open private Article169.Wide94.prefix_lower Article169.Wide94.lower_abel from Wide94
local notation "ω" => Article169.BE13.w
variable {a v : ℝ}

def rows (N : ℕ) (a : ℝ) := (small N).filter fun p ↦ z N p ≤ a
def rect (N : ℕ) (a : ℝ) := region (rows N a) (tall N) N
def localRows (N : ℕ) (a : ℝ) := (rect N a).filter (screened N) ∪
  (rect N a).filter (fun x ↦ (rem N x).Prime)
def seen (N : ℕ) (a : ℝ) := (localRows N a).image (rem N)

theorem rect_sub (N : ℕ) (a : ℝ) : rect N a ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem weighted (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hu : a ≤ 0.41175) :
    primitive a - primitive (1/6) - 1/10^30 ≤
      ∑ p ∈ rows N a, ω N p * kernel (z N p) := by
  have hl := log_pos (Article169.BG06.large hn)
  have nn (p : ℕ) : 0 ≤ ω N p :=
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hl.le
  have hh (t : ℝ) (ht : 1/6 ≤ t) (ht' : t ≤ a) :
      t-1/6-11/log N ≤ ∑ p ∈ rows N a with z N p < t, ω N p := by
    refine (Article169.Wide94.prefix_lower hn ht (ht'.trans hu)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ nn p))
    intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,l.le.trans ht'⟩,l⟩
  have h := Article169.Wide94.lower_abel hn (s:=rows N a) le_rfl ha (by linarith only [hu])
    (fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.1) (fun _ h ↦ (mem_filter.mp h).2) hh
  have hc := (hh a ha le_rfl).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun p _ _ ↦ nn p))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc)
    (show 0 ≤ kernel a by
      have hp : 0 < a := by linarith only [ha]
      have hq : 0 < 1-a := by linarith only [hu]
      unfold kernel
      positivity)
  have hd : 11/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [he,h,hd]

theorem area (N : ℕ) (a : ℝ) :
    ((rect N a).card:ℝ) = ∑ r ∈ rows N a, ((Extent94.partners N r).card:ℝ) := by
  have h : ∑ r ∈ rows N a, ((region {r} (tall N) N).card:ℝ) = ((rect N a).card:ℝ) := by
    simpa [rect] using Clip94.fibers N (rows N a) (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ Extent94.partners N r := by
    ext x
    simp only [region,Extent94.partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem volume (hn : threshold ≤ N) (ha : 1/6 ≤ a) (hu : a ≤ 0.41175)
    (hv : v ≤ 2) (hv' : v ≤ primitive a - primitive (1/6)) :
    (v-1/10^29) * H N ≤ CN N / log N * (rect N a).card := by
  have hl := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hv0 : 2/log N ≤ 2/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hc : v-1/10^29 ≤ (1-2/log N)*(v-1/10^30) := by
    linarith only [hv0,mul_le_mul_of_nonneg_right hv
      (show 0 ≤ 2/log N by positivity),show 0 ≤ 2/log N by positivity]
  have h := sum_le_sum (s:=rows N a) fun r hr ↦
    Extent94.row_lower hn (mem_filter.mp hr).1
      ((mem_filter.mp hr).2.trans (hu.trans (by norm_num)))
  rw [← mul_sum,← area,mul_right_comm] at h
  have h' := (mul_le_mul_of_nonneg_right (hc.trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub hv' (le_refl (1/10^30))).trans
      (weighted hn ha hu)) (by linarith only [hv0]))) (div_pos hp hl).le).trans h
  have hc' : 0 < CN N := by linarith only [Sector.cn N]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' (div_pos hc' hl).le)
  unfold H
  ring

def localCredit (N : ℕ) (a : ℝ) :=
  (∑ x ∈ rect N a, back N x) + offer N (rows N a) (tall N)

theorem localCredit_nn (hn : threshold ≤ N) (he : Even N) (a : ℝ) : 0 ≤ localCredit N a :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _)
    ((A95N11.rebate_nn _ _ _).trans (rebate_le hn he _ _))

theorem lower_seen (hn : threshold ≤ N) (he : Even N) (a : ℝ) :
    rate * (CN N / log N) * (rect N a).card + localCredit N a ≤
    ((seen N a).card:ℝ) + 2 + H N / 10^98 := by
  have h := offer_bound hn he (S:=rows N a) ((filter_subset _ _).trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
    (A88N05.band_above hn (by norm_num))
  have hs : localRows N a ⊆ Extent94.box N :=
    (union_subset (filter_subset _ _) (filter_subset _ _)).trans (rect_sub N a)
  have hd : Disjoint ((rect N a).filter (screened N))
      ((rect N a).filter (fun x ↦ (rem N x).Prime)) :=
    disjoint_left.mpr fun _ h k ↦ (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have hi : ((rect N a).filter fun x ↦ rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans (rect_sub N a))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_union_le ((rect N a).filter
    (fun x ↦ (rem N x).Prime)) _).trans (Nat.add_le_add_left hi _))
  rw [Nat.cast_add,card_range,Nat.cast_ofNat] at hu
  rw [seen,card_image_of_injOn ((Composite94.residue_injective hn).mono hs),localRows,
    card_union_of_disjoint hd,Nat.cast_add,localCredit]
  unfold net live at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,sum_boole,filter_or] at h
  unfold rect at hu ⊢
  linarith only [hu,h]

#print axioms lower_seen
#print axioms volume

open B95N14 (high)
open Pair95 (good keep)
open Refined95 (short)

def survivors (N : ℕ) (a : ℝ) :=
  good N \ (Angle95.upper N a ∪ short N ∪ B95N17.bad N)

def exceptions (N : ℕ) (a : ℝ) := (survivors N a).filter fun m ↦ ¬ m.Prime

theorem seen_data (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ seen N a) :
    m ∈ outputs N ∧ ¬ high N a (N-m) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hr : x ∈ rect N a :=
    (mem_union.mp hx).elim (fun h ↦ (mem_filter.mp h).1) (fun h ↦ (mem_filter.mp h).1)
  have hb := rect_sub N a hr
  constructor
  · refine mem_image_of_mem _ (mem_union_left _ (show x ∈ W N from ?_))
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,(mem_filter.mp h).2⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hb,(mem_filter.mp h).2⟩)
  obtain ⟨hp,hu⟩ := mem_filter.mp hr
  obtain ⟨hl,hz⟩ := mem_filter.mp (mem_product.mp hp).1
  have hN : (1:ℝ) < N := Article169.BG06.large hn
  intro h
  unfold rem at h
  rw [Nat.sub_sub_self hu] at h
  have h' := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
    (h x.1 (Wide94.facts hn hl).1 (dvd_mul_right _ _))
  rw [log_rpow (zero_lt_one.trans hN)] at h'
  exact h'.not_ge ((div_le_iff₀ (log_pos hN)).mp hz)

theorem coverage (hn : threshold ≤ N) (a : ℝ) :
    (seen N a).card + (part N 2).card ≤ (survivors N a).card + (short N).card +
      (B95N17.bad N).card + (rest N).card + (repeated N).card + (outputs N \ accepted N).card := by
  have hs : seen N a ⊆ survivors N a ∪ short N ∪ B95N17.bad N ∪
      (rest N \ part N 2) ∪ repeated N ∪ (outputs N \ accepted N) := by
    intro m hm
    obtain ⟨ho,hlo⟩ := seen_data hn hm
    by_cases ha : m ∈ accepted N
    · apply mem_union_left
      by_cases hsf : Squarefree m
      · apply mem_union_left
        by_cases hk : keep m
        · apply mem_union_left
          have hg : m ∈ good N := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hsf⟩,hk⟩
          by_cases hb : m ∈ B95N17.bad N
          · exact mem_union_right _ hb
          apply mem_union_left
          by_cases hsh : m ∈ short N
          · exact mem_union_right _ hsh
          refine mem_union_left _ (mem_sdiff.mpr ⟨hg,?_⟩)
          rw [mem_union,mem_union]
          exact not_or.mpr ⟨not_or.mpr ⟨fun h ↦ hlo (mem_filter.mp h).2,hsh⟩,hb⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨ha,fun h ↦ hk (.inl h)⟩,hsf⟩,fun h ↦ hk (.inr (mem_filter.mp h).2)⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ha,hsf⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨ho,ha⟩)
  have h := card_le_card hs
  have hb := card_sdiff_add_card_eq_card (show part N 2 ⊆ rest N from filter_subset _ _)
  have hu (A B C D E F : Finset ℕ) :
      (A ∪ B ∪ C ∪ D ∪ E ∪ F).card ≤ A.card + B.card + C.card + D.card + E.card + F.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _)
  have ht := h.trans (hu _ _ _ _ _ _)
  omega

theorem prefix_count (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ a) (hu : a ≤ 0.41175) (hv : v ≤ 2) (hv' : v ≤ primitive a - primitive (1/6)) :
    (rate * (v-1/10^29) - 6.074962120756955346557341) * H N + localCredit N a +
      B95N20.credit N < ((survivors N a).card:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (coverage hn a)
  push_cast at h
  have ht := mul_le_mul_of_nonneg_left (volume hn ha hu hv hv') (show 0 ≤ rate by norm_num [rate])
  linarith only [h,ht,lower_seen hn he a,Pair95.high hn he,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem log_eq (ha : 0 < a) (hu : a < 1) :
    primitive a - primitive (1/6) = log 2 + log ((5*a)/(2*(1-a))) := by
  have hh := sub_pos.mpr hu
  unfold primitive
  rw [← log_div ha.ne' hh.ne',← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
    ← log_div (by positivity) (by norm_num),← log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp
  ring

def cut : ℝ := 0.374281

theorem endpoint : 1.09554337610138775408 ≤ primitive cut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=(7*cut-2)/(3*cut+2))
    (by norm_num [cut]) (by norm_num [cut]) 17
  rw [log_eq (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,sum_range_succ] at h ⊢
  linarith only [h,A94N11.log_two_bounds.1]

theorem at_cut (hn : threshold ≤ N) (he : Even N) :
    0.0000202978494501776 * H N + localCredit N cut + B95N20.credit N <
      ((survivors N cut).card:ℝ) := by
  have h := prefix_count hn he (by norm_num [cut]) (by norm_num [cut]) (by norm_num) endpoint
  unfold rate at h
  linarith only [h,P13.hpos (above hn)]

theorem original_endpoint :
    1.14382463148965177014 ≤ primitive Refined95.cut - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=(7*Refined95.cut-2)/(3*Refined95.cut+2))
    (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut]) 18
  rw [log_eq (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])]
  norm_num [Refined95.cut,sum_range_succ] at h ⊢
  linarith only [h,A94N11.log_two_bounds.1]

theorem refined (hn : threshold ≤ N) (he : Even N) :
    0.26774842621960914 * H N + localCredit N Refined95.cut + B95N20.credit N <
      ((Refined95.S N).card:ℝ) := by
  have h := prefix_count hn he (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])
    (by norm_num) original_endpoint
  unfold rate at h
  change _ < ((survivors N Refined95.cut).card:ℝ)
  linarith only [h,P13.hpos (above hn)]

#print axioms prefix_count
#print axioms at_cut
#print axioms refined

theorem prime_split (hn : threshold ≤ N) (a : ℝ) :
    ((survivors N a).card:ℝ) + (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + (exceptions N a).card := by
  have hr : (simple N).filter (fun m ↦ ¬m.Prime) = rest N := by
    ext m
    simp only [rest,simple,Distinct94.composites,mem_filter]
    tauto
  have hc := card_filter_add_card_filter_not (s:=simple N) Nat.Prime
  rw [hr] at hc
  have hs : (survivors N a).filter Nat.Prime ⊆ (simple N).filter Nat.Prime :=
    filter_subset_filter _ (sdiff_subset.trans (filter_subset _ _))
  have h : (survivors N a).card + (A93N10.hits N).card + (A95N18.supplement N).card ≤
      D b170 N + (exceptions N a).card := by
    have h' := card_le_card hs
    have h'' := card_filter_add_card_filter_not (s:=survivors N a) Nat.Prime
    have he := A95N18.exact_split hn
    unfold exceptions
    omega
  exact_mod_cast h

def prefixCredit (N : ℕ) (a : ℝ) := localCredit N a + B95N20.credit N +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem prefixCredit_nn (hn : threshold ≤ N) (he : Even N) (a : ℝ) :
    0 ≤ prefixCredit N a := by
  unfold prefixCredit
  have h := localCredit_nn hn he a
  have ht := B95N20.credit_nn hn he
  positivity

theorem refinedMargin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.26774498696160914 * H N + prefixCredit N Refined95.cut -
        (Refined95.exceptions N).card) < (D b170 N:ℝ) := by
  have h := prime_split hn Refined95.cut
  change ((Refined95.S N).card:ℝ) + _ + _ ≤ _ + ((Refined95.exceptions N).card:ℝ) at h
  unfold prefixCredit
  linarith only [h,refined hn he]

theorem smallMargin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.0000168585914501776 * H N + prefixCredit N cut -
        (exceptions N cut).card) < (D b170 N:ℝ) := by
  unfold prefixCredit
  linarith only [prime_split hn cut,at_cut hn he]

variable {m r q : ℕ}
theorem smaller (hn : threshold ≤ N) (hm : m ∈ survivors N cut)
    (hr : r.Prime) (hq : q.Prime) (hle : r ≤ q) (he : N-m = r*q) :
    (r:ℝ) ≤ (q:ℝ)^(0.598162:ℝ) := by
  obtain ⟨hg,h⟩ := mem_sdiff.mp hm
  have hhi : ¬high N cut (N-m) := fun t ↦
    h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,t⟩)))
  have ha : (r:ℝ) ≤ (N:ℝ)^cut := by
    refine le_of_not_gt fun hu ↦ hhi ?_
    intro p hp hd
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq hp hr).mp h]
    rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
    exact hu.trans_le (Nat.cast_le.mpr hle)
  have ht : Sector.tiny N < ((N-m:ℕ):ℝ) := lt_of_not_ge fun t ↦
    h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,t⟩)))
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hl := log_le_log hr' ha
  rw [log_rpow hN] at hl
  have hpos : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have hb := (D89N06.tiny_log_fine hn).trans (log_le_log hpos ht.le)
  rw [he,Nat.cast_mul,log_mul hr'.ne' hq'.ne'] at hb
  rw [← log_le_log_iff hr' (rpow_pos_of_pos hq' _),log_rpow hq']
  unfold cut at hl
  linarith only [hl,hb,log_natCast_nonneg N]

theorem forced (hn : threshold ≤ N) (hm : m ∈ exceptions N cut) :
    ∃ a b r q : ℕ, B95N17.Four N a b r q ∧ m = a*b ∧ N-m = r*q ∧
      (r:ℝ) ≤ (q:ℝ)^(0.598162:ℝ) := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hg,hb⟩ := mem_sdiff.mp hm
  obtain ⟨ha,hk⟩ := mem_filter.mp hg
  obtain ⟨h,hs⟩ := mem_filter.mp ha
  have hc : m ∈ Square94.part N 2 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,hp⟩,hs⟩,Or.resolve_left hk hp⟩
  have ht : ¬ 1 < m.gcd N := fun hd ↦ hb (mem_union_right _ (mem_filter.mpr ⟨hc,hd⟩))
  have hx := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn hc).1)
  have hcop : m.Coprime N := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  obtain ⟨a,b,r,q,hf,he,hq⟩ := B95N17.shape hn (mem_filter.mpr ⟨hc,hcop⟩)
  exact ⟨a,b,r,q,hf,he,hq,smaller hn hm hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1.le hq⟩

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.0000202978494501776 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598162:ℝ) ∧
        (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
          [a,b,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨survivors N cut,by linarith only [at_cut hn he,localCredit_nn hn he cut,B95N20.credit_nn hn he],?_⟩
  intro m hm
  obtain ⟨ht,r,q,hr,hq,hl,heq,_⟩ := Refined95.data hn (mem_sdiff.mp hm).1
  refine ⟨ht,?_⟩
  by_cases hp : m.Prime
  · exact ⟨r,q,hr,hq,hl,heq,smaller hn hm hr hq hl heq,.inl hp⟩
  obtain ⟨a,b,x,y,hf,ha,hb,hc⟩ := forced hn (mem_filter.mpr ⟨hm,hp⟩)
  obtain ⟨pa,pb,px,py,hab,hxy,nd,_,hd,_⟩ := hf
  exact ⟨x,y,px,py,hxy.le,hb,hc,.inr ⟨a,b,pa,pb,hab,ha,nd,hd⟩⟩

#print axioms prefixCredit_nn
#print axioms refinedMargin
#print axioms smallMargin
#print axioms forced
#print axioms explicit

/-- The same four distinct primes as in R95, restricted only by the
smaller right prime and by the size of the right product. -/
def quadPrefix (N : ℕ) (a : ℝ) := (B95N17.actual N).filter fun x ↦
  (x.2.1:ℝ) ≤ (N:ℝ)^a ∧ Sector.tiny N < ((N - B95N17.left x : ℕ):ℝ)

theorem quad_image (hn : threshold ≤ N) (a : ℝ) :
    (quadPrefix N a).image B95N17.left = exceptions N a := by
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hr,ht⟩ := mem_filter.mp hx
    have hm := mem_image_of_mem B95N17.left hx
    rw [B95N17.image hn] at hm
    obtain ⟨hp,hc⟩ := mem_filter.mp hm
    obtain ⟨hs,hk⟩ := mem_filter.mp hp
    obtain ⟨hf,hq⟩ := mem_filter.mp hs
    obtain ⟨ha,hp⟩ := mem_filter.mp hf
    have hg : B95N17.left x ∈ good N :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hq⟩,Or.inr hk⟩
    have h4 : B95N17.Four N x.1.1 x.1.2 x.2.1 x.2.2 :=
      (mem_filter.mp (mem_filter.mp hx).1).2
    obtain ⟨_,_,pr,_,_,_,_,hsum,_⟩ := h4
    have he : N - B95N17.left x = x.2.1*x.2.2 := by unfold B95N17.left; omega
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,?_⟩,hp⟩
    rw [mem_union,mem_union]
    refine not_or.mpr ⟨not_or.mpr ⟨fun hu ↦ hr.not_gt ((mem_filter.mp hu).2 _ pr
      (by rw [he]; exact dvd_mul_right _ _)),fun h ↦ ht.not_ge (mem_filter.mp h).2⟩,?_⟩
    intro hb
    have hh := (mem_filter.mp hb).2
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hh
    exact lt_irrefl _ hh
  intro h
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  obtain ⟨hg,hb⟩ := mem_sdiff.mp hm
  obtain ⟨hs,hk⟩ := mem_filter.mp hg
  obtain ⟨ha,hq⟩ := mem_filter.mp hs
  have ht : Sector.tiny N < ((N-m:ℕ):ℝ) := lt_of_not_ge fun h ↦
    hb (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,h⟩)))
  have hl : ¬high N a (N-m) := fun h ↦
    hb (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)))
  have h2 : m ∈ part N 2 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hq⟩,hk.resolve_left hp⟩
  have hc : ¬ 1 < m.gcd N := fun h ↦ hb (mem_union_right _ (mem_filter.mpr ⟨h2,h⟩))
  have hgcd := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn h2).1)
  have hgood : m ∈ B95N17.good N :=
    mem_filter.mpr ⟨h2,Nat.coprime_iff_gcd_eq_one.mpr (by omega)⟩
  rw [← B95N17.image hn] at hgood
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hgood
  have h4 : B95N17.Four N x.1.1 x.1.2 x.2.1 x.2.2 :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨_,_,pr,pq,_,hrq,_,hsum,_⟩ := h4
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,le_of_not_gt fun hu ↦ hl ?_,ht⟩,rfl⟩
  intro p hprime hd
  have he : N - B95N17.left x = x.2.1*x.2.2 := by unfold B95N17.left; omega
  rw [he] at hd
  rcases hprime.dvd_mul.mp hd with h|h
  · rwa [(Nat.prime_dvd_prime_iff_eq hprime pr).mp h]
  rw [(Nat.prime_dvd_prime_iff_eq hprime pq).mp h]
  exact hu.trans_le (Nat.cast_le.mpr hrq.le)

theorem quad_count (hn : threshold ≤ N) (a : ℝ) :
    (exceptions N a).card = (quadPrefix N a).card := by
  have hs : quadPrefix N a ⊆ B95N17.quads N := (filter_subset _ _).trans (filter_subset _ _)
  rw [← quad_image hn,card_image_of_injOn ((B95N17.unique N).mono hs)]

theorem four_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.26774498696160914 * H N + prefixCredit N Refined95.cut -
        (quadPrefix N Refined95.cut).card) < (D b170 N:ℝ) := by
  rw [← quad_count hn]
  exact refinedMargin hn he

#print axioms quad_count
#print axioms four_margin
end Prefix
end Article169.A96N11
