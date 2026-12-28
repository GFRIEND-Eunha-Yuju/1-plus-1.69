import Refined95
import B95N02
import B95N13
import B95N18

/-! Charge the complementary rows outside the refined cut before switching
the surviving exceptions onto their own least prime divisors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N13
open Finset Real Annulus94
open Refined95 (exceptions cut)
open A88N05 (region)
open C86N05 (rem)
open Square94 (part)
open A86N05 (primitive kernel)
open A76N09 (z)
open A94N19 (screened back)
open B95N13 (rows low)
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
open private Article169.Wide94.decreasing from Wide94
open private Article169.BE13.w from Route56.E13
open private Article169.B95N02.log_eq from B95N02
open private Article169.A94N20.eps from A94N20
local notation "ω" => Article169.BE13.w
variable {N m : ℕ} {s : Finset ℕ} {l u c : ℝ}

def wing (N : ℕ) := small N \ rows N cut
def rect (N : ℕ) (s : Finset ℕ) := region s (tall N) N
def hits (N : ℕ) (s : Finset ℕ) := (rect N s).filter (screened N)
def paid (N : ℕ) (s : Finset ℕ) :=
  (∑ x ∈ rect N s, back N x) + A95N11.rebate N s (tall N)

theorem area (N : ℕ) (s : Finset ℕ) :
    ((rect N s).card:ℝ) = ∑ r ∈ s, ((Extent94.partners N r).card:ℝ) := by
  have h : ∑ r ∈ s, ((region {r} (tall N) N).card:ℝ) = ((rect N s).card:ℝ) := by
    simpa [rect] using Clip94.fibers N s (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ Extent94.partners N r := by
    ext x
    simp only [region,Extent94.partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem volume (hn : threshold ≤ N) (hs : s ⊆ small N)
    (hl : 1/6 ≤ l) (hu : l ≤ u) (ht : u ≤ 0.5)
    (ha : ∀ p ∈ s, l < z N p) (hb : ∀ p ∈ s, z N p ≤ u)
    (hc : c ≤ 2) (hend : primitive u - primitive l ≤ c) :
    ((rect N s).card:ℝ) ≤ (c + 1/10^33) * ((N:ℝ)/log N) := by
  have h := Article169.Ceiling94.abel hn hs hl hu ht ha hb
  have hk : 0 ≤ kernel u := by
    have hp : 0 < u := by linarith only [hl,hu]
    have hp' : 0 < 1-u := by linarith only [ht]
    unfold kernel
    positivity
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn hs hl hu ha hb)) hk
  have hL := A95N10.logpos hn
  have hd : 10/log N * kernel l ≤ 1/10^35 := by
    refine (mul_le_mul_of_nonneg_left (Article169.Wide94.decreasing le_rfl hl (hu.trans ht))
      (by positivity : 0 ≤ 10/log N)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  have hw : (∑ p ∈ s, ω N p * kernel (z N p)) ≤ c + 1/10^35 := by
    linarith only [h,he,hd,hend]
  have hv : 5/log N ≤ 5/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := sum_le_sum (s:=s) fun r hr ↦
    Ceiling94.partners_bound hn (hs hr) ((hb _ hr).trans ht)
  rw [← mul_sum,← area,mul_right_comm] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
  linarith only [hv,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 5/log N)]

theorem log_wing :
    0.10887762239472644 ≤ primitive 0.41175 - primitive cut ∧
    primitive 0.41175 - primitive cut ≤ 0.10887762239472645 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=(0.41175-cut)/(0.41175+cut-2*0.41175*cut)) (by norm_num [cut]) 9
  rw [Article169.B95N02.log_eq (by norm_num [cut]) (by norm_num)
    (by norm_num [cut]) (by norm_num)]
  norm_num [cut,sum_range_succ] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem wing_vol (hn : threshold ≤ N) :
    ((rect N (wing N)).card:ℝ) ≤
      (0.10887762239472645 + 1/10^33) * ((N:ℝ)/log N) := by
  apply volume hn (show wing N ⊆ small N from sdiff_subset)
    (by norm_num [cut]) (by norm_num [cut]) (by norm_num) _ _ (by norm_num) log_wing.2
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h ↦ hb (mem_filter.mpr ⟨ha,h⟩)
  exact fun _ hp ↦ (Wide94.facts hn (mem_sdiff.mp hp).1).2.2

theorem core_vol (hn : threshold ≤ N) :
    ((rect N (rows N cut)).card:ℝ) ≤
      (1.14382463148965178 + 1/10^33) * ((N:ℝ)/log N) := by
  refine volume hn (filter_subset _ _) (l:=1/6) (u:=cut) le_rfl (by norm_num [cut])
    (by norm_num [cut]) (fun _ hp ↦ (Wide94.facts hn (mem_filter.mp hp).1).2.1)
    (fun _ hp ↦ (mem_filter.mp hp).2) (by norm_num) ?_
  linarith only [log_wing.1,Ceiling94.endpoint]

theorem charge (hn : threshold ≤ N)
    (hv : ((rect N s).card:ℝ) ≤ (c + 1/10^33) * ((N:ℝ)/log N)) :
    ((hits N s).card:ℝ) + Clip94.kept N s (tall N) <
      (A95N11.rate * c + 1/10^30) * H N + paid N s := by
  have hr : Clip94.kept N s (tall N) - (∑ x ∈ rect N s, A95N11.net N x) ≤
      A95N11.rebate N s (tall N) := by
    unfold Clip94.kept rect A95N11.rebate
    rw [← A94N19.rows,← sum_sub_distrib]
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  unfold A95N11.net at hr
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at hr
  have hL := A95N10.logpos hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hp : 0 < A95N11.rate := by norm_num [A95N11.rate]
  have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ A95N11.rate * (CN N/log N) by positivity)
  rw [show A95N11.rate * (CN N/log N) * ((c + 1/10^33) * ((N:ℝ)/log N)) =
    A95N11.rate * (c + 1/10^33) * H N by unfold H; ring] at h
  unfold hits paid
  unfold A95N11.rate at h hr ⊢
  linarith only [hr,h,P13.hpos (above hn)]

#print axioms charge

theorem part_of_mem (hm : m ∈ exceptions N) : m ∈ part N 2 := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hg,_⟩ := mem_sdiff.mp hm
  obtain ⟨ha,hk⟩ := mem_filter.mp hg
  obtain ⟨h,hs⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,hp⟩,hs⟩,Or.resolve_left hk hp⟩

theorem core_cover (hn : threshold ≤ N) :
    exceptions N ⊆ (hits N (rows N cut)).image (rem N) := by
  intro m hm
  have hp := part_of_mem hm
  obtain ⟨hg,hs⟩ := mem_sdiff.mp (mem_filter.mp hm).1
  have hnhi : ¬ B95N14.high N cut (N-m) := fun hh ↦
    hs (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,hh⟩)))
  unfold B95N14.high at hnhi
  push Not at hnhi
  obtain ⟨p,pp,hd,hl⟩ := hnhi
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have no : ∀ r ∈ A93N11.outer N, ¬ p ∣ r := by
    intro r hr h
    obtain ⟨_,pr,ha⟩ := mem_filter.mp hr
    have e := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    subst r
    exact (not_lt.mpr (hl.trans (rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [cut] : cut ≤ 0.41175)))) ha
  rcases mem_union.mp (Ceiling94.cover N (mem_filter.mp (mem_filter.mp hp).1).1) with hw|ht
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hr,hq⟩ := mem_product.mp ha
    unfold rem at hd
    rw [Nat.sub_sub_self he] at hd
    have hd' := (pp.dvd_mul.mp hd).resolve_right (no _ (Cover94.tall_sub hn hq))
    have heq := (Nat.prime_dvd_prime_iff_eq pp (Wide94.facts hn hr).1).mp hd'
    have hz := log_le_log (Nat.cast_pos.mpr pp.pos) hl
    rw [log_rpow (zero_lt_one.trans hN),heq] at hz
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hr,(div_le_iff₀ (log_pos hN)).mpr hz⟩,hq⟩,he⟩,hb⟩,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,he⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  unfold rem at hd
  rw [Nat.sub_sub_self he] at hd
  exact False.elim ((pp.dvd_mul.mp hd).elim (no _ hr) (no _ hq))

theorem core_card (hn : threshold ≤ N) :
    ((exceptions N).card:ℝ) ≤ (hits N (rows N cut)).card :=
  Nat.cast_le.mpr ((card_le_card (core_cover hn)).trans card_image_le)

theorem net_upper (hn : threshold ≤ N) :
    ((exceptions N).card:ℝ) + Clip94.kept N (rows N cut) (tall N) <
      6.342710546976565 * H N + paid N (rows N cut) := by
  have h := charge hn (core_vol hn)
  unfold A95N11.rate at h
  linarith only [h,core_card hn,P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((exceptions N).card:ℝ) < 9.150597051917215 * H N := by
  have hL := A95N10.logpos hn
  have hm := A90N09.Joint.mass_bound hn he
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hcn hL
  have hb : A90N09.Joint.mass N + epsilon N ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α:=ℝ) (rect N (rows N cut)).card)).trans
      (mul_le_mul_of_nonneg_left (core_vol hn) (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) *
    ((1.14382463148965178 + 1/10^33) * ((N:ℝ)/log N)) =
    8.000000000000000016 * (1.14382463148965178 + 1/10^33) * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=rows N cut) (T:=tall N) hn he
    ((filter_subset _ _).trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  have hh : ((hits N (rows N cut)).card:ℝ) ≤ ∑ x ∈ rect N (rows N cut), pay N true x := by
    unfold hits
    rw [← sum_boole]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn hx).2
    by_cases hs : screened N x
    · rw [ite_eq_left hs]
      exact le_of_eq (by symm; simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]; exact hs.2.2)
    rw [ite_eq_right hs]
    exact B90N03.test_nn N x
  refine (core_card hn).trans_lt (hh.trans_lt ?_)
  unfold rect at hf ⊢
  linarith only [hf,ha,P13.hpos (above hn)]

theorem paid_split (N : ℕ) :
    paid N (wing N) + paid N (rows N cut) ≤ Composite94.saved N + A95N11.gain N := by
  have hs : rows N cut ⊆ small N := filter_subset _ _
  have hr : A95N11.rebate N (wing N) (tall N) + A95N11.rebate N (rows N cut) (tall N) =
      A95N11.rebate N (small N) (tall N) := sum_sdiff hs
  have hh : (∑ x ∈ rect N (wing N), back N x) + ∑ x ∈ rect N (rows N cut), back N x =
      Composite94.saved N := by
    unfold rect Composite94.saved Extent94.box
    rw [← A94N19.rows,← A94N19.rows,← A94N19.rows]
    exact sum_sdiff hs
  have hg : A95N11.rebate N (small N) (tall N) ≤ A95N11.gain N := le_max_left _ _
  unfold paid
  linarith only [hr,hh,hg]

theorem wing_charge (hn : threshold ≤ N) :
    ((hits N (wing N)).card:ℝ) + Clip94.kept N (wing N) (tall N) <
      0.603745735911801 * H N + paid N (wing N) := by
  have h := charge hn (wing_vol hn)
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

#print axioms net_upper
#print axioms upper
#print axioms paid_split

/-- Every discarded composite in the wide image has a row indexed by
the complementary small prime. The other image is already counted in outside. -/
theorem discard (hn : threshold ≤ N) :
    part N 2 ⊆ exceptions N ∪ Refined95.short N ∪ B95N17.bad N ∪
      (hits N (wing N)).image (rem N) ∪ B95N18.outside N := by
  intro m hm
  obtain ⟨hr,hk⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  have hsimple : m ∈ Square94.simple N := mem_filter.mpr ⟨ha,hs⟩
  have hg : m ∈ Pair95.good N := mem_filter.mpr ⟨hsimple,Or.inr hk⟩
  by_cases hw : m ∈ (Distinct94.W N).image (rem N)
  · apply mem_union_left
    by_cases hh : m ∈ Angle95.upper N cut
    · apply mem_union_right
      have hi := (mem_filter.mp hh).2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      have hx' := (mem_union.mp hx).resolve_right fun h ↦ hp (mem_filter.mp h).2
      obtain ⟨hb,hsc⟩ := mem_filter.mp hx'
      obtain ⟨hu,he⟩ := mem_filter.mp hb
      obtain ⟨hr,hq⟩ := mem_product.mp hu
      unfold rem at hi
      rw [Nat.sub_sub_self he] at hi
      have hN : (1:ℝ) < N := by exact_mod_cast above hn
      have hl := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
        (hi x.1 (Wide94.facts hn hr).1 (dvd_mul_right _ _))
      rw [log_rpow (zero_lt_one.trans hN)] at hl
      have hw : x.1 ∈ wing N := mem_sdiff.mpr
        ⟨hr,fun h ↦ ((lt_div_iff₀ (log_pos hN)).mpr hl).not_ge (mem_filter.mp h).2⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hw,hq⟩,he⟩,hsc⟩,rfl⟩
    apply mem_union_left
    by_cases hb : m ∈ B95N17.bad N
    · exact mem_union_right _ hb
    apply mem_union_left
    by_cases ht : m ∈ Refined95.short N
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,fun h ↦
      (mem_union.mp ((mem_union.mp h).resolve_right hb)).elim hh ht⟩,hp⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hsimple,hw⟩)

theorem discard_card (hn : threshold ≤ N) :
    ((part N 2).card:ℝ) ≤ (exceptions N).card + (hits N (wing N)).card +
      (B95N18.outside N).card + 2 * (H N / 10^150) := by
  have h := (card_le_card (discard hn)).trans (card_union_le _ _)
  have hc := h.trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      card_image_le)) _)
  have h' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h'
  linarith only [h',Refined95.negligible hn,B95N17.bad_tiny hn]

def reserve (N : ℕ) :=
  Composite94.saved N + A95N11.gain N - paid N (wing N) +
    Clip94.kept N (wing N) (tall N) + B95N20.credit N +
    (A93N10.hits N).card + (A95N18.supplement N).card

theorem reserve_ge (hn : threshold ≤ N) (he : Even N) :
    paid N (rows N cut) ≤ reserve N := by
  have hk : 0 ≤ Clip94.kept N (wing N) (tall N) := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold reserve
  linarith only [paid_split N,hk,B95N20.credit_nn hn he,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N :=
  le_trans (add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (A95N11.rebate_nn _ _ _))
    (reserve_ge hn he)

/-- The same exceptions as in Refined95, with the large angles paid at
the lower sieve rate and the remaining row savings kept separately. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.267744986961608 * H N + reserve N <
      (D b170 N:ℝ) + (exceptions N).card := by
  have hw := Nat.cast_le (α:=ℝ) |>.mpr (B95N18.wide_count hn)
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hw hs
  unfold reserve
  linarith only [hw,hs,Square94.tiny hn,Distinct94.tail hn,B95N11.wide_bound hn he,
    Pair95.high hn he,discard_card hn,wing_charge hn,P13.hpos (above hn)]

#print axioms margin

/-- The lower rows and the upper wing are disjoint, so a reserve covering
the remaining small-prime rows is available after the first elimination. -/
theorem paid_le (hn : threshold ≤ N) (he : Even N) (hu : u ≤ cut) :
    paid N (rows N u) ≤ reserve N := by
  have hs : rows N u ⊆ rows N cut := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,hp.trans hu⟩
  refine le_trans ?_ (reserve_ge hn he)
  unfold paid
  refine add_le_add ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (product_subset_product hs (Subset.refl _)))
      (fun _ _ _ ↦ le_max_left _ _)
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ le_max_left _ _)

def edge : ℝ := 0.16943
def left (N : ℕ) := B95N02.low N edge
def right (N : ℕ) := B95N13.cluster N edge
def residual (N : ℕ) := exceptions N \ (left N ∪ right N)
def overlap (N : ℕ) := left N ∩ right N

theorem left_price : B95N02.price Transfer95.a edge ≤ 0.158124500226614 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=(edge-Transfer95.a)/(edge+Transfer95.a-2*edge*Transfer95.a))
    (by norm_num [edge,Transfer95.a]) 6
  unfold B95N02.price
  rw [Article169.B95N02.log_eq (by norm_num [Transfer95.a]) (by norm_num [edge])
    (by norm_num [Transfer95.a]) (by norm_num [edge])]
  norm_num [edge,Transfer95.a,Transfer95.coeff,Article169.A94N20.eps,kernel,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem left_bound (hn : threshold ≤ N) (he : Even N) :
    ((left N).card:ℝ) + B95N02.refund N Transfer95.a edge ≤ 0.158124500226614 * H N :=
  (B95N02.bound hn he (by norm_num [Transfer95.a,edge]) (by norm_num [edge])).trans
    (mul_le_mul_of_nonneg_right left_price (P13.hpos (above hn)).le)

theorem log_edge : primitive edge - primitive (1/6) ≤ 0.01976556252832664 := by
  have h := Real.sum_range_sub_log_div_le (x:=(edge-1/6)/(edge+1/6-2*edge*(1/6)))
    (by norm_num [edge]) 6
  rw [Article169.B95N02.log_eq (by norm_num) (by norm_num [edge])
    (by norm_num) (by norm_num [edge])]
  norm_num [edge,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem right_bound (hn : threshold ≤ N) :
    ((right N).card:ℝ) + Clip94.kept N (rows N edge) (tall N) <
      0.109603551509528 * H N + paid N (rows N edge) := by
  have h := B95N13.net_bound hn (by norm_num [edge]) (by norm_num [edge]) (by norm_num) log_edge
  unfold A95N11.rate B95N13.spent B95N13.box at h
  unfold right paid rect
  linarith only [h,P13.hpos (above hn)]

/-- The cross-intersection has been charged by both switches. Refund it once,
together with points in the union which are not refined exceptions. -/
def rest (N : ℕ) :=
  reserve N - paid N (rows N edge) + Clip94.kept N (rows N edge) (tall N) +
    B95N02.refund N Transfer95.a edge + (overlap N).card +
    ((left N ∪ right N) \ exceptions N).card

theorem rest_ge (hn : threshold ≤ N) (he : Even N) : ((overlap N).card:ℝ) ≤ rest N := by
  have hk : 0 ≤ Clip94.kept N (rows N edge) (tall N) := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold rest
  linarith only [hk,paid_le hn he (by norm_num [edge,cut] : edge ≤ cut),
    B95N02.refund_nn (l:=Transfer95.a) (u:=edge) hn,
    Nat.cast_nonneg (α:=ℝ) ((left N ∪ right N) \ exceptions N).card]

theorem partition (N : ℕ) :
    ((exceptions N).card:ℝ) + (overlap N).card + ((left N ∪ right N) \ exceptions N).card =
      ((residual N).card:ℝ) + (left N).card + (right N).card := by
  have h₁ := card_union_add_card_inter (left N) (right N)
  have h₂ := card_sdiff_add_card_inter (exceptions N) (left N ∪ right N)
  have h₃ := card_sdiff_add_card_inter (left N ∪ right N) (exceptions N)
  rw [inter_comm] at h₃
  unfold overlap residual
  exact_mod_cast (show (exceptions N).card + (left N ∩ right N).card +
    ((left N ∪ right N) \ exceptions N).card =
      (exceptions N \ (left N ∪ right N)).card + (left N).card + (right N).card by omega)

theorem switched_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.000016935225466 * H N + rest N <
      (D b170 N:ℝ) + (residual N).card := by
  unfold rest
  linarith only [margin hn he,partition N,left_bound hn he,right_bound hn]

theorem residual_eq (N : ℕ) : residual N = (exceptions N).filter
    fun m ↦ B95N14.high N edge m ∧ B95N14.high N edge (N-m) := by
  ext m
  constructor
  · intro h
    obtain ⟨hm,h⟩ := mem_sdiff.mp h
    have hp := part_of_mem hm
    refine mem_filter.mpr ⟨hm,fun p pp hd ↦ lt_of_not_ge fun hu ↦ ?_,
      fun p pp hd ↦ lt_of_not_ge fun hu ↦ ?_⟩
    · exact h (mem_union_left _ (mem_filter.mpr ⟨hp,
        (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pp.two_le hd)).trans hu⟩))
    exact h (mem_union_right _ (mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1,p,pp,hd,hu⟩))
  intro h
  obtain ⟨hm,hl,hr⟩ := mem_filter.mp h
  refine mem_sdiff.mpr ⟨hm,fun h ↦ ?_⟩
  rcases mem_union.mp h with h|h
  · have hne : m ≠ 1 := by
      intro e
      have hk := (mem_filter.mp (part_of_mem hm)).2
      simp [e] at hk
    exact (hl _ (Nat.minFac_prime hne) (Nat.minFac_dvd _)).not_ge (mem_filter.mp h).2
  obtain ⟨p,pp,hd,hu⟩ := (mem_filter.mp h).2
  exact (hr p pp hd).not_ge hu

#print axioms switched_margin
#print axioms residual_eq

/-! A second alternative folds a mixed pair onto its low complementary row.
If both orientations occur, the repeated image is retained once. -/
def bend : ℝ := 0.17348
def direct (N : ℕ) := (exceptions N).filter fun m ↦ low N bend (N-m)
def reverseSet (N : ℕ) := (exceptions N \ direct N).filter (low N bend)
def flip (N m : ℕ) := N-m
def folded (N : ℕ) := (reverseSet N).image (flip N)
def repeated (N : ℕ) := direct N ∩ folded N
def middle (N : ℕ) := (exceptions N \ direct N) \ reverseSet N
def remainder (N : ℕ) := middle N ∪ repeated N
def dust (N : ℕ) := B95N02.low N (1/6) ∪ A95N14.low N

theorem reverse_cover (hn : threshold ≤ N) :
    folded N ⊆ (hits N (rows N bend)).image (rem N) ∪ (dust N).image (flip N) := by
  intro j hj
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  obtain ⟨hx,p,pp,pd,pu⟩ := mem_filter.mp hm
  have hm := part_of_mem (mem_sdiff.mp hx).1
  have hu : (m.minFac:ℝ) ≤ (N:ℝ)^bend :=
    (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pp.two_le pd)).trans pu
  obtain ⟨hp,_,q,hq,_,e⟩ := B95N02.min_data hn hm
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  by_cases ha : (m.minFac:ℝ) ≤ (N:ℝ)^((1:ℝ)/6)
  · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ (mem_filter.mpr ⟨hm,ha⟩)))
  by_cases hb : (q:ℝ) ≤ (N:ℝ)^(0.58824:ℝ)
  · apply mem_union_right
    apply mem_image_of_mem
    refine mem_union_right _ (mem_Icc.mpr ⟨(A95N14.factors hn hm).1.le,Nat.le_floor ?_⟩)
    rw [e,Nat.cast_mul]
    refine (mul_le_mul hu hb (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [bend])
  have hrp := (mem_filter.mp hp).2.1
  have hz := log_le_log (Nat.cast_pos.mpr hrp.pos) hu
  rw [log_rpow h0] at hz
  have hs : m.minFac ∈ rows N bend := by
    have hle := (div_le_iff₀ (log_pos hN)).mpr hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hrp,
      lt_of_not_ge ha⟩,hle.trans (by norm_num [bend])⟩,hle⟩
  have ht : q ∈ tall N := mem_filter.mpr
    ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1,lt_of_not_ge hb⟩
  have ht' : (m.minFac,q) ∈ rect N (rows N bend) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,e.symm.trans_le (A95N14.factors hn hm).2.1.le⟩
  refine mem_union_left _ (mem_image.mpr
    ⟨(m.minFac,q),mem_filter.mpr ⟨ht',?_⟩,?_⟩)
  · simp only [screened,rem,← e]
    exact A95N14.screen hn hm
  simp only [rem,flip,← e]

theorem direct_cover (hn : threshold ≤ N) :
    direct N ⊆ (hits N (rows N bend)).image (rem N) := by
  intro m hm
  obtain ⟨hm,h⟩ := mem_filter.mp hm
  have hc := (mem_filter.mp (mem_filter.mp (part_of_mem hm)).1).1
  obtain ⟨x,hx,e,hs⟩ := B95N13.cover hn (by norm_num [bend]) hc h
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hs⟩,e⟩

theorem flip_card (hn : threshold ≤ N) : (folded N).card = (reverseSet N).card := by
  apply card_image_of_injOn
  intro m hm n hn' h
  have ha := (A95N14.factors hn (part_of_mem (mem_sdiff.mp (mem_filter.mp hm).1).1)).2.1
  have hb := (A95N14.factors hn (part_of_mem (mem_sdiff.mp (mem_filter.mp hn').1).1)).2.1
  unfold flip at h
  omega

theorem fold_count (hn : threshold ≤ N) :
    (exceptions N).card = (remainder N).card + (direct N ∪ folded N).card := by
  have hd : Disjoint (middle N) (repeated N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_inter.mp k).1
  have h₁ := card_sdiff_add_card_eq_card (show direct N ⊆ exceptions N from filter_subset _ _)
  have h₂ := card_sdiff_add_card_eq_card
    (show reverseSet N ⊆ exceptions N \ direct N from filter_subset _ _)
  have h₃ := card_union_add_card_inter (direct N) (folded N)
  rw [remainder,card_union_of_disjoint hd]
  unfold repeated middle
  have h₄ := flip_card hn
  omega

theorem bend_price (hn : threshold ≤ N) :
    ((hits N (rows N bend)).card:ℝ) + Clip94.kept N (rows N bend) (tall N) <
      0.267699629582786 * H N + paid N (rows N bend) := by
  have hlog : primitive bend - primitive (1/6) ≤ 0.0482761160058621 := by
    have h := Real.sum_range_sub_log_div_le (x:=(bend-1/6)/(bend+1/6-2*bend*(1/6)))
      (by norm_num [bend]) 6
    rw [Article169.B95N02.log_eq (by norm_num) (by norm_num [bend])
      (by norm_num) (by norm_num [bend])]
    norm_num [bend,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have hv : ((rect N (rows N bend)).card:ℝ) ≤
      (0.0482761160058621 + 1/10^33) * ((N:ℝ)/log N) :=
    B95N13.volume hn (by norm_num [bend]) (by norm_num [bend]) (by norm_num) hlog
  have h := charge hn hv
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

theorem folded_bound (hn : threshold ≤ N) (he : Even N) :
    ((direct N ∪ folded N).card:ℝ) + Clip94.kept N (rows N bend) (tall N) <
      0.26769962958278601 * H N + paid N (rows N bend) := by
  have h := (card_le_card (union_subset ((direct_cover hn).trans subset_union_left)
    (reverse_cover hn))).trans (card_union_le _ _)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (h.trans (Nat.add_le_add card_image_le
    (card_image_le.trans (card_union_le _ _))))
  push_cast at hc
  linarith only [hc,bend_price hn,B95N02.rounding hn he,A95N14.low_bound hn,P13.hpos (above hn)]

theorem folded_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00004535737882199 * H N +
      (reserve N - paid N (rows N bend) + Clip94.kept N (rows N bend) (tall N)) <
        (D b170 N:ℝ) + (remainder N).card := by
  have h := margin hn he
  rw [fold_count hn,Nat.cast_add] at h
  linarith only [h,folded_bound hn he]

#print axioms fold_count
#print axioms folded_margin

theorem high_iff (N m : ℕ) (t : ℝ) : B95N14.high N t m ↔ ¬low N t m := by
  unfold B95N14.high low
  push Not
  rfl

/-- In a mixed orbit keep the orientation with large first least prime
only if its reflected partner is itself a refined exception. -/
theorem remainder_iff (hn : threshold ≤ N) :
    m ∈ remainder N ↔ m ∈ exceptions N ∧ B95N14.high N bend m ∧
      (B95N14.high N bend (N-m) ∨ N-m ∈ exceptions N) := by
  rw [high_iff,high_iff]
  constructor
  · intro h
    rcases mem_union.mp h with ha|hb
    · obtain ⟨hx,hk⟩ := mem_sdiff.mp ha
      obtain ⟨hm,hd⟩ := mem_sdiff.mp hx
      exact ⟨hm,fun ht ↦ hk (mem_filter.mpr ⟨hx,ht⟩),
        Or.inl fun ht ↦ hd (mem_filter.mpr ⟨hm,ht⟩)⟩
    obtain ⟨hd,hf⟩ := mem_inter.mp hb
    obtain ⟨n,hn',rfl⟩ := mem_image.mp hf
    obtain ⟨hex,hnd⟩ := mem_sdiff.mp (mem_filter.mp hn').1
    have hl := (A95N14.factors hn (part_of_mem hex)).2.1
    refine ⟨(mem_filter.mp hd).1,fun ht ↦ hnd (mem_filter.mpr ⟨hex,ht⟩),Or.inr ?_⟩
    rwa [flip,Nat.sub_sub_self hl.le]
  rintro ⟨hm,hk,h⟩
  by_cases ht : low N bend (N-m)
  · have he := h.resolve_left (not_not.mpr ht)
    have hl := (A95N14.factors hn (part_of_mem hm)).2.1
    have hd : N-m ∉ direct N := by
      intro hx
      have ha := (mem_filter.mp hx).2
      rw [Nat.sub_sub_self hl.le] at ha
      exact hk ha
    exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hm,ht⟩,mem_image.mpr
      ⟨N-m,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hd⟩,ht⟩,Nat.sub_sub_self hl.le⟩⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨hm,fun hx ↦ ht (mem_filter.mp hx).2⟩,fun hx ↦ hk (mem_filter.mp hx).2⟩)

def twoSmall (N : ℕ) (t : ℝ) :=
  (exceptions N).filter fun m ↦ low N t m ∧ low N t (N-m)

theorem twoSmall_upper (hn : threshold ≤ N) (he : Even N) :
    ((twoSmall N 0.19).card:ℝ) < 1.275421895424817 * H N := by
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (B95N13.upper hn he)
  intro m hm
  obtain ⟨hm,hl⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨part_of_mem hm,hl⟩

theorem twoSmall_net (hn : threshold ≤ N) (he : Even N) :
    ((twoSmall N 0.19).card:ℝ) + Clip94.kept N (rows N 0.19) (tall N) <
      0.884055090838134 * H N + reserve N := by
  have hs : twoSmall N 0.19 ⊆ B95N13.cluster N 0.19 := by
    intro m hm
    obtain ⟨hm,_,hr⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (part_of_mem hm)).1).1,hr⟩
  exact (add_le_add (Nat.cast_le.mpr (card_le_card hs)) le_rfl).trans_lt
    ((B95N13.net19 hn).trans_le (add_le_add le_rfl
      (paid_le hn he (by norm_num [cut] : (0.19:ℝ) ≤ cut))))

theorem disjoint_both (hn : threshold ≤ N) : Disjoint (twoSmall N bend) (remainder N) := by
  refine disjoint_left.mpr fun m hm hr ↦ ?_
  exact (high_iff N m bend).mp ((remainder_iff hn).mp hr).2.1 (mem_filter.mp hm).2.1

theorem folded_plain (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00004535737882199 * H N <
        (D b170 N:ℝ) + (remainder N).card := by
  have hk : 0 ≤ Clip94.kept N (rows N bend) (tall N) := sum_nonneg fun _ _ ↦ le_max_left _ _
  linarith only [hk,paid_le hn he (by norm_num [bend,cut] : bend ≤ cut),folded_margin hn he]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N +
      0.267744986961608 * GoldbachBelowTwo.H N + reserve N <
        (D GoldbachBelowTwo.b170 N:ℝ) + (exceptions N).card ∧
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N +
      0.000016935225466 * GoldbachBelowTwo.H N + (overlap N).card <
        (D GoldbachBelowTwo.b170 N:ℝ) + (residual N).card ∧
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N +
      0.00004535737882199 * GoldbachBelowTwo.H N <
        (D GoldbachBelowTwo.b170 N:ℝ) + (remainder N).card := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨margin hn he,?_,folded_plain hn he⟩
  exact lt_of_le_of_lt (add_le_add le_rfl (rest_ge hn he)) (switched_margin hn he)

#print axioms reserve_nn
#print axioms remainder_iff
#print axioms disjoint_both
#print axioms twoSmall_upper
#print axioms twoSmall_net
#print axioms explicit

end Article169.A96N13
