import Refined95

/-! Direct lower and upper sieves on the same initial interval of right
factors. The third row is charged only for its part inside the interval.
Keep its switched refund separately from the high-angle overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N14
open Finset Real
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A94N19 (screened back live)
open Annulus94 (small tall support pay)
open Extent94 (partners)
open C86N05 (rem)
open Square94 (part rest simple)
open B95N14 (high overlap)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.prefix_lower Article169.Wide94.lower_abel
  Article169.Wide94.tangent from Wide94
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
local notation "ω" => Article169.BE13.w
variable {N m : ℕ} {t : ℝ}

def rows (N : ℕ) (t : ℝ) := (small N).filter fun r ↦ z N r ≤ t
def box (N : ℕ) (t : ℝ) := region (rows N t) (tall N) N
def arc (t : ℝ) := primitive t - primitive (1/6)
def lower (t : ℝ) := A95N11.rate * arc t - 1/10^32
def upper (t : ℝ) := B95N14.rate * arc t + 1/10^32

theorem box_sub : box N t ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem area (N : ℕ) (t : ℝ) :
    ((box N t).card:ℝ) = ∑ r ∈ rows N t, ((partners N r).card:ℝ) := by
  have h : ∑ r ∈ rows N t, ((region {r} (tall N) N).card:ℝ) = ((box N t).card:ℝ) := by
    simpa [box] using Clip94.fibers N (rows N t) (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ partners N r := by
    ext x
    simp only [region,partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem arc_le (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) : arc t ≤ 2 := by
  refine (Article169.Wide94.tangent le_rfl ha (hb.trans (by norm_num))).2.trans ?_
  norm_num [kernel]
  linarith only [hb]

theorem weighted (hn : threshold ≤ N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    |(∑ p ∈ rows N t, ω N p * kernel (z N p)) - arc t| ≤ 1/10^37 := by
  have hL := log_pos (Article169.BG06.large hn)
  have hlo : ∀ p ∈ rows N t, 1/6 < z N p :=
    fun _ h ↦ (Wide94.facts hn (mem_filter.mp h).1).2.1
  have hhi : ∀ p ∈ rows N t, z N p ≤ t := fun _ h ↦ (mem_filter.mp h).2
  have hs : rows N t ⊆ small N := filter_subset _ _
  have hm : ∀ v, 1/6 ≤ v → v ≤ t → v-1/6-11/log N ≤
      ∑ p ∈ rows N t with z N p < v, ω N p := by
    intro v hv huv
    refine (Article169.Wide94.prefix_lower hn hv (huv.trans hb)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
        div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)
    intro p hp
    obtain ⟨hs,hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hz.le.trans huv⟩,hz⟩
  have ht : t ≤ 0.5 := hb.trans (by norm_num)
  have hk : 0 ≤ kernel t := by
    have ht' : 0 ≤ t := by linarith only [ha]
    have := show 0 ≤ 1-t by linarith only [ht]
    unfold kernel
    positivity
  have hl := Article169.Wide94.lower_abel hn le_rfl ha ht hlo hhi hm
  have hu := Article169.Ceiling94.abel hn hs le_rfl ha ht hlo hhi
  have hm₁ : t-1/6-11/log N ≤ ∑ p ∈ rows N t, ω N p :=
    (hm t ha le_rfl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦
      div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm₁) hk
  have he' := mul_nonneg (sub_nonneg.mpr
    (Article169.Ceiling94.mass hn hs le_rfl ha hlo hhi)) hk
  have hd : 11/log N * kernel (1/6) ≤ 1/10^37 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  have hd' : 10/log N * kernel (1/6) ≤ 1/10^37 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  unfold arc
  exact abs_le.mpr ⟨by linarith only [hl,he,hd], by linarith only [hu,he',hd']⟩

theorem volume (hn : threshold ≤ N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    (arc t - 1/10^36) * ((N:ℝ)/log N) ≤ ((box N t).card:ℝ) ∧
    ((box N t).card:ℝ) ≤ (arc t + 1/10^36) * ((N:ℝ)/log N) := by
  have hl := log_pos (Article169.BG06.large hn)
  have h₂ : 2/log N ≤ 2/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h₅ : 5/log N ≤ 5/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  obtain ⟨hlo,hhi⟩ := abs_le.mp (weighted hn ha hb)
  constructor
  · have h := sum_le_sum (s:=rows N t) fun r hr ↦ Extent94.row_lower hn
      (mem_filter.mp hr).1 ((mem_filter.mp hr).2.trans (hb.trans (by norm_num)))
    rw [← mul_sum,← area,mul_right_comm] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    have he := mul_le_mul_of_nonneg_left (arc_le ha hb) (by positivity : 0 ≤ 2/log N)
    have hw := mul_le_mul_of_nonneg_left hlo (by linarith only [h₂] : 0 ≤ 1-2/log N)
    linarith only [he,hw,h₂,show 0 ≤ 2/log N by positivity]
  have h := sum_le_sum (s:=rows N t) fun r hr ↦ Ceiling94.partners_bound hn
    (mem_filter.mp hr).1 ((mem_filter.mp hr).2.trans (hb.trans (by norm_num)))
  rw [← mul_sum,← area,mul_right_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have he := mul_le_mul_of_nonneg_left (arc_le ha hb) (by positivity : 0 ≤ 5/log N)
  have hw := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 1+5/log N)
  linarith only [he,hw,h₅]

theorem scale (hn : threshold ≤ N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    (arc t - 1/10^36) * H N ≤ CN N / log N * (box N t).card ∧
    CN N / log N * (box N t).card ≤ (arc t + 1/10^36) * H N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  obtain ⟨h₁,h₂⟩ := volume hn ha hb
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (div_pos hc hl).le)
    unfold H
    ring
  refine (mul_le_mul_of_nonneg_left h₂ (div_pos hc hl).le).trans (le_of_eq ?_)
  unfold H
  ring


def screenedBox (N : ℕ) (t : ℝ) := (box N t).filter (screened N)
def primeBox (N : ℕ) (t : ℝ) := (box N t).filter fun x ↦ (rem N x).Prime
def pool (N : ℕ) (t : ℝ) := (screenedBox N t ∪ primeBox N t).image (rem N)
def earn (N : ℕ) (t : ℝ) :=
  (∑ x ∈ box N t, back N x) + A95N11.rebate N (rows N t) (tall N)
def gross (N : ℕ) (t : ℝ) := ∑ x ∈ box N t, pay N true x
def refund (N : ℕ) (t : ℝ) := gross N t - ((screenedBox N t).card:ℝ)
def low (N : ℕ) (t : ℝ) := (simple N).filter fun m ↦ ¬high N t (N-m)
def lowRest (N : ℕ) (t : ℝ) := (rest N).filter fun m ↦ ¬high N t (N-m)

theorem earn_nn (N : ℕ) (t : ℝ) : 0 ≤ earn N t :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (A95N11.rebate_nn _ _ _)

theorem pool_card (hn : threshold ≤ N) (t : ℝ) :
    (pool N t).card = (screenedBox N t).card + (primeBox N t).card := by
  have hs : screenedBox N t ∪ primeBox N t ⊆ Extent94.box N :=
    (union_subset (filter_subset _ _) (filter_subset _ _)).trans box_sub
  have hd : Disjoint (screenedBox N t) (primeBox N t) := disjoint_left.mpr
    fun _ h k ↦ (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  rw [pool,card_image_of_injOn ((Composite94.residue_injective hn).mono hs),
    card_union_of_disjoint hd]

theorem live_le (hn : threshold ≤ N) (t : ℝ) :
    ∑ x ∈ box N t, live N x ≤ ((primeBox N t).card:ℝ) + 2 := by
  have hi : ((box N t).filter fun x ↦ rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans box_sub)
  unfold live
  rw [sum_boole,filter_or]
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_union_le (primeBox N t) _).trans (Nat.add_le_add_left hi _))
  simpa [primeBox] using h

theorem pool_lower (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    lower t * H N + earn N t + H N / 10^40 < ((pool N t).card:ℝ) := by
  have hs : rows N t ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have h := A95N11.grouped hn he hs ht (A88N05.band_above hn (by norm_num))
  change (∑ x ∈ box N t, A95N11.net N x) + _ ≤ (∑ x ∈ box N t, live N x) + _ at h
  unfold A95N11.net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  rw [pool_card hn,Nat.cast_add]
  unfold screenedBox lower earn
  unfold A95N11.rate at h ⊢
  linarith only [h,(scale hn ha hb).1,live_le hn t,A92N20.four_small hn,P13.hpos (above hn)]

theorem pool_sub (hn : threshold ≤ N) :
    pool N t ⊆ low N t ∪ Square94.repeated N := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hx' : x ∈ box N t := (mem_union.mp hx).elim
    (fun h ↦ (mem_filter.mp h).1) (fun h ↦ (mem_filter.mp h).1)
  have hw : x ∈ Distinct94.W N := (mem_union.mp hx).elim
    (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨box_sub hx',(mem_filter.mp h).2⟩))
    (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨box_sub hx',(mem_filter.mp h).2⟩))
  obtain ⟨hp,hle⟩ := mem_filter.mp hx'
  obtain ⟨hr,hq⟩ := mem_product.mp hp
  obtain ⟨hr,hz⟩ := mem_filter.mp hr
  have pr := (Wide94.facts hn hr).1
  have e : N-rem N x = x.1*x.2 := Nat.sub_sub_self hle
  have hc := Cover94.fits hn hr hq
  have ha : rem N x ∈ Distinct94.accepted N :=
    mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_union_left _ hw,rfl⟩,x.1,x.2,pr,
      (mem_filter.mp hq).2.1,hc.1.le,e,hc.2.1⟩
  by_cases hs : Squarefree (rem N x)
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hs⟩,?_⟩)
    rw [e]
    intro hh
    have hN := Article169.BG06.large hn
    have hh' := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
      (hh x.1 pr (dvd_mul_right _ _))
    rw [log_rpow (zero_lt_one.trans hN)] at hh'
    exact (not_lt.mpr hz) ((lt_div_iff₀ (log_pos hN)).mpr hh')
  exact mem_union_right _ (mem_filter.mpr ⟨ha,hs⟩)

theorem low_lower (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    lower t * H N + earn N t + H N / 10^41 < ((low N t).card:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (pool_sub (t:=t) hn)).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  linarith only [pool_lower hn he ha hb,h,Square94.tiny hn,P13.hpos (above hn)]

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

theorem refund_nn (hn : threshold ≤ N) (t : ℝ) : 0 ≤ refund N t := by
  unfold refund gross screenedBox
  rw [sub_nonneg,← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (Annulus94.test_bounds hn hx).2
  by_cases hs : screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x

theorem gross_upper (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    gross N t < upper t * H N := by
  have hm := A90N09.Joint.mass_bound hn he
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hp := div_pos hc hl
  have h : (A90N09.Joint.mass N + Annulus94.epsilon N) ≤
      (B95N14.rate + 1/10^38) * (CN N / log N) := by
    unfold Annulus94.epsilon B95N14.rate
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (box N t).card)
  have hs : rows N t ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have hu := (abs_le.mp (Annulus94.upper_approx hn he hs ht (A88N05.band_above hn (by norm_num)))).2
  have hd := mul_le_mul_of_nonneg_right (arc_le ha hb) (P13.hpos (above hn)).le
  have hv := (scale hn ha hb).2
  unfold gross box upper B95N14.rate
  unfold box B95N14.rate at hf
  unfold box at hv
  linarith only [hf,hu,hd,hv,P13.hpos (above hn)]


theorem high_product {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (h₁ : (N:ℝ)^t < (r:ℝ)) (h₂ : (N:ℝ)^t < (q:ℝ)) : high N t (r*q) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · rwa [(Nat.prime_dvd_prime_iff_eq hp hr).mp h]
  rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]

theorem low_cover (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    lowRest N t ⊆ (screenedBox N t).image (rem N) := by
  intro m hm
  obtain ⟨hm,hh⟩ := mem_filter.mp hm
  have hN := Article169.BG06.large hn
  have hN0 := zero_lt_one.trans hN
  have ho : ∀ p ∈ A93N11.outer N, (N:ℝ)^t < (p:ℝ) :=
    fun p hp ↦ (rpow_le_rpow_of_exponent_le hN.le hb).trans_lt (mem_filter.mp hp).2.2
  rcases mem_union.mp (Ceiling94.cover N (mem_filter.mp hm).1) with hw | hs
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hsc⟩ := mem_filter.mp hx
    obtain ⟨hp,hle⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hp
    rw [rem,Nat.sub_sub_self hle] at hh
    have pr := (Wide94.facts hn hr).1
    have hpow : (x.1:ℝ) ≤ (N:ℝ)^t := le_of_not_gt fun h ↦
      hh (high_product pr (mem_filter.mp hq).2.1 h (ho _ (Cover94.tall_sub hn hq)))
    have hz := log_le_log (Nat.cast_pos.mpr pr.pos) hpow
    rw [log_rpow hN0] at hz
    have hr' : x.1 ∈ rows N t := mem_filter.mpr ⟨hr,(div_le_iff₀ (log_pos hN)).mpr hz⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hr',hq⟩,hle⟩,hsc⟩,rfl⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,hle⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨hr,hq⟩ := mem_product.mp hp
  rw [rem,Nat.sub_sub_self hle] at hh
  exact False.elim (hh (high_product (mem_filter.mp hr).2.1 (mem_filter.mp hq).2.1
    (ho _ hr) (ho _ hq)))

theorem low_upper (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((lowRest N t).card:ℝ) + refund N t < upper t * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (low_cover hn hb)).trans card_image_le)
  unfold refund
  linarith only [hc,gross_upper hn he ha hb]

/-- Same exclusions as Refined95, with a variable angular endpoint. -/
def kept (N : ℕ) (t : ℝ) :=
  Pair95.good N \ (Angle95.upper N t ∪ Refined95.short N ∪ B95N17.bad N)
def exceptions (N : ℕ) (t : ℝ) := (kept N t).filter fun m ↦ ¬m.Prime
def actual (N : ℕ) (t : ℝ) :=
  (B95N17.actual N).filter fun x ↦ B95N17.left x ∈ kept N t

/-- Higher rows charged to the prefix. The legitimate credit on the other
side includes the full overlap with the high-angle sieve. -/
def higher (N : ℕ) (t : ℝ) := (rest N \ part N 2) \ overlap N t
def thirdHigh (N : ℕ) (t : ℝ) := (part N 3).filter fun m ↦ high N t (N-m)
def thirdLow (N : ℕ) (t : ℝ) := (part N 3).filter fun m ↦ ¬high N t (N-m)
def share (N : ℕ) (t : ℝ) := B95N20.best N + ((overlap N t).card:ℝ)
def gain (N : ℕ) (t : ℝ) := share N t + earn N t

theorem overlap_sub (N : ℕ) (t : ℝ) : overlap N t ⊆ rest N \ part N 2 :=
  fun _ hm ↦ mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hm).1).1,(mem_sdiff.mp hm).2⟩

theorem higher_eq (N : ℕ) (t : ℝ) :
    higher N t = lowRest N t \ part N 2 := by
  ext m
  simp only [higher,overlap,B95N14.right,lowRest,mem_sdiff,mem_filter]
  tauto

theorem third_sub (N : ℕ) (t : ℝ) :
    thirdHigh N t ⊆ overlap N t ∧ thirdLow N t ⊆ higher N t := by
  rw [higher_eq]
  have h : ∀ m ∈ part N 3, m ∉ part N 2 := by
    intro m hm hk
    exact (by decide : (3:ℕ) ≠ 2) ((mem_filter.mp hm).2.symm.trans (mem_filter.mp hk).2)
  constructor <;> intro m hm <;> obtain ⟨hm,hhi⟩ := mem_filter.mp hm <;>
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hm).1,hhi⟩,h m hm⟩

theorem three_split (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    ((thirdLow N t).card:ℝ) + (thirdHigh N t).card + B95N20.best N <
      5.46945551204567221655733 * H N := by
  rw [add_comm _ ((thirdHigh N t).card:ℝ),← Nat.cast_add,
    show (thirdHigh N t).card + (thirdLow N t).card = (part N 3).card from
      card_filter_add_card_filter_not (fun m ↦ high N t (N-m))]
  exact B95N20.sharp hn he

theorem gain_ge (N : ℕ) (t : ℝ) :
    B95N20.credit N + ((thirdHigh N t).card:ℝ) ≤ gain N t :=
  (add_le_add (le_max_left _ _) (Nat.cast_le.mpr (card_le_card (third_sub N t).1))).trans
    (le_add_of_nonneg_right (earn_nn N t))

theorem gain_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ gain N t :=
  (add_nonneg (B95N20.credit_nn hn he) (Nat.cast_nonneg _)).trans (gain_ge N t)

theorem higher_bound (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    ((higher N t).card:ℝ) + share N t < 6.07496212075695534655734 * H N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (overlap_sub N t))
  rw [Nat.cast_add,card_sdiff_of_subset (show part N 2 ⊆ rest N from filter_subset _ _),
    Nat.cast_sub (card_le_card (show part N 2 ⊆ rest N from filter_subset _ _))] at hc
  unfold higher share
  linarith only [hc,Pair95.split hn,B95N20.sharp hn he,B95N04.four hn he,B95N05.five hn he,
    High95.six hn he,P13.hpos (above hn)]


theorem decomposition (N : ℕ) (t : ℝ) :
    low N t ⊆ kept N t ∪ (Refined95.short N ∪ B95N17.bad N) ∪ higher N t := by
  rw [higher_eq]
  intro m hm
  obtain ⟨hs,hlo⟩ := mem_filter.mp hm
  by_cases hk : Pair95.keep m
  · have hg : m ∈ Pair95.good N := mem_filter.mpr ⟨hs,hk⟩
    refine mem_union_left _ ?_
    by_cases h : m ∈ Refined95.short N ∪ B95N17.bad N
    · exact mem_union_right _ h
    refine mem_union_left _ (mem_sdiff.mpr ⟨hg,?_⟩)
    intro hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact hlo (mem_filter.mp hx).2
      exact h (mem_union_left _ hx)
    exact h (mem_union_right _ hx)
  obtain ⟨ha,hsq⟩ := mem_filter.mp hs
  have hr : m ∈ rest N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨ha,fun hp ↦ hk (.inl hp)⟩,hsq⟩
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,hlo⟩,
    fun h ↦ hk (.inr (mem_filter.mp h).2)⟩)

theorem kept_count (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    (lower t - 6.07496212075695534655734) * H N + gain N t < ((kept N t).card:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card (decomposition N t)).trans
    (card_union_le _ _)).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  push_cast at h
  unfold gain
  linarith only [low_lower hn he ha hb,h,higher_bound hn he t,Refined95.negligible hn,
    B95N17.bad_tiny hn,P13.hpos (above hn)]

theorem exception_mem (hn : threshold ≤ N) (hm : m ∈ exceptions N t) :
    m ∈ B95N17.good N ∧ ¬ high N t (N-m) := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hg,hb⟩ := mem_sdiff.mp hm
  have hlow : ¬high N t (N-m) := fun h ↦
    hb (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)))
  obtain ⟨ha,hk⟩ := mem_filter.mp hg
  obtain ⟨h,hs⟩ := mem_filter.mp ha
  have hc : m ∈ part N 2 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,hp⟩,hs⟩,Or.resolve_left hk hp⟩
  have ht : ¬ 1 < m.gcd N := fun hd ↦ hb (mem_union_right _ (mem_filter.mpr ⟨hc,hd⟩))
  have hx := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn hc).1)
  exact ⟨mem_filter.mpr ⟨hc,Nat.coprime_iff_gcd_eq_one.mpr (by omega)⟩,hlow⟩

theorem exact_actual (hn : threshold ≤ N) (t : ℝ) :
    (actual N t).card = (exceptions N t).card := by
  have hs : actual N t ⊆ B95N17.quads N := (filter_subset _ _).trans (filter_subset _ _)
  rw [← card_image_of_injOn ((B95N17.unique N).mono hs)]
  apply congrArg Finset.card
  ext m
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,hk⟩ := mem_filter.mp hx
    have h : B95N17.left x ∈ B95N17.good N := by
      rw [← B95N17.image hn]
      exact mem_image_of_mem _ ha
    have h2 := (mem_filter.mp h).1
    exact mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).2⟩
  intro hm
  have hg := (exception_mem hn hm).1
  rw [← B95N17.image hn] at hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,(mem_filter.mp hm).1⟩)

theorem actual_upper (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((actual N t).card:ℝ) + (higher N t).card + refund N t < upper t * H N := by
  rw [exact_actual hn,higher_eq]
  have hsub : exceptions N t ⊆ lowRest N t ∩ part N 2 := by
    intro m hm
    obtain ⟨hg,hlo⟩ := exception_mem hn hm
    have h := (mem_filter.mp hg).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,hlo⟩,h⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (lowRest N t) (part N 2))
  rw [Nat.cast_add] at hc
  linarith only [h,hc,low_upper hn he ha hb]

def target (N : ℕ) := (3439258:ℝ)/10^12 * H N

theorem prime_margin (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    target N + ((lower t - 6.07496556001495534655734) * H N + gain N t -
      (actual N t).card) < (D b170 N:ℝ) := by
  have h : ((kept N t).filter Nat.Prime).card + (exceptions N t).card = (kept N t).card :=
    card_filter_add_card_filter_not Nat.Prime
  have hs : (kept N t).filter Nat.Prime ⊆ A93N10.fitsRows N := by
    intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨hl,hb⟩ := Refined95.data hn (mem_sdiff.mp hm).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,hp⟩,Or.inr hb⟩
  have ht : (kept N t).card ≤ D b170 N + (exceptions N t).card :=
    h ▸ Nat.add_le_add_right (card_le_card hs) _
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add] at hc
  rw [exact_actual hn]
  unfold target
  linarith only [kept_count hn he ha hb,hc]


/-- Complete third-row credit, including the alternative based on
distances. This strengthening uses the original R95 squarefree population. -/
theorem pair_margin (hn : threshold ≤ N) (he : Even N) :
    target N + Pair95.limit N + (B95N20.best N - B95N20.credit N) <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  unfold target Pair95.limit Pair95.retained
  linarith only [h,Pair95.split hn,B95N20.sharp hn he,B95N04.four hn he,B95N05.five hn he,
    High95.six hn he,P13.hpos (above hn),B95N11.count hn he]

def highActual (N : ℕ) (t : ℝ) :=
  (B95N17.actual N).filter fun x ↦ high N t (N-B95N17.left x)
def highCredit (N : ℕ) (t : ℝ) :=
  B95N14.refund N t + ((overlap N t).card:ℝ)

theorem high_actual_upper (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((highActual N t).card:ℝ) + highCredit N t < B95N14.priceAt t * H N := by
  have hs : highActual N t ⊆ B95N17.quads N := (filter_subset _ _).trans (filter_subset _ _)
  have hsub : (highActual N t).image B95N17.left ⊆ B95N14.right N t ∩ part N 2 := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hhi⟩ := mem_filter.mp hx
    have hg : B95N17.left x ∈ B95N17.good N := by
      rw [← B95N17.image hn]
      exact mem_image_of_mem _ hx
    have hp := (mem_filter.mp hg).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hhi⟩,hp⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn ((B95N17.unique N).mono hs)] at hc
  have hx := congrArg (Nat.cast (R:=ℝ))
    (card_sdiff_add_card_inter (B95N14.right N t) (part N 2))
  rw [Nat.cast_add] at hx
  unfold highCredit overlap
  linarith only [hx,Nat.cast_le (α:=ℝ) |>.mpr hc,
    B95N14.right_integral hn he ha (hb.trans (by norm_num [B95N14.top]))]

theorem high_cover (N : ℕ) (t : ℝ) :
    B95N14.remaining N t ⊆ exceptions N t ∪ (Refined95.short N ∪ B95N17.bad N) := by
  intro m hm
  obtain ⟨hp,hh⟩ := mem_sdiff.mp hm
  obtain ⟨hr,h2⟩ := mem_filter.mp hp
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hnp⟩ := mem_filter.mp hc
  have hg : m ∈ Pair95.good N := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hs⟩,Or.inr h2⟩
  by_cases he : m ∈ Refined95.short N ∪ B95N17.bad N
  · exact mem_union_right _ he
  refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,?_⟩,hnp⟩)
  intro hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · exact hh (mem_filter.mpr ⟨hr,(mem_filter.mp hx).2⟩)
    exact he (mem_union_left _ hx)
  exact he (mem_union_right _ hx)

def viaHigh (N : ℕ) (t : ℝ) :=
  Pair95.limit N + (B95N20.best N - B95N20.credit N) + highCredit N t -
    B95N14.priceAt t * H N - 2 * (H N / 10^150)

theorem high_margin (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    target N + viaHigh N t < (D b170 N:ℝ) + (actual N t).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card (high_cover N t)).trans
    (card_union_le _ _)).trans (Nat.add_le_add_left (card_union_le _ _) _))
  push_cast at h
  rw [exact_actual hn]
  unfold viaHigh highCredit
  linarith only [pair_margin hn he,h,Refined95.negligible hn,B95N17.bad_tiny hn,
    B95N14.split N t,B95N14.right_integral hn he ha (hb.trans (by norm_num [B95N14.top]))]

def omitted (N : ℕ) (t : ℝ) := (simple N).filter Nat.Prime \ (kept N t).filter Nat.Prime
def viaLow (N : ℕ) (t : ℝ) :=
  (lower t - 6.07496556001495534655734) * H N + gain N t + (omitted N t).card +
    (A93N10.hits N).card + (A95N18.supplement N).card

theorem low_margin (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    target N + viaLow N t < (D b170 N:ℝ) + (actual N t).card := by
  have hr : rest N = (simple N).filter fun m ↦ ¬m.Prime := by
    ext m
    simp only [rest,simple,Distinct94.composites,mem_filter]
    tauto
  have h₁ : ((simple N).filter Nat.Prime).card + (rest N).card = (simple N).card := by
    rw [hr]; exact card_filter_add_card_filter_not Nat.Prime
  have h₂ : ((kept N t).filter Nat.Prime).card + (exceptions N t).card = (kept N t).card :=
    card_filter_add_card_filter_not Nat.Prime
  have hs : (kept N t).filter Nat.Prime ⊆ (simple N).filter Nat.Prime :=
    filter_subset_filter _ (sdiff_subset.trans (filter_subset _ _))
  have h₃ := card_sdiff_add_card_eq_card hs
  have h₄ := A95N18.exact_split hn
  have hh : (kept N t).card + (omitted N t).card + (A93N10.hits N).card +
      (A95N18.supplement N).card ≤ D b170 N + (exceptions N t).card := by
    unfold omitted
    omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hc
  rw [exact_actual hn]
  unfold viaLow target
  linarith only [hc,kept_count hn he ha hb]

theorem joint (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    target N + max (viaLow N t) (viaHigh N t) < (D b170 N:ℝ) + (actual N t).card := by
  rw [add_max,max_lt_iff]
  exact ⟨low_margin hn he ha hb,high_margin hn he ha hb⟩


/- Explicit comparison with the R95 exception set, and a smaller angle. -/
def cut : ℝ := 0.374280287995405997207
def exponent : ℝ := 0.598159656495939271408
private def arg (x : ℝ) := (5*x-2*(1-x))/(5*x+2*(1-x))

private theorem arc_log (ha : 0 < t) (hb : t < 1) :
    arc t = log 2 + log ((5*t)/(2*(1-t))) := by
  have ht := sub_pos.mpr hb
  unfold arc primitive
  rw [← log_div ha.ne' ht.ne',← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
    ← log_div (by positivity) (by norm_num),← log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp
  ring

theorem old_prices :
    6.34271054697656448668654 ≤ lower Refined95.cut ∧
    upper Refined95.cut ≤ 9.15059705191721417829911 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg Refined95.cut)
    (by norm_num [arg,Refined95.cut]) 21
  have k := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 27
  unfold lower upper
  rw [arc_log (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])]
  norm_num [Refined95.cut,A95N11.rate,B95N14.rate,arg,sum_range_succ] at h k ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp k).1,(abs_le.mp k).2]

theorem new_prices :
    6.07496556001495534656069 ≤ lower cut ∧ upper cut ≤ 8.76432268700482050477436 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg cut) (by norm_num [arg,cut]) 21
  have k := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 27
  unfold lower upper
  rw [arc_log (by norm_num [cut]) (by norm_num [cut])]
  norm_num [cut,A95N11.rate,B95N14.rate,arg,sum_range_succ] at h k ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp k).1,(abs_le.mp k).2]

theorem old_count (hn : threshold ≤ N) (he : Even N) :
    0.26774842621960914012920 * H N + gain N Refined95.cut < ((Refined95.S N).card:ℝ) := by
  change _ < ((kept N Refined95.cut).card:ℝ)
  linarith only [kept_count (t:=Refined95.cut) hn he (by norm_num [Refined95.cut])
    (by norm_num [Refined95.cut]),mul_le_mul_of_nonneg_right old_prices.1 (P13.hpos (above hn)).le]

theorem old_upper (hn : threshold ≤ N) (he : Even N) :
    ((Refined95.exceptions N).card:ℝ) + (higher N Refined95.cut).card + refund N Refined95.cut <
      9.15059705191721417829911 * H N := by
  have h := actual_upper (t:=Refined95.cut) hn he (by norm_num [Refined95.cut])
    (by norm_num [Refined95.cut])
  rw [exact_actual hn] at h
  exact h.trans_le (mul_le_mul_of_nonneg_right old_prices.2 (P13.hpos (above hn)).le)


/-- The two complementary integrals telescope exactly. This prices
the actual four-prime count while retaining both upper refunds. -/
theorem combined_price (t : ℝ) :
    upper t + B95N14.priceAt t ≤ 10.02208089078689593425732 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg B95N14.top)
    (by norm_num [arg,B95N14.top]) 25
  have k := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 27
  have e : upper t + B95N14.priceAt t =
      B95N14.rate * arc B95N14.top + 1/10^32 + 1/10^35 := by
    unfold upper arc B95N14.priceAt
    ring
  rw [e,arc_log (by norm_num [B95N14.top]) (by norm_num [B95N14.top])]
  norm_num [B95N14.top,B95N14.rate,arg,sum_range_succ] at h k ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp k).1,(abs_le.mp k).2]

theorem combined (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    ((B95N17.actual N).card:ℝ) + (B95N17.bad N).card + (part N 3).card +
      (part N 4).card + (part N 5).card + (part N 6).card +
      refund N t + B95N14.refund N t < 10.02208089078689593425732 * H N := by
  have h : (B95N14.right N t).card + (lowRest N t).card = (rest N).card :=
    card_filter_add_card_filter_not (fun m ↦ high N t (N-m))
  have hc := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add,Pair95.split hn,B95N17.exact_count hn,Nat.cast_add] at hc
  have hi := B95N14.right_integral hn he ha (hb.trans (by norm_num [B95N14.top]))
  linarith only [hc,hi,low_upper hn he ha hb,
    mul_le_mul_of_nonneg_right (combined_price t) (P13.hpos (above hn)).le]

/-- Upper price on the high correlation alone, with the improved endpoint
and with higher rows charged once inside this price. -/
theorem high_sharp (hn : threshold ≤ N) (he : Even N) :
    ((highActual N Refined95.cut).card:ℝ) + highCredit N Refined95.cut <
      0.87148383886968175595823 * H N := by
  have hl : 9.15059705191721417829909 ≤ upper Refined95.cut := by
    have h := old_prices.1
    unfold lower A95N11.rate at h
    unfold upper B95N14.rate
    linarith only [h]
  have hu : B95N14.priceAt Refined95.cut ≤ 0.87148383886968175595823 := by
    linarith only [combined_price Refined95.cut,hl]
  exact (high_actual_upper hn he (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])).trans_le
    (mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le)

#print axioms combined
#print axioms high_sharp

theorem old_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.26774498696160914012920 * H N + gain N Refined95.cut <
      (D b170 N:ℝ) + (Refined95.exceptions N).card := by
  have h := prime_margin (t:=Refined95.cut) hn he (by norm_num [Refined95.cut])
    (by norm_num [Refined95.cut])
  rw [exact_actual hn] at h
  unfold target at h
  change _ < (D b170 N:ℝ) + (exceptions N Refined95.cut).card
  linarith only [h,mul_le_mul_of_nonneg_right old_prices.1 (P13.hpos (above hn)).le]

theorem new_count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800000000335 * H N + gain N cut < ((kept N cut).card:ℝ) := by
  linarith only [kept_count (t:=cut) hn he (by norm_num [cut]) (by norm_num [cut]),
    mul_le_mul_of_nonneg_right new_prices.1 (P13.hpos (above hn)).le]

theorem new_upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N cut).card:ℝ) + (higher N cut).card + refund N cut <
      8.76432268700482050477436 * H N :=
  (actual_upper hn he (by norm_num [cut]) (by norm_num [cut])).trans_le
    (mul_le_mul_of_nonneg_right new_prices.2 (P13.hpos (above hn)).le)

theorem new_margin (hn : threshold ≤ N) (he : Even N) :
    target N + 3.35e-21 * H N + gain N cut < (D b170 N:ℝ) + (actual N cut).card := by
  linarith only [prime_margin (t:=cut) hn he (by norm_num [cut]) (by norm_num [cut]),
    mul_le_mul_of_nonneg_right new_prices.1 (P13.hpos (above hn)).le]


/-- Joint charge for row three and the high-angle four-prime correlation.
A high triple consumes one unit of the high-angle estimate in addition
to its occurrence in the full third-row bound. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    ((highActual N Refined95.cut).card:ℝ) + (part N 3).card +
      (thirdHigh N Refined95.cut).card + B95N20.best N + B95N14.refund N Refined95.cut <
      6.34093935091535397251556 * H N := by
  have hh := high_sharp hn he
  unfold highCredit at hh
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (third_sub N Refined95.cut).1)
  linarith only [hh,hs,B95N20.sharp hn he]

theorem old_sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((Refined95.exceptions N).card:ℝ) ≤ 0.26774498696160914012920 * H N +
      gain N Refined95.cut) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,old_margin hn he]

theorem smaller {r q : ℕ} (hn : threshold ≤ N) (hm : m ∈ kept N cut)
    (hr : r.Prime) (hq : q.Prime) (hle : r ≤ q) (he : N-m = r*q) :
    (r:ℝ) ≤ (q:ℝ)^exponent := by
  obtain ⟨hg,h⟩ := mem_sdiff.mp hm
  have hhi : ¬high N cut (N-m) := fun u ↦
    h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,u⟩)))
  rw [he] at hhi
  have ha : (r:ℝ) ≤ (N:ℝ)^cut :=
    le_of_not_gt fun hu ↦ hhi (high_product hr hq hu (hu.trans_le (Nat.cast_le.mpr hle)))
  have ht : Sector.tiny N < ((N-m:ℕ):ℝ) := lt_of_not_ge fun u ↦
    h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,u⟩)))
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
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
  unfold exponent
  linarith only [hl,hb,log_natCast_nonneg N]

theorem forced (hn : threshold ≤ N) (hm : m ∈ exceptions N cut) :
    ∃ a b r q : ℕ, B95N17.Four N a b r q ∧ m = a*b ∧ N-m = r*q ∧
      (r:ℝ) ≤ (q:ℝ)^exponent := by
  obtain ⟨a,b,r,q,hf,he,hq⟩ := B95N17.shape hn (exception_mem hn hm).1
  exact ⟨a,b,r,q,hf,he,hq,smaller hn (mem_filter.mp hm).1 hf.2.2.1 hf.2.2.2.1
    hf.2.2.2.2.2.1.le hq⟩

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 0.00000343925800000000335 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598159656495939271408:ℝ) ∧
        (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
          [a,b,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨kept N cut,by linarith only [new_count hn he,gain_nn hn he cut],?_⟩
  intro m hm
  obtain ⟨ht,r,q,hr,hq,hl,heq,_⟩ := Refined95.data hn (mem_sdiff.mp hm).1
  refine ⟨ht,?_⟩
  by_cases hp : m.Prime
  · exact ⟨r,q,hr,hq,hl,heq,smaller hn hm hr hq hl heq,.inl hp⟩
  obtain ⟨a,b,x,y,hf,ha,hb,hc⟩ := forced hn (mem_filter.mpr ⟨hm,hp⟩)
  obtain ⟨pa,pb,px,py,hab,hxy,nd,_,hd,_⟩ := hf
  exact ⟨x,y,px,py,hxy.le,hb,hc,.inr ⟨a,b,pa,pb,hab,ha,nd,hd⟩⟩

#print axioms low_lower
#print axioms actual_upper
#print axioms exact_actual
#print axioms joint
#print axioms shared
#print axioms old_count
#print axioms old_upper
#print axioms old_margin
#print axioms old_sufficient
#print axioms new_upper
#print axioms new_margin
#print axioms explicit
end Article169.A96N14

