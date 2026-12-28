import B95N18
import Refined95

/-! Restrict the lower sieve before applying the signed row choices.
This pays only for the retained range and identifies the exact ordered
four-prime risk. All other simple rows outside the range are credited. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N18
open Finset Real Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A94N19 (screened live back)
open A95N11 (rate net rebate)
open Square94 (part rest simple repeated)
open Distinct94 (outputs accepted)
open C86N05 (rem)
open private Article169.Wide94.lower_abel Article169.Wide94.prefix_lower
  Article169.Wide94.tangent from Wide94
open private Article169.BE13.w from Route56.E13
local notation "ω" => Article169.BE13.w
variable {N m : ℕ} {t w : ℝ}

def rows (N : ℕ) (t : ℝ) := (small N).filter fun p => z N p ≤ t
def box (N : ℕ) (t : ℝ) := region (rows N t) (tall N) N

theorem box_sub (N : ℕ) (t : ℝ) : box N t ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem weighted (hn : threshold ≤ N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    primitive t - primitive (1/6) - 1/10^30 ≤
      ∑ p ∈ rows N t, ω N p * kernel (z N p) := by
  have hl := A95N10.logpos hn
  have pref (b : ℝ) (h : 1/6 ≤ b) (k : b ≤ t) :
      b-1/6-11/log N ≤ ∑ p ∈ rows N t with z N p < b, ω N p := by
    have eq : (rows N t).filter (fun p => z N p < b) =
        (small N).filter (fun p => z N p < b) := by
      ext p
      simp only [rows,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans k⟩,h.2⟩⟩
    rw [eq]
    exact Article169.Wide94.prefix_lower hn h (k.trans hb)
  have h := Article169.Wide94.lower_abel hn (s:=rows N t) le_rfl ha
    (hb.trans (by norm_num)) (fun _ h => (Wide94.facts hn (mem_filter.mp h).1).2.1)
    (fun _ h => (mem_filter.mp h).2) pref
  have hm : t-1/6-11/log N ≤ ∑ p ∈ rows N t, ω N p :=
    (pref t ha le_rfl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hl.le))
  have hk : 0 ≤ kernel t := by
    have ht : 0 < t := by linarith
    have hk : 0 < 1-t := by linarith
    unfold kernel
    positivity
  have hd : 11/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hk,hd]

theorem area (N : ℕ) (t : ℝ) :
    ((box N t).card:ℝ) = ∑ r ∈ rows N t, ((Extent94.partners N r).card:ℝ) := by
  have h : ∑ r ∈ rows N t, ((region {r} (tall N) N).card:ℝ) = ((box N t).card:ℝ) := by
    simpa [box] using Clip94.fibers N (rows N t) (tall N) (fun _ => True) (fun _ => 1)
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ Extent94.partners N r := by
    ext x
    simp only [region,Extent94.partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem scale (hn : threshold ≤ N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    w * H N < CN N / log N * (box N t).card := by
  have hl := A95N10.logpos hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hv : 2/log N ≤ 2/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hh : w < (1-2/log N)*(w + 1/10^29) := by
    linarith only [hv,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/log N)]
  have h := sum_le_sum (s:=rows N t) fun r hr =>
    Extent94.row_lower hn (mem_filter.mp hr).1 ((mem_filter.mp hr).2.trans (hb.trans (by norm_num)))
  rw [← mul_sum,← area,mul_right_comm] at h
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left
    (show w + 1/10^29 ≤ ∑ p ∈ rows N t, ω N p * kernel (z N p) by
      linarith only [hw,weighted hn ha hb]) (by linarith only [hv]))
  have hm := (mul_lt_mul_of_pos_right hh' (div_pos hp hl)).trans_le h
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hm (div_pos hc hl))
  unfold H
  ring

#print axioms scale

/-- The same rectangle may be priced with either of its factors indexing rows.
Both estimates retain the pointwise negative lower payments. -/
def dual (N : ℕ) (t : ℝ) := max (rebate N (rows N t) (tall N)) (rebate N (tall N) (rows N t))
def saved (N : ℕ) (t : ℝ) := (∑ x ∈ box N t, back N x) + dual N t

theorem saved_nn (N : ℕ) (t : ℝ) : 0 ≤ saved N t :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    ((A95N11.rebate_nn N _ _).trans (le_max_left _ _))

theorem band (hn : threshold ≤ N) (t : ℝ) : A88N05.PrimeBand (rows N t) N := by
  have h := A95N11.small_band hn
  refine ⟨fun _ hp => h.point _ (mem_filter.mp hp).1,?_⟩
  intro r hr s hs p hp hrp hps
  obtain ⟨hs,hu⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h.between r (mem_filter.mp hr).1 s hs p hp hrp hps,le_trans ?_ hu⟩
  exact div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hps)) (log_natCast_nonneg N)

theorem grouped (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    (∑ x ∈ box N t, net N x) + dual N t ≤ (∑ x ∈ box N t, live N x) + H N / 10^98 := by
  have hs : rows N t ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (outer_sub hn)
  have h := A95N11.grouped hn he ht hs (band hn t)
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hu : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hu.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hu.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  rw [dual,add_max,max_le_iff]
  exact ⟨A95N11.grouped hn he hs ht (A88N05.band_above hn (by norm_num)),h⟩

def cells (N : ℕ) (t : ℝ) := (box N t).filter fun x => screened N x ∨ (rem N x).Prime
def space (N : ℕ) (t : ℝ) := (cells N t).image (rem N)

theorem space_sub (N : ℕ) (t : ℝ) : space N t ⊆ outputs N := by
  refine image_mono (f:=rem N) ?_
  intro x hx
  obtain ⟨hb,h⟩ := mem_filter.mp hx
  have hx := box_sub N t hb
  exact mem_union_left _ (h.elim (fun hs => mem_union_left _ (mem_filter.mpr ⟨hx,hs⟩))
    (fun hp => mem_union_right _ (mem_filter.mpr ⟨hx,hp⟩)))

theorem signed_space (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    rate * (CN N / log N * (box N t).card) + saved N t ≤
      (space N t).card + 2 + H N / 10^98 := by
  have h := grouped hn he t
  have hi : ((box N t).filter fun x => rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans (box_sub N t))
  rw [card_range] at hi
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_ofNat] at hc
  have hl : (∑ x ∈ box N t, live N x) + (∑ x ∈ box N t, if screened N x then (1:ℝ) else 0) ≤
      (∑ x ∈ box N t, if screened N x ∨ (rem N x).Prime then (1:ℝ) else 0) +
        ∑ x ∈ box N t, if rem N x ≤ 1 then (1:ℝ) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold live
    by_cases hs : screened N x
    · simp [hs,hs.2.1,not_le.mpr hs.1]
    simp only [hs,false_or,ite_false,add_zero]
    by_cases hp : (rem N x).Prime
    · simp only [hp,true_or,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    simp [hp]
  rw [sum_boole,sum_boole,sum_boole] at hl
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  rw [space,card_image_of_injOn ((Composite94.residue_injective hn).mono
    (show cells N t ⊆ Extent94.box N from (filter_subset _ _).trans (box_sub N t)))]
  unfold saved cells
  linarith only [hc,hl,h]

#print axioms signed_space

def many (N : ℕ) := rest N \ part N 2
def fleet (N : ℕ) (t : ℝ) := (Pair95.good N ∩ space N t) \ (Refined95.short N ∪ B95N17.bad N)
def primesOut (N : ℕ) (t : ℝ) := A95N18.primeRows N \ space N t

/-- Only higher-order rows in this rectangle can subtract from its lower bound. -/
theorem ledger (N : ℕ) (t : ℝ) :
    (space N t).card + (many N \ space N t).card ≤
      (fleet N t).card + (many N).card + (Refined95.short N).card +
      (B95N17.bad N).card + (repeated N).card + (outputs N \ accepted N).card := by
  have hs : space N t ⊆ ((fleet N t ∪ (many N ∩ space N t)) ∪
      (Refined95.short N ∪ B95N17.bad N)) ∪ (repeated N ∪ (outputs N \ accepted N)) := by
    intro m hm
    by_cases ha : m ∈ accepted N
    · by_cases hf : Squarefree m
      · apply mem_union_left
        by_cases hu : m ∈ Refined95.short N ∪ B95N17.bad N
        · exact mem_union_right _ hu
        apply mem_union_left
        by_cases hk : Pair95.keep m
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr
            ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hf⟩,hk⟩,hm⟩,hu⟩)
        exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨ha,fun hp => hk (Or.inl hp)⟩,hf⟩,
            fun h => hk (Or.inr (mem_filter.mp h).2)⟩,hm⟩)
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,hf⟩))
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨space_sub N t hm,ha⟩))
  have h := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      (card_union_le _ _))) (card_union_le _ _))
  have h₁ := card_sdiff_add_card_inter (many N) (space N t)
  omega

def refund (N : ℕ) (t : ℝ) :=
  saved N t + B95N20.credit N + (many N \ space N t).card

theorem refund_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ refund N t :=
  add_nonneg (add_nonneg (saved_nn _ _) (B95N20.credit_nn hn he)) (Nat.cast_nonneg _)

theorem collected (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    rate * (CN N / log N * (box N t).card) + refund N t <
      ((fleet N t).card:ℝ) + 6.074962120756955346557341 * H N := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (ledger N t)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show part N 2 ⊆ rest N from filter_subset _ _))
  change (↑((many N).card + (part N 2).card):ℝ) = _ at hc
  push_cast at hl hc
  unfold refund
  linarith only [hl,hc,signed_space hn he t,Pair95.high hn he,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms collected

open B95N17 (Four quads left Quad)

/-- A sieve-independent risk. No output membership, no factorization
multiplicity and no extra coprimality condition remain in this set. -/
def risk (N : ℕ) (t : ℝ) := (quads N).filter fun x =>
  (x.2.1:ℝ) ≤ (N:ℝ)^t ∧ Sector.tiny N < (x.2.1:ℝ)*x.2.2

theorem logs (hn : threshold ≤ N) {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hs : (r:ℝ) ≤ (N:ℝ)^t) (ht : Sector.tiny N < (r:ℝ)*q) :
    log r ≤ t*log N ∧ (1-1/10^236)*log N ≤ log r + log q := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have h₁ := log_le_log (Nat.cast_pos.mpr hr.pos) hs
  rw [log_rpow hp] at h₁
  have hpos : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have h₂ := (D89N06.tiny_log_fine hn).trans (log_le_log hpos ht.le)
  rw [log_mul (Nat.cast_pos.mpr hr.pos).ne' (Nat.cast_pos.mpr hq.pos).ne'] at h₂
  exact ⟨h₁,h₂⟩

theorem inside (hn : threshold ≤ N) (hb : t ≤ 0.41175) {a b r q : ℕ}
    (hf : Four N a b r q) (hs : (r:ℝ) ≤ (N:ℝ)^t) (ht : Sector.tiny N < (r:ℝ)*q) :
    a*b ∈ space N t := by
  obtain ⟨pa,pb,pr,pq,hab,_,_,e,hcut,hr,_⟩ := hf
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl := A95N10.logpos hn
  obtain ⟨h₁,h₂⟩ := logs hn pr pq hs ht
  have hq : (N:ℝ)^(0.58824:ℝ) < (q:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hp _) (Nat.cast_pos.mpr pq.pos),log_rpow hp]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb hl.le,hl]
  have he : r*q ≤ N := by omega
  have hz : z N r ≤ t := (div_le_iff₀ hl).mpr h₁
  have hrn := (Nat.le_mul_of_pos_right r pq.pos).trans he
  have hqn := (Nat.le_mul_of_pos_left q pr.pos).trans he
  have hh : (r,q) ∈ box N t :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hrn),pr,hr⟩,hz.trans hb⟩,hz⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),pq,hq⟩⟩,he⟩
  have hx : rem N (r,q) = a*b := by change N-r*q = a*b; omega
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨hh,Or.inl ?_⟩,hx⟩
  rw [screened,hx]
  refine ⟨one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le,Nat.not_prime_mul pa.ne_one pb.ne_one,?_⟩
  intro p h hd
  have pp := Sift.is_prime N _ p h
  have hp' := (div_lt_iff₀ hl).mp (mem_filter.mp h).2.1
  have hlt : (p:ℝ) < Square94.cut N := by
    unfold Square94.cut
    rw [← log_lt_log_iff (Nat.cast_pos.mpr pp.pos) (rpow_pos_of_pos hp _),log_rpow hp]
    exact hp'
  have hpa := Nat.cast_lt (α:=ℝ) |>.mp (hlt.trans_le hcut)
  rcases pp.dvd_mul.mp hd with h | h
  · exact hpa.ne ((Nat.prime_dvd_prime_iff_eq pp pa).mp h)
  exact (hpa.trans hab).ne ((Nat.prime_dvd_prime_iff_eq pp pb).mp h)

theorem witness (hn : threshold ≤ N) (hm : m ∈ fleet N t) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
      (r:ℝ) ≤ (N:ℝ)^t ∧ Sector.tiny N < (r:ℝ)*q := by
  obtain ⟨hs,hu⟩ := mem_sdiff.mp hm
  obtain ⟨hg,hx⟩ := mem_inter.mp hs
  have ht : Sector.tiny N < ((N-m:ℕ):ℝ) := lt_of_not_ge fun h =>
    hu (mem_union_left _ (mem_filter.mpr ⟨hg,h⟩))
  obtain ⟨x,hcell,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hcell).1
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  obtain ⟨hr,hz⟩ := mem_filter.mp hr
  have pr := (Wide94.facts hn hr).1
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have he : N-rem N x = x.1*x.2 := Nat.sub_sub_self hb
  rw [he,Nat.cast_mul] at ht
  refine ⟨x.1,x.2,pr,(mem_filter.mp hq).2.1,(Cover94.fits hn hr hq).1,he,?_,ht⟩
  rw [← log_le_log_iff (Nat.cast_pos.mpr pr.pos) (rpow_pos_of_pos hp _),log_rpow hp]
  exact (div_le_iff₀ (A95N10.logpos hn)).mp hz

theorem bijection (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    (risk N t).image left = (fleet N t).filter fun m => ¬m.Prime := by
  ext m
  constructor
  · intro hm
    obtain ⟨⟨⟨a,b⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hr,ht⟩ := mem_filter.mp hx
    have hf : Four N a b r q := (mem_filter.mp hx).2
    have hs := inside hn hb hf hr ht
    obtain ⟨hm,hc⟩ := mem_filter.mp (B95N17.of_four hf (space_sub N t hs))
    obtain ⟨hm,hk⟩ := mem_filter.mp hm
    obtain ⟨hm,hq⟩ := mem_filter.mp hm
    obtain ⟨ha,hp⟩ := mem_filter.mp hm
    change a*b ∈ _
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,hq⟩,Or.inr hk⟩,hs⟩,?_⟩,hp⟩
    intro hu
    rcases mem_union.mp hu with h | h
    · have h₁ := (mem_filter.mp h).2
      have e := hf.2.2.2.2.2.2.2.1
      rw [show N-a*b = r*q by omega,Nat.cast_mul] at h₁
      exact ht.not_ge h₁
    exact (mem_filter.mp h).2.ne (Nat.coprime_iff_gcd_eq_one.mp hc).symm
  intro hm
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hm
  obtain ⟨hs,hk⟩ := mem_filter.mp (mem_inter.mp hu).1
  obtain ⟨ha,hq⟩ := mem_filter.mp hs
  have h₂ : m ∈ part N 2 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hq⟩,hk.resolve_left hp⟩
  have hne : ¬1 < m.gcd N := fun h => hv (mem_union_right _ (mem_filter.mpr ⟨h₂,h⟩))
  have hpos := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (Switch95.data (k:=1) hn h₂).1)
  have hcop := Nat.coprime_iff_gcd_eq_one.mpr (show m.gcd N = 1 by omega)
  obtain ⟨a,b,r,q,hf,he,hh⟩ := B95N17.shape hn (mem_filter.mpr ⟨h₂,hcop⟩)
  obtain ⟨u,v,pu,pv,huv,he',hs,ht⟩ := witness hn hm
  have pr := hf.2.2.1
  have pq := hf.2.2.2.1
  have hrq := hf.2.2.2.2.2.1
  obtain ⟨rfl,rfl⟩ := (A92N01.same_product pr pq pu pv (hh.symm.trans he')).resolve_right
    (by rintro ⟨h,k⟩; omega)
  exact mem_image.mpr ⟨((a,b),(r,q)),mem_filter.mpr ⟨B95N17.mem_quads hf,hs,ht⟩,he.symm⟩

#print axioms bijection

theorem exact_count (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    ((fleet N t).filter Nat.Prime).card + (risk N t).card = (fleet N t).card := by
  have hi := (B95N17.unique N).mono (show risk N t ⊆ quads N from filter_subset _ _)
  rw [← card_image_of_injOn hi,bijection hn hb]
  exact card_filter_add_card_filter_not Nat.Prime

theorem direct (hn : threshold ≤ N) (hb : t ≤ 0.41175) :
    (fleet N t).card + (primesOut N t).card + (A93N10.hits N).card +
      (A95N18.supplement N).card ≤ D b170 N + (risk N t).card := by
  have hi : (fleet N t).filter Nat.Prime ⊆ A95N18.primeRows N ∩ space N t := by
    intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨hg,hs⟩ := mem_inter.mp (mem_sdiff.mp hm).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hg).1,hp⟩,hs⟩
  have h := card_le_card hi
  have he : (simple N).filter (fun m => ¬m.Prime) = rest N := by
    ext m
    simp only [rest,simple,Distinct94.composites,mem_filter]
    tauto
  have hr : (A95N18.primeRows N).card + (rest N).card = (simple N).card := by
    rw [← he]
    exact card_filter_add_card_filter_not _
  have hc := card_sdiff_add_card_inter (A95N18.primeRows N) (space N t)
  have hd := A95N18.exact_split hn
  have hx := exact_count hn hb
  unfold primesOut
  omega

def credit (N : ℕ) (t : ℝ) := refund N t + (primesOut N t).card +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem credit_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ credit N t :=
  add_nonneg (add_nonneg (add_nonneg (refund_nn hn he _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- No volume rounding is used in this form. -/
theorem signed (hn : threshold ≤ N) (he : Even N) (hb : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + (rate * (CN N / log N * (box N t).card) -
      6.074965560014955346557341 * H N + credit N t - (risk N t).card) <
    (D b170 N:ℝ) := by
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (direct hn hb)
  push_cast at hd
  unfold credit
  linarith only [hd,collected hn he t]

theorem margin (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N +
      ((rate*w - 6.074965560014955346557341) * H N + credit N t - (risk N t).card) <
    (D b170 N:ℝ) := by
  have h := mul_lt_mul_of_pos_left (scale hn ha hb hw hu) (by norm_num [rate] : 0 < rate)
  linarith only [h,signed hn he hb]

theorem narrow (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (rate*w - 6.074962120756955346557341) * H N + refund N t <
      ((fleet N t).card:ℝ) := by
  have h := mul_lt_mul_of_pos_left (scale hn ha hb hw hu) (by norm_num [rate] : 0 < rate)
  linarith only [h,collected hn he t]

#print axioms exact_count
#print axioms credit_nn
#print axioms signed
#print axioms margin

/-- Certified prices, first at the R95 cut, then on strictly smaller ranges. -/
def cut : ℝ := 0.37429608309348016518
def edge : ℝ := 0.374280287995405997439
def last : ℝ := 0.374280142742086566751

private theorem logtwo : 0.693147180559945309417232 ≤ log 2 := by
  have h := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 26
  norm_num [sum_range_succ] at h
  linarith only [h]

private theorem exp_price (ht : 0 < t) (hu : t < 1) :
    primitive t - primitive (1/6) = log 2 + log (5*t/(2*(1-t))) := by
  have hp : 0 < 1-t := by linarith only [hu]
  unfold primitive
  rw [← log_div ht.ne' hp.ne',← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
    ← log_div (by positivity) (by norm_num),← log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp
  ring

theorem original_price :
    1.1438246314896517701427 + 1/10^28 ≤ primitive Refined95.cut - primitive (1/6) := by
  rw [exp_price (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])]
  have h := Real.sum_range_le_log_div
    (x:=(5*Refined95.cut-2*(1-Refined95.cut))/(5*Refined95.cut+2*(1-Refined95.cut)))
    (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut]) 18
  norm_num [Refined95.cut,sum_range_succ] at h ⊢
  linarith only [h,logtwo]

#print axioms original_price

theorem cut_price :
    1.095607779647810969557 + 1/10^28 ≤ primitive cut - primitive (1/6) := by
  rw [exp_price (by norm_num [cut]) (by norm_num [cut])]
  have h := Real.sum_range_le_log_div
    (x:=(5*cut-2*(1-cut))/(5*cut+2*(1-cut)))
    (by norm_num [cut]) (by norm_num [cut]) 18
  norm_num [cut,sum_range_succ] at h ⊢
  linarith only [h,logtwo]

#print axioms cut_price

theorem edge_price :
    1.0955403358756025620332 + 1/10^28 ≤ primitive edge - primitive (1/6) := by
  rw [exp_price (by norm_num [edge]) (by norm_num [edge])]
  have h := Real.sum_range_le_log_div
    (x:=(5*edge-2*(1-edge))/(5*edge+2*(1-edge)))
    (by norm_num [edge]) (by norm_num [edge]) 18
  norm_num [edge,sum_range_succ] at h ⊢
  linarith only [h,logtwo]

#print axioms edge_price

theorem last_price :
    1.0955397156505449443909 + 1/10^28 ≤ primitive last - primitive (1/6) := by
  rw [exp_price (by norm_num [last]) (by norm_num [last])]
  have h := Real.sum_range_le_log_div
    (x:=(5*last-2*(1-last))/(5*last+2*(1-last)))
    (by norm_num [last]) (by norm_num [last]) 18
  norm_num [last,sum_range_succ] at h ⊢
  linarith only [h,logtwo]

#print axioms last_price

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.00037398768442068446 * H N + credit N cut - (risk N cut).card) < (D b170 N:ℝ) := by
  have h := margin hn he (by norm_num [cut]) (by norm_num [cut]) cut_price (by norm_num)
  unfold rate at h
  linarith only [h,P13.hpos (above hn)]

theorem endpoint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (5.496e-18 * H N + credit N edge - (risk N edge).card) < (D b170 N:ℝ) := by
  have h := margin hn he (by norm_num [edge]) (by norm_num [edge]) edge_price (by norm_num)
  unfold rate at h
  linarith only [h,P13.hpos (above hn)]

#print axioms sharp
#print axioms endpoint

theorem fleet_sub (hn : threshold ≤ N) (ht : t ≤ Refined95.cut) :
    fleet N t ⊆ Refined95.S N := by
  intro m hm
  obtain ⟨r,q,pr,_,_,he,hr,_⟩ := witness hn hm
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hm
  refine mem_sdiff.mpr ⟨(mem_inter.mp hu).1,?_⟩
  intro h
  rcases mem_union.mp h with h | h
  · rcases mem_union.mp h with h | h
    · have hh := (mem_filter.mp h).2
      rw [he] at hh
      have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
      exact (hr.trans (rpow_le_rpow_of_exponent_le hN ht)).not_gt (hh r pr (dvd_mul_right r q))
    exact hv (mem_union_left _ h)
  exact hv (mem_union_right _ h)

theorem risk_le (hn : threshold ≤ N) (ht : t ≤ Refined95.cut) :
    (risk N t).card ≤ (Refined95.exceptions N).card := by
  have hb := ht.trans (show Refined95.cut ≤ 0.41175 by norm_num [Refined95.cut])
  have hi := (B95N17.unique N).mono (show risk N t ⊆ quads N from filter_subset _ _)
  rw [← card_image_of_injOn hi,bijection hn hb]
  exact card_le_card (filter_subset_filter _ (fleet_sub hn ht))


/-- At the original endpoint the selected remainder set is unchanged.
In particular the improved price does not rely on shrinking the claim. -/
theorem fleet_eq (hn : threshold ≤ N) : fleet N Refined95.cut = Refined95.S N := by
  refine Subset.antisymm (fleet_sub hn le_rfl) ?_
  intro m hm
  obtain ⟨hg,hx⟩ := mem_sdiff.mp hm
  have hh : ¬B95N14.high N Refined95.cut (N-m) :=
    fun h => hx (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)))
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hg,?_⟩,?_⟩
  · have ho := (mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).1).1
    obtain ⟨x,hw,rfl⟩ := mem_image.mp ho
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp hw with hw | ht
    · obtain ⟨ha,hu⟩ := mem_filter.mp (Distinct94.W_sub N hw)
      obtain ⟨hr,hq⟩ := mem_product.mp ha
      have pr := (Wide94.facts hn hr).1
      have pq := (mem_filter.mp hq).2.1
      have heq : N-rem N x = x.1*x.2 := Nat.sub_sub_self hu
      have bound : (x.1:ℝ) ≤ (N:ℝ)^Refined95.cut := by
        refine le_of_not_gt fun h => hh ?_
        intro p pp hd
        rw [heq] at hd
        rcases pp.dvd_mul.mp hd with h₁|h₂
        · rwa [(Nat.prime_dvd_prime_iff_eq pp pr).mp h₁]
        rw [(Nat.prime_dvd_prime_iff_eq pp pq).mp h₂]
        exact h.trans_le (Nat.cast_le.mpr (Cover94.fits hn hr hq).1.le)
      have hlog := log_le_log (Nat.cast_pos.mpr pr.pos) bound
      rw [log_rpow (zero_lt_one.trans_le hN)] at hlog
      have hz : z N x.1 ≤ Refined95.cut := (div_le_iff₀ (A95N10.logpos hn)).mpr hlog
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hz⟩,hq⟩,hu⟩,?_⟩,rfl⟩
      exact (mem_union.mp hw).elim (fun h => Or.inl (mem_filter.mp h).2)
        (fun h => Or.inr (mem_filter.mp h).2)
    obtain ⟨ha,hu⟩ := mem_filter.mp (mem_sdiff.mp (Distinct94.T_sub N ht)).1
    obtain ⟨hr,hq⟩ := mem_product.mp ha
    have h₁ := (mem_filter.mp hr).2
    have h₂ := (mem_filter.mp hq).2
    refine (hh ?_).elim
    intro p pp hd
    rw [show N-rem N x = x.1*x.2 from Nat.sub_sub_self hu] at hd
    have hle := rpow_le_rpow_of_exponent_le hN
      (by norm_num [Refined95.cut] : Refined95.cut ≤ 0.41175)
    rcases pp.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq pp h₁.1).mp h]
      exact hle.trans_lt h₁.2
    rw [(Nat.prime_dvd_prime_iff_eq pp h₂.1).mp h]
    exact hle.trans_lt h₂.2
  intro hu
  exact (mem_union.mp hu).elim (fun h => hx (mem_union_left _ (mem_union_right _ h)))
    (fun h => hx (mem_union_right _ h))

theorem risk_eq (hn : threshold ≤ N) :
    (risk N Refined95.cut).card = (Refined95.exceptions N).card := by
  have hi := (B95N17.unique N).mono (show risk N Refined95.cut ⊆ quads N from filter_subset _ _)
  rw [← card_image_of_injOn hi,bijection hn (by norm_num [Refined95.cut]),fleet_eq hn]
  rfl

#print axioms risk_eq

theorem same_count (hn : threshold ≤ N) (he : Even N) :
    0.26774842621960914012 * H N + refund N Refined95.cut <
      ((Refined95.S N).card:ℝ) := by
  have h := narrow hn he (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])
    original_price (by norm_num)
  unfold rate at h
  linarith only [h,P13.hpos (above hn),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (fleet_sub hn le_rfl))]

/-- Same exceptional set as Refined95.prime_margin, with the exact
four-prime savings and all prime and higher-order returns intact. -/
theorem same_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (0.26774498696160914012 * H N +
      credit N Refined95.cut - (Refined95.exceptions N).card) < (D b170 N:ℝ) := by
  have h := margin hn he (by norm_num [Refined95.cut]) (by norm_num [Refined95.cut])
    original_price (by norm_num)
  unfold rate at h
  rw [← risk_eq hn]
  linarith only [h,P13.hpos (above hn)]

theorem small_factor {b : ℝ} (hn : threshold ≤ N) (hm : m ∈ fleet N t)
    (hb : 0 ≤ b) (ht : t*(1+b) ≤ (1-1/10^236)*b) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b := by
  obtain ⟨r,q,pr,pq,hr,he,hs,hu⟩ := witness hn hm
  obtain ⟨h₁,h₂⟩ := logs hn pr pq hs hu
  refine ⟨r,q,pr,pq,hr,he,?_⟩
  rw [← log_le_log_iff (Nat.cast_pos.mpr pr.pos)
    (rpow_pos_of_pos (Nat.cast_pos.mpr pq.pos) _),log_rpow (Nat.cast_pos.mpr pq.pos)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+b by positivity),
    mul_le_mul_of_nonneg_left h₂ hb,mul_le_mul_of_nonneg_right ht (log_natCast_nonneg N)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ T : Finset ℕ, 3.1089e-18 * GoldbachBelowTwo.H N < (T.card:ℝ) ∧
      ∀ m ∈ T, m < N ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N-m = r*q ∧
        (r:ℝ) ≤ (q:ℝ)^(0.598159285502446907:ℝ) ∧
        (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ m = a*b ∧
          [a,b,r,q].Nodup ∧ (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (a:ℝ)) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  have h := narrow hn he (by norm_num [last]) (by norm_num [last]) last_price (by norm_num)
  unfold rate at h
  refine ⟨fleet N last,?_,?_⟩
  · linarith only [h,refund_nn hn he last,P13.hpos (above hn)]
  intro m hm
  obtain ⟨r,q,pr,pq,hr,he,hb⟩ := small_factor (b:=0.598159285502446907)
    hn hm (by norm_num) (by norm_num [last])
  have hs := fleet_sub hn (by norm_num [last,Refined95.cut] : last ≤ Refined95.cut) hm
  refine ⟨(Refined95.data hn (mem_sdiff.mp hs).1).1,r,q,pr,pq,hr,he,hb,?_⟩
  by_cases hp : m.Prime
  · exact Or.inl hp
  obtain ⟨a,b,x,y,hf,ha,hxy,_⟩ := Refined95.forced hn (mem_filter.mpr ⟨hs,hp⟩)
  obtain ⟨pa,pb,px,py,hab,hxy',hd,_,hc,_⟩ := hf
  obtain ⟨rfl,rfl⟩ := (A92N01.same_product pr pq px py (he.symm.trans hxy)).resolve_right
    (by rintro ⟨h,k⟩; omega)
  exact Or.inr ⟨a,b,pa,pb,hab,ha,hd,hc⟩

#print axioms same_count
#print axioms same_margin
#print axioms small_factor
#print axioms explicit

/-- Uniform signed four-prime estimate. The cutoff can be picked after
evaluating the local credits, without a union or discretization loss. -/
theorem uniform (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N +
      ((5.545177444479562475204 * log (5*t/(1-t)) - 6.074965560014955346557342) * H N +
        credit N t - (risk N t).card) < (D b170 N:ℝ) := by
  have ht : 0 < t := by linarith only [ha]
  have hu : t < 1 := by linarith only [hb]
  have hx : primitive t - primitive (1/6) = log (5*t/(1-t)) := by
    have hp : 0 < 1-t := sub_pos.mpr hu
    rw [exp_price ht hu,← log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have hw : primitive t - primitive (1/6) - 1/10^28 ≤ 2 := by
    have h := (Article169.Wide94.tangent le_rfl ha (hb.trans (by norm_num))).2
    norm_num [kernel] at h
    linarith only [hb,h]
  have h := margin hn he ha hb (le_of_eq (sub_add_cancel _ _)) hw
  rw [hx] at h
  unfold rate at h
  linarith only [h,P13.hpos (above hn)]

/-- Any single profitable angular interval suffices for the original count. -/
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    ∀ t : ℝ, 1/6 ≤ t → t ≤ 0.41175 →
      (5.545177444479562475204 * log (5*t/(1-t)) - 6.074965560014955346557342) * H N +
        credit N t < ((risk N t).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro hd t ha hb
  linarith only [uniform hn he ha hb,le_of_not_gt hd]

#print axioms uniform
#print axioms alternative

end Article169.A96N18
