import Pooled92
import A92N01

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 750000
open scoped Classical
namespace Article169.A93N01
open Finset Real
open B90N09 (primeMass good rough)
open A90N09.Coupled (band)
open A90N09 (edge)
open C86N05 (rem)
open A90N13 (badRows)
open Frontier92 (obstruction)
open A90N09.Joint (z cutPrimes)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ}

/-- The support of the *actual* summand, before identifying the two orientations. -/
def live (N : ℕ) := (good N).filter fun x ↦ rough N x = 1
def ordered (N : ℕ) := (live N).filter fun x ↦ x.1 ≤ x.2
def squares (N : ℕ) := (ordered N).filter fun x ↦ x.1 = x.2
def seen (N : ℕ) := (ordered N).image (rem N)
def extra (N : ℕ) := seen N \ badRows N
def lost (N : ℕ) := badRows N \ seen N

theorem support (N : ℕ) : primeMass N = ((live N).card:ℝ) := by
  unfold primeMass live
  rw [← sum_boole]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold rough siftInd
  split <;> norm_num

lemma flip {x : ℕ × ℕ} (hx : x ∈ live N) : x.swap ∈ live N := by
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hb,ha⟩,?_⟩,?_⟩,?_⟩
  · exact (Nat.mul_comm x.2 x.1).trans_le hm
  · simpa only [rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm] using hp
  · simpa only [rough,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm] using hw

lemma facts {x : ℕ × ℕ} (hx : x ∈ ordered N) :
    x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ x.2 ∧ x.1*x.2 ≤ N ∧ rem N x ∈ primes N := by
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have ha' := (mem_filter.mp ha).2.1
  have hb' := (mem_filter.mp hb).2.1
  exact ⟨ha',hb',hl,hm,mem_filter.mpr ⟨mem_range.mpr
    (Nat.sub_lt ((Nat.mul_pos ha'.pos hb'.pos).trans_le hm) (Nat.mul_pos ha'.pos hb'.pos)),hp⟩⟩

lemma unique_pair (N : ℕ) : Set.InjOn (rem N) ↑(ordered N) := by
  intro x hx y hy h
  obtain ⟨ha,hb,hl,hm,_⟩ := facts hx
  obtain ⟨hc,hd,hk,hn,_⟩ := facts hy
  unfold rem at h
  rcases A92N01.same_product ha hb hc hd (by omega) with e|e
  · exact Prod.ext e.1 e.2
  exact Prod.ext (by omega) (by omega)

theorem orientations (N : ℕ) :
    (live N).card + (squares N).card = 2 * (seen N).card := by
  have he : ((live N).filter (fun x ↦ ¬ x.1 ≤ x.2)).card =
      ((ordered N).filter (fun x ↦ ¬ x.1 = x.2)).card := by
    refine card_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip hx,(lt_of_not_ge h).le⟩,(lt_of_not_ge h).ne⟩
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨flip hx,not_le.mpr (lt_of_le_of_ne hl h)⟩
    · exact fun _ _ ↦ Prod.swap_swap _
    · exact fun _ _ ↦ Prod.swap_swap _
  have h := card_filter_add_card_filter_not (s:=live N) (fun x ↦ x.1 ≤ x.2)
  rw [he] at h
  rw [seen,card_image_of_injOn (unique_pair N)]
  have h' := card_filter_add_card_filter_not (s:=ordered N) (fun x ↦ x.1 = x.2)
  unfold squares
  change (ordered N).card + _ = _ at h
  omega

/-- A cardinal identity with no analytic remainder. -/
theorem accounting (N : ℕ) :
    primeMass N + ((squares N).card:ℝ) + 2 * (lost N).card =
      2 * (B b170 N:ℝ) + 2 * (extra N).card := by
  rw [support]
  have ha := card_sdiff_add_card_inter (seen N) (badRows N)
  have hb := card_sdiff_add_card_inter (badRows N) (seen N)
  rw [inter_comm] at hb
  have h : (live N).card + (squares N).card + 2 * (lost N).card =
      2 * (badRows N).card + 2 * (extra N).card := by
    unfold lost extra
    have := orientations N
    omega
  change _ = 2 * ((badRows N).card:ℝ) + _
  exact_mod_cast h

theorem squares_le (hn : threshold ≤ N) :
    ((squares N).card:ℝ) ≤ H N / 10^150 := by
  refine le_trans (Nat.cast_le.mpr ?_) (C89N06.diagonal hn)
  apply card_le_card_of_injOn (rem N)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,_,_,hm,hp⟩ := facts hx
    refine mem_filter.mpr ⟨hp,x.1,ha,?_⟩
    rw [rem,Nat.sub_sub_self hm,he]
  exact fun _ hx _ hy ↦ unique_pair N (mem_filter.mp hx).1 (mem_filter.mp hy).1

lemma tiny_pos (hn : threshold ≤ N) : 0 < Sector.tiny N := by
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hl := log_natCast_nonneg N
  unfold Sector.tiny
  positivity

lemma z_le (hn : threshold ≤ N) : (z N:ℝ) ≤ H N / 10^150 := by
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  refine le_trans ?_ (Sector.tiny_bound hn)
  refine le_trans (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.16666666666666666666:ℝ) by positivity)) ?_
  unfold Core53.z
  rw [← log_le_log_iff (rpow_pos_of_pos hN _) (tiny_pos hn),log_rpow hN]
  linarith only [D89N06.tiny_log_fine hn,log_natCast_nonneg N]

lemma lower_factor (hn : threshold ≤ N) {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hbad : (q:ℝ)^b170 < (r:ℝ)) (hbig : Sector.tiny N < (r:ℝ)*q) :
    (N:ℝ)^edge < (r:ℝ) := by
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hw := log_lt_log (rpow_pos_of_pos hq' _) hbad
  rw [log_rpow hq'] at hw
  have hm := log_lt_log (tiny_pos hn) hbig
  rw [log_mul hr'.ne' hq'.ne'] at hm
  rw [← log_lt_log_iff (rpow_pos_of_pos hN _) hr',log_rpow hN]
  unfold edge
  unfold b170 at hw
  linarith only [hw,hm,D89N06.tiny_log_fine hn,log_natCast_nonneg N]

theorem lost_sub (hn : threshold ≤ N) : lost N ⊆ Q18.u N ∪ Icc 1 (z N) := by
  intro p hp
  obtain ⟨hp,hnone⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hle,heq,hbad⟩ := mem_filter.mp hp
  by_cases hs : ((N-p : ℕ):ℝ) ≤ Sector.tiny N
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,hs⟩)
  by_cases hz : p ≤ z N
  · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos,hz⟩)
  exfalso
  apply hnone
  have hbig := lt_of_not_ge hs
  rw [heq,Nat.cast_mul] at hbig
  have hcut := lower_factor hn hr hq hbad hbig
  have hm : r * q ≤ N := heq.symm.trans_le (Nat.sub_le N p)
  have hqn : q ≤ N := (Nat.le_mul_of_pos_left q hr.pos).trans hm
  have hrS : r ∈ band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hqn)),hr,hcut⟩
  have hqS : q ∈ band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hcut.trans_le (Nat.cast_le.mpr hle)⟩
  have hback : rem N (r,q) = p := by
    change N - r * q = p
    rw [← heq,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hrS,hqS⟩,hm⟩,?_⟩,?_⟩,hle⟩,hback⟩
  · rw [hback]
    exact (mem_filter.mp hp).2
  rw [rough,hback,siftInd]
  apply ite_eq_left
  intro d hd hdv
  apply hz
  rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ d hd) (mem_filter.mp hp).2).mp hdv]
  exact Nat.le_floor (S10.small_lt_z hn hd).le

theorem lost_le (hn : threshold ≤ N) :
    ((lost N).card:ℝ) ≤ 2 * (H N / 10^150) := by
  have h := (card_le_card (lost_sub hn)).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at ht
  linarith only [ht,Q18.card_u_le hn,z_le hn]

/-- Exact removal of the non-bad mass from the measured wave. -/
def corrected (N : ℕ) := obstruction N - 8 * (extra N).card

theorem exact_wave (hn : threshold ≤ N) :
    corrected N + 4 * (squares N).card + 8 * (lost N).card = 8 * (B b170 N:ℝ) := by
  rw [corrected,Frontier92.evaluate hn]
  linarith only [accounting N]

theorem pinpoint (hn : threshold ≤ N) :
    8 * (B b170 N:ℝ) - 2e-149 * H N ≤ corrected N ∧
    corrected N ≤ 8 * (B b170 N:ℝ) := by
  constructor
  · linarith only [exact_wave hn,lost_le hn,squares_le hn]
  linarith only [exact_wave hn,Nat.cast_nonneg (α:=ℝ) (lost N).card,
    Nat.cast_nonneg (α:=ℝ) (squares N).card]

/-- Every row deducted in the corrected wave is itself a target representation. -/
theorem extra_sub (N : ℕ) : extra N ⊆ (primes N).filter (fun p ↦ Fits b170 (N-p)) := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hb,hl,hm,hp⟩ := facts hx
  have hs : N - rem N x = x.1 * x.2 := Nat.sub_sub_self hm
  refine mem_filter.mpr ⟨hp,Or.inr ⟨x.1,x.2,ha,hb,hl,hs,le_of_not_gt ?_⟩⟩
  exact fun h ↦ hn (mem_filter.mpr ⟨hp,x.1,x.2,ha,hb,hl,hs,h⟩)

theorem extra_le (N : ℕ) : (extra N).card ≤ D b170 N := card_le_card (extra_sub N)

open A92N01 (cut strip thin)
open A88N05 (abovePrimes region PrimeBand)
open A90N09 (rate rate_le rate_nn)
open A90N09.Joint (payment weight)
open B90N09 (box)

abbrev core (N : ℕ) := abovePrimes N cut
abbrev innerBox (N : ℕ) := region (core N) (core N) N
abbrev side (N : ℕ) := region (core N) (strip N) N

lemma core_sub (hn : threshold ≤ N) : core N ⊆ band N := by
  intro p hp
  obtain ⟨hu,hr,hp⟩ := mem_filter.mp hp
  have ht := rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega))
    (by norm_num [edge,cut] : edge ≤ cut)
  exact mem_filter.mpr ⟨hu,hr,ht.trans_lt hp⟩

lemma strip_band (hn : threshold ≤ N) : PrimeBand (strip N) N := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  refine ⟨fun t ht ↦ hb.point t (mem_sdiff.mp ht).1,?_⟩
  intro r hr s hs t ht h1 h2
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  refine mem_sdiff.mpr ⟨hb.between _ (mem_sdiff.mp hr).1 _ hs t ht h1 h2,?_⟩
  intro h
  obtain ⟨hs,hs',_⟩ := mem_filter.mp hs
  exact ho (mem_filter.mpr ⟨hs,hs',(mem_filter.mp h).2.2.trans_le (Nat.cast_le.mpr h2)⟩)

lemma difference (hn : threshold ≤ N) :
    box N \ innerBox N = thin N ∪ side N ∧ Disjoint (thin N) (side N) := by
  have hs := core_sub hn
  constructor
  · ext x
    simp only [B90N09.box,innerBox,thin,side,region,strip,mem_sdiff,mem_filter,mem_product,mem_union]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hm⟩,ho⟩
      by_cases hx : x.1 ∈ core N
      · exact Or.inr ⟨⟨hx,hb,fun hy ↦ ho ⟨⟨hx,hy⟩,hm⟩⟩,hm⟩
      exact Or.inl ⟨⟨⟨ha,hx⟩,hb⟩,hm⟩
    · rintro (⟨⟨⟨ha,hx⟩,hb⟩,hm⟩|⟨⟨ha,hb,hx⟩,hm⟩)
      · exact ⟨⟨⟨ha,hb⟩,hm⟩,fun h ↦ hx h.1.1⟩
      exact ⟨⟨⟨hs ha,hb⟩,hm⟩,fun h ↦ hx h.1.2⟩
  exact disjoint_left.mpr fun _ hx hy ↦
    (mem_sdiff.mp (mem_product.mp (mem_filter.mp hx).1).1).2
      (mem_product.mp (mem_filter.mp hy).1).1

lemma joint_volume (hn : threshold ≤ N) :
    ((thin N).card:ℝ) + (side N).card ≤ 8.00186487709965e-22 * ((N:ℝ)/log N) := by
  have sub := core_sub hn
  have hsub : innerBox N ⊆ box N :=
    filter_subset_filter _ (product_subset_product sub sub)
  have hc := card_sdiff_add_card_eq_card hsub
  rw [(difference hn).1,card_union_of_disjoint (difference hn).2] at hc
  have h := congrArg (Nat.cast (R:=ℝ)) hc
  push_cast at h
  have hlow := A86N05.band_lower hn (a:=cut) (by norm_num [cut]) (by norm_num [cut])
  rw [← C89N05.region_eq_band hn (by norm_num [cut] : 0.41175 ≤ cut)] at hlow
  have hu := C89N05.region_card hn (a:=edge) (by norm_num [edge]) (by norm_num [edge])
  have hl : 210 / log N ≤ 210 / 10^240 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (K15.huge hn)
  have hg : log ((1-edge)/edge) - log ((1-cut)/cut) ≤ 4.0009324385498245e-22 := by
    have hp : 0 < (1-edge)/edge := by norm_num [edge]
    have hq : 0 < (1-cut)/cut := by norm_num [cut]
    rw [← log_div hp.ne' hq.ne']
    exact (log_le_sub_one_of_pos (div_pos hp hq)).trans (by norm_num [edge,cut])
  have hd : (2 * log ((1-edge)/edge) + 90 / log N) -
      (2 * log ((1-cut)/cut) - 120 / log N) ≤ 8.00186487709965e-22 := by
    rw [show 210 / log N = 90 / log N + 120 / log N by ring] at hl
    linarith only [hg,hl]
  have ht := mul_le_mul_of_nonneg_right hd
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [sub_mul] at ht
  change _ ≤ ((innerBox N).card:ℝ) at hlow
  change ((box N).card:ℝ) ≤ _ at hu
  linarith only [ht,h,hlow,hu]

lemma rough_cap (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ band N) (ht : T ⊆ band N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, rough N x) ≤ rate N * (region S T N).card + H N / 10^241 := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have h := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := Subset.trans hs (A88N05.band_ready _ hn h).range
  have hc : A90N09.Joint.Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha (hs hm) h,
      fun _ hm ↦ A90N09.units hn ha (ht hm) h⟩
  have hd : (∑ x ∈ region S T N, rough N x) ≤ ∑ x ∈ region S T N, payment N (weight N) x :=
    sum_le_sum fun _ hx ↦ A90N09.Joint.Flex.dominates S T hn hx
  exact hd.trans ((A90N09.Joint.Flex.switched S T hn he hb hr hc).trans
    (add_le_add (mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg _)) le_rfl))

theorem shell (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N \ innerBox N, rough N x) ≤ 6.401491901679721e-21 * H N := by
  rw [(difference hn).1,sum_union (difference hn).2]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have h1 := rough_cap hn he (S:=strip N) (T:=band N) sdiff_subset (Subset.refl _) hb
  have h2 := rough_cap hn he (core_sub hn) (T:=strip N) sdiff_subset (strip_band hn)
  have ht := mul_le_mul_of_nonneg_left (joint_volume hn) (rate_nn N)
  rw [mul_add,show rate N * (8.00186487709965e-22 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 8.00186487709965e-22 * H N by unfold rate H; ring] at ht
  change (∑ x ∈ thin N, rough N x) ≤ rate N * (thin N).card + H N / 10^241 at h1
  change (∑ x ∈ side N, rough N x) ≤ rate N * (side N).card + H N / 10^241 at h2
  linarith only [h1,h2,ht,P13.hpos (above hn)]

lemma inner_bad (hn : threshold ≤ N) {r q : ℕ} (hr : r ∈ core N) (hq : q ∈ core N)
    (hrq : r ≤ q) (hm : r*q ≤ N) (hp : (N-r*q).Prime) :
    N-r*q ∈ badRows N := by
  have h1 : r.Prime := (mem_filter.mp hr).2.1
  have h2 : q.Prime := (mem_filter.mp hq).2.1
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr h1.pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr h2.pos
  have hu := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hr).2.2
  rw [log_rpow hN] at hu
  have hv := log_le_log (mul_pos hr' hq') (show (r:ℝ)*q ≤ N by exact_mod_cast hm)
  rw [log_mul hr'.ne' hq'.ne'] at hv
  have hh := Nat.mul_pos h1.pos h2.pos
  refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,r,q,h1,h2,hrq,Nat.sub_sub_self hm,?_⟩
  rw [← log_lt_log_iff (rpow_pos_of_pos hq' _) hr',log_rpow hq']
  unfold cut at hu
  unfold b170
  linarith only [hu,hv]

theorem inner_cap (hn : threshold ≤ N) : (live N ∩ innerBox N).card ≤ 2 * B b170 N := by
  let f : ℕ × ℕ → Bool × ℕ := fun x ↦ (decide (x.1 ≤ x.2),rem N x)
  have h : (live N ∩ innerBox N).card ≤ ((univ : Finset Bool) ×ˢ badRows N).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hi⟩ := mem_inter.mp hx
      have hp : (N-r*q).Prime := (mem_filter.mp (mem_filter.mp hx).1).2
      obtain ⟨hi,hm⟩ := mem_filter.mp hi
      obtain ⟨hr,hq⟩ := mem_product.mp hi
      change r*q ≤ N at hm
      refine mem_product.mpr ⟨mem_univ _,?_⟩
      change N-r*q ∈ badRows N
      rcases le_total r q with h|h
      · exact inner_bad hn hr hq h hm hp
      rw [Nat.mul_comm] at hm hp ⊢
      exact inner_bad hn hq hr h hm hp
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_inter.mp hx).2
    obtain ⟨hy,hv⟩ := mem_filter.mp (mem_inter.mp hy).2
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hc,hd⟩ := mem_product.mp hy
    change a*b ≤ N at hu
    change c*d ≤ N at hv
    have hp : N - a*b = N - c*d := congrArg Prod.snd he
    have hs : decide (a ≤ b) = decide (c ≤ d) := congrArg Prod.fst he
    have ho : a ≤ b ↔ c ≤ d := by simpa using hs
    have heq : a*b = c*d := by omega
    rcases A92N01.same_product (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
      (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 heq with h|h
    · exact Prod.ext h.1 h.2
    exact Prod.ext (show a = c by omega) (show b = d by omega)
  rw [card_product,card_univ,Fintype.card_bool] at h
  exact h

theorem raw (hn : threshold ≤ N) (he : Even N) :
    8 * (B b170 N:ℝ) - 2e-149 * H N ≤ obstruction N ∧
    obstruction N ≤ 8 * (B b170 N:ℝ) + 2.5605967606718884e-20 * H N := by
  constructor
  · have hl := (pinpoint hn).1
    unfold corrected at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) (extra N).card]
  have hsub : live N \ innerBox N ⊆ box N \ innerBox N := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,h⟩
  have hw : ((live N \ innerBox N).card:ℝ) ≤ ∑ x ∈ box N \ innerBox N, rough N x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ B90N09.rough_nn N x))
    rw [← mul_one ((live N \ innerBox N).card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hx ↦ (mem_filter.mp (mem_sdiff.mp hx).1).2.ge
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (live N) (innerBox N))
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (inner_cap hn)
  push_cast at hc hi
  rw [Frontier92.evaluate hn,support]
  linarith only [hc,hi,hw,shell hn he]

open Budget64 (edgeFee price)
open A90N13 (leftover)
open B90N05 (paid)
open A90N18 (Y)
open Frontier92 (baseline)

/-- The exact error to add back to the corrected wave. -/
def deficit (N : ℕ) : ℝ := 4 * (squares N).card + 8 * (lost N).card

theorem deficit_bounds (hn : threshold ≤ N) :
    0 ≤ deficit N ∧ deficit N ≤ 2e-149 * H N := by
  unfold deficit
  exact ⟨by positivity,by linarith only [lost_le hn,squares_le hn]⟩

def estimate (N : ℕ) :=
  (corrected N / 8 - ((leftover N).card:ℝ)) / H N - price

theorem exact_fee (hn : threshold ≤ N) :
    edgeFee N = estimate N + deficit N / (8 * H N) := by
  have hs := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at hs
  have he : corrected N / 8 - ((leftover N).card:ℝ) =
      (OffDiagonal.count N:ℝ) - deficit N / 8 := by
    unfold deficit
    linarith only [hs,exact_wave hn]
  unfold edgeFee estimate
  rw [he]
  field_simp [(P13.hpos (above hn)).ne']
  ring

theorem estimate_bounds (hn : threshold ≤ N) :
    estimate N ≤ edgeFee N ∧ edgeFee N ≤ estimate N + 2.5e-150 := by
  have hp := P13.hpos (above hn)
  obtain ⟨hl,hu⟩ := deficit_bounds hn
  rw [exact_fee hn]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu]

/-- Signed lower bound for the requested count, using the measured defects. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (baseline N + 4 * paid N Y - corrected N - deficit N) / 8 < (D b170 N:ℝ) := by
  unfold baseline deficit
  linarith only [Margin92.balance hn he,exact_wave hn]

theorem necessary (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    baseline N + 4 * paid N Y + 8 * (extra N).card <
      obstruction N + 2e-149 * H N := by
  have hc := count hn he
  unfold corrected at hc
  linarith only [hc,hd,(deficit_bounds hn).2]

/-- The actual prime-mass comparison, with the diagonal counted only once. -/
theorem prime_tracking (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) - 5e-150 * H N ≤ primeMass N - 2 * (extra N).card ∧
    primeMass N - 2 * (extra N).card ≤ 2 * (B b170 N:ℝ) := by
  have h := pinpoint hn
  rw [corrected,Frontier92.evaluate hn] at h
  constructor <;> linarith only [h.1,h.2]

theorem reverse (hn : threshold ≤ N) (he : Even N) :
    ((seen N).card:ℝ) ≤ (B b170 N:ℝ) + 3.200745950839861e-21 * H N := by
  have hu := (raw hn he).2
  rw [Frontier92.evaluate hn,support] at hu
  have h := congrArg (Nat.cast (R:=ℝ)) (orientations N)
  push_cast at h
  linarith only [hu,h,squares_le hn,P13.hpos (above hn)]

#print axioms prime_tracking
#print axioms reverse
#print axioms accounting
#print axioms exact_wave
#print axioms pinpoint
#print axioms extra_sub
#print axioms shell
#print axioms raw
#print axioms exact_fee
#print axioms estimate_bounds
#print axioms count
#print axioms necessary
end Article169.A93N01
