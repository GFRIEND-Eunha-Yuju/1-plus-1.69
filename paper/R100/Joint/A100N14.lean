import A99N14
import Gap99

/-! A simultaneous charge for all exceptional rank-three labels.
Each nonzero rounding unit consumes a hit in band 1, 6 or 11. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A100N14
open Finset Real Tables Angle Pricing
open A99N14 (triples mass3 higher basic dust reserve)
open private Article169.BE12.words Article169.BE12.mem_words from Route56.E12

variable {N q : ℕ}

open Charge55

theorem support (hn : threshold ≤ N) (hq : q ∈ triples N) :
    (V20.low N (N-q)).length ≤ 2 := by
  have hr := (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hp := (F09.low_perm hn hr).length_eq
  rw [List.length_map,length_toList] at hp
  rw [hp]
  refine le_trans (card_le_card ?_) (BG19.two_low hn hq)
  intro r h
  obtain ⟨hm,hl⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm,(F09.level_iff_late hn hr hm).mpr hl⟩

def hits (s : List ℕ) := s.count 1 + s.count 6 + s.count 11

private theorem table : ∀ n : Fin 3,
    (Article169.BE12.words 16 n.val).all (fun s =>
      decide (dust s ≤ hits s ∧ (dust s ≠ 0 → basic s = 0 ∧ dust s = 1 ∧ s.count 0 = 0))) = true := by
  decide +kernel

theorem price (hn : threshold ≤ N) (hq : q ∈ triples N) :
    let s := V20.low N (N-q)
    dust s ≤ hits s ∧ (dust s ≠ 0 → basic s = 0 ∧ dust s = 1 ∧ s.count 0 = 0) := by
  let s := V20.low N (N-q)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact of_decide_eq_true (List.all_eq_true.mp (table ⟨s.length,Nat.lt_succ_of_le (support hn hq)⟩)
    s (Article169.BE12.mem_words (by decide) hs rfl hb))

def marked (N : ℕ) := (triples N).filter fun q => dust (V20.low N (N-q)) ≠ 0
def plain (N : ℕ) := ∑ q ∈ triples N, (basic (V20.low N (N-q)) : ℝ) / 10^7

theorem mass_eq (hn : threshold ≤ N) :
    mass3 N = plain N + ((marked N).card : ℝ) / 10^7 := by
  have h : ((marked N).card : ℝ) = ∑ q ∈ triples N, (dust (V20.low N (N-q)) : ℝ) := by
    unfold marked
    rw [← sum_boole]
    refine sum_congr rfl fun q hq => ?_
    split
    · next ht => rw [((price hn hq).2 ht).2.1,Nat.cast_one]
    · next ht => rw [not_ne_iff.mp ht,Nat.cast_zero]
  rw [h,sum_div,plain,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by simp only [Nat.cast_add,add_div]

theorem marked_cost (hn : threshold ≤ N) :
    (∑ q ∈ marked N, V17.positive N (N-q)) = ((marked N).card : ℝ) / 10^7 := by
  have e : ∀ q ∈ marked N, V17.positive N (N-q) = (1:ℝ)/10^7 := by
    intro q h
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    obtain ⟨hb,hu,_⟩ := (price hn hq).2 hd
    rw [(A99N14.weight3 (mem_filter.mp hq).1 (mem_filter.mp hq).2).1,hb,hu]
    norm_num
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  ring

def bands (N : ℕ) := J12a.bandCount N 1 + J12a.bandCount N 6 + J12a.bandCount N 11

theorem count_eq (N : ℕ) :
    bands N = ∑ q ∈ V20.survivors N, (hits (V20.low N (N-q)) : ℝ) := by
  rw [bands,BL14.bandCount_eq,BL14.bandCount_eq,BL14.bandCount_eq,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  simp only [BL14.hits,sum_boole,BN01.band_card hq (by decide : 1 < 16),
    BN01.band_card hq (by decide : 6 < 16),BN01.band_card hq (by decide : 11 < 16),
    hits,Nat.cast_add]

def refund (N : ℕ) := bands N - ((marked N).card : ℝ)

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  rw [refund,sub_nonneg,count_eq]
  have hs : marked N ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    exact fun _ h => R55.live_subset hn (mem_filter.mp (mem_filter.mp h).1).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  calc
    _ = ∑ _q ∈ marked N, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun q h => ?_
      obtain ⟨hq,hd⟩ := mem_filter.mp h
      have h1 := (price hn hq).1
      have h2 := ((price hn hq).2 hd).2.1
      rw [h2] at h1
      exact_mod_cast h1

open private Article169.BN16.length_le from Route58.N16
open private Article169.Next75A17.base_id from Next75A17

theorem cross_le (hn : threshold ≤ N) :
    BQ16.cross N 0 1 + BQ16.cross N 0 11 ≤ 11 * refund N := by
  have hm : ((marked N).card : ℝ) =
      ∑ q ∈ V20.survivors N, if q ∈ marked N then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr]
    rw [R55.survivors_eq hn]
    exact fun _ h => R55.live_subset hn (mem_filter.mp (mem_filter.mp h).1).1
  rw [refund,hm,count_eq,← sum_sub_distrib,mul_sum,BQ16.cross,BQ16.cross,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  simp only [BQ16.countAt,BN01.band_card hq (by decide : 0 < 16),
    BN01.band_card hq (by decide : 1 < 16),BN01.band_card hq (by decide : 11 < 16)]
  let s := V20.low N (N-q)
  split
  · next h =>
      obtain ⟨hr,hd⟩ := mem_filter.mp h
      have ht := (price hn hr).1
      obtain ⟨_,h1,h0⟩ := (price hn hr).2 hd
      rw [h1] at ht
      rw [h0,Nat.cast_zero,zero_mul,zero_mul,add_zero]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast ht))
  · have hz : (s.count 0 : ℝ) ≤ 11 := by
      exact_mod_cast (List.count_le_length.trans (Article169.BN16.length_le hq) : s.count 0 ≤ 11)
    rw [sub_zero,← mul_add]
    refine mul_le_mul hz ?_ (by positivity) (by norm_num)
    unfold hits
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (s.count 6)]

theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    0.02694 * H N < refund N := by
  have hid := Article169.Next75A17.base_id N
  have hd := A93N16.base_two hn he
  unfold BE11.base at hd
  have h := A97N03.shifted01 hn he
  unfold A94N09.scale at h
  linarith only [hid,hd,h,A93N06.boost hn he,cross_le hn,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass3 N + 0.000000002694 * H N < plain N + bands N / 10^7 := by
  have hf := refund_floor hn he
  unfold refund at hf
  linarith only [hf,mass_eq hn]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (15.48045167871315264 * H N + reserve N + A99N13.diagonal N -
        plain N - bands N / 10^7 - higher N) / 18 < (D b170 N:ℝ) := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have hs := A99N03.signed_full hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold reserve A99N13.diagonal A94N09.scale
  linarith only [h,hs,A99N14.loss_upper hn,B95N09.two_price hn he,mass_bound hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem bands_upper (hn : threshold ≤ N) (he : Even N) :
    bands N ≤ 3.636131063649 * H N + 9 * totalErr N := by
  have aux (i : ℕ) (hi : i < 16) (u : ℚ) (ha : 0 ≤ BE15.budget i)
      (hb : 12.902353 * BE15.budget i ≤ u) :
      J12a.bandCount N i ≤ (u:ℝ) * H N + 3 * totalErr N := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h
    refine (Integrated56.price hn he hi).trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he)
      (show (0:ℝ) ≤ BE15.budget i by exact_mod_cast ha)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le
  have h1 := aux 1 (by decide) 1.681548761579 (by decide +kernel) (by decide +kernel)
  have h6 := aux 6 (by decide) 1.303262957751 (by decide +kernel) (by decide +kernel)
  have h11 := aux 11 (by decide) 0.651319344319 (by decide +kernel) (by decide +kernel)
  push_cast at h1 h6 h11
  unfold bands
  linarith only [h1,h6,h11]

theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ marked N, V17.positive N (N-q)) <
      0.0000003609191063649 * H N + 0.0000009 * totalErr N := by
  have hf := refund_floor hn he
  unfold refund at hf
  linarith only [marked_cost hn,hf,bands_upper hn he]

end Article169.A100N14
