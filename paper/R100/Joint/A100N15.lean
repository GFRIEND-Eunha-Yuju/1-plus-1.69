import Score99
import A97N01

/-! Localize the actual bad prime count by the least factor of N-p.
The complement is charged by at most two orientations per prime.
Keep the unused payment in each interval, even for nonprime remainders. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A100N15
open Finset Real
open A90N13 (badRows)
open A93N10 (live rows hits)
open A90N09 (edge)
open A90N09.Joint (payment weight)
open A94N20 (densitySave coeff)
open B95N01 (box bill)
open B95N20 (rate)
open C86N05 (rem)
variable {N : ℕ} {a b : ℝ}

def window (N : ℕ) (a b : ℝ) := (badRows N).filter fun p ↦
  (N:ℝ)^a < ((N-p).minFac:ℝ) ∧ ((N-p).minFac:ℝ) ≤ (N:ℝ)^b

def shell (N : ℕ) (a b : ℝ) := box N a \ box N b

def unused (N : ℕ) (a b : ℝ) :=
  (∑ x ∈ shell N a b \ live N, payment N (weight N) x) / 2

lemma nested (hn : threshold ≤ N) (hab : a ≤ b) : box N b ⊆ box N a := by
  have hs : B95N01.band N b ⊆ B95N01.band N a := by
    intro p hp
    obtain ⟨hr,pr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr,pr,(rpow_le_rpow_of_exponent_le (B95N01.large hn).le hab).trans_lt hp⟩
  exact filter_subset_filter _ (product_subset_product hs hs)

lemma unused_nn (hn : threshold ≤ N) (a b : ℝ) : 0 ≤ unused N a b :=
  div_nonneg (sum_nonneg fun _ hx ↦ A90N09.pay_nn hn
    (show _ ∈ box N a from (mem_sdiff.mp (mem_sdiff.mp hx).1).1)) (by norm_num)

lemma locate {r q : ℕ} (hx : (r,q) ∈ live N) (hw : rem N (r,q) ∈ window N a b) :
    (r,q) ∈ shell N a b := by
  obtain ⟨hr,hq,hm,_⟩ := A93N10.facts hx
  obtain ⟨ir,pr,_⟩ := mem_filter.mp hr
  obtain ⟨iq,pq,_⟩ := mem_filter.mp hq
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hw
  change (N:ℝ)^a < ((N-(N-r*q)).minFac:ℝ) at hl
  change ((N-(N-r*q)).minFac:ℝ) ≤ (N:ℝ)^b at hu
  rw [Nat.sub_sub_self hm] at hl hu
  have er : (r*q).minFac ≤ r := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right _ _)
  have eq : (r*q).minFac ≤ q := Nat.minFac_le_of_dvd pq.two_le (dvd_mul_left _ _)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨ir,pr,hl.trans_le (Nat.cast_le.mpr er)⟩,
     mem_filter.mpr ⟨iq,pq,hl.trans_le (Nat.cast_le.mpr eq)⟩⟩,hm⟩,?_⟩
  intro h
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).1
  have hp := Nat.minFac_prime (one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le).ne'
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (r*q)) with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hp pr).mp h] at hu
    exact (not_lt.mpr hu) (mem_filter.mp h₁).2.2
  · rw [(Nat.prime_dvd_prime_iff_eq hp pq).mp h] at hu
    exact (not_lt.mpr hu) (mem_filter.mp h₂).2.2

theorem orientations (N : ℕ) (a b : ℝ) :
    (live N \ shell N a b).card ≤ ((badRows N \ window N a b).card + (hits N).card)*2 := by
  let T := (badRows N \ window N a b) ∪ hits N
  have ht : (live N \ shell N a b).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2)))
    · rintro ⟨r,q⟩ hx
      obtain ⟨hl,ho⟩ := mem_sdiff.mp hx
      refine mem_product.mpr ⟨mem_union.mpr ?_,mem_univ _⟩
      by_cases hb : rem N (r,q) ∈ badRows N
      · exact Or.inl (mem_sdiff.mpr ⟨hb,fun hw ↦ ho (locate hl hw)⟩)
      right
      rw [A93N10.hits_eq]
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hl,hb⟩
    rintro ⟨r,q⟩ hr ⟨s,t⟩ hs e
    have he : N-r*q = N-s*t := congrArg Prod.fst e
    have hd : decide (r<q) = decide (s<t) := congrArg Prod.snd e
    have hi : r<q ↔ s<t := by simpa using hd
    have := A93N10.same (mem_sdiff.mp hr).1 (mem_sdiff.mp hs).1 he
    exact Prod.ext (show r=s by omega) (show q=t by omega)
  rw [card_product,card_univ,Fintype.card_bool] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (card_union_le _ _))

theorem local_charge (hn : threshold ≤ N) (hab : a ≤ b) :
    ((window N a b).card:ℝ) + unused N a b ≤
      (bill N a - bill N b)/2 + A93N10.defect N := by
  have ho := Nat.cast_le (α:=ℝ) |>.mpr (orientations N a b)
  have hw := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show window N a b ⊆ badRows N from filter_subset _ _))
  have hs := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (live N) (shell N a b))
  push_cast at ho hw hs
  change _ + _ = (B b170 N:ℝ) at hw
  have hb := A93N10.bad_exact hn
  rw [A93N10.mass_card] at hb
  have hx : (∑ x ∈ live N ∩ shell N a b, payment N (weight N) x) =
      ((live N ∩ shell N a b).card:ℝ) := by
    calc
      _ = ∑ _x ∈ live N ∩ shell N a b, (1:ℝ) := by
        refine sum_congr rfl fun x h ↦ ?_
        obtain ⟨hg,hr⟩ := mem_filter.mp (mem_inter.mp h).1
        exact (A95N08.prime_equal hn hg).trans hr
      _ = _ := by simp
  have hh := A97N01.add_pay N (shell N a b) (live N)
  unfold A97N01.pay at hh
  rw [inter_comm,hx] at hh
  have hf := sum_sdiff (f:=payment N (weight N)) (nested hn hab)
  change (∑ x ∈ shell N a b, payment N (weight N) x) + bill N b = bill N a at hf
  unfold unused
  linarith only [hb,ho,hw,hs,hh,hf]


/-- Logarithmic length in the variable log((1-t)/t). -/
def width (a b : ℝ) := log ((1-a)/a) - log ((1-b)/b)

theorem width_nn (ha : edge ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) : 0 ≤ width a b := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num [edge]) ha
  have hq := hp.trans_le hab
  have ht : 0 < 1-b := by linarith only [hb]
  exact sub_nonneg.mpr (Real.log_le_log (by positivity)
    ((div_le_div_iff₀ hq hp).mpr (by linarith only [hab])))

lemma area_diff (hn : threshold ≤ N) (ha : edge ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    ((box N a).card:ℝ) - (box N b).card ≤
      2 * ((width a b + 105 / 10^40) * ((N:ℝ)/log N)) := by
  have h₀ : 0.41175 ≤ a := le_trans (by norm_num [edge]) ha
  have h₁ := h₀.trans hab
  have hu := A96N01.area hn h₀ (hab.trans hb) (le_refl (log ((1-a)/a) + 45/10^40))
  unfold A96N01.room at hu
  have hv : 120 / log N ≤ 120 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hd : (2 * log ((1-b)/b) - 120/10^40) * ((N:ℝ)/log N) ≤ ((box N b).card:ℝ) := by
    unfold B95N01.box B95N01.band
    rw [C89N05.region_eq_band hn h₁]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hv])
      (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))).trans (A86N05.band_lower hn h₁ hb)
  unfold width
  linarith only [hu,hd]

theorem price_diff (hn : threshold ≤ N) (he : Even N) (ha : edge ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.5) :
    (bill N a - bill N b)/2 + width a b * densitySave N <
      (coeff * width a b + 9e-38) * H N := by
  have h₀ : 0.41175 ≤ a := le_trans (by norm_num [edge]) ha
  have hu : bill N a ≤ rate N * (box N a).card + H N / 10^241 := by
    unfold rate
    linarith only [(abs_le.mp (B95N01.approx hn he h₀)).2]
  have hd : rate N * (box N b).card - 2 * (Annulus94.epsilon N * (box N b).card) -
      H N / 10^241 ≤ bill N b := by
    unfold rate
    linarith only [(abs_le.mp (B95N01.approx hn he (h₀.trans hab))).1]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have heps : 0 ≤ Annulus94.epsilon N := by unfold Annulus94.epsilon; positivity
  have hex := mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (card_le_card (nested hn (ha.trans hab)))).trans (B95N09.volume hn)) heps
  have heq : Annulus94.epsilon N * (B95N09.vol * ((N:ℝ)/log N)) =
      8.000000000000000015 * (1/10^40) * B95N09.vol * H N := by
    unfold Annulus94.epsilon H
    ring
  rw [heq] at hex
  have hr := mul_le_mul_of_nonneg_left (area_diff hn ha hab hb) (B95N20.rate_nn hn he)
  have hid := A96N01.identity N (width a b + 105 / 10^40)
  unfold coeff A94N20.massCap A94N20.excCap B95N09.vol at *
  linarith only [hu,hd,hr,hid,hex,A94N20.densitySave_nn hn he,P13.hpos (above hn)]

theorem window_bound (hn : threshold ≤ N) (he : Even N) (ha : edge ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.5) :
    ((window N a b).card:ℝ) + unused N a b + width a b * densitySave N <
      (coeff * width a b + 1e-37) * H N := by
  linarith only [local_charge hn hab,price_diff hn he ha hab hb,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem narrow (hn : threshold ≤ N) (he : Even N) (ha : edge ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.5) (hw : width a b ≤ 0.095856249999999999996) :
    ((window N a b).card:ℝ) + unused N a b < 0.76685 * H N := by
  have hc := window_bound hn he ha hab hb
  unfold coeff A94N20.massCap A94N20.excCap at hc
  have hp := P13.hpos (above hn)
  linarith only [hc,mul_le_mul_of_nonneg_right hw hp.le,hp,
    mul_nonneg (width_nn ha hab hb) (A94N20.densitySave_nn hn he)]


abbrev Family := Finset (ℝ × ℝ)
def covered (N : ℕ) (F : Family) := F.biUnion fun i ↦ window N i.1 i.2
def span (F : Family) := ∑ i ∈ F, width i.1 i.2
def returned (N : ℕ) (F : Family) := ∑ i ∈ F, unused N i.1 i.2
def outside (N : ℕ) (F : Family) := badRows N \ covered N F

theorem cover_bound (hn : threshold ≤ N) (he : Even N) (F : Family)
    (hf : ∀ i ∈ F, edge ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ 0.5) :
    ((covered N F).card:ℝ) + returned N F + span F * densitySave N ≤
      (coeff * span F + F.card * 1e-37) * H N := by
  have hx := sum_le_sum (s:=F) fun i hi ↦
    (window_bound hn he (hf i hi).1 (hf i hi).2.1 (hf i hi).2.2).le
  have hy : ((covered N F).card:ℝ) ≤ ∑ i ∈ F, ((window N i.1 i.2).card:ℝ) := by
    unfold covered
    exact_mod_cast (card_biUnion_le (s:=F) (t:=fun i ↦ window N i.1 i.2))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at hx
  unfold returned span
  linarith only [hx,hy]

theorem cover_price (hn : threshold ≤ N) (he : Even N) (F : Family)
    (hf : ∀ i ∈ F, edge ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ 0.5)
    (hw : span F ≤ 0.095856249999999999996) (hk : F.card ≤ 10^16) :
    ((covered N F).card:ℝ) + returned N F + span F * densitySave N < 0.76685 * H N := by
  have hc := cover_bound hn he F hf
  have hp := P13.hpos (above hn)
  have hk' : (F.card:ℝ) ≤ 10^16 := by exact_mod_cast hk
  unfold coeff A94N20.massCap A94N20.excCap at hc
  linarith only [hc,hp,mul_le_mul_of_nonneg_right hw hp.le,mul_le_mul_of_nonneg_right hk' hp.le]

theorem cover_split (N : ℕ) (F : Family) :
    ((outside N F).card:ℝ) + (covered N F).card = (B b170 N:ℝ) := by
  have hs : covered N F ⊆ badRows N := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  exact_mod_cast (card_sdiff_add_card_eq_card hs)

theorem simultaneous (hn : threshold ≤ N) (he : Even N) (F : Family)
    (hf : ∀ i ∈ F, edge ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ 0.5) :
    (0.76685886780913648126938 - coeff * span F - F.card * 1e-37) * H N +
      Score99.savedCredit N + returned N F + span F * densitySave N <
      (D b170 N:ℝ) + (outside N F).card := by
  have h := Score99.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,cover_split N F,cover_bound hn he F hf]

theorem exclusion (hn : threshold ≤ N) (he : Even N) (F : Family)
    (hf : ∀ i ∈ F, edge ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ 0.5)
    (hw : span F ≤ 0.095856249999999999996) (hk : F.card ≤ 10^16) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.00000542855113648126938 * H N + Score99.savedCredit N +
      returned N F + span F * densitySave N < ((outside N F).card:ℝ) := by
  have h := Score99.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  apply or_iff_not_imp_left.mpr
  intro hd
  linarith only [h,le_of_not_gt hd,cover_split N F,cover_price hn he F hf hw hk]


/-- Everything outside the full factor range is already absent from the live rows. -/
theorem off_range (hn : threshold ≤ N) :
    ((badRows N \ window N edge 0.5).card:ℝ) ≤ 2 * (H N / 10^150) := by
  have hs : badRows N \ window N edge 0.5 ⊆ badRows N \ rows N := by
    intro p hp
    obtain ⟨hb,hw⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨hb,fun hr ↦ hw (mem_filter.mpr ⟨hb,?_⟩)⟩
    obtain ⟨r,q,hx,hl,e⟩ := A93N10.sorted hr
    obtain ⟨h₁,h₂,hm,_⟩ := A93N10.facts hx
    obtain ⟨_,pr,hlo⟩ := mem_filter.mp h₁
    have pq := (mem_filter.mp h₂).2.1
    have hf : (r*q).minFac = r := by
      have hd : (r*q).minFac ≤ r := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right _ _)
      have hpr := Nat.minFac_prime (one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le).ne'
      rcases hpr.dvd_mul.mp (Nat.minFac_dvd (r*q)) with h|h
      · exact (Nat.prime_dvd_prime_iff_eq hpr pr).mp h
      · have := (Nat.prime_dvd_prime_iff_eq hpr pq).mp h
        omega
    rw [← e,Nat.sub_sub_self hm,hf]
    refine ⟨hlo,?_⟩
    rw [show (0.5:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (show r^2 ≤ N by rw [pow_two]; exact (Nat.mul_le_mul_left r hl).trans hm)
  have he := congrArg (Nat.cast (R:=ℝ)) (A93N10.count_loss N)
  push_cast at he
  linarith only [he,A93N10.loss hn,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)]

def wings : Family := {(edge,0.423),(0.488,0.5)}

theorem legal : ∀ i ∈ wings, edge ≤ i.1 ∧ i.1 ≤ i.2 ∧ i.2 ≤ 0.5 := by
  intro i hi
  simp only [wings,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> norm_num [edge]

theorem wings_span : span wings ≤ 0.094216932810212 := by
  have hl : 0.310470087461821 ≤ log ((1-0.423)/0.423) := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.423) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have hu : log ((1-0.488)/0.488) ≤ 0.048009219186361 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.488) (by norm_num) 6
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h₀ : log ((1-0.5)/0.5) = 0 := by norm_num
  have hn : (edge,(0.423:ℝ)) ∉ ({(0.488,0.5)} : Family) := by norm_num [edge]
  rw [span,wings,sum_insert hn,sum_singleton]
  unfold width
  dsimp only
  linarith only [hl,hu,h₀,A93N08.edge_log]

theorem wings_sub (N : ℕ) :
    badRows N \ window N 0.423 0.488 ⊆
      covered N wings ∪ (badRows N \ window N edge 0.5) := by
  intro p hp
  obtain ⟨hb,hm⟩ := mem_sdiff.mp hp
  by_cases hf : p ∈ window N edge 0.5
  · obtain ⟨_,hl,hu⟩ := mem_filter.mp hf
    apply mem_union.mpr
    left
    by_cases h : ((N-p).minFac:ℝ) ≤ (N:ℝ)^(0.423:ℝ)
    · exact mem_biUnion.mpr ⟨(edge,0.423),by simp [wings],mem_filter.mpr ⟨hb,hl,h⟩⟩
    · have hk : (N:ℝ)^(0.488:ℝ) < ((N-p).minFac:ℝ) :=
        lt_of_not_ge fun e ↦ hm (mem_filter.mpr ⟨hb,lt_of_not_ge h,e⟩)
      exact mem_biUnion.mpr ⟨(0.488,0.5),by simp [wings],mem_filter.mpr ⟨hb,hk,hu⟩⟩
  exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hb,hf⟩))

theorem wings_price (hn : threshold ≤ N) (he : Even N) :
    ((badRows N \ window N 0.423 0.488).card:ℝ) + returned N wings +
      span wings * densitySave N < 0.753735462481697 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (wings_sub N)).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  have hc := cover_bound hn he wings legal
  have hk : wings.card = 2 := by norm_num [wings,edge]
  rw [hk,Nat.cast_ofNat] at hc
  unfold coeff A94N20.massCap A94N20.excCap at hc
  have hp := P13.hpos (above hn)
  linarith only [h,hc,hp,off_range hn,mul_le_mul_of_nonneg_right wings_span hp.le]


theorem returned_nn (hn : threshold ≤ N) (F : Family) : 0 ≤ returned N F :=
  sum_nonneg fun _ _ ↦ unused_nn hn _ _

theorem span_nn : 0 ≤ span wings :=
  sum_nonneg fun i hi ↦ width_nn (legal i hi).1 (legal i hi).2.1 (legal i hi).2.2

/-- Direct bound for all bad contributions except the central interval,
including any missed, tiny and diagonal rows outside that interval. -/
theorem b170_wings (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) - (window N 0.423 0.488).card < 0.753735462481697 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show window N 0.423 0.488 ⊆ badRows N from filter_subset _ _))
  rw [Nat.cast_add] at h
  change _ + _ = (B b170 N:ℝ) at h
  linarith only [h,wings_price hn he,returned_nn hn wings,
    mul_nonneg span_nn (A94N20.densitySave_nn hn he)]

theorem middle_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01311996606943948126938 * H N +
      Score99.savedCredit N + returned N wings + span wings * densitySave N <
    (D b170 N:ℝ) + (window N 0.423 0.488).card := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show window N 0.423 0.488 ⊆ badRows N from filter_subset _ _))
  rw [Nat.cast_add] at h
  change _ + _ = (B b170 N:ℝ) at h
  have hh := Score99.chen hn he
  rw [P01.split b170,Nat.cast_add] at hh
  linarith only [hh,h,wings_price hn he]

theorem middle_forced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.01311996606943948126938 * H N < ((window N 0.423 0.488).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro h
  linarith only [le_of_not_gt h,middle_margin hn he,Score99.saved_nn hn he,
    returned_nn hn wings,mul_nonneg span_nn (A94N20.densitySave_nn hn he)]

/-- A uniform exclusion stated in ordinary exponent length. -/
theorem short_width (ha : edge ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hd : b-a ≤ 0.0223) : width a b ≤ 0.095709 := by
  have h₀ : 0.4117 ≤ a := le_trans (by norm_num [edge]) ha
  have hp : 0 < a := by linarith only [h₀]
  have hq := hp.trans_le hab
  have ht : 0 < 1-b := by linarith only [hb]
  have hs : 0 < 1-a := by linarith only [hab,hb]
  have hm : 0.233 ≤ a*(1-b) := by
    have h₁ : 0 ≤ 0.566-a := by linarith only [hab,hb]
    have h₂ : 0 ≤ 0.0223-(b-a) := sub_nonneg.mpr hd
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) h₁,mul_nonneg hp.le h₂]
  unfold width
  rw [← Real.log_div (by positivity) (by positivity),show ((1-a)/a)/((1-b)/b) = (1-a)*b/(a*(1-b)) by field_simp]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hm,hd]

theorem short_price (hn : threshold ≤ N) (he : Even N) (ha : edge ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.5) (hd : b-a ≤ 0.0223) :
    ((window N a b).card:ℝ) + unused N a b < 0.765673 * H N := by
  have hc := window_bound hn he ha hab hb
  unfold coeff A94N20.massCap A94N20.excCap at hc
  have hp := P13.hpos (above hn)
  linarith only [hc,hp,mul_le_mul_of_nonneg_right (short_width ha hab hb hd) hp.le,
    mul_nonneg (width_nn ha hab hb) (A94N20.densitySave_nn hn he)]

end Article169.A100N15
