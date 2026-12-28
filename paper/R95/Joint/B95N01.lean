import High95
import A95N10
import A95N14

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B95N01
open Finset Real
open Square94 (part)
open A90N09.Joint (payment weight)
open A88N05 (region abovePrimes)
open A90N09 (rate rate_nn)
open C86N05 (rem)
variable {N m : ℕ} {a b : ℝ}

/-- Include the lower endpoint. On the squarefree second part the upper
endpoint 1/2 is always strict. -/
def tail (N : ℕ) (a : ℝ) := (part N 2).filter fun m : ℕ ↦ (N:ℝ)^a ≤ (m.minFac:ℝ)
def below (N : ℕ) (a : ℝ) := part N 2 \ tail N a
def band (N : ℕ) (b : ℝ) := abovePrimes N b
def box (N : ℕ) (b : ℝ) := region (band N b) (band N b) N
def prod (x : ℕ × ℕ) := x.1*x.2
def marked (N : ℕ) (a b : ℝ) := (box N b).filter fun x ↦ prod x ∈ tail N a
def bill (N : ℕ) (b : ℝ) := ∑ x ∈ box N b, payment N (weight N) x
def refund (N : ℕ) (a b : ℝ) :=
  (∑ x ∈ box N b \ marked N a b, payment N (weight N) x) / 2

lemma large (hn : threshold ≤ N) : (1:ℝ) < N := by exact_mod_cast above hn

theorem interval (hn : threshold ≤ N) (hm : m ∈ part N 2) :
    m ∈ tail N a ↔ a ≤ log m.minFac / log N ∧ log m.minFac / log N < 1/2 := by
  obtain ⟨hl,hu,r,q,hr,hq,hle,he⟩ := A95N14.factors hn hm
  have hp : 0 < (m.minFac:ℝ) := Nat.cast_pos.mpr (Nat.minFac_prime hl.ne').pos
  have hle' : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le (he.symm ▸ dvd_mul_right r q)
  have hsq : (m.minFac:ℝ)^2 < N := by
    have hv : m.minFac*m.minFac ≤ r*q := Nat.mul_le_mul hle' (hle'.trans hle.le)
    rw [sq]
    exact_mod_cast hv.trans_lt (he ▸ hu)
  have h := log_lt_log (by positivity) hsq
  rw [log_pow,Nat.cast_ofNat] at h
  have hN := zero_lt_one.trans (large hn)
  rw [tail,mem_filter,and_iff_right hm,← log_le_log_iff (rpow_pos_of_pos hN _) hp,
    log_rpow hN,le_div_iff₀ (log_pos (large hn)),div_lt_iff₀ (log_pos (large hn))]
  exact ⟨fun u ↦ ⟨u,by linarith only [h]⟩,And.left⟩

theorem orientations (hn : threshold ≤ N) (hba : b < a) :
    (marked N a b).card = 2 * (tail N a).card := by
  have hc : (marked N a b).card = (tail N a ×ˢ (univ : Finset Bool)).card := by
    apply card_bij (fun x _ ↦ (prod x,decide (x.1 < x.2)))
    · exact fun _ h ↦ mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
    · rintro ⟨r,q⟩ hx ⟨s,t⟩ hy e
      obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
      obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1
      have hp : r*q = s*t := congrArg Prod.fst e
      have ho : decide (r < q) = decide (s < t) := congrArg Prod.snd e
      have he : r < q ↔ s < t := by simpa using ho
      have := A92N01.same_product (mem_filter.mp hr).2.1 (mem_filter.mp hq).2.1
        (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1 hp
      exact Prod.ext (show r = s by omega) (show q = t by omega)
    · rintro ⟨m,d⟩ h
      have hm : m ∈ tail N a := (mem_product.mp h).1
      obtain ⟨_,hu,r,q,hr,hq,hl,he⟩ := A95N14.factors hn (mem_filter.mp hm).1
      have hb : (N:ℝ)^b < m.minFac :=
        (rpow_lt_rpow_of_exponent_lt (large hn) hba).trans_le (mem_filter.mp hm).2
      have h1 : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le
        (by rw [he]; exact dvd_mul_right _ _)
      have h2 := h1.trans hl.le
      have hul : r*q ≤ N := he.symm.trans_le hu.le
      have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hul
      have hr' : r ∈ band N b := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hl.le.trans hqn)),hr,hb.trans_le (Nat.cast_le.mpr h1)⟩
      have hq' : q ∈ band N b := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hb.trans_le (Nat.cast_le.mpr h2)⟩
      have hmem {u v : ℕ} (hs : u ∈ band N b) (ht : v ∈ band N b) (heq : u*v = m) :
          (u,v) ∈ marked N a b := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hs,ht⟩,heq.trans_le hu.le⟩,show u*v ∈ tail N a by rwa [heq]⟩
      cases d
      · have hqr := (Nat.mul_comm q r).trans he.symm
        exact ⟨(q,r),hmem hq' hr' hqr,Prod.ext hqr (decide_eq_false hl.not_gt)⟩
      exact ⟨(r,q),hmem hr' hq' he.symm,Prod.ext he.symm (decide_eq_true hl)⟩
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] at hc
  exact hc

lemma refund_nn (hn : threshold ≤ N) (a b : ℝ) : 0 ≤ refund N a b :=
  div_nonneg (sum_nonneg fun _ h ↦ A90N09.pay_nn hn (mem_sdiff.mp h).1) (by norm_num)

theorem transfer (hn : threshold ≤ N) (hba : b < a) :
    ((tail N a).card:ℝ) + refund N a b ≤ bill N b / 2 := by
  have hs : marked N a b ⊆ box N b := filter_subset _ _
  have hm : ((marked N a b).card:ℝ) ≤ ∑ x ∈ marked N a b, payment N (weight N) x := by
    rw [← mul_one ((marked N a b).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    have h := (A95N14.screen hn (mem_filter.mp (mem_filter.mp hx).2).1).2.2
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn (hs hx))
    unfold prod at h
    rw [GoldbachBelowTwo.Lower170.siftInd,ite_eq_left h]
  rw [orientations hn hba,Nat.cast_mul,Nat.cast_ofNat] at hm
  rw [bill,← sum_sdiff hs,refund]
  linarith only [hm]

theorem area_bound (hn : threshold ≤ N) (he : Even N) (hb : 0.41175 ≤ b)
    (hu : b ≤ 0.5) :
    bill N b ≤ 8.000000000000000016 *
      (2 * log ((1-b)/b) + 90 / log N) * H N + H N / 10^241 := by
  have hp := A88N05.band_above hn (show 0.166633 ≤ b by linarith only [hb])
  have hr := (A88N05.band_ready _ hn hp).range
  have hc : A90N09.Joint.Flex.Compatible (band N b) (band N b) N :=
    fun _ h ↦ ⟨fun _ ht ↦ A90N09.units hn hb ht h,fun _ ht ↦ A90N09.units hn hb ht h⟩
  have hh := A90N09.Joint.Flex.switched _ _ hn he hp hr hc
  have ht := mul_le_mul_of_nonneg_left (C89N05.region_card hn hb hu) (rate_nn N)
  rw [show rate N * ((2 * log ((1-b)/b) + 90 / log N) * ((N:ℝ)/log N)) =
    8.000000000000000016 * (2 * log ((1-b)/b) + 90 / log N) * H N by unfold rate H; ring] at ht
  exact hh.trans (add_le_add ((mul_le_mul_of_nonneg_right
    (A90N09.rate_le N) (Nat.cast_nonneg _)).trans ht) le_rfl)

theorem upper (hn : threshold ≤ N) (he : Even N) (hba : b < a)
    (hb : 0.41175 ≤ b) (hu : b ≤ 0.5) {u : ℝ} (hlog : log ((1-b)/b) ≤ u) :
    ((tail N a).card:ℝ) + refund N a b < (8.000000000000000016 * u + 1e-35) * H N := by
  have hv : 90 / log N ≤ 90 / 10^40 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [transfer hn hba,area_bound hn he hb hu,mul_le_mul_of_nonneg_right hlog hp.le,
    mul_le_mul_of_nonneg_right hv hp.le,hp]

theorem tail_47_paid (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.47).card:ℝ) + refund N 0.47 (0.47-1e-24) < 0.961154494736505981 * H N := by
  have hl : log ((1-(0.47-1e-24))/(0.47-1e-24)) ≤ 0.120144311842063247324 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*(0.47-1e-24)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  refine (upper hn he (a:=0.47) (b:=0.47-1e-24) (by norm_num) (by norm_num)
    (by norm_num) hl).trans_le ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem tail_47 (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.47).card:ℝ) < 0.961154494736505981 * H N := by
  exact (le_add_of_nonneg_right (refund_nn hn 0.47 (0.47-1e-24))).trans_lt (tail_47_paid hn he)

theorem tail_half_paid (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.4843800843).card:ℝ) + refund N 0.4843800843 (0.4843800843-1e-24) < 0.49999999926278043 * H N := by
  have hl : log ((1-(0.4843800843-1e-24))/(0.4843800843-1e-24)) ≤ 0.062499999907847553 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*(0.4843800843-1e-24)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  refine (upper hn he (a:=0.4843800843) (b:=0.4843800843-1e-24) (by norm_num) (by norm_num)
    (by norm_num) hl).trans_le ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem tail_half (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.4843800843).card:ℝ) < 0.49999999926278043 * H N := by
  exact (le_add_of_nonneg_right (refund_nn hn 0.4843800843 (0.4843800843-1e-24))).trans_lt (tail_half_paid hn he)

theorem tail_budget_paid (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.483801).card:ℝ) + refund N 0.483801 (0.483801-1e-24) < 0.51854947924314989 * H N := by
  have hl : log ((1-(0.483801-1e-24))/(0.483801-1e-24)) ≤ 0.064818684905393735 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*(0.483801-1e-24)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  refine (upper hn he (a:=0.483801) (b:=0.483801-1e-24) (by norm_num) (by norm_num)
    (by norm_num) hl).trans_le ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem tail_budget (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.483801).card:ℝ) < 0.51854947924314989 * H N := by
  exact (le_add_of_nonneg_right (refund_nn hn 0.483801 (0.483801-1e-24))).trans_lt (tail_budget_paid hn he)

lemma split_part (N : ℕ) (a : ℝ) :
    ((below N a).card:ℝ) + (tail N a).card = (part N 2).card := by
  exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _ : tail N a ⊆ part N 2)

/-- Keep both previously available credits when pricing the remaining two-prime row. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211852498 * H N +
      Composite94.credit N / 2 + A95N10.refund N <
    (D b170 N:ℝ) + (part N 2).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc 2 6 = ({2,3,4,5,6}:Finset ℕ) by decide] at h
  simp [Square94.limit] at h
  linarith only [h,A95N10.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem margin_47 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + Composite94.credit N / 2 + A95N10.refund N +
      refund N 0.47 (0.47-1e-24) <
    (D b170 N:ℝ) + (below N 0.47).card + 0.4425777489758847957502 * H N := by
  linarith only [margin hn he,split_part N 0.47,tail_47_paid hn he]

theorem margin_half (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0185767464978407552498 * H N +
      Composite94.credit N / 2 + A95N10.refund N + refund N 0.4843800843 (0.4843800843-1e-24) <
    (D b170 N:ℝ) + (below N 0.4843800843).card := by
  linarith only [margin hn he,split_part N 0.4843800843,tail_half_paid hn he]

theorem margin_budget (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0000272665174712952498 * H N +
      Composite94.credit N / 2 + A95N10.refund N + refund N 0.483801 (0.483801-1e-24) <
    (D b170 N:ℝ) + (below N 0.483801).card := by
  linarith only [margin hn he,split_part N 0.483801,tail_budget_paid hn he]

def lo : ℝ := 0.47-1e-24
def mid : ℝ := 0.4843800843

theorem nested (hn : threshold ≤ N) : box N mid ⊆ box N lo := by
  have h : band N mid ⊆ band N lo := by
    intro p hp
    obtain ⟨hr,hp,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr,hp,(rpow_le_rpow_of_exponent_le (large hn).le
      (by norm_num [mid,lo] : lo ≤ mid)).trans_lt hl⟩
  exact filter_subset_filter _ (product_subset_product h h)

theorem approx (hn : threshold ≤ N) (he : Even N) (hb : 0.41175 ≤ b) :
    |bill N b - A90N09.Joint.mass N * (box N b).card| ≤
      Annulus94.epsilon N * (box N b).card + H N / 10^241 := by
  have hs := Annulus94.support_sub hn (show 1/6 ≤ b by linarith only [hb])
  exact Annulus94.upper_approx hn he hs hs
    (A88N05.band_above hn (by linarith only [hb]))

theorem gap (hn : threshold ≤ N) (he : Even N) :
    bill N lo - bill N mid < 0.92230903 * H N := by
  have hl : log ((1-lo)/lo) ≤ 0.120144312 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*lo) (by norm_num [lo]) 6
    norm_num [lo,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hm : 0.062499999 ≤ log ((1-mid)/mid) := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*mid) (by norm_num [mid]) 6
    norm_num [mid,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have hv : 120 / log N ≤ 120 / 10^40 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (Grid80.tall hn)
  have hw : 90 / log N ≤ 90 / 10^40 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (Grid80.tall hn)
  have hs : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hu : ((box N lo).card:ℝ) ≤ 0.240288625 * ((N:ℝ)/log N) :=
    (C89N05.region_card hn (by norm_num [lo] : 0.41175 ≤ lo) (by norm_num [lo])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hl,hw]) hs)
  have hd : 0.124999997 * ((N:ℝ)/log N) ≤ ((box N mid).card:ℝ) := by
    unfold box band
    rw [C89N05.region_eq_band hn (by norm_num [mid] : 0.41175 ≤ mid)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hm,hv]) hs).trans
      (A86N05.band_lower hn (by norm_num [mid] : 0.41175 ≤ mid) (by norm_num [mid]))
  have hsub := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (nested hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hc (log_pos (large hn))
  have hu' := mul_le_mul_of_nonneg_left hu hp.le
  have hd' := mul_le_mul_of_nonneg_left hd hp.le
  have hsub' := mul_le_mul_of_nonneg_left hsub hp.le
  have hmass := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he) (sub_nonneg.mpr hsub)
  have h₁ := (abs_le.mp (approx hn he (by norm_num [lo] : 0.41175 ≤ lo))).2
  have h₂ := (abs_le.mp (approx hn he (by norm_num [mid] : 0.41175 ≤ mid))).1
  unfold Annulus94.epsilon at h₁ h₂
  have hH : CN N / log N * ((N:ℝ)/log N) = H N := by unfold H; ring
  rw [mul_div_assoc] at hmass h₁ h₂
  linarith only [hu',hd',hsub',hmass,h₁,h₂,hH,P13.hpos (above hn)]

/-- The portion lost when moving the lower endpoint up to the half-budget cutoff. -/
theorem short (hn : threshold ≤ N) (he : Even N) :
    ((tail N 0.47 \ tail N mid).card:ℝ) < 0.461154515 * H N := by
  have hs : tail N mid ⊆ tail N 0.47 := by
    intro m hm
    obtain ⟨ht,hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ht,(rpow_le_rpow_of_exponent_le (large hn).le
      (by norm_num [mid] : (0.47:ℝ) ≤ mid)).trans hp⟩
  have hsub : marked N mid lo ⊆ marked N 0.47 lo := fun _ hx ↦
    mem_filter.mpr ⟨(mem_filter.mp hx).1,hs (mem_filter.mp hx).2⟩
  let s := marked N 0.47 lo \ marked N mid lo
  have hcard : s.card = 2 * (tail N 0.47 \ tail N mid).card := by
    have h := card_sdiff_add_card_eq_card hsub
    rw [orientations hn (by norm_num [lo,mid] : lo < mid),
      orientations hn (by norm_num [lo] : lo < 0.47)] at h
    have := card_sdiff_add_card_eq_card hs
    unfold s
    omega
  have hss : s ⊆ box N lo \ box N mid := by
    intro x hx
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hbox,ht⟩ := mem_filter.mp hm
    refine mem_sdiff.mpr ⟨hbox,fun h ↦ hnot (mem_filter.mpr ⟨hbox,mem_filter.mpr
      ⟨(mem_filter.mp ht).1,?_⟩⟩)⟩
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp h).1
    have hp := Nat.minFac_prime (A95N14.factors hn (mem_filter.mp ht).1).1.ne'
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (prod x)) with ha|ha
    · rw [(Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hr).2.1).mp ha]
      exact (mem_filter.mp hr).2.2.le
    · rw [(Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2.1).mp ha]
      exact (mem_filter.mp hq).2.2.le
  have hsum : (s.card:ℝ) ≤ ∑ x ∈ box N lo \ box N mid, payment N (weight N) x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hss fun _ h _ ↦
      A90N09.pay_nn hn (mem_sdiff.mp h).1)
    rw [← mul_one (s.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨hb,ht⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    have h := (A95N14.screen hn (mem_filter.mp ht).1).2.2
    unfold prod at h
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn hb)
    rw [GoldbachBelowTwo.Lower170.siftInd,ite_eq_left h]
  rw [hcard,Nat.cast_mul,Nat.cast_ofNat,sum_sdiff_eq_sub (nested hn)] at hsum
  have h := gap hn he
  unfold bill at h
  linarith only [hsum,h]

#print axioms short
#print axioms interval
#print axioms tail_47
#print axioms tail_half
#print axioms tail_budget
#print axioms margin_47
#print axioms margin_half
#print axioms margin_budget
end Article169.B95N01
