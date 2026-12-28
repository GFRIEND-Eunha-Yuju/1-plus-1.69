import Risk96
import Full96
import A96N01

/-! Split the switched edge by the actual smaller left prime. The two
ordered prime pairs over a squarefree product have a common charge.
Separate prime remainders and all unassigned payments before adding
the two strips. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 900000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N01
open Real Finset
open B95N17 (actual bad)
open A96N01 (high low shared floorAngle volume price rebate)
open A95N02 (far switched)
open B90N09 (good primeMass)
open A90N09.Joint (payment weight)
open A90N09 (edge)
open A94N20 (coeff densitySave)
open B95N20 (rate)
open B95N09 (edgeSaving)
open B95N01 (marked)
variable {N : ℕ} {t : ℝ} {x : ℕ × ℕ}

abbrev Rows := Finset (ℕ × ℕ)
def pay (N : ℕ) (S : Rows) := ∑ x ∈ S, payment N (weight N) x
def residual (N : ℕ) := B90N09.box N \ (switched N ∪ good N)
def inner (N : ℕ) (t : ℝ) := B95N01.box N (floorAngle t)
def hit (N : ℕ) (t : ℝ) := marked N t (floorAngle t)
def fringe (N : ℕ) (t : ℝ) := (switched N ∩ inner N t) \ hit N t
def isolated (N : ℕ) (t : ℝ) := pay N (good N ∩ inner N t) / 2
def back (N : ℕ) (t : ℝ) := pay N (residual N ∩ inner N t) / 2
def outside (N : ℕ) (t : ℝ) := pay N (residual N \ inner N t) / 2
def primeOut (N : ℕ) (t : ℝ) := pay N (good N \ inner N t) / 2

lemma sub (hn : threshold ≤ N) (ht : 0.412 ≤ t) : inner N t ⊆ B90N09.box N := by
  have hs : B95N01.band N (floorAngle t) ⊆ A90N09.Coupled.band N := by
    intro p hp
    obtain ⟨hr,hp,h⟩ := mem_filter.mp hp
    have hh : edge ≤ floorAngle t := by unfold edge floorAngle; linarith only [ht]
    exact mem_filter.mpr ⟨hr,hp,(rpow_le_rpow_of_exponent_le (B95N01.large hn).le hh).trans_lt h⟩
  exact filter_subset_filter _ (product_subset_product hs hs)

lemma switched_sub : switched N ⊆ B90N09.box N := by
  intro x hx
  exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1

lemma disjoint (N : ℕ) : Disjoint (switched N) (good N) := by
  exact disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).2

lemma hit_sub (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    hit N t ⊆ switched N ∩ inner N t := by
  rintro ⟨a,b⟩ hx
  obtain ⟨hi,hm⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (sub hn ht hi)).1
  exact mem_inter.mpr ⟨A95N02.reverse_mem hn ha hb (mem_filter.mp hm).1,hi⟩

lemma pay_nn (hn : threshold ≤ N) {S : Rows} (hs : S ⊆ B90N09.box N) :
    0 ≤ pay N S := sum_nonneg fun _ hx ↦ A90N09.pay_nn hn (hs hx)

lemma switch_pay (hn : threshold ≤ N) {S : Rows} (hs : S ⊆ switched N) :
    pay N S = S.card := by
  unfold pay
  rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx ↦ ?_
  have hp := (mem_filter.mp (hs hx)).2
  exact A96N12.unit_pay hn (mem_filter.mp (switched_sub (hs hx))).2
    (A95N02.reverse_test hn hp).2.2

theorem primes (hn : threshold ≤ N) : pay N (good N) = primeMass N :=
  sum_congr rfl fun _ hx ↦ A95N08.prime_equal hn hx

theorem add_pay (N : ℕ) (S T : Rows) :
    pay N (S \ T) + pay N (S ∩ T) = pay N S := by
  unfold pay
  have h : S \ (S ∩ T) = S \ T := by ext x; simp only [mem_sdiff,mem_inter]; exact ⟨fun h ↦ ⟨h.1,fun e ↦ h.2 ⟨h.1,e⟩⟩,fun h ↦ ⟨h.1,fun e ↦ h.2 e.2⟩⟩
  rw [← h,sum_sdiff (inter_subset_left : S ∩ T ⊆ S)]

theorem inside (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    B95N01.refund N t (floorAngle t) =
      isolated N t + back N t + (fringe N t).card / (2:ℝ) := by
  have h : inner N t \ hit N t =
      (fringe N t ∪ (good N ∩ inner N t)) ∪ (residual N ∩ inner N t) := by
    ext x
    have hi : x ∈ inner N t → x ∈ B90N09.box N := fun h ↦ sub hn ht h
    have hh : x ∈ hit N t → x ∈ switched N := fun h ↦ (mem_inter.mp (hit_sub hn ht h)).1
    have hd : x ∈ switched N → x ∉ good N := fun h ↦ disjoint_left.mp (disjoint N) h
    simp only [fringe,residual,mem_sdiff,mem_union,mem_inter]
    constructor
    · rintro ⟨h,k⟩
      by_cases ha : x ∈ switched N
      · exact Or.inl (Or.inl ⟨⟨ha,h⟩,k⟩)
      by_cases hb : x ∈ good N
      · exact Or.inl (Or.inr ⟨hb,h⟩)
      exact Or.inr ⟨⟨hi h,fun h ↦ h.elim ha hb⟩,h⟩
    · rintro ((⟨⟨_,h⟩,k⟩|⟨hg,h⟩)|⟨⟨_,ha⟩,h⟩)
      · exact ⟨h,k⟩
      · exact ⟨h,fun k ↦ hd (hh k) hg⟩
      · exact ⟨h,fun k ↦ ha (Or.inl (hh k))⟩
  have hf : fringe N t ⊆ switched N := sdiff_subset.trans inter_subset_left
  have hd : Disjoint (fringe N t) (good N ∩ inner N t) :=
    (disjoint N).mono hf inter_subset_left
  have hu : Disjoint (fringe N t ∪ (good N ∩ inner N t)) (residual N ∩ inner N t) := by
    refine disjoint_left.mpr fun x hx hy ↦ (mem_sdiff.mp (mem_inter.mp hy).1).2 ?_
    exact union_subset_union hf inter_subset_left hx
  change pay N (inner N t \ hit N t) / 2 = _
  rw [h,show pay N ((fringe N t ∪ (good N ∩ inner N t)) ∪ (residual N ∩ inner N t)) =
    pay N (fringe N t) + pay N (good N ∩ inner N t) + pay N (residual N ∩ inner N t) by
      unfold pay; rw [sum_union hu,sum_union hd],switch_pay hn hf]
  unfold isolated back
  ring

theorem refund_split (hn : threshold ≤ N) (t : ℝ) :
    B95N09.refund N = back N t + outside N t + edgeSaving N/2 + (A93N10.hits N).card := by
  have hs : switched N ∪ good N ⊆ B90N09.box N := union_subset switched_sub (filter_subset _ _)
  have hu : pay N (residual N) + (pay N (switched N) + pay N (good N)) = A95N08.gross N := by
    unfold pay residual
    rw [← sum_union (disjoint N),sum_sdiff hs]
    rfl
  rw [switch_pay hn (Subset.rfl),A95N02.switch_exact hn,Nat.cast_mul,Nat.cast_ofNat,primes hn,
    A95N08.gross_eq hn,A95N02.account hn] at hu
  unfold B95N09.refund back outside
  linarith only [hu,add_pay N (residual N) (inner N t)]

theorem prime_split (hn : threshold ≤ N) (t : ℝ) :
    isolated N t + primeOut N t = primeMass N / 2 := by
  unfold isolated primeOut
  linarith only [primes hn,add_pay N (good N) (inner N t)]

def modelGain (N : ℕ) (t : ℝ) :=
  volume t * densitySave N + rate N * A96N01.room N (floorAngle t) (volume t)

theorem recycle (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    rebate N t = back N t + isolated N t + (fringe N t).card / (2:ℝ) +
      (shared N t).card + modelGain N t := by
  unfold rebate A96N01.gain modelGain
  rw [inside hn ht]
  ring

theorem shared_exact (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    rebate N t + outside N t + primeOut N t + edgeSaving N/2 + A93N10.defect N =
    B95N09.refund N + (B b170 N:ℝ) + (fringe N t).card / (2:ℝ) +
      (shared N t).card + modelGain N t := by
  linarith only [recycle hn ht,refund_split hn t,prime_split hn t,A93N10.bad_exact hn]

theorem local_exact (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    ((high N t).card:ℝ) + rebate N t = coeff * volume t * H N +
      (B95N01.bill N (floorAngle t) - rate N * (inner N t).card)/2 := by
  have hh : hit N t ⊆ switched N := (hit_sub hn ht).trans inter_subset_left
  have hs : hit N t ⊆ inner N t := filter_subset _ _
  have hm := switch_pay hn hh
  have hc : ((hit N t).card:ℝ) = 2 * ((B95N01.tail N t).card:ℝ) := by
    unfold hit
    rw [B95N01.orientations hn (by unfold floorAngle; linarith : floorAngle t < t),
      Nat.cast_mul,Nat.cast_ofNat]
  have hp : 2 * B95N01.refund N t (floorAngle t) + pay N (hit N t) =
      B95N01.bill N (floorAngle t) := by
    change 2 * ((∑ x ∈ inner N t \ hit N t, payment N (weight N) x) / 2) +
      (∑ x ∈ hit N t, payment N (weight N) x) = ∑ x ∈ inner N t, payment N (weight N) x
    rw [mul_comm (2:ℝ),div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_sdiff hs]
  rw [hm,hc] at hp
  unfold rebate A96N01.gain A96N01.room inner
  linarith only [hp,A96N01.split hn t,A96N01.identity N (volume t)]

def annulus (N : ℕ) (t : ℝ) := switched N \ inner N t
def ringCost (N : ℕ) (t : ℝ) :=
  ((annulus N t).card:ℝ)/2 + outside N t + primeOut N t

theorem split_switched (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    ((annulus N t).card:ℝ)/2 + (fringe N t).card / (2:ℝ) +
      (high N t).card + ((shared N t).card:ℝ) = (far N).card := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (switched N) (inner N t))
  have k := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (hit_sub hn ht))
  rw [A95N02.switch_exact hn,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [Nat.cast_add] at k
  have hh : ((hit N t).card:ℝ) = 2 * ((B95N01.tail N t).card:ℝ) := by
    unfold hit
    rw [B95N01.orientations hn (by unfold floorAngle; linarith : floorAngle t < t),
      Nat.cast_mul,Nat.cast_ofNat]
  unfold annulus fringe
  linarith only [h,k,hh,A96N01.split hn t]

theorem edge_exact (hn : threshold ≤ N) :
    ((far N).card:ℝ) + B95N09.refund N + (B b170 N:ℝ) =
      coeff * (B95N09.vol/2) * H N + A95N08.error N / 2 + A93N10.defect N := by
  unfold B95N09.refund A95N08.error
  linarith only [B95N09.model_price N,A95N08.gross_eq hn,A95N02.account hn,A93N10.bad_exact hn]

theorem ring_exact (hn : threshold ≤ N) (ht : 0.412 ≤ t) :
    ringCost N t = (A95N08.gross N - B95N01.bill N (floorAngle t))/2 := by
  have hh := local_exact hn ht
  rw [recycle hn ht] at hh
  unfold modelGain A96N01.room at hh
  unfold inner at hh
  unfold ringCost
  have he := split_switched hn ht
  have hr := refund_split hn t
  unfold B95N09.refund at hr
  linarith only [hh,he,hr,prime_split hn t,A96N01.identity N (volume t),
    A95N08.gross_eq hn,A95N02.account hn]

theorem ring_cap (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5)
    {u : ℝ} (hv : u ≤ log ((1-floorAngle t)/floorAngle t)) :
    ringCost N t + (B95N09.vol/2-u) * densitySave N <
      (coeff * (B95N09.vol/2-u) + 1e-36) * H N := by
  have hb : 0.41175 ≤ floorAngle t := by unfold floorAngle; linarith only [ht]
  have ha : floorAngle t ≤ 0.5 := by unfold floorAngle; linarith only [hu]
  have hl := A86N05.band_lower hn hb ha
  rw [← C89N05.region_eq_band hn hb] at hl
  have h0 := log_pos (B95N01.large hn)
  have hp := P13.hpos (above hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hv' : 120/log N ≤ 120/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hi : (2*u-120/10^40)*((N:ℝ)/log N) ≤ ((inner N t).card:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hv,hv'])
      (div_nonneg (Nat.cast_nonneg _) h0.le)).trans hl
  have hr := B95N20.rate_nn hn he
  have heps : 0 ≤ Annulus94.epsilon N := by unfold Annulus94.epsilon; positivity
  have hex := mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (card_le_card (sub hn ht))).trans (B95N09.volume hn)) heps
  have heq : Annulus94.epsilon N * (B95N09.vol * ((N:ℝ)/log N)) =
      8.000000000000000015 * (1/10^40) * B95N09.vol * H N := by
    unfold Annulus94.epsilon H; ring
  rw [heq] at hex
  have h₁ := (abs_le.mp (B95N01.approx hn he hb)).1
  have h₂ : rate N * (inner N t).card - 2 * (Annulus94.epsilon N * (inner N t).card) -
      H N / 10^241 ≤ B95N01.bill N (floorAngle t) := by
    unfold rate inner
    linarith only [h₁]
  have h₃ : A95N08.gross N ≤ rate N * (B95N09.vol * ((N:ℝ)/log N)) + H N / 10^241 := by
    have h := (abs_le.mp (A95N08.error_bound hn he)).2
    have hq := B95N09.conductorGap_nn hn he
    unfold A95N08.error A94N19.model at h
    unfold B95N09.conductorGap B95N09.exceptional A94N20.excCap at hq
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (B95N09.volume hn) hr) le_rfl)
    unfold rate Annulus94.epsilon
    linarith only [h,hq]
  have h₄ := mul_le_mul_of_nonneg_left hi hr
  have h₅ := A96N01.identity N (B95N09.vol/2-u)
  have h₆ := A96N01.identity N 1
  rw [ring_exact hn ht]
  unfold coeff A94N20.massCap A94N20.excCap B95N09.vol at *
  linarith only [h₂,h₃,h₄,h₅,h₆,hex,A94N20.densitySave_nn hn he,hp]

/-- Only the prime remainders on the inner box are charged against D.
The non-prime switched products and the exterior returns stay visible. -/
theorem forced_prime (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t)
    (hu : t ≤ 0.5) {u : ℝ} (hv : u ≤ log ((1-floorAngle t)/floorAngle t)) :
    (0.76683163949538888086740 - coeff * (B95N09.vol/2-u) - 2e-36) * H N +
      Full96.savedCredit N + (A93N10.hits N).card +
      ((annulus N t).card:ℝ)/2 + outside N t + (B95N09.vol/2-u) * densitySave N <
    (D b170 N:ℝ) + isolated N t := by
  have hc := Full96.chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  have h := ring_cap hn he ht hu hv
  unfold ringCost at h
  linarith only [hc,h,prime_split hn t,A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,
    P13.hpos (above hn)]

theorem isolate43 (hn : threshold ≤ N) (he : Even N) :
    0.168218447937921406712513 * H N + Full96.savedCredit N + (A93N10.hits N).card +
      ((annulus N 0.43).card:ℝ)/2 + outside N 0.43 + 0.07482664894468 * densitySave N <
    (D b170 N:ℝ) + isolated N 0.43 := by
  have hv : 0.28185115214098772793143015 ≤
      log ((1-floorAngle 0.43)/floorAngle 0.43) := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*floorAngle 0.43)
      (by norm_num [floorAngle]) 17
    norm_num [floorAngle,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have h := forced_prime hn he (by norm_num : (0.412:ℝ) ≤ 0.43) (by norm_num) hv
  unfold B95N09.vol coeff A94N20.massCap A94N20.excCap at h
  linarith only [h,A94N20.densitySave_nn hn he,P13.hpos (above hn)]

theorem isolated_signal (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.168215008679921406712513 * H N < isolated N 0.43 := by
  apply or_iff_not_imp_left.mpr
  intro h
  have ho : 0 ≤ outside N 0.43 := div_nonneg (pay_nn hn
    (sdiff_subset.trans (sdiff_subset : residual N ⊆ B90N09.box N))) (by norm_num)
  linarith only [le_of_not_gt h,isolate43 hn he,ho,Full96.saved_nn hn he,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (annulus N 0.43).card,A94N20.densitySave_nn hn he]

/-- Cancel the exact higher multiplicities before applying any analytic
bound. In particular the third-row credit occurs just once. -/
def gap (N : ℕ) := ((actual N).card:ℝ) - Risk96.limit N
def common (N : ℕ) := A96N12.spare N + (bad N).card + A96N11.supplement N

theorem gap_identity (hn : threshold ≤ N) :
    gap N + common N = ((Square94.rest N).card:ℝ) -
      (6.9467736735346420699872206 - 1/10^150) * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at h
  unfold gap common Risk96.limit Risk96.release Pair95.quadLimit Pair95.limit
    Pair95.retained A96N12.spare
  linarith only [h]

theorem common_nn (N : ℕ) : 0 ≤ common N :=
  add_nonneg (add_nonneg (A96N12.spare_nn _) (Nat.cast_nonneg _)) (A96N11.supplement_nn _)

theorem global_price (hn : threshold ≤ N) (he : Even N) :
    gap N + common N + A96N01.rightGain N (1/6) <
      3.075307217252253845879572411 * H N := by
  have h := (A96N01.right_paid hn he (1/6)).trans_lt
    (mul_lt_mul_of_pos_right A96N01.right_cost (P13.hpos (above hn)))
  rw [A96N01.right_full hn] at h
  linarith only [h,gap_identity hn,P13.hpos (above hn)]

/-- Keep whichever of the two certificates leaves more money. -/
def best (N : ℕ) :=
  max (common N + A96N01.rightGain N (1/6))
    (Risk96.rebates N - 0.000000000000000020028215589 * H N)

theorem best_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ best N :=
  (add_nonneg (common_nn N) (A96N01.right_nn hn he le_rfl
    (by norm_num [B95N14.top] : 1/6 ≤ B95N14.top))).trans (le_max_left _ _)

theorem risk (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - Risk96.limit N + best N <
      3.075307217252253845879572411 * H N := by
  rw [best,add_max,max_lt_iff]
  constructor
  · rw [← add_assoc]
    exact global_price hn he
  · linarith only [Risk96.gap hn he]

def credit (N : ℕ) := Pair95.retained N + Risk96.premium N + A96N11.supplement N
theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (Pair95.retained_nn hn he) (Risk96.premium_nn hn))
    (A96N11.supplement_nn N)

def budget : ℝ := 0.87221210252637088599341625309

theorem limit_floor (hn : threshold ≤ N) (he : Even N) :
    budget * H N + credit N < Risk96.limit N := by
  unfold budget credit Risk96.limit Pair95.quadLimit Pair95.limit
  linarith only [Risk96.gain hn he,P13.hpos (above hn)]

theorem local_gap (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5) :
    gap N + credit N + back N t + isolated N t + (fringe N t).card / (2:ℝ) +
      (shared N t).card + modelGain N t <
      (low N t).card + (price t - budget) * H N := by
  linarith only [limit_floor hn he,A96N01.upper hn he ht hu,recycle hn ht,
    A96N01.partition N t,show gap N = ((actual N).card:ℝ) - Risk96.limit N from rfl]

def cut : ℝ := 0.472770339203983807353027090852
theorem cut_upper : price cut ≤ budget - 3.4e-30 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*cut) (by norm_num [cut]) 14
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,cut,budget,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem cut_lower : budget < price (cut - 1e-30) := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*(cut-1e-30)) (by norm_num [cut]) 14
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,cut,budget,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1]

theorem bracket : cut - 1e-30 < A96N01.endpoint budget ∧ A96N01.endpoint budget ≤ cut := by
  refine ⟨lt_of_not_ge fun h ↦ cut_lower.not_ge
    ((A96N01.price_iff (by norm_num [cut]) (by norm_num [cut])).mpr h),?_⟩
  exact (A96N01.price_iff (by norm_num [cut]) (by norm_num [cut])).mp (by linarith only [cut_upper])

theorem high_cut (hn : threshold ≤ N) (he : Even N) :
    ((high N cut).card:ℝ) + credit N + rebate N cut + 3.4e-30 * H N < Risk96.limit N := by
  have h := A96N01.upper hn he (by norm_num [cut] : 0.412 ≤ cut) (by norm_num [cut])
  linarith only [h,limit_floor hn he,mul_le_mul_of_nonneg_right cut_upper (P13.hpos (above hn)).le]

/-- The isolated charge yields distinct prime remainders, after deleting
all remainders already accepted by the article target. -/
def lives (N : ℕ) (t : ℝ) :=
  (good N ∩ inner N t).filter fun x ↦ B90N09.rough N x = 1
def values (N : ℕ) (t : ℝ) := (lives N t).image (C86N05.rem N)
def misses (N : ℕ) (t : ℝ) := values N t \ A93N10.fitsRows N

lemma lives_sub (N : ℕ) (t : ℝ) : lives N t ⊆ A93N10.live N := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

theorem value_data {p : ℕ} (hp : p ∈ misses N t) :
    p.Prime ∧ p ∉ A93N10.fitsRows N ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧
      (N:ℝ)^floorAngle t < (a:ℝ) ∧ (N:ℝ)^floorAngle t < (b:ℝ) ∧ N-p = a*b := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hp
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨_,_,hl,hp⟩ := A93N10.facts (lives_sub N t hx)
  have hi := (mem_inter.mp (mem_filter.mp hx).1).2
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hi).1
  exact ⟨hp,hn,a,b,(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1,
    (mem_filter.mp ha).2.2,(mem_filter.mp hb).2.2,Nat.sub_sub_self hl⟩

theorem isolated_card (hn : threshold ≤ N) (t : ℝ) :
    2 * isolated N t = ((lives N t).card:ℝ) := by
  unfold isolated pay lives
  rw [mul_comm,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← sum_boole]
  refine sum_congr rfl fun x hx ↦ ?_
  have hp : payment N (weight N) x = B90N09.rough N x :=
    A95N08.prime_equal hn (mem_inter.mp hx).1
  rw [hp]
  unfold B90N09.rough GoldbachBelowTwo.Lower170.siftInd
  split <;> norm_num

theorem distinct (hn : threshold ≤ N) (t : ℝ) :
    isolated N t ≤ (misses N t).card + ((A93N10.hits N).card:ℝ) := by
  have h : (lives N t).card ≤ (values N t ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (C86N05.rem N x,decide (x.1 < x.2)))
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    obtain ⟨p,q,hu,_⟩ := A93N10.facts (lives_sub N t ha)
    obtain ⟨r,s,hv,_⟩ := A93N10.facts (lives_sub N t hc)
    have he : N-a*b = N-c*d := congrArg Prod.fst e
    have hd : decide (a<b) = decide (c<d) := congrArg Prod.snd e
    have ht : a<b ↔ c<d := by simpa using hd
    rcases A92N01.same_product (mem_filter.mp p).2.1 (mem_filter.mp q).2.1
      (mem_filter.mp r).2.1 (mem_filter.mp s).2.1 (by omega) with h|h <;>
        exact Prod.ext (show a=c by omega) (show b=d by omega)
  rw [card_product,card_univ,Fintype.card_bool] at h
  have hsub : values N t ∩ A93N10.fitsRows N ⊆ A93N10.hits N :=
    inter_subset_inter (image_mono (C86N05.rem N) (lives_sub N t)) (Subset.refl _)
  have h₁ : (lives N t).card ≤ ((misses N t).card + (A93N10.hits N).card)*2 := by
    have := card_le_card hsub
    have := card_sdiff_add_card_inter (values N t) (A93N10.fitsRows N)
    unfold misses
    omega
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr h₁
  push_cast at h₂
  linarith only [h₂,isolated_card hn t]

theorem miss43 (hn : threshold ≤ N) (he : Even N) :
    0.168218447937921406712513 * H N + Full96.savedCredit N +
      ((annulus N 0.43).card:ℝ)/2 + outside N 0.43 + 0.07482664894468 * densitySave N <
    (D b170 N:ℝ) + (misses N 0.43).card := by
  linarith only [isolate43 hn he,distinct hn 0.43]

/-- Compare the price of the smaller strip with the full edge certificate.
The prime part of the inner box is transferred once in this identity. -/
theorem shared_gap (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5) :
    gap N + credit N + B95N09.refund N + (B b170 N:ℝ) +
      (fringe N t).card / (2:ℝ) + (shared N t).card + modelGain N t <
    (low N t).card + (price t - budget) * H N +
      outside N t + primeOut N t + edgeSaving N/2 + A93N10.defect N := by
  linarith only [local_gap hn he ht hu,recycle hn ht,shared_exact hn ht]

theorem gap473 (hn : threshold ≤ N) (he : Even N) :
    gap N + credit N + rebate N 0.473 + 0.007370822130936016807519 * H N <
      ((low N 0.473).card:ℝ) := by
  have h := limit_floor hn he
  unfold budget at h
  unfold gap
  linarith only [h,A96N01.high_473 hn he,A96N01.partition N 0.473,P13.hpos (above hn)]

theorem risk_plain (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - Risk96.limit N < 3.075307217252253845879572411 * H N :=
  (le_add_of_nonneg_right (best_nn hn he)).trans_lt (risk hn he)

theorem miss_or_target (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.168215008679921406712513 * H N + Full96.savedCredit N +
      ((annulus N 0.43).card:ℝ)/2 + outside N 0.43 + 0.07482664894468 * densitySave N <
      ((misses N 0.43).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro h
  linarith only [le_of_not_gt h,miss43 hn he]

theorem margin473 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.007370822130936016807519 * H N +
      credit N + rebate N 0.473 < (D b170 N:ℝ) + (low N 0.473).card := by
  have h := gap473 hn he
  unfold gap at h
  linarith only [h,Risk96.margin hn he]

#print axioms refund_split
#print axioms shared_exact
#print axioms local_exact
#print axioms split_switched
#print axioms edge_exact
#print axioms ring_cap
#print axioms risk
#print axioms best_nn
#print axioms credit_nn
#print axioms high_cut
#print axioms bracket
#print axioms gap473
#print axioms isolated_signal
#print axioms value_data
#print axioms distinct
#print axioms miss43
#print axioms shared_gap
#print axioms risk_plain
#print axioms miss_or_target
#print axioms margin473
end Article169.A97N01
