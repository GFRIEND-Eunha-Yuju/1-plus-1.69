import Pair95
import B95N01
import B95N14

/-! The high left tail of the actual four-prime population. Each quadruple
is counted just once, and the two orders of its left pair pay for it.
The shared-factor loss is charged only outside the tail. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N01
open Real Finset
open B95N17 (actual left Quad bad good)
open B95N01 (box bill band refund)
open B95N20 (rate)
open A94N20 (densitySave coeff)
open A76N09 (z)
open Square94 (part)
variable {N : ℕ} {x : Quad} {t b u : ℝ}

def high (N : ℕ) (t : ℝ) := (actual N).filter fun x ↦ t ≤ z N x.1.1
def low (N : ℕ) (t : ℝ) := (actual N).filter fun x ↦ z N x.1.1 < t
def shared (N : ℕ) (t : ℝ) := B95N01.tail N t ∩ bad N

theorem first (hx : x ∈ actual N) : (left x).minFac = x.1.1 := by
  obtain ⟨ha,hb,_,_,hl,_⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
  have hp : (left x).minFac.Prime := Nat.minFac_prime
    (one_lt_mul_of_lt_of_le ha.one_lt hb.one_lt.le).ne'
  have hu : (left x).minFac ≤ x.1.1 :=
    Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right _ _)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (left x)) with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hp ha).mp h
  · have := (Nat.prime_dvd_prime_iff_eq hp hb).mp h
    omega

theorem left_good (hx : x ∈ actual N) : left x ∈ good N :=
  B95N17.of_four (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2

theorem interval (hn : threshold ≤ N) (hx : x ∈ actual N) :
    x ∈ high N t ↔ t ≤ z N x.1.1 ∧ z N x.1.1 < 1/2 := by
  have hm := (mem_filter.mp (left_good hx)).1
  have ht : left x ∈ B95N01.tail N (z N x.1.1) := by
    rw [B95N01.tail,mem_filter,and_iff_right hm,first hx]
    have hN := zero_lt_one.trans (B95N01.large hn)
    have ha := (mem_filter.mp (mem_filter.mp hx).1).2.1
    rw [← log_le_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr ha.pos),
      log_rpow hN,z,div_mul_cancel₀ _ (log_pos (B95N01.large hn)).ne']
  have hh := ((B95N01.interval hn hm).mp ht).2
  rw [first hx] at hh
  change z N x.1.1 < 1/2 at hh
  rw [high,mem_filter,and_iff_right hx,and_iff_left hh]

theorem image (hn : threshold ≤ N) :
    (high N t).image left = B95N01.tail N t \ bad N := by
  ext m
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have ha := (mem_filter.mp hx).1
    obtain ⟨hp,hc⟩ := mem_filter.mp (left_good ha)
    refine mem_sdiff.mpr ⟨(B95N01.interval hn hp).mpr ?_,fun h ↦ ?_⟩
    · rw [first ha]
      exact (interval hn ha).mp hx
    have hgt := (mem_filter.mp h).2
    exact (Nat.coprime_iff_gcd_eq_one.mp hc).not_gt hgt
  intro hm
  obtain ⟨ht,hb⟩ := mem_sdiff.mp hm
  have hp := (mem_filter.mp ht).1
  have hc : m.Coprime N := by
    have hle : ¬ 1 < m.gcd N := fun h ↦ hb (mem_filter.mpr ⟨hp,h⟩)
    have hpos := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans (A95N14.factors hn hp).1)
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hg : m ∈ (actual N).image left := by
    rw [B95N17.image hn]
    exact mem_filter.mpr ⟨hp,hc⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  refine mem_image.mpr ⟨x,(interval hn hx).mpr ?_,rfl⟩
  rw [← first hx]
  exact (B95N01.interval hn hp).mp ht

theorem split (hn : threshold ≤ N) (t : ℝ) :
    ((high N t).card:ℝ) + (shared N t).card = (B95N01.tail N t).card := by
  have hs : high N t ⊆ B95N17.quads N := (filter_subset _ _).trans (filter_subset _ _)
  have h := card_sdiff_add_card_inter (B95N01.tail N t) (bad N)
  rw [← image hn,card_image_of_injOn ((B95N17.unique N).mono hs)] at h
  exact_mod_cast h

theorem partition (N : ℕ) (t : ℝ) :
    ((high N t).card:ℝ) + (low N t).card = (actual N).card := by
  have h := card_filter_add_card_filter_not (s:=actual N) (fun x ↦ t ≤ z N x.1.1)
  simp only [not_le] at h
  exact_mod_cast h

/-- Retain the entire density saving and any deficit of the actual
number of prime pairs relative to the analytic area. -/
def room (N : ℕ) (b u : ℝ) := u * ((N:ℝ)/log N) - (box N b).card / (2:ℝ)
def gain (N : ℕ) (t b u : ℝ) :=
  refund N t b + (shared N t).card + u * densitySave N + rate N * room N b u

theorem identity (N : ℕ) (u : ℝ) :
    u * densitySave N + rate N * (u * ((N:ℝ)/log N)) = coeff * u * H N := by
  unfold densitySave rate Annulus94.epsilon coeff A94N20.excCap H
  ring

theorem area (hn : threshold ≤ N) (hb : 0.41175 ≤ b) (hu : b ≤ 0.5)
    (hv : log ((1-b)/b) + 45/10^40 ≤ u) : 0 ≤ room N b u := by
  have hv' : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have h := (C89N05.region_card hn hb hu).trans (mul_le_mul_of_nonneg_right
    (show 2 * log ((1-b)/b) + 90 / log N ≤ 2*u by linarith only [hv,hv'])
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
  unfold room B95N01.box band
  linarith only [h]

theorem gain_nn (hn : threshold ≤ N) (he : Even N) (hb : 0.41175 ≤ b) (hu : b ≤ 0.5)
    (hv : log ((1-b)/b) + 45/10^40 ≤ u) (t : ℝ) : 0 ≤ gain N t b u := by
  have h : 0 ≤ log ((1-b)/b) := log_nonneg ((le_div_iff₀ (by linarith only [hb] : 0 < b)).mpr
    (by linarith only [hu]))
  have hh : 0 ≤ u := by linarith only [h,hv]
  exact add_nonneg (add_nonneg (add_nonneg (B95N01.refund_nn hn t b) (Nat.cast_nonneg _))
    (mul_nonneg hh (A94N20.densitySave_nn hn he)))
    (mul_nonneg (B95N20.rate_nn hn he) (area hn hb hu hv))

theorem paid (hn : threshold ≤ N) (he : Even N) (hb : 0.41175 ≤ b) (ht : b < t) (u : ℝ) :
    ((high N t).card:ℝ) + gain N t b u ≤ coeff * u * H N + H N / (2 * 10^241) := by
  have h := (abs_le.mp (B95N01.approx hn he hb)).2
  have ha : bill N b ≤ rate N * (box N b).card + H N / 10^241 := by
    unfold rate
    linarith only [h]
  unfold gain room
  linarith only [identity N u,ha,B95N01.transfer hn ht,split hn t]

def floorAngle (t : ℝ) := t - 1e-38
def volume (t : ℝ) := log ((1-t)/t) + 1e-36
def price (t : ℝ) := coeff * volume t + 1e-200
def rebate (N : ℕ) (t : ℝ) := gain N t (floorAngle t) (volume t)

theorem perturb (ht : 0.412 ≤ t) (hu : t ≤ 0.5) :
    log ((1-floorAngle t)/floorAngle t) + 45/10^40 ≤ volume t := by
  have h0 : 0 < t := by linarith only [ht]
  have h1 : 0 < 1-t := by linarith only [hu]
  have h2 : 0.41 ≤ floorAngle t := by unfold floorAngle; linarith only [ht]
  have h3 : 0 < floorAngle t := by linarith only [h2]
  have h4 : 0 < 1-floorAngle t := by unfold floorAngle; linarith only [hu]
  have h := log_le_sub_one_of_pos (div_pos (div_pos h4 h3) (div_pos h1 h0))
  rw [log_div (div_pos h4 h3).ne' (div_pos h1 h0).ne'] at h
  have he : (1-floorAngle t)/floorAngle t / ((1-t)/t) - 1 ≤ 1e-37 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (div_pos h1 h0),div_le_iff₀ h3]
    field_simp
    have hb := mul_le_mul h2 (show 0.5 ≤ 1-t by linarith only [hu]) (by norm_num) h3.le
    unfold floorAngle at hb ⊢
    linarith only [hb]
  unfold volume
  linarith only [h,he]

theorem rebate_nn (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5) :
    0 ≤ rebate N t :=
  gain_nn hn he (by unfold floorAngle; linarith only [ht])
    (by unfold floorAngle; linarith only [hu]) (perturb ht hu) t

theorem upper (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (_hu : t ≤ 0.5) :
    ((high N t).card:ℝ) + rebate N t < price t * H N := by
  have h := paid hn he (t:=t) (b:=floorAngle t) (by unfold floorAngle; linarith only [ht])
    (by unfold floorAngle; linarith) (volume t)
  unfold price rebate
  linarith only [h,P13.hpos (above hn)]


def budget : ℝ := 0.8718115527776867234298806
def endpoint (c : ℝ) := 1 / (1 + exp ((c-1e-200)/coeff - 1e-36))

theorem price_iff {c : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    price t ≤ c ↔ endpoint c ≤ t := by
  have hp : 0 < coeff := by norm_num [coeff,A94N20.massCap,A94N20.excCap]
  unfold price volume endpoint
  rw [← le_sub_iff_add_le, mul_comm coeff, ← le_div_iff₀ hp,← le_sub_iff_add_le,
    log_le_iff_le_exp (div_pos (sub_pos.mpr h1) h0),div_le_iff₀ h0,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem margin (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5) :
    (3439258:ℝ)/10^12 * H N + (budget - price t - 1/10^150) * H N +
      Pair95.retained N + rebate N t < (D b170 N:ℝ) + (low N t).card := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  unfold budget
  linarith only [h,partition N t,upper hn he ht hu]

def cut : ℝ := 0.472782819276969287720702044850062

theorem cost_cut : price cut ≤ budget - 2.6e-33 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*cut) (by norm_num [cut]) 15
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,budget,cut,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem cost_below : budget < price (cut - 1e-33) := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*(cut-1e-33)) (by norm_num [cut]) 15
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,budget,cut,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1]

theorem bracket : cut - 1e-33 < endpoint budget ∧ endpoint budget ≤ cut := by
  refine ⟨lt_of_not_ge fun h ↦ cost_below.not_ge
    ((price_iff (by norm_num [cut]) (by norm_num [cut])).mpr h),?_⟩
  exact (price_iff (by norm_num [cut]) (by norm_num [cut])).mp (by linarith only [cost_cut])

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    ((high N cut).card:ℝ) + rebate N cut < (budget - 2.6e-33) * H N :=
  (upper hn he (by norm_num [cut] : 0.412 ≤ cut) (by norm_num [cut])).trans_le
    (mul_le_mul_of_nonneg_right cost_cut (P13.hpos (above hn)).le)

theorem margin_cut (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2.59e-33 * H N + Pair95.retained N + rebate N cut <
      (D b170 N:ℝ) + (low N cut).card := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  have hp := sharp hn he
  unfold budget at hp
  linarith only [h,hp,partition N cut,P13.hpos (above hn)]

theorem cost_473 : price 0.473 ≤ 0.864841280395434869185897 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.473) (by norm_num) 12
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem high_473 (hn : threshold ≤ N) (he : Even N) :
    ((high N 0.473).card:ℝ) + rebate N 0.473 < 0.864841280395434869185897 * H N :=
  (upper hn he (by norm_num : (0.412:ℝ) ≤ 0.473) (by norm_num)).trans_le
    (mul_le_mul_of_nonneg_right cost_473 (P13.hpos (above hn)).le)

theorem margin_473 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0069702723822518542439835 * H N +
      Pair95.retained N + rebate N 0.473 < (D b170 N:ℝ) + (low N 0.473).card := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  linarith only [h,high_473 hn he,partition N 0.473,P13.hpos (above hn)]

theorem high_47 (hn : threshold ≤ N) (he : Even N) :
    ((high N 0.47).card:ℝ) + rebate N 0.47 < 0.961154494736505978626594 * H N := by
  have hc : price 0.47 ≤ 0.961154494736505978626594 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47) (by norm_num) 12
    norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  exact (upper hn he (by norm_num : (0.412:ℝ) ≤ 0.47) (by norm_num)).trans_le
    (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le)

open B95N14 (top right)
open A86N05 (primitive)

def rightVolume (b : ℝ) := primitive top - primitive b + 1/10^37
def rightPrice (b : ℝ) := coeff * rightVolume b + 1/10^241
def rightRoom (N : ℕ) (b : ℝ) :=
  rightVolume b * ((N:ℝ)/log N) - (B95N14.box N b).card
def rightGain (N : ℕ) (b : ℝ) :=
  B95N14.refund N b + rightVolume b * densitySave N + rate N * rightRoom N b

theorem right_nn (hn : threshold ≤ N) (he : Even N) (hb : 1/6 ≤ b) (hu : b ≤ top) :
    0 ≤ rightGain N b := by
  have h : 0 ≤ rightRoom N b := sub_nonneg.mpr (B95N14.volume hn hb hu)
  have hp : 0 ≤ rightVolume b := by
    have h := (Nat.cast_nonneg _).trans (B95N14.volume hn hb hu)
    exact nonneg_of_mul_nonneg_left h
      (div_pos (zero_lt_one.trans (B95N01.large hn)) (log_pos (B95N01.large hn)))
  exact add_nonneg (add_nonneg (B95N14.refund_nn hn)
    (mul_nonneg hp (A94N20.densitySave_nn hn he))) (mul_nonneg (B95N20.rate_nn hn he) h)

theorem right_paid (hn : threshold ≤ N) (he : Even N) (b : ℝ) :
    ((right N b).card:ℝ) + rightGain N b ≤ rightPrice b * H N := by
  have hu := (abs_le.mp (Annulus94.upper_approx (S:=B95N14.slice N b)
    (T:=A93N11.outer N) hn he (filter_subset _ _) (Annulus94.outer_sub hn)
    (A88N05.band_above hn (by norm_num)))).2
  have hx : B95N14.gross N b ≤ rate N * (B95N14.box N b).card + H N / 10^241 := by
    unfold B95N14.gross B95N14.box rate
    linarith only [hu]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (B95N14.cover (a:=b) hn)).trans card_image_le)
  unfold rightGain B95N14.refund rightRoom rightPrice
  linarith only [identity N (rightVolume b),hx,hc]

theorem right_cost : rightPrice (1/6) < 10.02208089078689591586679301 := by
  let v := (top * 5)/(2*(1-top))
  have h := Real.sum_range_sub_log_div_le (x:=(v-1)/(v+1)) (by norm_num [v,top]) 29
  have h₂ := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 32
  have heq : primitive top - primitive (1/6) = log 2 + log v := by
    rw [B95N14.log_ratio (by norm_num) (by norm_num),← log_mul (by norm_num)
      (by norm_num [v,top])]
    norm_num [v,top]
  unfold rightPrice rightVolume
  rw [heq]
  norm_num [v,top,coeff,A94N20.massCap,A94N20.excCap,sum_range_succ] at h h₂ ⊢
  linarith only [(abs_le.mp h).2,(abs_le.mp h₂).2]

/-- The opposite product is internally ordered as well. -/
def second (N : ℕ) (b : ℝ) := (actual N).filter fun x ↦ b < z N x.2.1
def other (N : ℕ) (b : ℝ) := right N b \ (second N b).image left
def overlap (N : ℕ) (t b : ℝ) := high N t ∩ second N b
def core (N : ℕ) (t b : ℝ) := (low N t).filter fun x ↦ z N x.2.1 ≤ b

theorem second_sub (hn : threshold ≤ N) (b : ℝ) :
    (second N b).image left ⊆ right N b := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hz⟩ := mem_filter.mp hx
  obtain ⟨_,_,hr,hq,_,hl,_,hs,_⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
  have hN := zero_lt_one.trans (B95N01.large hn)
  have hp : (N:ℝ)^b < (x.2.1:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
    exact (lt_div_iff₀ (log_pos (B95N01.large hn))).mp hz
  refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (left_good ha)).1).1,?_⟩
  intro p pp hd
  have ee : N - left x = x.2.1*x.2.2 := by unfold left; omega
  rw [ee] at hd
  rcases pp.dvd_mul.mp hd with h|h
  · rwa [(Nat.prime_dvd_prime_iff_eq pp hr).mp h]
  · rw [(Nat.prime_dvd_prime_iff_eq pp hq).mp h]
    exact hp.trans (Nat.cast_lt.mpr hl)

theorem second_eq (hn : threshold ≤ N) (b : ℝ) :
    ((second N b).card:ℝ) + (other N b).card = (right N b).card := by
  have hs : second N b ⊆ B95N17.quads N := (filter_subset _ _).trans (filter_subset _ _)
  have h := card_sdiff_add_card_eq_card (second_sub hn b)
  rw [card_image_of_injOn ((B95N17.unique N).mono hs),add_comm] at h
  exact_mod_cast h

theorem right_full (hn : threshold ≤ N) : right N (1/6) = Square94.rest N := by
  refine Subset.antisymm (filter_subset _ _) (fun m hm ↦ mem_filter.mpr ⟨hm,?_⟩)
  intro p hp hd
  exact B95N17.right_large hn (mem_filter.mp (mem_filter.mp hm).1).1 hp hd

/-- Global cap retaining all other squarefree rows and shared factors.
The area needs only one orientation of the smaller right prime. -/
theorem actual_paid (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + (bad N).card + ((part N 3).card:ℝ) + (part N 4).card +
      (part N 5).card + (part N 6).card + rightGain N (1/6) <
      10.02208089078689591586679301 * H N := by
  have h := (right_paid hn he (1/6)).trans_lt
    (mul_lt_mul_of_pos_right right_cost (P13.hpos (above hn)))
  rw [right_full hn,Pair95.split hn,B95N17.exact_count hn,Nat.cast_add] at h
  exact h

theorem actual_upper (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) < 10.02208089078689591586679301 * H N := by
  have hs : actual N ⊆ B95N17.quads N := filter_subset _ _
  have hu : good N ⊆ Square94.rest N := fun _ hm ↦
    (mem_filter.mp (mem_filter.mp hm).1).1
  have ht := card_le_card hu
  rw [← B95N17.image hn,card_image_of_injOn ((B95N17.unique N).mono hs),← right_full hn] at ht
  exact (le_add_of_le_of_nonneg (Nat.cast_le.mpr ht)
    (right_nn hn he le_rfl (by norm_num [top] : 1/6 ≤ top))).trans_lt
      ((right_paid hn he (1/6)).trans_lt (mul_lt_mul_of_pos_right right_cost (P13.hpos (above hn))))

theorem union_eq (N : ℕ) (t b : ℝ) :
    ((actual N).card:ℝ) + (overlap N t b).card =
      (core N t b).card + (high N t).card + ((second N b).card:ℝ) := by
  have hsub : high N t ∪ second N b ⊆ actual N := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : actual N \ (high N t ∪ second N b) = core N t b := by
    ext x
    simp only [high,second,core,low,mem_sdiff,mem_union,mem_filter,not_or,not_and,not_le,not_lt]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1 h.1⟩,h.2.2 h.1⟩,fun h ↦ ⟨h.1.1,fun _ ↦ h.1.2,fun _ ↦ h.2⟩⟩
  have h := card_sdiff_add_card_eq_card hsub
  rw [hc] at h
  have hu := card_union_add_card_inter (high N t) (second N b)
  unfold overlap
  have he : (actual N).card + (high N t ∩ second N b).card =
      (core N t b).card + (high N t).card + (second N b).card := by omega
  exact_mod_cast he

/-- The overlap and the other right-hand hits return to the budget. -/
def jointGain (N : ℕ) (t b : ℝ) := rebate N t + rightGain N b +
  (overlap N t b).card + ((other N b).card:ℝ)

theorem joint_nn (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5)
    (hb : 1/6 ≤ b) (hv : b ≤ top) : 0 ≤ jointGain N t b :=
  add_nonneg (add_nonneg (add_nonneg (rebate_nn hn he ht hu) (right_nn hn he hb hv))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem joint (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t) (hu : t ≤ 0.5) (b : ℝ) :
    ((actual N).card:ℝ) - (core N t b).card + jointGain N t b <
      (price t + rightPrice b) * H N := by
  unfold jointGain
  linarith only [upper hn he ht hu,right_paid hn he b,second_eq hn b,union_eq N t b]

theorem joint_margin (hn : threshold ≤ N) (he : Even N) (ht : 0.412 ≤ t)
    (hu : t ≤ 0.5) (b : ℝ) :
    (3439258:ℝ)/10^12 * H N + (budget - price t - rightPrice b - 1/10^150) * H N +
      Pair95.retained N + jointGain N t b < (D b170 N:ℝ) + (core N t b).card := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  unfold budget
  linarith only [h,joint hn he ht hu b]

theorem cost_41156 : rightPrice 0.41156 ≤ 0.006738790309305481908805 := by
  let b : ℝ := 0.41156
  have h := Real.sum_range_sub_log_div_le
    (x:=(top*(1-b)-(1-top)*b)/(top*(1-b)+(1-top)*b)) (by norm_num [b,top]) 5
  unfold rightPrice rightVolume
  rw [B95N14.log_ratio (by norm_num) (by norm_num)]
  norm_num [b,top,coeff,A94N20.massCap,A94N20.excCap,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem core_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0002314820729463723351785 * H N + Pair95.retained N +
      jointGain N 0.473 0.41156 < (D b170 N:ℝ) + (core N 0.473 0.41156).card := by
  have h := joint_margin hn he (by norm_num : (0.412:ℝ) ≤ 0.473) (by norm_num) 0.41156
  unfold budget at h
  have hp := P13.hpos (above hn)
  linarith only [h,mul_le_mul_of_nonneg_right cost_473 hp.le,
    mul_le_mul_of_nonneg_right cost_41156 hp.le,hp]

/-- A relative diagonal test, independent of the scale of the product. -/
def near (N : ℕ) (k : ℝ) := (actual N).filter fun x ↦ (x.1.2:ℝ)^k ≤ (x.1.1:ℝ)
def rightProd (x : Quad) := x.2.1 * x.2.2
def tiny (N : ℕ) (f : Quad → ℕ) :=
  (actual N).filter fun x ↦ (f x:ℝ) ≤ Sector.tiny N

theorem small {f : Quad → ℕ} (hn : threshold ≤ N)
    (hi : Set.InjOn f (actual N : Set Quad)) (hp : ∀ x ∈ actual N, 0 < f x) :
    ((tiny N f).card:ℝ) ≤ H N / 10^150 := by
  have hs : tiny N f ⊆ actual N := filter_subset _ _
  have h : (tiny N f).card ≤ (Icc 1 ⌊Sector.tiny N⌋₊).card := by
    refine card_le_card_of_injOn f ?_ (hi.mono hs)
    intro x hx
    exact mem_Icc.mpr ⟨hp x (hs hx),Nat.le_floor (mem_filter.mp hx).2⟩
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  exact (Nat.cast_le.mpr h).trans ((Nat.floor_le ht).trans (Sector.tiny_bound hn))

theorem small_left (hn : threshold ≤ N) : ((tiny N left).card:ℝ) ≤ H N / 10^150 := by
  have hs : actual N ⊆ B95N17.quads N := filter_subset _ _
  refine small hn ((B95N17.unique N).mono hs) ?_
  intro x hx
  obtain ⟨ha,hb,_⟩ := (mem_filter.mp (hs hx)).2
  exact Nat.mul_pos ha.pos hb.pos

theorem small_right (hn : threshold ≤ N) : ((tiny N rightProd).card:ℝ) ≤ H N / 10^150 := by
  have hs : actual N ⊆ B95N17.quads N := filter_subset _ _
  refine small hn ?_ ?_
  · intro x hx y hy e
    have hf (z : Quad) (hz : z ∈ actual N) : left z + rightProd z = N :=
      (mem_filter.mp (hs hz)).2.2.2.2.2.2.2.2.1
    exact B95N17.unique N (hs hx) (hs hy) (Nat.add_right_cancel
      ((hf x hx).trans (by rw [e]; exact (hf y hy).symm)))
  intro x hx
  obtain ⟨_,_,hr,hq,_⟩ := (mem_filter.mp (hs hx)).2
  exact Nat.mul_pos hr.pos hq.pos

theorem slope {p q : ℕ} {k : ℝ} (hn : threshold ≤ N) (hp : p.Prime) (hq : q.Prime)
    (hz : z N p ≤ t) (hl : Sector.tiny N < ((p*q:ℕ):ℝ)) (hk : 0 < k)
    (hc : (1+k)*t < k*(1-1/10^236)) : (p:ℝ) < (q:ℝ)^k := by
  have hh := log_pos (B95N01.large hn)
  have ha := (div_le_iff₀ hh).mp hz
  have hpos : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := zero_lt_one.trans (B95N01.large hn)
    positivity
  have h := (D89N06.tiny_log_fine hn).trans (log_le_log hpos hl.le)
  have hp' := Nat.cast_pos (α:=ℝ) |>.mpr hp.pos
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq.pos
  rw [Nat.cast_mul,log_mul hp'.ne' hq'.ne'] at h
  rw [← log_lt_log_iff hp' (rpow_pos_of_pos hq' _),log_rpow hq']
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+k by positivity),
    mul_lt_mul_of_pos_right hc hh,mul_le_mul_of_nonneg_left h hk.le]

theorem near_cap {k : ℝ} (hn : threshold ≤ N) (hk : 0 < k)
    (hc : (1+k)*t < k*(1-1/10^236)) :
    ((near N k).card:ℝ) ≤ (high N t).card + H N / 10^150 := by
  have hs : near N k ⊆ high N t ∪ tiny N left := by
    intro x hx
    obtain ⟨ha,hh⟩ := mem_filter.mp hx
    obtain ⟨hp,hq,_⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
    by_cases h : t ≤ z N x.1.1
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,le_of_not_gt fun hu ↦
      hh.not_gt (slope hn hp hq (le_of_not_ge h) hu hk hc)⟩)
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add le_rfl (small_left hn))

def ratio : ℝ := 0.896751541041569211124451909634291

theorem diagonal (hn : threshold ≤ N) (he : Even N) :
    ((near N ratio).card:ℝ) + rebate N cut < (budget - 2.59e-33) * H N := by
  have h := near_cap (k:=ratio) (t:=cut) hn (by norm_num [ratio]) (by norm_num [ratio,cut])
  linarith only [h,sharp hn he,P13.hpos (above hn)]

def interior (N : ℕ) (k l : ℝ) := (actual N).filter fun x ↦
  (x.1.1:ℝ) < (x.1.2:ℝ)^k ∧ (x.2.1:ℝ) < (x.2.2:ℝ)^l

theorem interior_bound {k l : ℝ} (hn : threshold ≤ N) (hk : 0 < k) (hl : 0 < l)
    (h1 : (1+k)*t < k*(1-1/10^236)) (h2 : (1+l)*b < l*(1-1/10^236)) :
    ((core N t b).card:ℝ) ≤ (interior N k l).card + 2 * (H N / 10^150) := by
  have hs : core N t b ⊆ interior N k l ∪ (tiny N left ∪ tiny N rightProd) := by
    intro x hx
    obtain ⟨hleft,hz⟩ := mem_filter.mp hx
    obtain ⟨ha,hz'⟩ := mem_filter.mp hleft
    obtain ⟨hp,hq,hr,hs,_⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
    by_cases h : (left x:ℝ) ≤ Sector.tiny N
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    by_cases g : (rightProd x:ℝ) ≤ Sector.tiny N
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,g⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨ha,
      slope hn hp hq hz'.le (lt_of_not_ge h) hk h1,
      slope hn hr hs hz (lt_of_not_ge g) hl h2⟩)
  have h := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  push_cast at h
  linarith only [h,small_left hn,small_right hn]

def oblique (N : ℕ) := (actual N).filter fun x ↦
  (x.1.1:ℝ) < (x.1.2:ℝ)^(0.897534:ℝ) ∧ (x.2.1:ℝ) < (x.2.2:ℝ)^(0.699409:ℝ)

theorem oblique_bound (hn : threshold ≤ N) :
    ((core N 0.473 0.41156).card:ℝ) ≤ (oblique N).card + 2 * (H N / 10^150) :=
  interior_bound (k:=0.897534) (l:=0.699409) hn (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem oblique_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0002314820729463723351784 * H N + Pair95.retained N +
      jointGain N 0.473 0.41156 < (D b170 N:ℝ) + (oblique N).card := by
  linarith only [core_margin hn he,oblique_bound hn,P13.hpos (above hn)]

/-- Move each relative slope to the log-N scale just below its exact
boundary. This leaves room for products as small as Sector.tiny. -/
def angle (k : ℝ) := k/(1+k)-1e-32

theorem cost90 : price (angle 0.9) ≤ 0.84288412526261040985372322 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*angle 0.9) (by norm_num [angle]) 13
  norm_num [price,volume,coeff,A94N20.massCap,A94N20.excCap,angle,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem near90 (hn : threshold ≤ N) (he : Even N) :
    ((near N 0.9).card:ℝ) + rebate N (angle 0.9) < 0.84288412526261040985372323 * H N := by
  have h := near_cap (k:=0.9) (t:=angle 0.9) hn (by norm_num) (by norm_num [angle])
  have hp := P13.hpos (above hn)
  have hu := upper hn he (by norm_num [angle] : 0.412 ≤ angle 0.9) (by norm_num [angle])
  linarith only [h,hu,mul_le_mul_of_nonneg_right cost90 hp.le,hp]

theorem cost6975 : rightPrice (angle 0.6975) ≤ 0.02859971360702378386731793 := by
  let b := angle 0.6975
  have h := Real.sum_range_sub_log_div_le
    (x:=(top*(1-b)-(1-top)*b)/(top*(1-b)+(1-top)*b)) (by norm_num [b,angle,top]) 6
  unfold rightPrice rightVolume
  rw [B95N14.log_ratio (by norm_num [angle]) (by norm_num [angle])]
  norm_num [b,angle,top,coeff,A94N20.massCap,A94N20.excCap,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

def extra (N : ℕ) := Pair95.retained N + jointGain N (angle 0.9) (angle 0.6975)
theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N :=
  add_nonneg (Pair95.retained_nn hn he) (joint_nn hn he (by norm_num [angle])
    (by norm_num [angle]) (by norm_num [angle]) (by norm_num [angle,top]))

theorem relative_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00032771390805252970883944 * H N + extra N <
      (D b170 N:ℝ) + (interior N 0.9 0.6975).card := by
  have h := joint_margin hn he (by norm_num [angle] : 0.412 ≤ angle 0.9)
    (by norm_num [angle]) (angle 0.6975)
  have hv := interior_bound (k:=0.9) (l:=0.6975) (t:=angle 0.9) (b:=angle 0.6975)
    hn (by norm_num) (by norm_num) (by norm_num [angle]) (by norm_num [angle])
  unfold budget at h
  unfold extra
  have hp := P13.hpos (above hn)
  linarith only [hv,h,mul_le_mul_of_nonneg_right cost90 hp.le,
    mul_le_mul_of_nonneg_right cost6975 hp.le,hp]

/-- Charge the union of the two relative high bands only once. -/
theorem removed (hn : threshold ≤ N) (he : Even N) :
    ((actual N \ interior N 0.9 0.6975).card:ℝ) +
      jointGain N (angle 0.9) (angle 0.6975) < 0.87148383886963419372104116 * H N := by
  have h := joint hn he (by norm_num [angle] : 0.412 ≤ angle 0.9)
    (by norm_num [angle]) (angle 0.6975)
  have hv := interior_bound (k:=0.9) (l:=0.6975) (t:=angle 0.9) (b:=angle 0.6975)
    hn (by norm_num) (by norm_num) (by norm_num [angle]) (by norm_num [angle])
  have hs : interior N 0.9 0.6975 ⊆ actual N := filter_subset _ _
  have hi := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hi
  have hp := P13.hpos (above hn)
  linarith only [hv,h,hi,mul_le_mul_of_nonneg_right cost90 hp.le,
    mul_le_mul_of_nonneg_right cost6975 hp.le,hp]

theorem margin90 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.02892742751507631357615736 * H N +
      Pair95.retained N + rebate N (angle 0.9) <
      (D b170 N:ℝ) + (actual N \ near N 0.9).card := by
  have hs : near N 0.9 ⊆ actual N := filter_subset _ _
  have hi := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hi
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  linarith only [h,hi,near90 hn he,P13.hpos (above hn)]

theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    0.00032771390805252970883944 * H N + extra N < ((interior N 0.9 0.6975).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro h
  linarith only [le_of_not_gt h,relative_margin hn he]

theorem sufficient (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((interior N 0.9 0.6975).card:ℝ) ≤ 0.00032771390805252970883944 * H N + extra N) :
    Statement312 := by
  intro N he hn
  linarith only [relative_margin hn he,h N he hn]

#print axioms interval
#print axioms split
#print axioms upper
#print axioms rebate_nn
#print axioms bracket
#print axioms sharp
#print axioms margin_cut
#print axioms margin_473
#print axioms high_47
#print axioms actual_paid
#print axioms actual_upper
#print axioms joint_nn
#print axioms joint_margin
#print axioms core_margin
#print axioms diagonal
#print axioms oblique_margin
#print axioms near90
#print axioms extra_nn
#print axioms relative_margin
#print axioms removed
#print axioms margin90
#print axioms dichotomy
#print axioms sufficient
end Article169.A96N01
