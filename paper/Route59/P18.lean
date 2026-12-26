import Route59.Base59
import Article169.F10
import Article169.M60

/-! The single-anchor fourth rank, grouped by the number of paying side primes.
The sets before clipping include complements of either sign. No order on the
three side primes is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.BP18
open Finset Base57 Anchor57 Base59 BM19 BN19 V04
variable {N p q k : ℕ}

/-- The signed support before requiring a positive price. -/
def four (N : ℕ) := (single N).filter fun p ↦ (N-p).primeFactorsList.length = 4

/-- Equality with the payment edge belongs to the free side. -/
def low (N p : ℕ) := (rest N p).filter fun q ↦ size N q < 0.2945
def high (N p : ℕ) := rest N p \ low N p
def lowSum (N p : ℕ) := ∑ q ∈ low N p, size N q
def highSum (N p : ℕ) := ∑ q ∈ high N p, size N q

def row (N k : ℕ) := (four N).filter fun p ↦ (low N p).card = k
def cell (N k : ℕ) := (active N 4).filter fun p ↦ (low N p).card = k
def price (N k : ℕ) := ∑ p ∈ cell N k, boosted N p

theorem mem_active : p ∈ active N 4 ↔ p ∈ four N ∧ 0 < boosted N p := by
  simp only [active,Single58.once,Base58.removed,Base58.hot,four,single,mem_filter]
  grind

theorem mem_cell : p ∈ cell N k ↔ p ∈ row N k ∧ 0 < boosted N p := by
  simp only [cell,row,mem_filter,mem_active,and_assoc,and_comm]

theorem clean_four (hp : p ∈ four N) : p ∈ clean N := (mem_filter.mp (mem_filter.mp hp).1).1

theorem one (hp : p ∈ four N) : (start N p).card = 1 :=
  (mem_filter.mp (mem_filter.mp hp).1).2

theorem live (hp : p ∈ four N) : p ∈ Angle.live N := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean_four hp)
  have hl := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨hc,(mem_filter.mp hv).2,?_⟩
  rintro (hm | ⟨a,b,ha,hb,_,he⟩)
  · rw [Nat.primeFactorsList_prime hm] at hl
    simp at hl
  · rw [he,(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
      Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb] at hl
    simp at hl

private theorem below (hp : p ∈ four N) : p < N := by
  have h := (mem_filter.mp (mem_inter.mp (clean_four hp)).1).2.1
  omega

theorem anchor_bounds (hp : p ∈ four N) :
    100/1149 ≤ anchorSum N p ∧ anchorSum N p < 0.105 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (one hp)
  rw [anchorSum,hr,sum_singleton]
  exact start_size (show r ∈ start N p by simp [hr])

theorem side_lower (hp : p ∈ four N) (hq : q ∈ rest N p) : 0.105 ≤ size N q := by
  obtain ⟨hm,he⟩ := mem_sdiff.mp hq
  rw [BM16.start_eq (live hp),mem_filter,and_iff_right hm,Q01.level_zero_iff] at he
  change ¬ size N q < 21/200 at he
  linarith only [he]

theorem cut (hn : threshold ≤ N) (p : ℕ) :
    low N p = (rest N p).filter fun q ↦ q < Thin.highStart N := by
  refine filter_congr fun r hr ↦ ?_
  have h := F10.highStart_le_iff hn (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1)
  rw [← not_le,← not_le (a := Thin.highStart N),h]
  rfl

theorem count_low (hp : p ∈ four N) :
    Thin.smallCount N p = (low N p).card + 1 := by
  let s := (N-p).primeFactors.filter fun q ↦ Tables.level N q < 16
  have ha : start N p ⊆ s := by
    rw [BM16.start_eq (live hp)]
    exact fun q h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,by rw [(mem_filter.mp h).2]; decide⟩
  have he : low N p = s \ start N p := by
    ext q
    simp only [low,rest,s,mem_filter,mem_sdiff,← not_le,F04.level16_iff,size]
    tauto
  rw [F04.smallCount_eq,he,card_sdiff_of_subset ha,← one hp]
  exact (Nat.sub_add_cancel (card_le_card ha)).symm

/-- The three cells can be selected directly from the original low labels. -/
theorem row_eq (N k : ℕ) :
    row N k = (Angle.live N).filter fun p ↦ Thin.rank N p = 4 ∧
      (V20.low N (N-p)).count 0 = 1 ∧ Thin.smallCount N p = k + 1 := by
  ext p
  rw [row,mem_filter,mem_filter]
  constructor
  · rintro ⟨hp,hk⟩
    exact ⟨live hp,(mem_filter.mp hp).2,(BM16.start_card (live hp)).symm.trans (one hp),
      by rw [count_low hp,hk]⟩
  · rintro ⟨hl,hr,ha,hk⟩
    have hp : p ∈ four N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨BM16.live_clean hl,(BM16.start_card hl).trans ha⟩,hr⟩
    exact ⟨hp,Nat.add_right_cancel ((count_low hp).symm.trans hk)⟩

theorem sides (hp : p ∈ four N) :
    (rest N p).card = 3 ∧
    (∑ q ∈ rest N p, size N q) = size N (N-p) - anchorSum N p := by
  have hs := start_subset (below hp)
  obtain ⟨hc,he⟩ := BG19.clean_sizes (clean_four hp)
  rw [rest,card_sdiff_of_subset hs,hc,(mem_filter.mp hp).2,one hp,sum_sdiff_eq_sub hs,he]
  exact ⟨rfl,rfl⟩

theorem high_card (hp : p ∈ four N) : (high N p).card = 3 - (low N p).card := by
  rw [high,card_sdiff_of_subset (show low N p ⊆ rest N p from filter_subset _ _),(sides hp).1]

theorem budget (hp : p ∈ four N) :
    highSum N p = size N (N-p) - anchorSum N p - lowSum N p := by
  rw [highSum,high,sum_sdiff_eq_sub (show low N p ⊆ rest N p from filter_subset _ _),
    (sides hp).2]
  rfl

theorem total_bounds (hn : threshold ≤ N) (hp : p ∈ four N) :
    0.9999999 < size N (N-p) ∧ size N (N-p) < 1 := by
  have hl : 1 - 1/18384000 < size N (N-p) := Z18.live_log_lower hn (live hp)
  have h := mem_inter.mp (clean_four hp)
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions h.2 (mem_filter.mp h.1).2
  refine ⟨by linarith only [hl],?_⟩
  rw [size,div_lt_one (Real.log_pos (by exact_mod_cast above hn))]
  exact Real.log_lt_log (by exact_mod_cast Nat.sub_pos_of_lt hlt)
    (by exact_mod_cast Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)

theorem at_most_two (hn : threshold ≤ N) (hp : p ∈ four N) : (low N p).card ≤ 2 := by
  by_contra! h
  have he : low N p = rest N p :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [(sides hp).1]; exact h)
  have hu : (∑ q ∈ rest N p, size N q) ≤ ∑ _q ∈ rest N p, (0.2945:ℝ) :=
    sum_le_sum fun q hq ↦ (mem_filter.mp (show q ∈ low N p by rwa [he])).2.le
  rw [(sides hp).2,sum_const,nsmul_eq_mul,(sides hp).1,Nat.cast_ofNat] at hu
  linarith only [hu,(total_bounds hn hp).1,(anchor_bounds hp).2]

theorem side_payment (N p : ℕ) :
    (∑ q ∈ rest N p, pay N q) = (low N p).card * (0.2945:ℝ) - lowSum N p := by
  have h : (∑ q ∈ low N p, pay N q) = ∑ q ∈ rest N p, pay N q := by
    refine sum_filter_of_ne fun q _ hq ↦ lt_of_not_ge fun he ↦ ?_
    exact hq (max_eq_left (sub_nonpos.mpr he))
  rw [← h,lowSum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact sum_congr rfl fun _ hq ↦ max_eq_right (sub_nonneg.mpr (mem_filter.mp hq).2.le)

/-- Unclipped price, including any negative two-payment term. -/
theorem signed (hp : p ∈ row N k) :
    boosted N p = 0.178 + anchorSum N p + lowSum N p - (k:ℝ) * 0.2945 := by
  obtain ⟨hf,hk⟩ := mem_filter.mp hp
  have hd := side_payment N p
  have hpay : (∑ r ∈ start N p, pay N r) = ∑ r ∈ start N p, (0.2945 - size N r) :=
    sum_congr rfl fun _ hr ↦ start_pay hr
  rw [hk,rest,sum_sdiff_eq_sub (start_subset (below hf)),hpay,sum_sub_distrib,sum_const,
    nsmul_eq_mul,one hf] at hd
  change cost N p - ((1:ℕ) * (0.2945:ℝ) - anchorSum N p) = _ at hd
  rw [boosted,one hf]
  push_cast at hd ⊢
  linarith only [hd]

theorem zero_eq (hp : p ∈ row N 0) : boosted N p = 0.178 + anchorSum N p := by
  rw [signed hp,lowSum,card_eq_zero.mp (mem_filter.mp hp).2,sum_empty]
  ring

theorem one_eq (hp : p ∈ row N 1) :
    boosted N p = anchorSum N p + lowSum N p - 0.1165 := by
  rw [signed hp]
  ring

theorem two_eq (hp : p ∈ row N 2) :
    boosted N p = anchorSum N p + lowSum N p - 0.411 ∧
    boosted N p = size N (N-p) - 0.411 - highSum N p := by
  rw [signed hp,budget (mem_filter.mp hp).1]
  constructor <;> ring

theorem cell_zero (N : ℕ) : cell N 0 = row N 0 := by
  ext p
  rw [mem_cell,and_iff_left_iff_imp]
  intro hp
  rw [zero_eq hp]
  linarith only [(anchor_bounds (mem_filter.mp hp).1).1]

theorem cell_one (N : ℕ) : cell N 1 = row N 1 := by
  ext p
  rw [mem_cell,and_iff_left_iff_imp]
  intro hp
  obtain ⟨hf,hk⟩ := mem_filter.mp hp
  obtain ⟨q,hq⟩ := card_eq_one.mp hk
  have hm : q ∈ low N p := by simp [hq]
  rw [one_eq hp,lowSum,hq,sum_singleton]
  linarith only [(anchor_bounds hf).1,side_lower hf (mem_filter.mp hm).1]

/-- The only clipping occurs in the two-payment row. -/
def supported (N : ℕ) :=
  (row N 2).filter fun p ↦ highSum N p < size N (N-p) - 0.411

theorem cell_two (N : ℕ) : cell N 2 = supported N := by
  ext p
  rw [mem_cell,supported,mem_filter]
  exact and_congr_right fun hp ↦ by rw [(two_eq hp).2,sub_pos]

theorem support_low (N : ℕ) :
    supported N = (row N 2).filter fun p ↦ 0.411 < anchorSum N p + lowSum N p := by
  ext p
  rw [← cell_two,mem_cell,mem_filter]
  exact and_congr_right fun hp ↦ by rw [(two_eq hp).1,sub_pos]

theorem row_three (hn : threshold ≤ N) : row N 3 = ∅ := by
  refine filter_eq_empty_iff.mpr fun _ hp ↦ ?_
  exact (Nat.lt_succ_of_le (at_most_two hn hp)).ne

theorem cell_three (hn : threshold ≤ N) : cell N 3 = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  have h := (mem_cell.mp hp).1
  rw [row_three hn] at h
  exact notMem_empty _ h

/-- Before imposing the lower bound on N, split into all four possible counts. -/
theorem split (N : ℕ) :
    Single58.part N 4 = price N 0 + price N 1 + price N 2 + price N 3 := by
  change (∑ p ∈ active N 4, boosted N p) = _
  simp only [price,cell,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have h : (low N p).card ≤ 3 :=
    (card_le_card (show low N p ⊆ rest N p from filter_subset _ _)).trans_eq
      (sides (mem_active.mp hp).1).1
  interval_cases (low N p).card <;> simp

/-- No truncation is needed on the first two rows. The last row consists
of one term for each supported complement, with its actual logarithmic size. -/
theorem reduced (hn : threshold ≤ N) :
    Single58.part N 4 =
      (∑ p ∈ row N 0, (0.178 + anchorSum N p)) +
      (∑ p ∈ row N 1, (anchorSum N p + lowSum N p - 0.1165)) +
      ∑ p ∈ supported N, (size N (N-p) - 0.411 - highSum N p) := by
  rw [split,price,price,price,price,cell_zero,cell_one,cell_two,cell_three hn,sum_empty,add_zero]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (sum_congr rfl fun _ hp ↦ zero_eq hp) (sum_congr rfl fun _ hp ↦ one_eq hp))
    (sum_congr rfl fun _ hp ↦ (two_eq (mem_filter.mp hp).1).2)

/-- Negative terms in the signed fourth rank occur only on the rejected side
of the two-payment cutoff. Keep their exact value when passing to the net loss. -/
theorem signed_reduction (hn : threshold ≤ N) :
    Single58.part N 4 = Base59.loss N 4 +
      ∑ p ∈ row N 2 with size N (N-p) - 0.411 ≤ highSum N p,
        (highSum N p - (size N (N-p) - 0.411)) := by
  have h : active N 4 = (four N).filter (fun p ↦ 0 < boosted N p) := by
    ext p
    rw [mem_active,mem_filter]
  change (∑ p ∈ active N 4, boosted N p) = (∑ p ∈ four N, boosted N p) + _
  rw [h,row,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hk : (low N p).card = 2
  · have he := (two_eq (show p ∈ row N 2 from mem_filter.mpr ⟨hp,hk⟩)).2
    rw [ite_eq_left hk]
    split_ifs <;> linarith
  · have hl := at_most_two hn hp
    have ha : p ∈ active N 4 := by
      rcases (show (low N p).card = 0 ∨ (low N p).card = 1 by omega) with h0|h1
      · have hm : p ∈ cell N 0 := by rw [cell_zero]; exact mem_filter.mpr ⟨hp,h0⟩
        exact (mem_filter.mp hm).1
      · have hm : p ∈ cell N 1 := by rw [cell_one]; exact mem_filter.mpr ⟨hp,h1⟩
        exact (mem_filter.mp hm).1
    rw [ite_eq_right hk,ite_eq_left (mem_active.mp ha).2,add_zero]

/-- The actual number of paying side primes seen up to height t. -/
def layer (N k : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ cell N k, (((low N p).filter fun q ↦ size N q ≤ t).card : ℝ)

private theorem step (N p : ℕ) (t : ℝ) :
    (((low N p).filter fun q ↦ size N q ≤ t).card : ℝ) =
      ∑ q ∈ low N p, if size N q ≤ t then (1:ℝ) else 0 := by
  rw [sum_boole]

/-- Integrating the cumulative count through the payment edge gives precisely
the side debit. The layer uses distinct primes and only supported complements. -/
theorem integral (N k : ℕ) :
    (∫ t in (0:ℝ)..0.2945, layer N k t) =
      ∑ p ∈ cell N k, ∑ q ∈ rest N p, pay N q := by
  simp only [layer,step]
  have hi (p : ℕ) (_ : p ∈ cell N k) :
      IntervalIntegrable (fun t ↦ ∑ q ∈ low N p, if size N q ≤ t then (1:ℝ) else 0)
        MeasureTheory.volume 0 0.2945 := by
    simpa using M60.layer_integrable (low N p) (fun _ ↦ 1) (size N) 0.2945 1
  rw [intervalIntegral.integral_finsetSum hi]
  refine sum_congr rfl fun p hp ↦ ?_
  have hf := (mem_filter.mp (mem_cell.mp hp).1).1
  have hx : ∀ q ∈ low N p, 0 ≤ size N q ∧ size N q ≤ 0.2945 := fun _ hq ↦
    ⟨le_trans (by norm_num) (side_lower hf (mem_filter.mp hq).1),(mem_filter.mp hq).2.le⟩
  rw [side_payment,lowSum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  simpa using M60.layer_integral (low N p) (fun _ ↦ 1) (size N)
    (by norm_num : (0:ℝ) < 0.2945) (le_refl 1) hx

theorem price_integral (N k : ℕ) :
    price N k = (∑ p ∈ cell N k, (0.178 + anchorSum N p)) -
      ∫ t in (0:ℝ)..0.2945, layer N k t := by
  rw [price,integral,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hr := (mem_cell.mp hp).1
  rw [signed hr,side_payment,(mem_filter.mp hr).2]
  ring

/-- Two payments leave just one free prime. It must lie in this open interval,
even when the two low primes are arbitrarily close to the payment edge. -/
theorem high_window (hn : threshold ≤ N) (hp : p ∈ supported N) :
    (high N p).card = 1 ∧ 0.3059999 < highSum N p ∧ highSum N p < 0.589 ∧
      0.306 < lowSum N p := by
  obtain ⟨hr,he⟩ := mem_filter.mp hp
  obtain ⟨hf,hk⟩ := mem_filter.mp hr
  have hu : lowSum N p ≤ ∑ _q ∈ low N p, (0.2945:ℝ) :=
    sum_le_sum fun _ hq ↦ (mem_filter.mp hq).2.le
  rw [sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat] at hu
  have hb := budget hf
  have ha := (anchor_bounds hf).2
  obtain ⟨hl,ht⟩ := total_bounds hn hf
  refine ⟨by rw [high_card hf,hk],?_⟩
  constructor
  · linarith only [hu,hb,ha,hl]
  constructor <;> linarith only [he,ht,hb,ha]

/-- Actual progression hits in a specified set of complements. -/
def hits (N : ℕ) (s : Finset ℕ) (q : ℕ) := s.filter fun p ↦ q ∣ N-p

/-- Suppress every modulus without a hit. -/
def billed (N : ℕ) (s t : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ t with (hits N s q).Nonempty, f q * ((hits N s q).card:ℝ)

theorem transpose (N : ℕ) (s t : Finset ℕ) (f : ℕ → ℝ) :
    billed N s t f = ∑ p ∈ s, ∑ q ∈ t with q ∣ N-p, f q := by
  have he : billed N s t f = ∑ q ∈ t, f q * ((hits N s q).card:ℝ) := by
    refine sum_filter_of_ne fun q _ h ↦ ?_
    by_contra! hh
    simp [hh] at h
  rw [he]
  simp only [sum_filter]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private theorem side_band (hp : p ∈ four N) {a b : ℝ} (ha : 0.105 ≤ a) :
    ((V04.band N a b).filter fun q ↦ q ∣ N-p) =
      (rest N p).filter fun q ↦ a ≤ size N q ∧ size N q < b := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean_four hp)
  obtain ⟨hpool,hr⟩ := mem_filter.mp hv
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc hr
  ext q
  rw [mem_filter,V04.mem_band,mem_filter,rest,mem_sdiff]
  constructor
  · rintro ⟨⟨hq,_,hl,hu⟩,hd⟩
    exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hq).2,hd,Nat.sub_ne_zero_of_lt hlt⟩,
      fun hm ↦ (start_size hm).2.not_ge (ha.trans hl)⟩,hl,hu⟩
  · rintro ⟨⟨hq,_⟩,hl,hu⟩
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hqN := (Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt
      (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr hqN,hprime⟩,
      F11.not_dvd_of_hit hpool hprime hd,hl,hu⟩,hd⟩

theorem one_band (hp : p ∈ row N 1) :
    ((V04.band N 0.105 0.2945).filter fun q ↦ q ∣ N-p) = low N p := by
  have hf := (mem_filter.mp hp).1
  rw [side_band hf le_rfl]
  exact filter_congr fun _ hq ↦ and_iff_right (side_lower hf hq)

theorem two_band (hn : threshold ≤ N) (hp : p ∈ supported N) :
    ((V04.band N 0.3059999 0.589).filter fun q ↦ q ∣ N-p) = high N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hc,hl,hu,_⟩ := high_window hn hp
  obtain ⟨r,hr⟩ := card_eq_one.mp hc
  rw [side_band hf (by norm_num)]
  ext q
  constructor
  · intro h
    obtain ⟨hm,hq,_⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨hm,fun he ↦ (mem_filter.mp he).2.not_ge
      (le_trans (by norm_num) hq)⟩
  · intro h
    have he : highSum N p = size N q := by
      rw [highSum,hr,sum_singleton,mem_singleton.mp (hr ▸ h : q ∈ ({r} : Finset ℕ))]
    rw [he] at hl hu
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,hl.le,hu⟩

/-- Each row needs only one prime per complement: respectively the anchor,
the paying side prime, and the free side prime. -/
def quoteZero (N : ℕ) := billed N (row N 0) (J12a.band N 0) fun q ↦ 0.178 + size N q
def quoteOne (N : ℕ) := billed N (row N 1) (V04.band N 0.105 0.2945)
  fun q ↦ size N q - 0.0115
def quoteTwo (N : ℕ) := billed N (supported N) (V04.band N 0.3059999 0.589)
  fun q ↦ 0.589 - size N q

def savingOne (N : ℕ) := ∑ p ∈ row N 1, (0.105 - anchorSum N p)
def savingTwo (N : ℕ) := ∑ p ∈ supported N, (1 - size N (N-p))

theorem zero_price (N : ℕ) : price N 0 = quoteZero N := by
  rw [price,cell_zero,quoteZero,transpose]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [zero_eq hp,sum_add_distrib,sum_const,nsmul_eq_mul]
  change 0.178 + anchorSum N p = ((start N p).card:ℝ) * 0.178 + anchorSum N p
  rw [one (mem_filter.mp hp).1,Nat.cast_one,one_mul]

theorem one_price (N : ℕ) : price N 1 + savingOne N = quoteOne N := by
  rw [price,cell_one,savingOne,← sum_add_distrib,quoteOne,transpose]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [one_eq hp,one_band hp,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_filter.mp hp).2,
    lowSum,Nat.cast_one]
  ring

theorem two_price (hn : threshold ≤ N) : price N 2 + savingTwo N = quoteTwo N := by
  rw [price,cell_two,savingTwo,← sum_add_distrib,quoteTwo,transpose]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [(two_eq (mem_filter.mp hp).1).2,two_band hn hp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    (high_window hn hp).1,highSum,Nat.cast_one]
  ring

/-- Exact reduction to three disjoint prime ranges with both rebates retained. -/
theorem progression_eq (hn : threshold ≤ N) :
    Single58.part N 4 + savingOne N + savingTwo N = quoteZero N + quoteOne N + quoteTwo N := by
  rw [split,← zero_price,← one_price,← two_price hn,
    show price N 3 = 0 by rw [price,cell_three hn,sum_empty]]
  ring

theorem progression_bound (hn : threshold ≤ N) :
    Single58.part N 4 ≤ quoteZero N + quoteOne N + quoteTwo N := by
  have h1 : 0 ≤ savingOne N :=
    sum_nonneg fun _ hp ↦ sub_nonneg.mpr (anchor_bounds (mem_filter.mp hp).1).2.le
  have h2 : 0 ≤ savingTwo N := sum_nonneg fun _ hp ↦
    sub_nonneg.mpr (total_bounds hn (mem_filter.mp (mem_filter.mp hp).1).1).2.le
  rw [← progression_eq hn]
  exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right h2)

/-- Transfer of the remaining analytic target with the exact two savings. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Single58.part N 3 + quoteZero N + quoteOne N + quoteTwo N ≤
      0.15162451054 * H N + savingOne N + savingTwo N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Single58.count hn he hb
  linarith only [h,progression_eq hn]

end Article169.BP18
