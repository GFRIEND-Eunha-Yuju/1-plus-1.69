import Bridge65
import Finish64

/-! Joint side-prime prices for the fourth rank. All bills use unrestricted
ordinary survivor counts at the marked pair modulus. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
open scoped Classical

namespace Article169.R66A12
open Finset Anchor57 Base59 BM19
variable {N p r q : ℕ}

def panel (N : ℕ) (f : ℕ × ℕ → ℝ) : Finset (ℕ × ℕ) :=
  (BM11.region N Sift.shifted (0.311545 + 0.089)).filter fun x => 0 < f x

def bill (N : ℕ) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∑ x ∈ panel N f, f x * actual N x

private def row (N p : ℕ) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∑ x ∈ panel N f, if Sift.modulus {x.1,x.2} ∣ N-p then f x else 0

private theorem hit {j : ℕ} (hp : p ∈ active N j) (hr : r ∈ start N p) (hq : q ∈ rest N p)
    (hlow : Sift.shifted ≤ V04.size N q)
    (hu : V04.size N q < 0.311545 + 0.089) :
    (r,q) ∈ BM11.region N Sift.shifted (0.311545 + 0.089) ∧
    Sift.modulus {r,q} ∣ N-p := by
  have hn : r ≠ q := fun e => (mem_sdiff.mp hq).2 (e ▸ hr)
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  obtain ⟨hpool,hl⟩ := mem_filter.mp hv
  have hpr := Nat.prime_of_mem_primeFactors (start_subset (BP01.active_data hp).1 hr)
  have hpq := BP01.prime_of_mem_rest hq
  have hdq := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hq).1
  have hqn : q < N := (Nat.le_of_dvd (zero_lt_one.trans hl.1) hdq).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (hl.1.trans_le (Nat.sub_le N p)))
      (mem_filter.mp (mem_filter.mp hpool).1).2.pos)
  refine ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨(mem_filter.mp hr).1,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hpq⟩,
    F11.not_dvd_of_hit hpool hpq hdq,hlow,hu⟩⟩,hn⟩,?_⟩
  rw [Sift.modulus,prod_pair hn]
  exact ((Nat.coprime_primes hpr hpq).mpr hn).mul_dvd_of_dvd_of_dvd (mem_filter.mp hr).2 hdq

private theorem row_nonneg (N p : ℕ) (f : ℕ × ℕ → ℝ) : 0 ≤ row N p f :=
  sum_nonneg fun _ hx => ite_nonneg (mem_filter.mp hx).2.le le_rfl

/-- Signed prices need only cover the three sides in total. A negative
price can be dropped even if the corresponding modulus exceeds the level. -/
private theorem row_le (hp : p ∈ active N 4) (hr : start N p = {r})
    (f : ℕ × ℕ → ℝ) (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089) :
    (∑ q ∈ rest N p, f (r,q)) ≤ row N p f := by
  let T := (start N p ×ˢ rest N p).filter fun x => 0 < f x
  have hits (x : ℕ × ℕ) (hx : x ∈ T) :
      x ∈ panel N f ∧ Sift.modulus {x.1,x.2} ∣ N-p := by
    obtain ⟨hm,hpos⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨hm',hd⟩ := hit hp ha hb (BP02.rest_lower hp hb) (hu x.1 x.2 hpos)
    exact ⟨mem_filter.mpr ⟨hm',hpos⟩,hd⟩
  calc
    _ = ∑ x ∈ start N p ×ˢ rest N p, f x := by rw [sum_product,hr,sum_singleton]
    _ ≤ ∑ x ∈ T, f x := by
      unfold T
      rw [sum_filter]
      exact sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact le_of_not_gt ‹_›
    _ = ∑ x ∈ T, if Sift.modulus {x.1,x.2} ∣ N-p then f x else 0 :=
      sum_congr rfl fun x hx => (ite_eq_left (hits x hx).2).symm
    _ ≤ row N p f := sum_le_sum_of_subset_of_nonneg (fun x hx => (hits x hx).1)
      (fun _ hx _ => ite_nonneg (mem_filter.mp hx).2.le le_rfl)

private theorem row_sum (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ V20.survivors N, row N p f) = bill N f := by
  unfold row bill
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]

theorem cover (N : ℕ) (d : ℝ) (f : ℕ × ℕ → ℝ)
    (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089)
    (hc : ∀ {p r}, p ∈ active N 4 → start N p = {r} →
      3 * (d - Candidate64.saving N p) ≤ ∑ q ∈ rest N p, f (r,q)) :
    3 * (d * ((active N 4).card : ℝ) - ∑ p ∈ active N 4, Candidate64.saving N p) ≤
      bill N f := by
  have hsub : active N 4 ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have h := sum_le_sum (s := active N 4) fun p hp => by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    exact (hc hp hr).trans (row_le hp hr f hu)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ d] at h
  refine h.trans ((sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => row_nonneg N p f)).trans (row_sum N f).le)

/-- A signed share of the entire rank-four charge (divide the bill by three). -/
def high (N q : ℕ) : ℝ := max 0 (V04.size N q - 0.2945)

def full (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  0.2945 - R64A05.premium N x.1 - 3 * high N x.2

private theorem high_le (N p : ℕ) :
    (∑ q ∈ rest N p, high N q) ≤ BP19.excess N p :=
  sum_le_sum_of_subset_of_nonneg (show rest N p ⊆ (N-p).primeFactors from sdiff_subset)
    fun _ _ _ => le_max_left _ _

theorem full_point (hp : p ∈ active N 4) (hr : start N p = {r}) :
    3 * (0.2772 - Candidate64.saving N p) < ∑ q ∈ rest N p, full N (r,q) := by
  have hs := (mem_filter.mp (R64A06.active_positive hp)).1
  have ht := Candidate64.point hs
  rw [hr,sum_singleton] at ht
  have hc : (rest N p).card = 3 := BP01.rest_card hp
  simp only [full,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,← mul_sum]
  linarith only [ht,(BQ19.four hs (mem_filter.mp hp).2).1,high_le N p]

private theorem full_upper (N a b : ℕ) (h : 0 < full N (a,b)) :
    V04.size N b < 0.311545 + 0.089 := by
  have h₁ : V04.size N b - 0.2945 ≤ high N b := le_max_right _ _
  have h₂ : 0 ≤ R64A05.premium N a := le_max_left _ _
  change 0 < 0.2945 - R64A05.premium N a - 3 * high N b at h
  linarith only [h,h₁,h₂]

theorem full_bound (N : ℕ) :
    0.2772 * ((active N 4).card : ℝ) - (∑ p ∈ active N 4, Candidate64.saving N p) ≤
      bill N (full N) / 3 := by
  have h := cover N 0.2772 (full N) (full_upper N) (fun hp hr => (full_point hp hr).le)
  linarith only [h]

private theorem modulus_lt {f : ℕ × ℕ → ℝ} {x : ℕ × ℕ} {L : ℝ} (hx : x ∈ panel N f)
    (he : V04.size N x.1 + V04.size N x.2 < L) :
    (Sift.modulus {x.1,x.2} : ℝ) < (N:ℝ) ^ L := by
  obtain ⟨hm,hne⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  obtain ⟨hqN,pq⟩ := mem_filter.mp (V04.mem_band.mp hq).1
  have hN : (1:ℝ) < N := by exact_mod_cast pq.one_lt.trans (mem_range.mp hqN)
  have hr0 : (0:ℝ) < x.1 := by exact_mod_cast pr.pos
  have hq0 : (0:ℝ) < x.2 := by exact_mod_cast pq.pos
  rw [V04.size,V04.size,← add_div,div_lt_iff₀ (Real.log_pos hN)] at he
  rw [Sift.modulus,prod_pair hne,Nat.cast_mul,
    ← Real.log_lt_log_iff (mul_pos hr0 hq0) (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _),
    Real.log_mul hr0.ne' hq0.ne',Real.log_rpow (zero_lt_one.trans hN)]
  exact he

theorem full_level {x : ℕ × ℕ} (hx : x ∈ panel N (full N)) :
    (Sift.modulus {x.1,x.2} : ℝ) < (N:ℝ) ^ ((1859:ℝ) / 3750) := by
  have ha := (band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  have h₁ : V04.size N x.2 - 0.2945 ≤ high N x.2 := le_max_right _ _
  have h₂ : V04.size N x.1 - 0.0992 ≤ R64A05.premium N x.1 := le_max_right _ _
  have h : 0 < 0.2945 - R64A05.premium N x.1 - 3 * high N x.2 := (mem_filter.mp hx).2
  exact modulus_lt hx (by linarith only [h,ha,h₁,h₂])

/-! An alternative that decreases the old bill pointwise. The unused
logarithmic interval 0.1165 - size(r) is shared across all three sides. -/

def gap (N r : ℕ) : ℝ := max 0 (0.0992 - V04.size N r)

def overshoot (N r q : ℕ) : ℝ := max 0 (V04.size N r + V04.size N q - 0.411)

private theorem gap_eq (N r : ℕ) :
    R64A05.premium N r - gap N r = V04.size N r - 0.0992 := by
  unfold R64A05.premium gap
  rcases le_total (V04.size N r) 0.0992 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),sub_zero]

/-- Only one side needs to pay the entire free interval. Every other
side's overshoot can then be charged to its ordinary positive excess. -/
theorem over_le_pay (hp : p ∈ active N 4) (hr : start N p = {r}) :
    (∑ q ∈ rest N p, overshoot N r q) ≤ ∑ q ∈ rest N p, Base57.pay N q := by
  have ha := (start_size (show r ∈ start N p by simp [hr])).2
  by_cases h : ∃ q ∈ rest N p, 0 < overshoot N r q
  · obtain ⟨q,hq,hpos⟩ := h
    have hsplit : overshoot N r q = V04.size N r + V04.size N q - 0.411 :=
      max_eq_right (lt_of_not_ge (fun hle => hpos.ne' (max_eq_left hle))).le
    have hsmall (b : ℕ) : overshoot N r b ≤ high N b := by
      have he : V04.size N b - 0.2945 ≤ high N b := le_max_right _ _
      exact max_le (le_max_left _ _) (by linarith only [ha,he])
    have hsum : (∑ b ∈ rest N p, overshoot N r b) + (0.1165 - V04.size N r) ≤
        ∑ b ∈ rest N p, high N b := by
      rw [← add_sum_erase _ _ hq,← add_sum_erase _ (high N) hq]
      have he : V04.size N q - 0.2945 ≤ high N q := le_max_right _ _
      linarith only [he,hsplit,sum_le_sum (s := (rest N p).erase q) (fun b _ => hsmall b)]
    have hs := (mem_filter.mp (R64A06.active_positive hp)).1
    have ht := Candidate64.point hs
    rw [Candidate64.saving,hr,sum_singleton,sum_singleton] at ht
    change boosted N p + (gap N r + _) = _ at ht
    linarith only [hsum,ht,gap_eq N r,(BQ19.four hs (mem_filter.mp hp).2).1,high_le N p]
  · push Not at h
    exact sum_le_sum fun b hb => (h b hb).trans (le_max_left _ _)

/-- The two slopes can be chosen separately at each anchor. -/
def price (N : ℕ) (d : ℝ) (k : ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  d - gap N x.1 - k x.1 * Base57.pay N x.2 - (3 - k x.1) * overshoot N x.1 x.2

theorem price_point (d : ℝ) (k : ℕ → ℝ) (hk : k r ≤ 3)
    (hp : p ∈ active N 4) (hr : start N p = {r}) :
    3 * (d - Candidate64.saving N p) ≤ ∑ q ∈ rest N p, price N d k (r,q) := by
  have hc : (rest N p).card = 3 := BP01.rest_card hp
  rw [Candidate64.saving,hr,sum_singleton]
  change 3 * (d - (gap N r + _)) ≤ _
  simp only [price,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (over_le_pay hp hr) (sub_nonneg.mpr hk)]

private theorem price_drop (N : ℕ) (d : ℝ) (k : ℕ → ℝ) (x : ℕ × ℕ)
    (hk : 1 ≤ k x.1 ∧ k x.1 ≤ 2) :
    price N d k x + gap N x.1 + Base57.pay N x.2 + overshoot N x.1 x.2 ≤ d := by
  have hl : 0 ≤ Base57.pay N x.2 := le_max_left _ _
  have hu : 0 ≤ overshoot N x.1 x.2 := le_max_left _ _
  unfold price
  linarith only [mul_le_mul_of_nonneg_right hk.1 hl,mul_le_mul_of_nonneg_right hk.2 hu]

private theorem price_upper (N : ℕ) (d : ℝ) (hd : d ≤ 0.088745) (k : ℕ → ℝ)
    (hk : ∀ r, 1 ≤ k r ∧ k r ≤ 2) (a b : ℕ) (h : 0 < price N d k (a,b)) :
    V04.size N b < 0.311545 + 0.089 := by
  have h₁ : 0.0992 - V04.size N a ≤ gap N a := le_max_right _ _
  have h₂ : V04.size N a + V04.size N b - 0.411 ≤ overshoot N a b := le_max_right _ _
  have h₃ : 0 ≤ Base57.pay N b := le_max_left _ _
  have ht := price_drop N d k (a,b) (hk a)
  dsimp only at ht
  -- The old box ends at 0.400545. The anchor gap pays the difference.
  linarith only [h₁,h₂,h₃,h,hd,ht]

/-- Maximum symmetric slope under the simultaneous overshoot inequality. -/
def balanced (N : ℕ) := price N 0.088745 (fun _ => 1.5)

theorem balanced_level {x : ℕ × ℕ} (hx : x ∈ panel N (balanced N)) :
    (Sift.modulus {x.1,x.2} : ℝ) < (N:ℝ) ^ ((141049:ℝ) / 300000) := by
  have hg : 0 ≤ gap N x.1 := le_max_left _ _
  have hl : 0 ≤ Base57.pay N x.2 := le_max_left _ _
  have hu : V04.size N x.1 + V04.size N x.2 - 0.411 ≤ overshoot N x.1 x.2 := le_max_right _ _
  have h := (mem_filter.mp hx).2
  unfold balanced price at h
  exact modulus_lt hx (by linarith only [h,hg,hl,hu])

theorem weighted_bound (N : ℕ) (k : ℕ → ℝ) (hk : ∀ r, 1 ≤ k r ∧ k r ≤ 2) :
    0.2772 * ((active N 4).card : ℝ) - (∑ p ∈ active N 4, Candidate64.saving N p) ≤
      0.188455 * ((active N 4).card : ℝ) + bill N (price N 0.088745 k) / 3 := by
  have h := cover N 0.088745 (price N 0.088745 k) (price_upper N _ le_rfl k hk)
    (fun {p r} hp hr => price_point _ _ ((hk r).2.trans (by norm_num)) hp hr)
  linarith only [h]

private theorem old_penalty (N : ℕ) (x : ℕ × ℕ) :
    R64A06.penalty N x ≤
      0.000255 + gap N x.1 + Base57.pay N x.2 + overshoot N x.1 x.2 := by
  have hg : 0 ≤ gap N x.1 := le_max_left _ _
  have hg' : 0.0992 - V04.size N x.1 ≤ gap N x.1 := le_max_right _ _
  have hl : 0 ≤ Base57.pay N x.2 := le_max_left _ _
  have hu : 0 ≤ overshoot N x.1 x.2 := le_max_left _ _
  have hu' : V04.size N x.1 + V04.size N x.2 - 0.411 ≤ overshoot N x.1 x.2 :=
    le_max_right _ _
  have hm : max 0 (0.099455 - V04.size N x.1) ≤ 0.000255 + gap N x.1 :=
    max_le (by linarith only [hg]) (by linarith only [hg'])
  unfold R64A06.penalty BQ19.premium
  refine max_le (by linarith only [hm,hu]) ?_
  rcases max_choice (0:ℝ) (V04.size N x.1 - 0.099455) with h|h <;> rw [h] <;>
    linarith only [hu',hl,hg',hg]

private theorem actual_nonneg (N : ℕ) (x : ℕ × ℕ) : 0 ≤ actual N x := by
  rw [actual,← Prime55.count_eq,S14.count]
  exact Nat.cast_nonneg _

/-- The original bill covers even a nonnegative extra credit on the
surviving support. Omitted old terms could only increase the difference. -/
private theorem compare_bill (N : ℕ) (f c : ℕ × ℕ → ℝ)
    (hc : ∀ x, 0 ≤ c x) (hb : ∀ x, f x + c x ≤ 0.089 - R64A06.penalty N x) :
    bill N f + (∑ x ∈ panel N f, c x * actual N x) ≤ R64A06.bill N 0.089 := by
  have hs : panel N f ⊆ R64A06.panel N 0.089 := by
    intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,by linarith only [hp,hb x,hc x]⟩
  unfold bill R64A06.bill
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun x hx _ =>
    mul_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2.le) (actual_nonneg N x))
  exact sum_le_sum fun x _ => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (actual_nonneg N x)

theorem weighted_le_old (N : ℕ) (k : ℕ → ℝ) (hk : ∀ r, 1 ≤ k r ∧ k r ≤ 2) :
    bill N (price N 0.088745 k) ≤ R64A06.bill N 0.089 := by
  have h := compare_bill N (price N 0.088745 k) (fun _ => 0) (fun _ => le_rfl)
    (fun x => by linarith only [price_drop N 0.088745 k x (hk x.1),old_penalty N x])
  simpa only [zero_mul,sum_const_zero,add_zero] using h

def credit (N : ℕ) : ℝ :=
  ∑ x ∈ panel N (balanced N), (Base57.pay N x.2 + overshoot N x.1 x.2) * actual N x

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N :=
  sum_nonneg fun x _ => mul_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (actual_nonneg N x)

theorem balanced_gain (N : ℕ) :
    bill N (balanced N) + credit N / 2 ≤ R64A06.bill N 0.089 := by
  let c := fun x : ℕ × ℕ => (Base57.pay N x.2 + overshoot N x.1 x.2) / 2
  have hc (x : ℕ × ℕ) : 0 ≤ c x :=
    div_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (by norm_num)
  have h := compare_bill N (balanced N) c hc (fun x => by
    unfold balanced price c
    linarith only [old_penalty N x])
  unfold credit
  rw [sum_div]
  simpa only [c,div_mul_eq_mul_div] using h

/-! A rank-three complement caught by the fourth-rank bill must not
be paid in full a second time. The smaller of its two side primes is
known in the R64A07 sieve, even without identifying the anchor. -/

private theorem single_row {j : ℕ} (hp : p ∈ active N j) (hr : r ∈ start N p)
    (hq : q ∈ rest N p) (hlow : Sift.shifted ≤ V04.size N q)
    (f : ℕ × ℕ → ℝ) (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089) :
    f (r,q) ≤ row N p f := by
  by_cases h : 0 < f (r,q)
  · obtain ⟨hm,hd⟩ := hit hp hr hq hlow (hu r q h)
    have hx : (r,q) ∈ panel N f := mem_filter.mpr ⟨hm,h⟩
    unfold row
    refine le_trans ?_ (single_le_sum (f := fun x : ℕ × ℕ =>
      if Sift.modulus {x.1,x.2} ∣ N-p then f x else 0)
      (fun x hx => ite_nonneg (mem_filter.mp hx).2.le le_rfl) hx)
    exact le_of_eq (ite_eq_left hd).symm
  · exact (le_of_not_gt h).trans (row_nonneg N p f)

/-- The residual anchor is bounded using both coordinates of the rank-three row. -/
def cap (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  min 0.105 (1 - V04.size N t.1 - V04.size N t.2)

private theorem anchor_lt {s t : ℕ} (hp : p ∈ active N 3) (hr : start N p = {r})
    (ht : rest N p = {s,t}) (hst : s < t) : V04.size N r < cap N (s,t) := by
  have hs := (mem_filter.mp (R64A06.active_positive hp)).1
  have hlt := (BP01.active_data hp).1
  have h : ∑ q ∈ rest N p, V04.size N q =
      (∑ q ∈ (N-p).primeFactors, V04.size N q) - ∑ q ∈ start N p, V04.size N q :=
    sum_sdiff_eq_sub (start_subset hlt)
  rw [ht,sum_pair hst.ne,hr,sum_singleton,(BG19.clean_sizes (mem_filter.mp hs).1).2] at h
  exact lt_min (start_size (show r ∈ start N p by simp [hr])).2
    (show V04.size N r < 1 - V04.size N s - V04.size N t by
      linarith only [h,BP19.size_lt_one hs])

def rebateFull (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  max 0 (0.0992 - cap N t) + Base57.pay N t.1 +
    max 0 (0.2945 - max 0 (cap N t - 0.0992) - 3 * high N t.1) / 3

def rebateBalanced (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  max 0 (0.0992 - cap N t) + Base57.pay N t.1 +
    max 0 (0.088745 - max 0 (0.0992 - cap N t) - 1.5 * Base57.pay N t.1 -
      1.5 * max 0 (cap N t + V04.size N t.1 - 0.411)) / 3

private theorem rebates (hn : threshold ≤ N) {t : ℕ × ℕ} (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : R64A07.hit N t p) :
    rebateFull N t ≤ Candidate64.saving N p + row N p (full N) / 3 ∧
    rebateBalanced N t ≤ Candidate64.saving N p + row N p (balanced N) / 3 := by
  rcases t with ⟨s,t⟩
  obtain ⟨hp,he⟩ := R64A07.recover hn hc ht hh
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hst : s < t := (mem_filter.mp ht).2.1
  have hlow : Sift.shifted ≤ V04.size N s :=
    (V04.mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  have hcap := (anchor_lt hp hr he hst).le
  have hsave : gap N r + Base57.pay N s ≤ Candidate64.saving N p := by
    rw [Candidate64.saving,hr,sum_singleton,he,sum_pair hst.ne]
    exact add_le_add le_rfl (le_add_of_nonneg_right (le_max_left _ _))
  have hg : max 0 (0.0992 - cap N (s,t)) ≤ gap N r :=
    max_le_max le_rfl (sub_le_sub_left hcap _)
  have hr' : r ∈ start N p := by simp [hr]
  have hs : s ∈ rest N p := by simp [he]
  constructor
  · have hf := single_row hp hr' hs hlow (full N) (full_upper N)
    have hu : R64A05.premium N r ≤ max 0 (cap N (s,t) - 0.0992) :=
      max_le_max le_rfl (sub_le_sub_right hcap _)
    have hx : max 0 (0.2945 - max 0 (cap N (s,t) - 0.0992) - 3 * high N s) ≤
        row N p (full N) :=
      max_le (row_nonneg N p _) ((sub_le_sub_right (sub_le_sub_left hu 0.2945)
        (3 * high N s)).trans hf)
    unfold rebateFull
    dsimp only
    linarith only [hsave,hg,hx]
  · have hf := single_row hp hr' hs hlow (balanced N)
      (price_upper N _ le_rfl _ (fun _ => by norm_num))
    change 0.088745 - gap N r - 1.5 * Base57.pay N s -
      (3 - 1.5) * overshoot N r s ≤ row N p (balanced N) at hf
    have hu : overshoot N r s ≤ max 0 (cap N (s,t) + V04.size N s - 0.411) :=
      max_le_max le_rfl (sub_le_sub_right (add_le_add_left hcap _) _)
    have hz := row_nonneg N p (balanced N)
    unfold rebateBalanced
    dsimp only
    rcases max_choice (0:ℝ) (0.088745 - max 0 (0.0992 - cap N (s,t)) -
        1.5 * Base57.pay N s - 1.5 * max 0 (cap N (s,t) + V04.size N s - 0.411))
      with h|h <;> rw [h] <;> linarith only [hsave,hg,hu,hf,hz]

/-- All arguments of the refund are visible on the original rank-three
sieve. No new primality or rank test is used in either bill. -/
def refund (N : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ t ∈ R64A07.pairs N, w t * V04.restricted N Sift.ordinary (R64A07.window N t) (t.1*t.2)

private theorem refund_le (hn : threshold ≤ N) (w : ℕ × ℕ → ℝ) (g : ℕ → ℝ)
    (hw : ∀ {p t}, p ∈ Base57.clean N → t ∈ R64A07.pairs N → R64A07.hit N t p →
      w t ≤ g p) :
    refund N w ≤ ∑ p ∈ active N 3, g p := by
  rw [R64A07.active_eq hn,R64A07.filtered,sum_filter]
  have he : refund N w = ∑ t ∈ R64A07.pairs N,
      ∑ p ∈ Base57.clean N, if R64A07.hit N t p then w t else 0 := by
    refine sum_congr rfl fun t ht => ?_
    rw [← R64A07.row_eq hn ht,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [he,sum_comm]
  refine sum_le_sum fun p hp => ?_
  by_cases hx : ∃ t ∈ R64A07.pairs N, R64A07.hit N t p
  · rw [ite_eq_left hx]
    obtain ⟨t,ht,hh⟩ := hx
    rw [sum_eq_single_of_mem t ht,ite_eq_left hh]
    · exact hw hp ht hh
    · exact fun u hu hne => ite_eq_right fun h => hne (R64A07.unique_pair hn hp hu ht h hh)
  · rw [ite_eq_right hx]
    exact le_of_eq (sum_eq_zero fun t ht => ite_eq_right fun h => hx ⟨t,ht,h⟩)

theorem refund_nonneg (hn : threshold ≤ N) (w : ℕ × ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    0 ≤ refund N w := by
  refine sum_nonneg fun t ht => mul_nonneg (hw t) ?_
  rw [← R64A07.row_eq hn ht]
  exact Nat.cast_nonneg _

def third (N : ℕ) : ℝ :=
  0.2772 * ∑ t ∈ R64A07.pairs N,
    V04.restricted N Sift.ordinary (R64A07.window N t) (t.1*t.2)

def oldCost (N : ℕ) : ℝ :=
  third N + 0.188455 * ((active N 4).card : ℝ) + R64A06.bill N 0.089 / 3

def fullCost (N : ℕ) : ℝ :=
  third N + bill N (full N) / 3 - refund N (rebateFull N)

def balancedCost (N : ℕ) : ℝ :=
  third N + 0.188455 * ((active N 4).card : ℝ) + bill N (balanced N) / 3 -
    refund N (rebateBalanced N)

def scaledCost (N : ℕ) : ℝ :=
  third N + 0.1501664 * ((active N 4).card : ℝ) + R64A06.bill N 0.089 / 2 -
    refund N (rebateBalanced N)

def cost (N : ℕ) : ℝ := min (fullCost N) (min (balancedCost N) (scaledCost N))

theorem improvement (N : ℕ) :
    cost N + credit N / 6 + refund N (rebateBalanced N) ≤ oldCost N := by
  have h : cost N ≤ balancedCost N := (min_le_right _ _).trans (min_le_left _ _)
  unfold balancedCost at h
  unfold oldCost
  linarith only [h,balanced_gain N]

theorem cost_le_old (hn : threshold ≤ N) : cost N ≤ oldCost N := by
  have h : ∀ t, 0 ≤ rebateBalanced N t := fun _ =>
    add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (div_nonneg (le_max_left _ _) (by norm_num))
  linarith only [improvement N,credit_nonneg N,refund_nonneg hn _ h]

/-- Keep savings at both ranks before transposing the marked pairs. -/
def netCost (N : ℕ) : ℝ :=
  0.2772 * (((active N 3).card:ℝ) + ((active N 4).card:ℝ)) -
    (∑ p ∈ active N 3, Candidate64.saving N p) - ∑ p ∈ active N 4, Candidate64.saving N p

private theorem apart (N : ℕ) : Disjoint (active N 3) (active N 4) := by
  refine disjoint_left.mpr fun p h₃ h₄ => ?_
  have h := (mem_filter.mp h₃).2
  have h' := (mem_filter.mp h₄).2
  omega

private theorem positive_subset (N : ℕ) : active N 3 ∪ active N 4 ⊆ BQ19.positive N :=
  fun _ hp => (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive

private theorem joint (hn : threshold ≤ N) (f w : ℕ × ℕ → ℝ) (d : ℝ)
    (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089)
    (hc : ∀ {p r}, p ∈ active N 4 → start N p = {r} →
      3 * (d - Candidate64.saving N p) ≤ ∑ q ∈ rest N p, f (r,q))
    (hw : ∀ {p t}, p ∈ Base57.clean N → t ∈ R64A07.pairs N → R64A07.hit N t p →
      w t ≤ Candidate64.saving N p + row N p f / 3) :
    netCost N ≤ third N + (0.2772 - d) * ((active N 4).card:ℝ) + bill N f / 3 -
      refund N w := by
  have h₃ := refund_le hn w (fun p => Candidate64.saving N p + row N p f / 3) hw
  rw [sum_add_distrib,← sum_div] at h₃
  have h₄ := sum_le_sum (s := active N 4) fun p hp => by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    exact (hc hp hr).trans (row_le hp hr f hu)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h₄
  have hs : active N 3 ∪ active N 4 ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp (positive_subset N hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => row_nonneg N p f
  rw [sum_union (apart N),row_sum] at ht
  unfold netCost third
  rw [← R64A07.sieve_eq hn]
  linarith only [ht,h₃,h₄]

/-! Rescale the original bill. The anchor floor pays the only term lost
when both side slopes rise from 1 to 3/2. -/
private def scaled (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  1.5 * (0.089 - R64A06.penalty N x)

private theorem scaled_lower {x : ℕ × ℕ} (hr : x.1 ∈ J12a.band N 0) :
    price N 0.1270336 (fun _ => 1.5) x ≤ scaled N x := by
  have ha := (band_size hr).1
  unfold Sift.ordinary at ha
  have hg : gap N x.1 ≤ 0.0121678 :=
    max_le (by norm_num) (by linarith only [ha])
  unfold scaled price
  linarith only [hg,old_penalty N x]

private theorem scaled_upper (N a b : ℕ) (h : 0 < scaled N (a,b)) :
    V04.size N b < 0.311545 + 0.089 := by
  have h₁ : V04.size N b + BQ19.premium N a - 0.311545 ≤ R64A06.penalty N (a,b) :=
    le_max_right _ _
  have h₂ : 0 ≤ BQ19.premium N a := le_max_left _ _
  unfold scaled at h
  linarith only [h₁,h₂,h]

private theorem scaled_eq (N : ℕ) :
    bill N (scaled N) = 1.5 * R64A06.bill N 0.089 := by
  have he : panel N (scaled N) = R64A06.panel N 0.089 := by
    ext x
    rw [panel,R64A06.panel,mem_filter,mem_filter,scaled]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith only [h]
  rw [bill,he,R64A06.bill,mul_sum]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

private theorem balanced_le_scaled (N p : ℕ) : row N p (balanced N) ≤ row N p (scaled N) := by
  have hle (x : ℕ × ℕ) (hx : x ∈ panel N (balanced N)) : balanced N x ≤ scaled N x := by
    refine le_trans ?_ (scaled_lower (x := x)
      (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1)
    unfold balanced price
    linarith only
  have hs : panel N (balanced N) ⊆ panel N (scaled N) := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 (hle x hx)⟩
  unfold row
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ hx _ =>
    ite_nonneg (mem_filter.mp hx).2.le le_rfl)
  exact sum_le_sum fun x hx => by split <;> first | exact hle x hx | exact le_rfl

private theorem scaled_point (hp : p ∈ active N 4) (hr : start N p = {r}) :
    3 * (0.1270336 - Candidate64.saving N p) ≤ ∑ q ∈ rest N p, scaled N (r,q) := by
  have ha := (mem_filter.mp (show r ∈ start N p by simp [hr])).1
  exact (price_point _ (fun _ => 1.5) (by norm_num) hp hr).trans
    (sum_le_sum fun q _ => scaled_lower (x := (r,q)) ha)

/-- Unchanged original bill, divisor two instead of three. Even before
the rank-three refund this branch wins when B < 0.2297316 times the rank. -/
theorem scaled_bound (N : ℕ) :
    0.2772 * ((active N 4).card : ℝ) - (∑ p ∈ active N 4, Candidate64.saving N p) ≤
      0.1501664 * ((active N 4).card : ℝ) + R64A06.bill N 0.089 / 2 := by
  have h := cover N _ _ (scaled_upper N) scaled_point
  rw [scaled_eq] at h
  linarith only [h]

theorem scaled_gain (N : ℕ) :
    cost N + (0.2297316 * ((active N 4).card:ℝ) - R64A06.bill N 0.089) / 6 +
      refund N (rebateBalanced N) ≤ oldCost N := by
  have h : cost N ≤ scaledCost N := (min_le_right _ _).trans (min_le_right _ _)
  unfold scaledCost at h
  unfold oldCost
  linarith only [h]

theorem net_le_cost (hn : threshold ≤ N) : netCost N ≤ cost N := by
  apply le_min
  · have h := joint hn (full N) (rebateFull N) 0.2772 (full_upper N)
      (fun hp hr => (full_point hp hr).le) (fun hc ht hh => (rebates hn hc ht hh).1)
    simpa only [sub_self,zero_mul,add_zero,fullCost] using h
  apply le_min
  · have h := joint hn (balanced N) (rebateBalanced N) 0.088745
      (price_upper N _ le_rfl _ (fun _ => by norm_num))
      (fun hp hr => price_point _ (fun _ => 1.5) (by norm_num) hp hr)
      (fun hc ht hh => (rebates hn hc ht hh).2)
    unfold balancedCost
    linarith only [h]

  · have h := joint hn (scaled N) (rebateBalanced N) 0.1270336
      (scaled_upper N) scaled_point (fun {p t} hc ht hh => by
        linarith only [(rebates hn hc ht hh).2,balanced_le_scaled N p])
    rw [scaled_eq] at h
    unfold scaledCost
    linarith only [h]

/-- Joint numerical gain, measured using the original bill and an
explicit nonnegative credit for the balanced panel. -/
def gain (N : ℕ) : ℝ :=
  max (credit N) (0.2297316 * ((active N 4).card:ℝ) - R64A06.bill N 0.089) / 6 +
    refund N (rebateBalanced N)

theorem gain_nonneg (hn : threshold ≤ N) : 0 ≤ gain N := by
  have h : ∀ t, 0 ≤ rebateBalanced N t := fun _ =>
    add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (div_nonneg (le_max_left _ _) (by norm_num))
  exact add_nonneg (div_nonneg ((credit_nonneg N).trans (le_max_left _ _)) (by norm_num))
    (refund_nonneg hn _ h)

theorem gain_bound (N : ℕ) : cost N + gain N ≤ oldCost N := by
  unfold gain
  rw [← add_assoc]
  rcases max_choice (credit N)
    (0.2297316 * ((active N 4).card : ℝ) - R64A06.bill N 0.089) with h|h
  · rw [h]
    exact improvement N
  · rw [h]
    exact scaled_gain N

/-- A concrete rank-three discount at and below the side payment cutoff. -/
theorem low_side {t : ℕ × ℕ} (h : V04.size N t.1 ≤ 0.2945) :
    0.088745 / 3 + Base57.pay N t.1 / 2 ≤ rebateBalanced N t ∧
    0.2887 / 3 + Base57.pay N t.1 ≤ rebateFull N t := by
  have hc : cap N t ≤ 0.105 := min_le_left _ _
  have hz : 0 ≤ max 0 (0.0992 - cap N t) := le_max_left _ _
  have he : max 0 (cap N t + V04.size N t.1 - 0.411) = 0 :=
    max_eq_left (by linarith only [hc,h])
  have hp : max 0 (cap N t - 0.0992) ≤ 0.0058 :=
    max_le (by norm_num) (by linarith only [hc])
  have hh : high N t.1 = 0 := max_eq_left (sub_nonpos.mpr h)
  constructor
  · rw [rebateBalanced,he]
    linarith only [hz,le_max_right (0:ℝ) (0.088745 - max 0 (0.0992 - cap N t) -
      1.5 * Base57.pay N t.1 - 1.5 * 0)]
  · rw [rebateFull,hh]
    linarith only [hp,hz,le_max_right (0:ℝ) (0.2945 - max 0 (cap N t - 0.0992) - 3 * 0)]

/-- No hypothesis on the size of a panel. Keep tail and clipped losses. -/
theorem balance (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1633830047731650245 * H N + BP19.tailLoss N +
      BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
    0.2772 * (D b170 N : ℝ) + cost N := by
  have hs := sum_le_sum_of_subset_of_nonneg (positive_subset N)
    (fun p _ _ => Candidate64.saving_nonneg N p)
  rw [sum_union (apart N)] at hs
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have h := net_le_cost hn
  unfold netCost at h
  linarith only [h,hs,hd,BQ19.support_card hn,Candidate64.retained hn he hb]

open Filter in
/-- Unconditional eventual price inequality for each sufficiently large even N. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.1633830047731650245 * H N + BP19.tailLoss N +
      BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
      0.2772 * (D b170 N:ℝ) + cost N ∧
    cost N + gain N ≤ oldCost N ∧ 0 ≤ gain N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨balance hn he hb,gain_bound N,gain_nonneg hn⟩

/-- The only new numerical input for this counting corollary is the
estimate on the reduced cost. The preceding inequalities do not assume it. -/
theorem panel_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : cost N ≤ 0.1633820514108474245 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,balance hn he hb,BP19.tailLoss_nonneg N,
    BP19.clippedLoss_nonneg N 3,BP19.clippedLoss_nonneg N 4]

/-- Rank-four cardinality is absent from this sufficient condition. -/
theorem pure_panel_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : third N + bill N (full N) / 3 ≤
      0.1633820514108474245 * H N + refund N (rebateFull N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact panel_count hn he hb ((min_le_left _ _).trans (show fullCost N ≤ _ by
    unfold fullCost
    linarith only [h]))

#print axioms full_bound
#print axioms full_level
#print axioms over_le_pay
#print axioms weighted_bound
#print axioms weighted_le_old
#print axioms balanced_level
#print axioms balanced_gain
#print axioms scaled_bound
#print axioms net_le_cost
#print axioms cost_le_old
#print axioms gain_bound
#print axioms low_side
#print axioms main
#print axioms panel_count
#print axioms pure_panel_count
end Article169.R66A12
