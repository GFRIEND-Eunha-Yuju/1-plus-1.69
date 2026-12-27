import Finish64
import Article169.P05

/-! Exact integration of the off-diagonal row kernel. A finite Abel comparison
uses the Mertens discrepancy for tails and the tangent inequality for a
primitive. There is no polynomial error or quadrature mesh. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.R66A16
open Finset Real Filter Sift U15
open private Article169.BE13.strip Article169.BE13.x Article169.BE13.w
  Article169.BE13.dist Article169.BE13.strip_mem from Route56.E13
open private Article169.BN06.in_strip from Route58.N06

variable {N r : ℕ}

private def K (x : ℝ) := 1 / (x * (1 - x)^2)
private def F (x : ℝ) := log x - log (1 - x) + 1 / (1 - x)
private def z (N p : ℕ) : ℝ := log p / log N

private theorem increasing {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    K a ≤ K b := by
  have hb0 : 0 < b := by linarith only [ha,hab]
  have hb1 : 0 < 1 - b := by linarith only [hb]
  apply one_div_le_one_div_of_le (by positivity : 0 < b * (1 - b)^2)
  have h : 0 ≤ (1-b) * (2*a+b-1) + a*(b-a) :=
    add_nonneg (mul_nonneg hb1.le (by linarith only [ha,hab]))
      (mul_nonneg (by linarith only [ha]) (sub_nonneg.mpr hab))
  linarith only [mul_nonneg (sub_nonneg.mpr hab) h]

private theorem primitive {x : ℝ} (hl : 0.4 ≤ x) (hu : x ≤ 0.5) :
    HasDerivAt F (K x) x := by
  have h : 0 < x := by linarith only [hl]
  have h' : 0 < 1 - x := by linarith only [hu]
  have d := (hasDerivAt_id' x).const_sub (1:ℝ)
  have e := (((hasDerivAt_id' x).log h.ne').sub (d.log h'.ne')).add
    ((hasDerivAt_const x (1:ℝ)).div d h'.ne')
  convert e using 1
  · rfl
  unfold K
  field_simp
  ring

private theorem tangent {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    K a * (b - a) ≤ F b - F a ∧ F b - F a ≤ K b * (b - a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope F K h
    (fun t ht ↦ (primitive (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ primitive (ha.trans ht.1.le) (ht.2.le.trans hb))
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp
    ((increasing ha hx.1.le (hx.2.le.trans hb)).trans hd.le),
    (div_le_iff₀ (sub_pos.mpr h)).mp
      (hd.symm.le.trans (increasing (ha.trans hx.1.le) hx.2.le hb))⟩

private theorem w_nonneg (N r : ℕ) : 0 ≤ Article169.BE13.w N r :=
  div_nonneg (div_nonneg (log_natCast_nonneg r) (Nat.cast_nonneg _)) (log_natCast_nonneg N)

private theorem upper (hn : threshold ≤ N) (hr : r ∈ rows N) : z N r ≤ 0.5 := by
  have h := (Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)).2
  unfold Article169.BE13.x at h
  unfold z
  linarith only [h]

/-- Inclusive lower endpoint. Move the distribution query left by 10⁻²⁴, so even
an atom at the endpoint is charged. Both distribution errors are kept. -/
private theorem tail (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a : ℝ} (ha : 0.411764013840016 ≤ a) (hb : a ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) :
    ∑ p ∈ s, Article169.BE13.w N p ≤ 0.5 - a + 3/10^24 := by
  let u := a - 0.41175 - 1/10^24
  have hu : u ∈ Set.Icc (0:ℝ) 0.08825 := by
    unfold u
    constructor <;> linarith only [ha,hb]
  have h₁ := (Article169.BE13.dist hn u hu).1
  have h₂ := (Article169.BE13.dist hn 0.08825 ⟨by norm_num, le_rfl⟩).2
  have he : (∑ p ∈ Article169.BE13.strip N,
      if Article169.BE13.x N p ≤ 0.08825 then Article169.BE13.w N p else 0) =
      ∑ p ∈ Article169.BE13.strip N, Article169.BE13.w N p :=
    sum_congr rfl fun _ h ↦ ite_eq_left (Article169.BE13.strip_mem hn h).2
  rw [he] at h₂
  rw [← sum_filter] at h₁
  have h₃ := sum_filter_add_sum_filter_not (Article169.BE13.strip N)
    (fun p ↦ Article169.BE13.x N p ≤ u) (Article169.BE13.w N)
  have sub : s ⊆ (Article169.BE13.strip N).filter (fun p ↦ ¬ Article169.BE13.x N p ≤ u) := by
    intro p hp
    refine mem_filter.mpr ⟨Article169.BN06.in_strip (hs hp), ?_⟩
    have h := hl p hp
    unfold z at h
    unfold Article169.BE13.x u
    linarith only [h]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ w_nonneg N p)).trans ?_
  have hu' : u = a - 0.41175 - 1/10^24 := rfl
  linarith only [h₁,h₂,h₃,hu']

/-- Abel comparison, with the unused tail mass priced at the left endpoint.
Erase a smallest ordinate and advance the endpoint to that ordinate. -/
private theorem abel (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a : ℝ} (ha : 0.411764013840016 ≤ a) (hb : a ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) :
    (∑ p ∈ s, Article169.BE13.w N p * K (z N p)) +
      (0.5 - a + 3/10^24 - ∑ p ∈ s, Article169.BE13.w N p) * K a ≤
    F 0.5 - F a + 3/10^24 * K 0.5 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have ha' : 0.4 ≤ a := by linarith only [ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty, sum_empty]
      linarith only [(tangent ha' hb le_rfl).1, increasing ha' hb le_rfl]
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image (z N) hne
    have hpa := hl p hp
    have hpb := upper hn (hs hp)
    have ht := tail hn s hs (ha.trans hpa) hpb hmin
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      (ha.trans hpa) hpb (fun _ h ↦ hmin _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (increasing ha' hpa hpb))
    rw [← add_sum_erase s (Article169.BE13.w N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ Article169.BE13.w N q * K (z N q)) hp]
    linarith only [hi, hm, (tangent ha' hpa hpb).1]

private theorem price (hn : threshold ≤ N) (hr : r ∈ rows N) :
    R64A08.rowCost N r = Article169.BE13.w N r * K (z N r) := by
  have hx := (Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)).1
  unfold Article169.BE13.x at hx
  have hp : 0 < z N r := by unfold z; linarith only [hx]
  have he : Article169.BE13.w N r = z N r / r := by
    unfold Article169.BE13.w z
    ring
  rw [he, K, R64A08.rowCost]
  change 1 / ((r:ℝ) * (1 - z N r)^2) = _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hq : 0 < 1 - z N r := by linarith only [upper hn hr]
  field_simp

/-- Exact primitive with an explicit endpoint error for any subfamily of rows. -/
theorem integral_bound (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a : ℝ} (ha : 0.411764013840016 ≤ a) (hb : a ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ log p / log N) :
    ∑ p ∈ s, R64A08.rowCost N p ≤
      log (1-a) - log a + 2 - 1/(1-a) + 24/10^24 := by
  have ha' : 0 < a := by linarith only [ha]
  have hk : 0 ≤ K a := by unfold K; positivity
  have hm := mul_nonneg (sub_nonneg.mpr (tail hn s hs ha hb hl)) hk
  rw [sum_congr (s₂ := s) rfl (fun p hp ↦ price hn (hs hp))]
  have hf : F 0.5 = 2 := by
    unfold F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num, sub_self]
    norm_num
  have hi := abel hn s hs ha hb hl
  rw [hf, show K 0.5 = 8 by norm_num [K], F] at hi
  linarith only [hm, hi]

/-- Transfer the certified logarithm at 500000/349999 to the exact cutoff
actually used in the row filter. The linear remainder bounds log(1+h) by h. -/
private theorem endpoint {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    log (1-a) - log a + 2 - 1/(1-a) + 24/10^24 <
    35667780108567116220 / 10^20 + ((1-a)/a / (500000/349999) - 1) +
      2 - 1/(1-a) + 24/10^24 := by
  have h : 0 < 1-a := sub_pos.mpr hb
  have t := log_le_sub_one_of_pos (show 0 < (1-a)/a / (500000/349999) by positivity)
  rw [log_div (by positivity) (by norm_num), log_div h.ne' ha.ne'] at t
  linarith only [P05.log_cap, t]

/-- The original active set and the original exact kernel, for every N at the
printed threshold or above. No evenness or distribution hypothesis is needed. -/
theorem active_price (hn : threshold ≤ N) :
    ∑ p ∈ BE13.active N, R64A08.rowCost N p ≤ 0.65667980108567314405 := by
  have h := integral_bound hn (BE13.active N) (filter_subset _ _) le_rfl (by norm_num)
    (fun _ hp ↦ (lt_of_not_ge (mem_filter.mp hp).2).le)
  exact h.trans ((endpoint (a := 0.411764013840016) (by norm_num) (by norm_num)).le.trans
    (by norm_num))

/-- The part of the R64 allowance remaining after extracting an absolute saving. -/
def remainder (N : ℕ) : ℝ :=
  0.65667980108567314405 - ∑ p ∈ BE13.active N, R64A08.rowCost N p

theorem remainder_nonneg (hn : threshold ≤ N) : 0 ≤ remainder N :=
  sub_nonneg.mpr (active_price hn)

theorem unused_lower (hn : threshold ≤ N) :
    0.00000000000024585595 ≤ R64A08.unused N := by
  unfold R64A08.unused
  linarith only [active_price hn]

private theorem unused_eq (N : ℕ) :
    R64A08.unused N = 0.00000000000024585595 + remainder N := by
  unfold R64A08.unused remainder
  ring

theorem finite (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ BE13.active N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) + BQ06.credit N + (Q06.diagonal N).card +
      8 * remainder N * H N ≤ 5.2544893065466948984 * H N := by
  have h := R64A08.finite hn he hb
  rw [unused_eq] at h
  linarith only [h]

/-- Retain both R64 charges. The saved constant is removed from the unused
kernel allowance exactly once. -/
theorem eventual_charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + BQ06.credit N + (Q06.diagonal N).card +
      8 * remainder N * H N ≤ 5.2534384086853851664 * H N := by
  filter_upwards [R64A08.eventual_charged] with N h he
  specialize h he
  rw [unused_eq] at h
  linarith only [h]

theorem full_credit_bound : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.2534384086853851664 * H N ∧
    (Sector.highB N : ℝ) ≤ 5.2534384086853851664 * H N ∧
    5.2534384086853851664 * H N < 5.253438408687352014 * H N := by
  filter_upwards [eventually_ge_atTop threshold, eventual_charged] with N hn hc he
  have h := P13.hpos (above hn)
  have hb : (Sector.highB N : ℝ) ≤ (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  have hu := mul_nonneg (remainder_nonneg hn) h.le
  refine ⟨?_,?_,mul_lt_mul_of_pos_right (by norm_num) h⟩ <;>
    linarith only [hb, hc he, hu, BQ06.credit_nonneg hn,
      Nat.cast_nonneg (α := ℝ) (Q06.diagonal N).card]

/-- The residual payment needed for Pool64. The implication is conditional. -/
theorem without_off : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 32.4148487383309329952 * H N ≤ J07a.credit N + V17.saving N +
      5.3207547 * Third58.refund N +
        18 * (BQ06.credit N + (Q06.diagonal N).card + 8 * remainder N * H N) →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [eventually_ge_atTop threshold, Prefix54.eventual, eventual_charged]
    with N hn hb hc he h
  apply Pool64.count hn he hb
  unfold Sharp54.bill
  linarith only [h,hc he]

section Secondary

open private Article169.BN06.short from Route58.N06
open private Article169.BQ06.bv Article169.BQ06.weight_pos from Route60.Q06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.R64A08.quote Article169.R64A08.y Article169.R64A08.ends
  Article169.R64A08.logpos Article169.R64A08.logbounds from R64A08

/-- This is the boundary q = y of the existing R64 endpoint allowance
combined with q^b170 < r. Both exponents are unchanged. -/
def edge : ℝ := 0.99999999999999999999 * b170 / (1 + b170)

/-- Only rows where the old short interval might not cover all target pairs. -/
def longRows (N : ℕ) : Finset ℕ :=
  (BE13.active N).filter fun p ↦ edge < log p / log N

/-- The outside-pair credit is claimed only on rows where the sieve is used. -/
def longCredit (N : ℕ) : ℝ := ∑ r ∈ longRows N, BQ06.extra N r

theorem longCredit_nonneg (hn : threshold ≤ N) : 0 ≤ longCredit N := by
  refine sum_nonneg fun r hr ↦
    div_nonneg (sum_nonneg fun q _ ↦ Article169.BQ06.weight_pos N r q) ?_
  have h : r ∈ rows N := (mem_filter.mp (mem_filter.mp hr).1).1
  exact (Article169.R64A08.logpos hn h).le.trans (Article169.R64A08.logbounds hn h).2

theorem long_price (hn : threshold ≤ N) :
    ∑ p ∈ longRows N, R64A08.rowCost N p ≤ 0.65667980108567116223 := by
  have h := integral_bound hn (longRows N) ((filter_subset _ _).trans (filter_subset _ _))
    (show 0.411764013840016 ≤ edge by norm_num [edge,b170])
    (by norm_num [edge,b170]) (fun _ hp ↦ (mem_filter.mp hp).2.le)
  exact h.trans ((endpoint (a := edge) (by norm_num [edge,b170])
    (by norm_num [edge,b170])).le.trans (by norm_num [edge,b170]))

/-- All pairs in the low part of the active strip are already paid for by
one of the two small-coordinate terms of R64A08.ends. -/
private theorem covered (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hl : log r / log N ≤ edge) :
    ((Q16.Q N r).card : ℝ) ≤ Article169.R64A08.y N r := by
  have hn' := Article169.BG06.large hn
  have hN := zero_lt_one.trans hn'
  have hL := (div_le_iff₀ (log_pos hn')).mp hl
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hy : 0 < Article169.R64A08.y N r := by unfold Article169.R64A08.y; positivity
  have point (q : ℕ) (hq : q ∈ Q16.Q N r) : (q:ℝ) ≤ Article169.R64A08.y N r := by
    obtain ⟨h,_,_,_,hb⟩ := mem_filter.mp hq
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_filter.mp h).2.pos
    have ht := log_lt_log (rpow_pos_of_pos hq' _) hb
    rw [log_rpow hq'] at ht
    rw [← log_le_log_iff hq' hy, Article169.R64A08.y, log_div (by positivity) hr'.ne',
      log_rpow hN]
    unfold edge at hL
    unfold b170 at hL ht
    linarith only [hL,ht]
  have h := Article169.BN06.short (s := Q16.Q N r) (f := fun q ↦ q)
    (fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).2.pos) (fun _ _ _ _ h ↦ h) hy.le
  have e : (∑ q ∈ Q16.Q N r, if (q:ℝ) ≤ Article169.R64A08.y N r then (1:ℝ) else 0) =
      ∑ _q ∈ Q16.Q N r, (1:ℝ) := sum_congr rfl fun q h ↦ ite_eq_left (point q h)
  rw [e, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private theorem selected (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0.49 ≤ t ∧ t ≤ 0.5)
    (hb : ∀ r ∈ longRows N, BQ06.uniform (t+0.0000000000000000001) (N/r+1)) :
    (OffDiagonal.count N : ℝ) + longCredit N + (Q06.diagonal N).card ≤
      (4.000000000000000009 / t * 0.65667980108567116223 + 3/10^100) * H N := by
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp := P13.hpos (above hn)
  let k : ℝ := 4.000000000000000009 / t
  have hk : 4.000000000000000009 ≤ k * t := (div_mul_cancel₀ _ ht0.ne').symm.le
  have hrow (r : ℕ) (hr : r ∈ BE13.active N) :
      ((Q16.Q N r).card:ℝ) + (if edge < log r / log N then BQ06.extra N r else 0) ≤
        k * H N * (if edge < log r / log N then R64A08.rowCost N r else 0) +
          2 * Article169.R64A08.y N r := by
    have hr' := (mem_filter.mp hr).1
    by_cases h : edge < log r / log N
    · rw [ite_eq_left h, ite_eq_left h]
      exact Article169.R64A08.quote hn he hr' ht (hb r (mem_filter.mpr ⟨hr,h⟩)) hk
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add, add_zero]
      linarith only [covered hn hr' (le_of_not_gt h),
        Nat.cast_nonneg (α := ℝ) (Q16.Q N r).card]
  have hh := sum_le_sum hrow
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter] at hh
  have hm := mul_le_mul_of_nonneg_left (long_price hn)
    (show 0 ≤ k * H N by unfold k; positivity)
  have hs := sum_filter_add_sum_filter_not (rows N)
    (fun r : ℕ ↦ log r / log N ≤ 0.411764013840016) (fun r ↦ ((Q16.Q N r).card:ℝ))
  change (∑ r ∈ BE13.smallRows N, ((Q16.Q N r).card:ℝ)) +
    (∑ r ∈ BE13.active N, ((Q16.Q N r).card:ℝ)) = _ at hs
  rw [count_eq, Nat.cast_sum, ← hs, longCredit]
  unfold longRows at hm ⊢
  unfold k at hm hh
  linarith only [hh,hm,Article169.R64A08.ends hn,BE13.short_pairs hn,Q06.bound hn]

theorem finite_selected (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ longRows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) + longCredit N + (Q06.diagonal N).card ≤
      5.25448930654667864645 * H N := by
  have h : ∀ r ∈ longRows N, BQ06.uniform (0.4998999999999999999+0.0000000000000000001)
      (N/r+1) := by
    rw [show (0.4998999999999999999:ℝ)+0.0000000000000000001 = 0.4999 by norm_num]
    exact hb
  exact (selected hn he (t := 0.4998999999999999999) (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Use exactly R64A08's eventual BV parameter, with no new distribution input. -/
theorem eventual_selected : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + longCredit N + (Q06.diagonal N).card ≤
      5.253438408685369311762 * H N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Article169.BQ06.bv (by norm_num : (0.4999999999999999998:ℝ)+0.0000000000000000001 < 0.5))
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop (m^2)] with N hn hN he
  have hu : ∀ r ∈ longRows N, BQ06.uniform (0.4999999999999999998+0.0000000000000000001)
      (N/r+1) := by
    intro r hr
    have hs : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
    have h : r ∈ rows N := (mem_filter.mp (mem_filter.mp hr).1).1
    exact hm _ (Nat.cast_le.mp (hs.trans (Article169.BG06.scale h)))
  exact (selected hn he (t := 0.4999999999999999998) (by norm_num) hu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Compare the two accounts at the same price. Do not add overlapping credits. -/
def bestCredit (N : ℕ) : ℝ :=
  max (longCredit N)
    (BQ06.credit N + 8 * remainder N * H N - 0.000000000000015854638 * H N)

theorem bestCredit_nonneg (hn : threshold ≤ N) : 0 ≤ bestCredit N :=
  (longCredit_nonneg hn).trans (le_max_left _ _)

theorem best_charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) + bestCredit N + (Q06.diagonal N).card ≤
      5.253438408685369311762 * H N := by
  filter_upwards [eventual_charged,eventual_selected] with N h₁ h₂ he
  have hm : bestCredit N ≤ 5.253438408685369311762 * H N -
      (OffDiagonal.count N : ℝ) - (Q06.diagonal N).card := by
    apply max_le
    · linarith only [h₂ he]
    · linarith only [h₁ he]
  linarith only [hm]

/-- Unconditional bounds with the exponents of R64A08. The tiny extra
allowance in the third claim covers the low-product truncation. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.253438408685369311762 * H N ∧
    (Sector.highB N : ℝ) ≤ 5.253438408685369311762 * H N ∧
    (B b170 N : ℝ) + bestCredit N < 5.25343840868536931177 * H N ∧
    5.253438408685369311762 * H N < 5.253438408687352014 * H N := by
  filter_upwards [eventually_ge_atTop threshold, best_charged] with N hn hc he
  have h := P13.hpos (above hn)
  have hb : (Sector.highB N : ℝ) ≤ (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  refine ⟨?_,?_,?_,mul_lt_mul_of_pos_right (by norm_num) h⟩ <;>
    linarith only [hb,hc he,h,bestCredit_nonneg hn,(OffDiagonal.sandwich hn).2,
      Nat.cast_nonneg (α := ℝ) (Q06.diagonal N).card]

/-- Direct insertion in Sharp54.account, retaining the exact diagonal.
This is unconditional. Its right side still contains Top.total. -/
theorem balance : ∀ᶠ N : ℕ in atTop, Even N →
    J07a.credit N + V17.saving N + 5.3207547 * Third58.refund N +
      18 * (bestCredit N + (Q06.diagonal N).card) <
    Top.total N + 32.414786831685647611717 * H N + 18 * (D b170 N : ℝ) := by
  filter_upwards [eventually_ge_atTop threshold, Prefix54.eventual, best_charged]
    with N hn hb hc he
  linarith only [hc he,Pool64.full hn he hb,Sharp54.account hn,P13.hpos (above hn)]

/-- The explicit remaining sufficient condition. Its antecedent is open. -/
theorem count_of_payment : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 32.414848738329647611717 * H N ≤
      J07a.credit N + V17.saving N + 5.3207547 * Third58.refund N +
        18 * (bestCredit N + (Q06.diagonal N).card) →
    (3439258:ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [balance] with N hb he h
  linarith only [hb he,h]

end Secondary

section Sharpness

/- A reverse comparison locates the actual kernel sum. This is a lower
bound on a price, not on the number of representations. -/

private def upto (N : ℕ) (a : ℝ) :=
  (Article169.BE13.strip N).filter fun p ↦ Article169.BE13.x N p ≤ a - 0.41175

private theorem upto_mem {a : ℝ} :
    r ∈ upto N a ↔ r ∈ Article169.BE13.strip N ∧ z N r ≤ a := by
  rw [upto, mem_filter, Article169.BE13.x, sub_le_sub_iff_right, z]

private theorem dist' (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    a - 0.41175 - 1/10^24 ≤ ∑ p ∈ upto N a, Article169.BE13.w N p ∧
    ∑ p ∈ upto N a, Article169.BE13.w N p ≤ a - 0.41175 + 1/10^24 := by
  have h := Article169.BE13.dist hn (a - 0.41175)
    (by constructor <;> linarith only [ha,hb])
  rw [← sum_filter] at h
  exact h

private theorem interval_mass (hn : threshold ≤ N) {a b : ℝ}
    (ha : 0.41175 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    b-a-2/10^24 ≤ ∑ p ∈ upto N b \ upto N a, Article169.BE13.w N p ∧
    ∑ p ∈ upto N b \ upto N a, Article169.BE13.w N p ≤ b-a+2/10^24 := by
  have hsub : upto N a ⊆ upto N b := by
    intro p hp
    obtain ⟨h,h'⟩ := upto_mem.mp hp
    exact upto_mem.mpr ⟨h,h'.trans hab⟩
  rw [sum_sdiff_eq_sub hsub]
  have h₁ := dist' hn ha (hab.trans hb)
  have h₂ := dist' hn (ha.trans hab) hb
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

private theorem head_mass (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.41175 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    ∑ p ∈ s, Article169.BE13.w N p ≤ b-a+2/10^24 := by
  have hsub : s ⊆ upto N b \ upto N a := by
    intro p hp
    exact mem_sdiff.mpr ⟨upto_mem.mpr ⟨Article169.BN06.in_strip (hs hp), hu p hp⟩,
      fun h ↦ (hl p hp).not_ge (upto_mem.mp h).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ w_nonneg N p)).trans
    (interval_mass hn ha hab hb).2

private theorem reverse_abel (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.41175 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    F b - F a ≤ (∑ p ∈ s, Article169.BE13.w N p * K (z N p)) +
      (b-a+2/10^24 - ∑ p ∈ s, Article169.BE13.w N p) * K b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have ha' : 0.4 ≤ a := by linarith only [ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have h : 0 < b := by linarith only [ha,hab]
      have hk : 0 ≤ K b := by unfold K; positivity
      rw [sum_empty, sum_empty]
      linarith only [(tangent ha' hab hb).2, hk]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have ht := head_mass hn s hs ha hpa (hpb.trans hb) hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h ↦ hl _ (mem_of_mem_erase h))
      (fun _ h ↦ hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (increasing (ha'.trans hpa) hpb hb))
    rw [← add_sum_erase s (Article169.BE13.w N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ Article169.BE13.w N q * K (z N q)) hp]
    linarith only [hi, hm, (tangent (ha'.trans hpa) hpb hb).2]

open private Article169.BG06.large from Route57.G06

/-- Stay just inside the open square-root cutoff. This also covers odd N. -/
private theorem inner_row (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a)
    (hr : r ∈ upto N (0.5-1/10^24) \ upto N a) : r ∈ rows N ∧ a < z N r := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hr
  obtain ⟨hs,hz⟩ := upto_mem.mp h₁
  have h : a < z N r := lt_of_not_ge fun h ↦ h₂ (upto_mem.mpr ⟨hs,h⟩)
  have hp := Nat.prime_of_mem_primesLE (mem_sdiff.mp hs).1
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hp.pos
  have hN := Article169.BG06.large hn
  have hL := log_pos hN
  have hx := (lt_div_iff₀ hL).mp (ha.trans_lt h)
  have hy := (div_lt_iff₀ hL).mp (hz.trans_lt (show (0.5:ℝ)-1/10^24 < 0.5 by norm_num))
  have hr2 : r^2 < N := by
    have e : (r:ℝ)^2 < (N:ℝ) := by
      rw [← log_lt_log_iff (by positivity) (zero_lt_one.trans hN), log_pow, Nat.cast_ofNat]
      linarith only [hy]
    exact_mod_cast e
  have hlt : r < N := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hr2
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩,hx⟩,hr2⟩,h⟩

private theorem cost_floor (hn : threshold ≤ N) (s : Finset ℕ)
    {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5-1/10^24)
    (hs : ∀ p, p ∈ s ↔ p ∈ rows N ∧ a < z N p) :
    35667780108567116219 / 10^20 + 1 - (500000/349999)/((1-a)/a) +
      2 - 1/(1-a) - 40/10^24 < ∑ p ∈ s, R64A08.rowCost N p := by
  have hsub : s ⊆ rows N := fun p hp ↦ ((hs p).mp hp).1
  have hsub' : upto N (0.5-1/10^24) \ upto N a ⊆ s :=
    fun p hp ↦ (hs p).mpr (inner_row hn ha hp)
  have hm := (interval_mass hn ha hb (by norm_num)).1.trans
    (sum_le_sum_of_subset_of_nonneg hsub' (fun p _ _ ↦ w_nonneg N p))
  have hi := reverse_abel hn s hsub ha (hb.trans (by norm_num : (0.5:ℝ)-1/10^24 ≤ 0.5))
    le_rfl (fun p hp ↦ ((hs p).mp hp).2) (fun _ hp ↦ upper hn (hsub hp))
  have hf : F 0.5 = 2 := by
    unfold F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num, sub_self]
    norm_num
  rw [hf, show K 0.5 = 8 by norm_num [K], F] at hi
  rw [sum_congr (s₂ := s) rfl (fun p hp ↦ price hn (hsub hp))]
  have h : 0 < a := by linarith only [ha]
  have h' : 0 < 1-a := by linarith only [hb]
  have ht := log_le_sub_one_of_pos (show 0 < (500000/349999) / ((1-a)/a) by positivity)
  rw [log_div (by norm_num) (by positivity), log_div h'.ne' h.ne'] at ht
  linarith only [P05.log_floor,ht,hm,hi]

/-- There is less than 1.3 × 10⁻²⁰ of integration slack on the original rows. -/
theorem active_window (hn : threshold ≤ N) :
    0.656679801085673144037 < ∑ p ∈ BE13.active N, R64A08.rowCost N p ∧
    ∑ p ∈ BE13.active N, R64A08.rowCost N p ≤ 0.65667980108567314405 := by
  refine ⟨?_,active_price hn⟩
  refine lt_of_le_of_lt ?_ (cost_floor hn (BE13.active N)
    (a := 0.411764013840016) (by norm_num) (by norm_num) ?_)
  · norm_num
  · intro p
    rw [BE13.active, mem_filter, not_le, z]

/-- The same obstruction for the rows remaining after the arithmetic step. -/
theorem long_window (hn : threshold ≤ N) :
    0.656679801085671162218 < ∑ p ∈ longRows N, R64A08.rowCost N p ∧
    ∑ p ∈ longRows N, R64A08.rowCost N p ≤ 0.65667980108567116223 := by
  refine ⟨?_,long_price hn⟩
  refine lt_of_le_of_lt ?_ (cost_floor hn (longRows N)
    (a := edge) (by norm_num [edge,b170]) (by norm_num [edge,b170]) ?_)
  · norm_num [edge,b170]
  · intro p
    rw [longRows, mem_filter, BE13.active, mem_filter, not_le, z]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,
      lt_trans (by norm_num [edge,b170] : 0.411764013840016 < edge) h.2⟩,h.2⟩⟩

end Sharpness

#print axioms integral_bound
#print axioms active_window
#print axioms unused_lower
#print axioms finite
#print axioms eventual_charged
#print axioms full_credit_bound
#print axioms without_off
#print axioms long_window
#print axioms finite_selected
#print axioms eventual_selected
#print axioms best_charged
#print axioms main
#print axioms balance
#print axioms count_of_payment
end Article169.R66A16
