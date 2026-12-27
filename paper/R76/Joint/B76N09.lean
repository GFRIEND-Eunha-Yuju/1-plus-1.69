import A76N09

/-! Lower bounds on the switched sieve majorant, not on OffDiagonal.count.
Use the actual prime rows, with their integer angular and product cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.B76N09
open Finset Filter Real A76N09
open U15 (rows row_prime)
open private Article169.A76N09.K Article169.A76N09.F Article169.A76N09.increasing
  Article169.A76N09.tangent Article169.A76N09.tail Article169.A76N09.price
  Article169.A76N09.sub from A76N09
open private Article169.BE13.strip Article169.BE13.cut Article169.BE13.cut_mem
  Article169.BE13.w Article169.BE13.x Article169.BE13.dist from Route56.E13

variable {N p r k : ℕ}

def alpha : ℝ := 349999/849999
def beta : ℝ := 0.5 - 1/10^24

private def partialRows (N : ℕ) (x : ℝ) :=
  (Article169.BE13.strip N).filter fun p ↦ z N p ≤ x

/-- Stay just below the square-root endpoint and strictly above the b170 transition. -/
def innerRows (N : ℕ) := partialRows N beta \ partialRows N alpha

private theorem prefix_mass (hn : threshold ≤ N) {x : ℝ} (hx : 0.41175 ≤ x) (hu : x ≤ 0.5) :
    x - 0.41175 - 1/10^24 ≤ (∑ p ∈ partialRows N x, Article169.BE13.w N p) ∧
    (∑ p ∈ partialRows N x, Article169.BE13.w N p) ≤ x - 0.41175 + 1/10^24 := by
  have h := Article169.BE13.dist hn (x-0.41175)
    ⟨by linarith only [hx],by linarith only [hu]⟩
  rw [← sum_filter] at h
  have e : partialRows N x = (Article169.BE13.strip N).filter
      (fun p ↦ Article169.BE13.x N p ≤ x-0.41175) := by
    ext p
    rw [partialRows,mem_filter,mem_filter,z,Article169.BE13.x,sub_le_sub_iff_right]
  rw [e]
  exact h

private theorem mass (hn : threshold ≤ N) :
    beta - alpha - 2/10^24 ≤ ∑ p ∈ innerRows N, Article169.BE13.w N p := by
  have hs : partialRows N alpha ⊆ partialRows N beta := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
      (mem_filter.mp hp).2.trans (by norm_num [alpha,beta])⟩
  rw [innerRows,sum_sdiff_eq_sub hs]
  linarith only [(prefix_mass hn (x := alpha) (by norm_num [alpha]) (by norm_num [alpha])).2,
    (prefix_mass hn (x := beta) (by norm_num [beta]) (by norm_num [beta])).1]

private theorem data (hr : r ∈ innerRows N) :
    r.Prime ∧ alpha < z N r ∧ z N r ≤ beta := by
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hr
  obtain ⟨hm,hu⟩ := mem_filter.mp hb
  exact ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp hm).1,
    lt_of_not_ge (fun h ↦ ha (mem_filter.mpr ⟨hm,h⟩)),hu⟩

private theorem log_pos_N (hn : threshold ≤ N) : 0 < log N := by
  linarith only [K15.huge hn]

private theorem cut_le (hn : threshold ≤ N) : Side75A09.cutoff N + 1 ≤ N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have h : Sector.tiny N < N := by
    apply div_lt_self hp
    exact one_lt_pow₀ (by linarith only [log_pos_N hn]) (by decide)
  have h0 : 0 ≤ Sector.tiny N := by
    have := log_pos_N hn
    unfold Sector.tiny
    positivity
  exact Nat.succ_le_of_lt ((Nat.floor_lt h0).mpr h)

theorem interior_sub (hn : threshold ≤ N) : innerRows N ⊆ main N := by
  intro r hr
  obtain ⟨pr,hl,hu⟩ := data hr
  have hp : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have h₁ := (lt_div_iff₀ (log_pos_N hn)).mp hl
  have h₂ := (div_le_iff₀ (log_pos_N hn)).mp hu
  have hsq : r^2 < N := by
    have h : (r:ℝ)^2 < N := by
      rw [← log_lt_log_iff (by positivity) hN,log_pow,Nat.cast_ofNat]
      unfold beta at h₂
      linarith only [h₂,log_pos_N hn]
    exact_mod_cast h
  have hrN : r < N := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hlog := log_le_log (show 0 < (Side75A09.cutoff N:ℝ)+1 by positivity)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ N by exact_mod_cast cut_le hn)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hrN,pr⟩,?_⟩,hsq⟩,?_⟩
  · unfold alpha at h₁
    linarith only [h₁,log_pos_N hn]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ alpha by norm_num [alpha])) h₁

local notation "K₀" => Article169.A76N09.K
local notation "F₀" => Article169.A76N09.F
local notation "w₀" => Article169.BE13.w

/-- Reverse Abel comparison. The weight deficit is placed at the right
edge. Erasing a largest ordinate uses only the cumulative upper estimate. -/
private theorem reverse_abel (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {b : ℝ} (hab : alpha ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, alpha ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    F₀ b - F₀ alpha ≤ (∑ p ∈ s, w₀ N p * K₀ (z N p)) +
      (b - alpha + 3/10^24 - ∑ p ∈ s, w₀ N p) * K₀ b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have ha : 0.4 ≤ alpha := by norm_num [alpha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,sum_empty]
      have hb0 : 0 < b := by linarith only [ha,hab]
      have hk : 0 ≤ K₀ b := by unfold Article169.A76N09.K; positivity
      linarith only [(Article169.A76N09.tangent ha hab hb).2,hk]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := hl p hp
    have hpb := hu p hp
    have ht := Article169.A76N09.tail hn s hs (by norm_num [alpha] :
      0.411764013840016 ≤ alpha) hpa (hpb.trans hb) hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h ↦ hl _ (mem_of_mem_erase h))
      (fun _ h ↦ hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (Article169.A76N09.increasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (w₀ N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ w₀ N q * K₀ (z N q)) hp]
    linarith only [hi,hm,(Article169.A76N09.tangent (ha.trans hpa) hpb hb).2]

private theorem value :
    0.656679801085671162189952 ≤ F₀ beta - F₀ alpha - 40/10^24 := by
  have h₁ : F₀ alpha = -log (500000/349999) + 1 + b170 := by
    rw [Article169.A76N09.F,← log_div (by norm_num [alpha]) (by norm_num [alpha]),
      ← log_inv,show ((500000:ℝ)/349999)⁻¹ = alpha/(1-alpha) by norm_num [alpha]]
    unfold b170 alpha
    ring
  have h₂ : F₀ 0.5 = 2 := by
    unfold Article169.A76N09.F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num,sub_self]
    norm_num
  have h₃ := (Article169.A76N09.tangent (show 0.4 ≤ beta by norm_num [beta])
    (show beta ≤ 0.5 by norm_num [beta]) le_rfl).2
  rw [show K₀ 0.5 = 8 by norm_num [Article169.A76N09.K]] at h₃
  unfold b170 at h₁
  linarith only [h₁,h₂,h₃,P05.log_floor,show beta = 0.5 - 1/10^24 from rfl]

/-- The lower bound is for a finite sum over actual primes. -/
theorem inner_cost (hn : threshold ≤ N) :
    0.656679801085671162189952 ≤ cost N (innerRows N) := by
  have hs := (interior_sub hn).trans Article169.A76N09.sub
  have h := reverse_abel hn (innerRows N) hs (show alpha ≤ beta by norm_num [alpha,beta])
    (by norm_num [beta]) (fun _ hr ↦ (data hr).2.1.le) (fun _ hr ↦ (data hr).2.2)
  have hk := Article169.A76N09.increasing (show 0.4 ≤ beta by norm_num [beta])
    (show beta ≤ 0.5 by norm_num [beta]) le_rfl
  rw [show K₀ 0.5 = 8 by norm_num [Article169.A76N09.K]] at hk
  have h0 : 0 ≤ K₀ beta := by unfold Article169.A76N09.K beta; norm_num
  unfold cost
  rw [sum_congr (s₂ := innerRows N) rfl (fun _ hp ↦ Article169.A76N09.price hn (hs hp))]
  linarith only [h,hk,value,mul_le_mul_of_nonneg_right (mass hn) h0]

theorem cost_bracket (hn : threshold ≤ N) :
    0.656679801085671162189952 ≤ cost N (main N) ∧
    cost N (main N) ≤ 0.656679801085671162203 :=
  ⟨(inner_cost hn).trans (sum_le_sum_of_subset_of_nonneg (interior_sub hn)
    (fun _ _ _ ↦ by unfold R64A08.rowCost; positivity)),combined_cost hn⟩

/-- Use the stricter of the lower cuts and require p larger than the row prime.
These are lengths before testing q and p for primality. -/
def leftEnd (N r : ℕ) := max r (Side75A09.cutoff N / r)
def lengthQ (N r : ℕ) := J15a.stop N r r - leftEnd N r
def fraction (N r : ℕ) := (lengthQ N r : ℝ) * r / N

theorem actual_interval (hr : r.Prime) (N : ℕ) :
    ((Q16.Q N r).filter fun q ↦ Side75A09.cutoff N < r*q ∧ r < N-r*q) =
      (Ioc (leftEnd N r) (J15a.stop N r r)).filter (fun q ↦ q.Prime ∧ (N-r*q).Prime) :=
  (Side75A09.row_eq hr N (Side75A09.cutoff N) r).symm

private theorem small_square (hn : threshold ≤ N) (hr : r ∈ innerRows N) :
    10^28 * (r*r) ≤ N := by
  have hp : (0:ℝ) < r := by exact_mod_cast (data hr).1.pos
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have h := (div_le_iff₀ (log_pos_N hn)).mp (data hr).2.2
  unfold beta at h
  have hu : (10:ℝ)^28 * ((r:ℝ)*r) ≤ N := by
    rw [← log_le_log_iff (by positivity) hN,log_mul (by positivity) (by positivity),
      log_mul hp.ne' hp.ne']
    linarith only [h,K15.huge hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10^28)]
  exact_mod_cast hu

private theorem small_product (hn : threshold ≤ N) :
    10^28 * Side75A09.cutoff N ≤ N := by
  have hl := log_pos_N hn
  have hL : (10:ℝ)^28 ≤ (1 + log N)^12 :=
    (show (10:ℝ)^28 ≤ 1 + log N by linarith only [K15.huge hn]).trans
      (le_self_pow₀ (by linarith only [hl]) (by decide))
  have h : (Side75A09.cutoff N:ℝ) ≤ Sector.tiny N := Nat.floor_le (by
    unfold Sector.tiny
    positivity)
  unfold Sector.tiny at h
  have hu := (le_div_iff₀ (by positivity)).mp h
  have hb := (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ)
    (Side75A09.cutoff N))).trans hu
  rw [mul_comm] at hb
  exact_mod_cast hb

private theorem stop_eq (hn : threshold ≤ N) (hr : r ∈ innerRows N) :
    J15a.stop N r r = (N-(r+1))/r := by
  have hp : (0:ℝ) < r := by exact_mod_cast (data hr).1.pos
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have h := (lt_div_iff₀ (log_pos_N hn)).mp (data hr).2.1
  unfold alpha at h
  have hpow : (N:ℝ)/r < (r:ℝ)^((500000:ℝ)/349999) := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_div hN.ne' hp.ne',log_rpow hp]
    linarith only [h]
  have hu : (((N-(r+1))/r:ℕ):ℝ) ≤ (N:ℝ)/r :=
    (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le _ _))).trans Nat.cast_div_le
  have ht := Nat.lt_ceil.mpr (hu.trans_lt hpow)
  exact min_eq_left (by omega)

theorem retained (hn : threshold ≤ N) (hr : r ∈ innerRows N) :
    1 - 1/10^24 ≤ fraction N r := by
  have hp := (data hr).1.pos
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hs := small_square hn hr
  have hc := small_product hn
  have hl : 10^28 * (leftEnd N r * r) ≤ N := by
    unfold leftEnd
    rcases max_choice r (Side75A09.cutoff N / r) with h|h
    · rw [h]; exact hs
    · rw [h]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hc
  have hup : N-(r+1) < (J15a.stop N r r+1)*r := by
    rw [stop_eq hn hr,← Nat.div_lt_iff_lt_mul hp]
    omega
  rw [Nat.add_mul,one_mul] at hup
  have hv : J15a.stop N r r * r ≤ lengthQ N r * r + leftEnd N r * r := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold lengthQ; omega)
  have hr2 := Nat.le_mul_of_pos_right r hp
  have ht : (10^24 - 1) * N ≤ 10^24 * (lengthQ N r * r) := by omega
  have ht' : ((10:ℝ)^24 - 1) * N ≤ 10^24 * ((lengthQ N r:ℝ) * r) := by
    norm_num at ht ⊢
    exact_mod_cast ht
  rw [fraction,le_div_iff₀ hN]
  linarith only [ht']

/-- Normalized row price after charging only the length in actual_interval. -/
def base (N r : ℕ) := fraction N r * R64A08.rowCost N r
def bill (N : ℕ) (k : ℕ → ℝ) := ∑ r ∈ main N, k r * base N r

private theorem base_nonneg (N r : ℕ) : 0 ≤ base N r := by
  unfold base fraction R64A08.rowCost
  positivity

theorem geometry_lower (hn : threshold ≤ N) :
    0.656679801085671162189951 ≤ ∑ r ∈ main N, base N r := by
  have h : (1-1/10^24:ℝ) * cost N (innerRows N) ≤ ∑ r ∈ main N, base N r := by
    rw [cost,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (interior_sub hn)
      (fun r _ _ ↦ base_nonneg N r))
    exact sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (retained hn hr)
      (by unfold R64A08.rowCost; positivity)
  linarith only [h,inner_cost hn]

/-- Even with free end corrections and independent levels in each row, this
    is a lower bound on the majorant coefficient, not on the sifted set. -/
theorem budget (hn : threshold ≤ N) {k t : ℕ → ℝ} {T c : ℝ}
    (hc : 0 ≤ c)
    (ht : ∀ r ∈ main N, 0 < t r ∧ t r ≤ T)
    (hk : ∀ r ∈ main N, c ≤ k r * t r) :
    c * 0.656679801085671162189951 ≤ T * bill N k := by
  refine (mul_le_mul_of_nonneg_left (geometry_lower hn) hc).trans ?_
  rw [bill,mul_sum,mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hp : 0 ≤ k r := nonneg_of_mul_nonneg_left (hc.trans (hk r hr)) (ht r hr).1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hk r hr).trans
    ((mul_le_mul_of_nonneg_left (ht r hr).2 hp).trans_eq (mul_comm _ _))) (base_nonneg N r)

theorem half_level (hn : threshold ≤ N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ main N, 0 < t r ∧ t r ≤ 0.5)
    (hk : ∀ r ∈ main N, 4 ≤ k r * t r) :
    5.253438408685369297519608 ≤ bill N k := by
  linarith only [budget hn (by norm_num) ht hk]

theorem required_level (hn : threshold ≤ N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ main N, 0 < t r) (hk : ∀ r ∈ main N, 4 ≤ k r * t r)
    (h : bill N k ≤ 5.2) :
    ∃ r ∈ main N, 0.50513830852743935553 < t r := by
  by_contra! hneg
  have hb := budget hn (by norm_num) (fun r hr ↦ ⟨ht r hr,hneg r hr⟩) hk
  linarith only [hb,h]

theorem required_numerator (hn : threshold ≤ N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ main N, 0 < t r ∧ t r ≤ 0.5) (h : bill N k ≤ 5.2) :
    ∃ r ∈ main N, k r * t r < 3.959311670164804061 := by
  by_contra! hneg
  linarith only [budget hn (by norm_num) ht hneg,h]

open Sift

/-- Exact debit of the actual A76N09.on_subset + covered certificate
    relative to 5.2 H, prior to applying its allowance. -/
def debit (N : ℕ) := multiplier * H N * cost N (main N) + H N / 10^100 +
  2 * (H N / 10^150) - 5.2 * H N

theorem debit_bounds (hn : threshold ≤ N) :
    0.05343840868536930933 * H N ≤ debit N ∧
    debit N ≤ 0.053438408685369309445 * H N := by
  have hh := P13.hpos (above hn)
  have hc := cost_bracket hn
  unfold debit multiplier
  constructor <;> linarith only [hh,mul_le_mul_of_nonneg_right hc.1 hh.le,
    mul_le_mul_of_nonneg_right hc.2 hh.le]

theorem insufficient (hn : threshold ≤ N) :
    ((Q06.diagonal N).card:ℝ) + 10.66 * (H N / log N) +
      0.05343840868536930932 * H N < debit N := by
  have hh := P13.hpos (above hn)
  have h₁ := div_le_div_of_nonneg_left hh.le (by norm_num : (0:ℝ)<10^240) (K15.huge hn)
  linarith only [hh,h₁,Q06.bound hn,(debit_bounds hn).1]

theorem certificate (hn : threshold ≤ N) (he : Even N) (hv : needed N) :
    (OffDiagonal.count N:ℝ) + allowance N (main N) ≤ 5.2 * H N + debit N := by
  unfold debit
  linarith only [covered hn,on_subset hn he hv (Subset.refl (main N))]

theorem target_of_credit : ∀ᶠ N : ℕ in atTop, Even N →
    0.053438408685369309445 * H N ≤ allowance N (main N) →
    (OffDiagonal.count N:ℝ) ≤ 5.2 * H N := by
  filter_upwards [eventually_ge_atTop threshold,available] with N hn hv he h
  linarith only [certificate hn he hv,(debit_bounds hn).2,h]

open private Article169.A76N09.interval Article169.A76N09.lower Article169.A76N09.upper
  Article169.A76N09.quote Article169.A76N09.active_sub from A76N09
open private Article169.R64A08.ends Article169.R64A08.y from R64A08
open private Article169.BQ06.bv from Route60.Q06
open private Article169.BG06.scale from Route57.G06

private theorem log_tight :
    log (500000/349999) ≤ 0.356677801085671162197398 := by
  have h := Real.sum_range_sub_log_div_le (x := 150001/849999) (by norm_num) 18
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem one_interval (hn : threshold ≤ N) :
    cost N (main N) ≤ 0.656679801085671162197423 := by
  have ha : 0 < start := by norm_num [start,b170]
  have hb : 0 < 1 - start := by norm_num [start,b170]
  have t := log_le_sub_one_of_pos
    (show 0 < (1-start)/start / (500000/349999) by positivity)
  rw [log_div (by positivity) (by norm_num),log_div hb.ne' ha.ne'] at t
  have hl : 1.343320198914328837802601 ≤ F₀ start := by
    unfold Article169.A76N09.F start b170 at *
    linarith only [t,log_tight]
  have hu : F₀ 0.5 = 2 := by
    unfold Article169.A76N09.F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num,sub_self]
    norm_num
  have h := Article169.A76N09.interval hn (main N) Article169.A76N09.sub
    (show 0.411764013840016 ≤ start by norm_num [start,b170])
    (show start ≤ 0.5 by norm_num [start,b170]) le_rfl
    (fun _ hr ↦ (Article169.A76N09.lower hn hr).le)
    (fun _ hr ↦ Article169.A76N09.upper hn (Article169.A76N09.sub hr))
  unfold cost
  linarith only [h,hl,hu]

def level : ℝ := 0.49999999999999999989999999
def factor : ℝ := 8.00000000000000001796200017

theorem tightened : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card + allowance N (main N) ≤
      5.25343840868536930937467 * H N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv
    (by norm_num [level] : level + 0.0000000000000000001 < 0.5))
  filter_upwards [eventually_ge_atTop (m^2),eventually_ge_atTop threshold] with N hN hn he
  have hm' : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
  have hs := sum_le_sum (s := main N) fun r hr ↦
    Article169.A76N09.quote hn he (Article169.A76N09.sub hr) (t := level) (k := factor)
      (by norm_num [level])
      (hm _ (Nat.cast_le.mp (hm'.trans (Article169.BG06.scale (Article169.A76N09.sub hr)))))
      (by norm_num [level,factor])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hs
  have h : pairs N (main N) + allowance N (main N) ≤
      factor * H N * cost N (main N) + H N / 10^100 := by
    refine hs.trans (add_le_add le_rfl ?_)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.R64A08.ends hn)
    intro r _ _
    unfold Article169.R64A08.y
    positivity
  have hh := P13.hpos (above hn)
  unfold factor at h
  linarith only [hh,h,covered hn,Q06.bound hn,mul_le_mul_of_nonneg_right (one_interval hn) hh.le]

/-- If the best allowed level is 0.51, an improvement confined to a tiny
    exceptional set cannot close the gap. Measure the upgraded rows in the
    same truncated geometry as the bill. -/
theorem upgraded_mass (hn : threshold ≤ N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ main N, 0 < t r ∧ t r ≤ 0.51)
    (hk : ∀ r ∈ main N, 4 ≤ k r * t r) (h : bill N k ≤ 5.2) :
    0.340669855369229271687501 ≤
      ∑ r ∈ (main N).filter (fun r ↦ 0.5 < t r), base N r := by
  have ha : 8 * (∑ r ∈ main N, base N r) ≤ bill N k +
        (8/51) * (∑ r ∈ (main N).filter (fun r ↦ 0.5 < t r), base N r) := by
    rw [bill,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r hr ↦ ?_
    have hp : 0 ≤ k r := nonneg_of_mul_nonneg_left
      (le_trans (by norm_num : (0:ℝ) ≤ 4) (hk r hr)) (ht r hr).1
    by_cases hu : 0.5 < t r
    · rw [ite_eq_left hu,← add_mul]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [hk r hr,mul_le_mul_of_nonneg_left (ht r hr).2 hp]) (base_nonneg N r)
    · rw [ite_eq_right hu,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [hk r hr,mul_le_mul_of_nonneg_left (le_of_not_gt hu) hp]) (base_nonneg N r)
  linarith only [geometry_lower hn,h,ha]

theorem count_upper : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) ≤ 5.25343840868536930937467 * H N := by
  filter_upwards [eventually_ge_atTop threshold,tightened] with N hn h he
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_right (A76N09.nonneg hn (Subset.refl (main N)))).trans (h he))

#print axioms half_level
#print axioms required_level
#print axioms required_numerator
#print axioms debit_bounds
#print axioms insufficient
#print axioms target_of_credit
#print axioms tightened
#print axioms upgraded_mass
#print axioms count_upper
end Article169.B76N09
