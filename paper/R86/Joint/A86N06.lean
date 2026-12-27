import Close85
import A85N10

/-! A quantitative test for the eighth budget and a curved boundary
estimate for the unswitched three-factor part. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A86N06
open Finset Real Sift V04
open A76N09 (main)
open A78N09 (unitCost)
open A85N06 (quote refinePrice cost)
open A81N10 (switchedMass)
open A80N10 (deficit pending expense)
open B81N19 (untouched remain)
open Close85 (eighth)
variable {N p r : ℕ}

theorem remain_nonneg (N : ℕ) : 0 ≤ remain N :=
  sum_nonneg fun _ hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2.le

/-- Cost of every switched endpoint, including duplicate allowances
and all positive deficits not touched by a switch. -/
theorem compulsory (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + A81N19.survivors N) +
      expense N + A81N10.excess N ≤ eighth N := by
  unfold eighth
  linarith only [B81N19.settlement hn he,A85N06.pool hn he]

open private Article169.A85N06.floor_price from A85N06
open private Article169.A81N10.vnn Article169.A81N10.switched from A81N10
open private Article169.A78N09.unit_nn from A78N09
open private Article169.R64A08.y from R64A08

private theorem first (hn : threshold ≤ N) (r : ℕ) :
    16 * unitCost N r ≤ A78N09.eta * unitCost N r + A78N09.loss N r := by
  have hy : 0 ≤ Article169.R64A08.y N r := by unfold Article169.R64A08.y; positivity
  have hb : 0 ≤ L17.budget N 1 * (1/(r:ℝ)) := by unfold L17.budget; positivity
  unfold A78N09.eta A78N09.loss B76N09.factor
  linarith only [Article169.A78N09.unit_nn hn r,hy,hb]

private theorem local_nn (hn : threshold ≤ N) (he : Even N) (hr : r ∈ main N) :
    0 ≤ refinePrice N r 64 0 N + switchedMass N r := by
  have hs : 0 ≤ switchedMass N r := sum_nonneg fun _ _ ↦ Article169.A81N10.vnn _ _ _
  exact add_nonneg ((show 0 ≤ A81N19.amount N r 0 N by unfold A81N19.amount; positivity).trans
    (Article169.A85N06.floor_price hn he (mem_filter.mp hr).1 64 (Nat.zero_le N) le_rfl)) hs

/-- Rows for which the recursive interval estimate, after restoring
the actual switched mass, beats a specified multiple of the unit price. -/
def cheap (N : ℕ) (k : ℝ) := (main N).filter fun r ↦
  refinePrice N r 64 0 N + switchedMass N r < k * unitCost N r
def weight (N : ℕ) (k : ℝ) := ∑ r ∈ cheap N k, unitCost N r

theorem fee_floor (hn : threshold ≤ N) (he : Even N) {k : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 16) :
    18 * (k * ((∑ r ∈ main N, unitCost N r) - weight N k)) +
      36 * (H N / 10^150) + remain N ≤ eighth N := by
  unfold eighth cost weight
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) le_rfl
  rw [← sum_sdiff_eq_sub (show cheap N k ⊆ main N from filter_subset _ _),mul_sum]
  have hu (r : ℕ) : k * unitCost N r ≤ A78N09.eta * unitCost N r + A78N09.loss N r :=
    (mul_le_mul_of_nonneg_right hk' (Article169.A78N09.unit_nn hn r)).trans (first hn r)
  refine le_trans (b := ∑ r ∈ main N \ cheap N k, quote N r) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  · intro r hr
    exact le_min (hu r) (not_lt.mp fun h ↦ (mem_sdiff.mp hr).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩))
  · intro r hr _
    exact le_min ((mul_nonneg hk (Article169.A78N09.unit_nn hn r)).trans (hu r))
      (local_nn hn he hr)

section Abel
open U15
open A76N09 (z)
open private Article169.A76N09.F Article169.A76N09.tangent from A76N09
open private Article169.BG06.large from Route57.G06
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.A76N09.K Article169.A76N09.price Article169.A76N09.increasing
  Article169.A76N09.upper from A76N09
open private Article169.B76N09.cut_le from B76N09
local notation "K₀" => Article169.A76N09.K
local notation "F₀" => Article169.A76N09.F
local notation "W₀" => Article169.BE13.w

/-- Abel summation from below. Peel the largest atom. Applying the
upper Mertens estimate to the prefix charges the missing weight only
at the right endpoint, and nowhere in the interior. -/
private theorem reverse_sum (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    F₀ b - F₀ a ≤ (∑ p ∈ s, W₀ N p * K₀ (z N p)) +
      (b - a + 11/log N - ∑ p ∈ s, W₀ N p) * K₀ b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,sum_empty]
      have hk : 0 ≤ K₀ b := by
        have hb0 : 0 < b := by linarith
        unfold Article169.A76N09.K
        positivity
      linarith only [(Article169.A76N09.tangent ha hab hb).2,
        mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 11) (log_natCast_nonneg N)) hk]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := hl p hp
    have hpb := hu p hp
    have ht := A80N19.prime_tail hn s hs ha hpa hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h ↦ hl _ (mem_of_mem_erase h))
      (fun _ h ↦ hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (Article169.A76N09.increasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (W₀ N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ W₀ N q * K₀ (z N q)) hp]
    linarith only [hi,hm,(Article169.A76N09.tangent (ha.trans hpa) hpb hb).2]

local notation "t₀" => ((349999:ℝ)/849999)
local notation "lo₀" => (t₀ + 1/10^30)
local notation "hi₀" => ((0.5:ℝ) - 1/10^30)

private theorem integral : 0.65667980108567116219739783 ≤ F₀ hi₀ - F₀ lo₀ := by
  have hlog : 0.356677801085671162197397839 ≤ log (500000/349999) := by
    have h := Real.sum_range_sub_log_div_le (x := 150001/849999) (by norm_num) 20
    norm_num [sum_range_succ] at h
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have hr : 0.656679801085671162197397839 ≤ F₀ 0.5 - F₀ t₀ := by
    unfold Article169.A76N09.F
    rw [show (1:ℝ)-0.5 = 0.5 by norm_num]
    rw [show (500000/349999:ℝ) = (1-t₀)/t₀ by norm_num,
      log_div (by norm_num) (by norm_num)] at hlog
    linarith only [hlog]
  have hl := (Article169.A76N09.tangent (show 0.4 ≤ t₀ by norm_num)
    (show t₀ ≤ lo₀ by norm_num) (by norm_num)).2
  have hu := (Article169.A76N09.tangent (show 0.4 ≤ hi₀ by norm_num)
    (show hi₀ ≤ 0.5 by norm_num) le_rfl).2
  unfold Article169.A76N09.K at hl hu
  linarith only [hr,hl,hu]

theorem units_floor (hn : threshold ≤ N) :
    0.6566798010856711621973978 * H N ≤ ∑ r ∈ main N, unitCost N r := by
  let T := Article169.BE13.cut N hi₀ \ Article169.BE13.cut N lo₀
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hh := P13.hpos (above hn)
  have hs (p : ℕ) (h : p ∈ T) : p ∈ main N ∧ lo₀ ≤ A76N09.z N p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have pr := (Nat.mem_primesLE.mp h₁).2
    rw [Article169.BE13.cut_mem pr] at h₁ h₂
    have hpp : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
    have hpn : p < N := by
      exact_mod_cast (log_lt_log_iff hpp hp).mp (by linarith only [h₁,hl])
    have hs : p^2 < N := by
      have ht : (p:ℝ)^2 < N := by
        rw [← log_lt_log_iff (by positivity) hp,log_pow,Nat.cast_ofNat]
        linarith only [h₁,hl]
      exact_mod_cast ht
    have he := log_le_log (by positivity : 0 < (Side75A09.cutoff N:ℝ)+1)
      (show (Side75A09.cutoff N:ℝ)+1 ≤ N by exact_mod_cast Article169.B76N09.cut_le hn)
    have hr : p ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hpn,pr⟩,by linarith only [h₂,hl]⟩,hs⟩
    refine ⟨mem_filter.mpr ⟨hr,?_⟩,(le_div_iff₀ hl).mpr (not_le.mp h₂).le⟩
    unfold Side75A09.edge
    linarith only [h₂,he,hl]
  have hm : hi₀-lo₀-1/10^40 ≤ ∑ p ∈ T, W₀ N p := by
    have hsub : Article169.BE13.cut N lo₀ ⊆ Article169.BE13.cut N hi₀ :=
      Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (by linarith only [hl])))
    unfold T
    rw [sum_sdiff_eq_sub hsub]
    unfold Article169.BE13.w
    simp only [← sum_div,← sub_div]
    change _ ≤ (M50.F (hi₀*log N) - M50.F (lo₀*log N)) / log N
    rw [le_div_iff₀ hl]
    linarith only [(M59.F_bounds_five (show 0 ≤ hi₀*log N by exact mul_nonneg (by norm_num) hl.le)).1,
      (M59.F_bounds_five (show 0 ≤ lo₀*log N by exact mul_nonneg (by norm_num) hl.le)).2,K15.huge hn]
  have hu (p : ℕ) (h : p ∈ T) : z N p ≤ hi₀ :=
    (div_le_iff₀ hl).mpr ((Article169.BE13.cut_mem
      (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2).mp (mem_sdiff.mp h).1)
  have ha := reverse_sum hn T (fun p h ↦ (mem_filter.mp (hs p h).1).1)
    (by norm_num : 0.4 ≤ lo₀) (by norm_num : lo₀ ≤ hi₀) (by norm_num)
    (fun p h ↦ (hs p h).2) hu
  have hl' : 11/log N ≤ 1/10^40 := by rw [div_le_iff₀ hl]; linarith only [K15.huge hn]
  have ht : 0.6566798010856711621973978 ≤ ∑ p ∈ T, W₀ N p * K₀ (z N p) := by
    have hk := mul_le_mul_of_nonneg_right
      (show hi₀-lo₀ + 11/log N - ∑ p ∈ T, W₀ N p ≤ 2/10^40 by linarith only [hm,hl'])
      (show 0 ≤ K₀ hi₀ by norm_num [Article169.A76N09.K])
    have hk' : 2/10^40 * K₀ hi₀ ≤ 1/10^38 := by norm_num [Article169.A76N09.K]
    linarith only [ha,hk,hk',integral]
  unfold unitCost
  rw [← mul_sum,mul_comm]
  refine mul_le_mul_of_nonneg_left (ht.trans ?_) hh.le
  refine le_trans (b:=∑ r ∈ T, R64A08.rowCost N r) ?_
    (sum_le_sum_of_subset_of_nonneg (fun p h ↦ (hs p h).1)
      (fun _ _ _ ↦ by unfold R64A08.rowCost; positivity))
  exact le_of_eq (sum_congr rfl fun p h ↦ (Article169.A76N09.price hn
    (mem_filter.mp (hs p h).1).1).symm)

end Abel

/-- The full Selberg alternative, even restricted to the rows where
the interval price is not better, is already too costly if too few
rows receive a discount. -/
theorem barrier (hn : threshold ≤ N) (he : Even N) :
    189.1237827126732947128505 * H N + remain N <
      eighth N + 288 * weight N 16 := by
  linarith only [fee_floor hn he (by norm_num : (0:ℝ) ≤ 16) le_rfl,units_floor hn,P13.hpos (above hn)]

theorem necessary (hn : threshold ≤ N) (he : Even N) (h : eighth N ≤ 2.35179282 * H N) :
    0.6403479 * H N < weight N 8 ∧ 0.5260246 * H N < weight N 1 := by
  constructor
  · linarith only [h,units_floor hn,fee_floor hn he (by norm_num : (0:ℝ) ≤ 8)
      (by norm_num),remain_nonneg N,P13.hpos (above hn)]
  · linarith only [h,units_floor hn,fee_floor hn he (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num),remain_nonneg N,P13.hpos (above hn)]


section Strips
open Tables
open A85N10 (cell due invoice tilt)
open Next75A03 (interval)
open private Article169.A85N10.clean Article169.A85N10.singled
  Article169.A85N10.part_debit Article169.A85N10.cap Article169.A85N10.bounds
  Article169.A85N10.invoice_hit Article169.A85N10.invoice_nn Article169.A85N10.due_bound
  Article169.A85N10.tilt_nn Article169.A85N10.pos_interval
  Article169.A85N10.rectangle Article169.A85N10.flat Article169.A85N10.half
  Article169.A85N10.quarter from A85N10
open private Article169.A76N05.moment Article169.A76N05.inv from A76N05
open private Article169.A79N10.ticket from A79N10
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
local notation "P₀" => Article169.BQ11.poly
local notation "U₀" => Article169.A85N10.invoice_nn

private def grid (a b : ℚ) (i : ℕ) := a + (b-a)*(i:ℚ)/48
private def a3 := grid 0.1345 0.14275
private def a9 := grid 0.19825 0.2015
private def top3 (i : ℕ) := 0.5 - a3 i
private def lo9 (i : ℕ) := 0.5882349 - a9 (i+1)
private def hi9 (i : ℕ) := (1 - a9 i)/2

private def mid (a b : ℚ) :=
  ((a+b)/2-a+1/10^12)/a + (b-(a+b)/2+1/10^12)/((a+b)/2)
private def quad (a b : ℚ) := mid a ((a+b)/2) + mid ((a+b)/2) b
private def integral3 (u : ℚ) :=
  18/0.10805 * (u-0.33435+1/10^12 - 0.33435 * (P₀ (u/0.33435+1)-2/10^12))
private def fee3 (i : ℕ) := 64.23 * quad (a3 i) (a3 (i+1)) * integral3 (top3 i)
private def fee9 (i : ℕ) := 100.81 * quad (a9 i) (a9 (i+1)) * (8.7169811 * quad (lo9 i) (hi9 i))

private theorem check3 : (∑ i ∈ range 48, fee3 i) ≤ 0.671135 := by decide +kernel
private theorem check9 : (∑ i ∈ range 48, fee9 i) ≤ 0.427631 := by decide +kernel

private theorem quad_cast (a b : ℚ) :
    (quad a b : ℝ) = Article169.A85N10.quarter (a:ℝ) (b:ℝ) := by
  unfold quad mid Article169.A85N10.quarter Article169.A85N10.half
  push_cast
  rfl

private theorem weighted (hn : threshold ≤ N) {u : ℚ} (hu : 0.33435 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ 0.3655) :
    (∑ s ∈ interval N 0.33435 u, tilt (size N s) * (1/(s:ℝ))) ≤ (integral3 u:ℝ) := by
  have hl : (P₀ (u/0.33435+1):ℝ) ≤ log ((u:ℝ) / 0.33435) := by
    have hh := Article169.BQ11.poly_le (show (2:ℝ) ≤ ((u/0.33435+1:ℚ):ℝ) by
      push_cast; rw [← sub_le_iff_le_add, le_div_iff₀ (by norm_num)]; linarith only [hu])
    push_cast at hh
    rw [add_sub_cancel_right] at hh
    exact hh
  have hm := Article169.A76N05.moment hn (by norm_num : (0.01:ℝ) ≤ 0.33435) hu
  have hv := Article169.A76N05.inv hn (by norm_num : (0.01:ℝ) ≤ 0.33435) hu (by linarith)
  refine le_trans (b:=18/0.10805 * ((∑ s ∈ interval N 0.33435 u,
      size N s / ((s:ℝ)-1)) - 0.33435 * ∑ s ∈ interval N 0.33435 u, 1/((s:ℝ)-1))) ?_ ?_
  · rw [mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hs
    refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (sub_pos.mpr (by exact_mod_cast pr.one_lt) : (0:ℝ) < s - 1)
      (sub_le_self _ zero_le_one)) (Article169.A85N10.tilt_nn _ h1 (h2.trans_le hu'))).trans_eq ?_
    unfold tilt
    ring
  · unfold integral3
    push_cast
    linarith only [hm,hv,hl]

private def part3 (N p i : ℕ) :=
  invoice N p (a3 i) (a3 (i+1)) 0.33435 (top3 i) 0.5 tilt
private def part9 (N p i : ℕ) :=
  invoice N p (a9 i) (a9 (i+1)) (lo9 i) (hi9 i) 0.60075 (fun _ ↦ 8.7169811)

private theorem edge3 (i : ℕ) (hi : i ∈ range 48) :
    ordinary ≤ (a3 i : ℝ) ∧ (a3 i : ℝ) ≤ a3 (i+1) ∧
    0.33435 ≤ (top3 i:ℝ) ∧ (top3 i:ℝ) ≤ 0.3655 := by
  have ht : (i:ℝ) ≤ 47 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  unfold top3 a3 grid ordinary
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht,Nat.cast_nonneg (α:=ℝ) i]

private theorem price3 (hn : threshold ≤ N) (he : Even N) (i : ℕ) (hi : i ∈ range 48) :
    (∑ p ∈ V20.survivors N, part3 N p i) ≤ (fee3 i:ℝ) * H N := by
  obtain ⟨ha,hb,hl,hu⟩ := edge3 i hi
  refine (Article169.A85N10.rectangle (v:=0.5) (C:=64.23) (d:=0.24995)
    hn he ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht h ↦ Article169.A85N10.tilt_nn t ht (h.trans_le hu))
    (weighted hn hl hu)).trans_eq ?_
  unfold fee3
  push_cast
  rw [quad_cast]
  ring

private theorem price9 (hn : threshold ≤ N) (he : Even N) (i : ℕ) (hi : i ∈ range 48) :
    (∑ p ∈ V20.survivors N, part9 N p i) ≤ (fee9 i:ℝ) * H N := by
  have ht : (i:ℝ) ≤ 47 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have hx : ordinary ≤ (a9 i:ℝ) ∧ (a9 i:ℝ) ≤ a9 (i+1) ∧
      0.25 ≤ (lo9 i:ℝ) ∧ (lo9 i:ℝ) ≤ hi9 i := by
    unfold lo9 hi9 a9 grid ordinary
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht,Nat.cast_nonneg (α:=ℝ) i]
  refine (Article169.A85N10.flat (v:=0.60075) (C:=100.81) (d:=0.1995) (K:=8.7169811)
    hn he hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans_eq ?_
  unfold fee9
  push_cast
  rw [quad_cast,quad_cast]
  ring

private theorem locate (f : ℕ → ℚ) {n : ℕ} {x : ℝ}
    (hl : (f 0:ℝ) ≤ x) (hu : x < (f n:ℝ)) :
    ∃ i ∈ range n, (f i:ℝ) ≤ x ∧ x < (f (i+1):ℝ) := by
  induction n with
  | zero => exact (hu.not_ge hl).elim
  | succ n ih =>
    rcases lt_or_ge x (f n:ℝ) with h|h
    · obtain ⟨i,hi,hl,hu⟩ := ih h
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hl,hu⟩
    exact ⟨n,mem_range.mpr (Nat.lt_succ_self _),h,hu⟩

private theorem nn3 (hn : threshold ≤ N) (p i : ℕ) (hi : i ∈ range 48) : 0 ≤ part3 N p i :=
  U₀ hn p _ _ _ (fun t ht h ↦ Article169.A85N10.tilt_nn t ht (h.trans_le (edge3 i hi).2.2.2))

private theorem nn9 (hn : threshold ≤ N) (p i : ℕ) : 0 ≤ part9 N p i :=
  U₀ hn p _ _ _ (by intros; norm_num)

private theorem single3 (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : V20.low N (N-p) = [3]) : deficit N p ≤ ∑ i ∈ range 48, part3 N p i := by
  obtain ⟨r,s,q,pr,ps,pq,hr,hs,hslo,ho,h,hl,hu,hq⟩ := Article169.A85N10.singled hn hp hi
  have hr' := Article169.A85N10.bounds (by decide : 3 < 16) (by decide) hr
  norm_num [edges,List.getD] at hr'
  have hq' : 0.5 ≤ size N q := hq.resolve_left (by intro hq; linarith only [hr'.2,ho,hl,hq])
  have hs' : size N s < 0.3655 := by linarith only [hr'.1,hq',hu]
  have hd := Article169.A85N10.part_debit hn hp hs hslo (by linarith only [hs'])
  have hc := Article169.A85N10.cap hp (show 3 ∈ V20.low N (N-p) by simp [hi])
  norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hc
  have hlt : deficit N p ≤ tilt (size N s) := by unfold tilt; linarith only [hc,hd]
  have hpos := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨i,hi,hi1,hi2⟩ := locate a3 (n:=48) (x:=size N r)
    (by norm_num [a3,grid]; linarith only [hr'.1]) (by norm_num [a3,grid]; linarith only [hr'.2])
  refine le_trans ?_ (single_le_sum (nn3 hn p) hi)
  have ht : 0.33435 ≤ size N s := by unfold tilt at hlt; linarith only [hlt,hpos]
  have ht' : size N s < (top3 i:ℝ) := by
    unfold top3
    push_cast
    linarith only [hi1,hu,hq']
  exact hlt.trans (Article169.A85N10.invoice_hit (v:=0.5) (w := tilt) hn (mem_inter.mp (Article169.A85N10.clean hn hp)).1 pr ps pq
    hi1 hi2 ht ht' (by linarith only [hu,hq']) (by linarith only [hq']) h
    (fun t ht h ↦ Article169.A85N10.tilt_nn t ht (h.trans_le (edge3 i hi).2.2.2)))

private theorem single9 (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : V20.low N (N-p) = [9]) : deficit N p ≤ ∑ i ∈ range 48, part9 N p i := by
  obtain ⟨r,s,q,pr,ps,pq,hr,hs,hslo,ho,h,hl,hu,hq⟩ := Article169.A85N10.singled hn hp hi
  have hr' := Article169.A85N10.bounds (by decide : 9 < 16) (by decide) hr
  norm_num [edges,List.getD] at hr'
  have hc := Article169.A85N10.cap hp (show 9 ∈ V20.low N (N-p) by simp [hi])
  norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hc
  have hq' : size N q < 0.411765 := by
    rcases hq with hq|hq
    · exact hq
    have hd := Article169.A85N10.part_debit hn hp hs hslo (by linarith only [hr'.1,hq,hu])
    linarith only [hd,hc,hu,hq,hr'.1,(mem_filter.mp (mem_filter.mp hp).1).2]
  have hcap : deficit N p ≤ 8.7169811 := by linarith only [hc,A78N10.debit_nonneg N p]
  obtain ⟨i,hi,hi1,hi2⟩ := locate a9 (n:=48) (x:=size N r)
    (by norm_num [a9,grid]; linarith only [hr'.1]) (by norm_num [a9,grid]; linarith only [hr'.2])
  refine le_trans ?_ (single_le_sum (f:=part9 N p) (fun j _ ↦ nn9 hn p j) hi)
  refine hcap.trans (Article169.A85N10.invoice_hit (v:=0.60075) (l:=lo9 i) (u:=hi9 i) (w:=fun _ ↦ 8.7169811) hn (mem_inter.mp (Article169.A85N10.clean hn hp)).1
    pr ps pq hi1 hi2 ?_ ?_ (by linarith only [hu,ho,hr'.2]) (by linarith only [hslo,ho]) h (by intros; norm_num))
  · unfold lo9
    push_cast
    linarith only [hl,hq',hi2]
  · unfold hi9
    push_cast
    linarith only [hu,ho,hi1]

/-- Charge the two singletons on the actual triangular region, using
a different cofactor interval in each slice of the first prime. -/
theorem charges (hn : threshold ≤ N) (he : Even N) :
    due N 1 ≤ 0.671135 * H N ∧ due N 2 ≤ 0.427631 * H N := by
  constructor
  · refine le_trans (Article169.A85N10.due_bound hn 1
      (f:=fun p ↦ ∑ i ∈ range 48, part3 N p i) ?_ (fun p ↦ sum_nonneg (nn3 hn p))) ?_
    · intro p hp hc
      apply single3 hn hp
      unfold cell at hc
      split_ifs at hc <;> first | assumption | contradiction
    rw [sum_comm]
    refine (sum_le_sum (price3 hn he)).trans ?_
    rw [← sum_mul,← Rat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by rw [← show ((0.671135:ℚ):ℝ) = 0.671135 by norm_num]; exact (Rat.cast_le (K:=ℝ)).mpr check3) (P13.hpos (above hn)).le
  · refine le_trans (Article169.A85N10.due_bound hn 2
      (f:=fun p ↦ ∑ i ∈ range 48, part9 N p i) ?_ (fun p ↦ sum_nonneg fun i _ ↦ nn9 hn p i)) ?_
    · intro p hp hc
      apply single9 hn hp
      unfold cell at hc
      split_ifs at hc <;> first | assumption | contradiction
    rw [sum_comm]
    refine (sum_le_sum (price9 hn he)).trans ?_
    rw [← sum_mul,← Rat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by rw [← show ((0.427631:ℚ):ℝ) = 0.427631 by norm_num]; exact (Rat.cast_le (K:=ℝ)).mpr check9) (P13.hpos (above hn)).le

theorem unswitched (hn : threshold ≤ N) (he : Even N) :
    remain N ≤ due N 0 + due N 3 + due N 4 + 1.098766 * H N := by
  obtain ⟨h1,h2⟩ := charges hn he
  linarith only [A85N10.remaining_eq N,h1,h2]
end Strips

section Integer
open A85N06 (localPrice)
open A81N19 (amount)
open Next75A09 (block)
open A81N10 (allowance)
open private Article169.B81N10.share_full Article169.B81N10.combined from B81N10
open private Article169.A81N10.selberg_row Article169.A81N10.pool_eq from A81N10
open private Article169.A81N19.split_count_le Article169.A81N19.splits_nonempty from A81N19
variable {a b : ℕ}

/-- Restrict the congruence cone inside each interval. In particular
an interval disjoint from the cone pays only its own endpoints.
The complementary prime test is not part of this restriction. -/
def conePart (N r a b : ℕ) :=
  (A85N05.sifted N r ∪ {(N-1)/r,N/(r+1)}).filter fun q ↦ a < r*q ∧ r*q ≤ b

def leaf (N r a b : ℕ) : ℝ :=
  min (⌊localPrice N r a b⌋₊:ℝ)
    ((conePart N r a b).card + ((A81N19.extra N a b r).card:ℝ))

def tree (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0,a,b => leaf N r a b
  | d+1,a,b => min (leaf N r a b)
      ((Icc a (max a b)).inf' (Article169.A81N19.splits_nonempty a b)
        (fun c => tree N r d a c + tree N r d c b))

private theorem leaf_bounds (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b ≤ leaf N r a b ∧ leaf N r a b ≤ localPrice N r a b := by
  have hs : block N a b r ⊆ conePart N r a b := by
    intro q hq
    obtain ⟨hq,ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨A85N05.reduce hr hq,ha,hb⟩
  have hu : amount N r a b ≤ localPrice N r a b :=
    Article169.A85N06.floor_price hn he hr 0 hab hb
  have hnn : 0 ≤ amount N r a b := by unfold amount; positivity
  unfold leaf
  refine ⟨le_min ?_ (add_le_add (Nat.cast_le.mpr (card_le_card hs)) le_rfl),
    (min_le_left _ _).trans (Nat.floor_le (hnn.trans hu))⟩
  unfold amount at hu ⊢
  rw [← Nat.cast_add] at hu ⊢
  exact Nat.cast_le.mpr (Nat.le_floor hu)

theorem tree_bounds (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b ≤ tree N r d a b ∧ tree N r d a b ≤ refinePrice N r d a b := by
  induction d generalizing a b with
  | zero => rw [tree,refinePrice]; exact leaf_bounds hn he hr hab hb
  | succ d ih =>
    rw [tree,refinePrice]
    obtain ⟨h₁,h₂⟩ := leaf_bounds hn he hr hab hb
    refine ⟨le_min h₁ ?_,min_le_min h₂ ?_⟩
    · apply Finset.le_inf'
      intro c hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp hc
      rw [max_eq_right hab] at hu
      exact (Article169.A81N19.split_count_le hl hu).trans
        (add_le_add (ih hl (hu.trans hb)).1 (ih hu hb).1)
    · apply Finset.le_inf'
      intro c hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp hc
      rw [max_eq_right hab] at hu
      exact (Finset.inf'_le _ hc).trans (add_le_add (ih hl (hu.trans hb)).2 (ih hu hb).2)

def localCap (N r : ℕ) :=
  min (A78N09.eta * unitCost N r + A78N09.loss N r - switchedMass N r)
    (tree N r 64 0 N) - (A81N19.extra N 0 N r).card

def countCap (N r : ℕ) := min ⌊localCap N r⌋₊ (A85N05.invoice N r)

theorem row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ main N) :
    (Q16.Q N r).card ≤ countCap N r ∧
    (countCap N r:ℝ) + (A81N19.extra N 0 N r).card + switchedMass N r ≤ quote N r := by
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  have eq : block N 0 N r = Q16.Q N r := by
    refine filter_true_of_mem fun q hq => ?_
    exact ⟨Nat.mul_pos (U15.row_prime hr').pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
      (mem_filter.mp hq).2.2.1.le⟩
  have hx := Article169.B81N10.combined hn he hr' 0 N
  rw [A81N19.amount,eq,Article169.B81N10.share_full hn hr',Nat.zero_div] at hx
  have hy := tree_bounds hn he hr' 64 (Nat.zero_le N) le_rfl
  rw [A81N19.amount,eq] at hy
  have hl : ((Q16.Q N r).card:ℝ) ≤ localCap N r :=
    le_sub_iff_add_le.mpr (le_min
      (le_sub_iff_add_le.mpr (hx.trans (Article169.A81N10.selberg_row hn he hr'))) hy.1)
  have hu : (countCap N r:ℝ) ≤ localCap N r :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ((Nat.cast_nonneg _).trans hl))
  refine ⟨le_min (Nat.le_floor hl) (A85N05.invoice_bounds hn he hr').1,?_⟩
  have h := le_sub_iff_add_le.mp hu
  exact le_min (le_sub_iff_add_le.mp (h.trans (min_le_left _ _)))
    (add_le_add ((h.trans (min_le_right _ _)).trans hy.2) le_rfl)

/-- Prime cost, with the switched allowance and the extra survivors removed. -/
def primeCost (N : ℕ) := 18 * (∑ r ∈ main N, (countCap N r:ℝ)) + 36 * (H N / 10^150)

theorem cost_bounds (hn : threshold ≤ N) (he : Even N) :
    18 * (OffDiagonal.count N:ℝ) ≤ primeCost N ∧
    primeCost N + 18 * A81N19.survivors N + (∑ p ∈ pending N, allowance N p) ≤ cost N := by
  have hl := sum_le_sum (s:=main N) fun _ hr ↦ (Nat.cast_le (α:=ℝ)).mpr (row hn he hr).1
  have hu := sum_le_sum (s:=main N) fun _ hr ↦ (row hn he hr).2
  rw [sum_add_distrib,sum_add_distrib] at hu
  have h := A76N09.covered hn
  unfold A76N09.pairs at h
  rw [Article169.A81N10.pool_eq]
  unfold primeCost A81N19.survivors cost
  constructor <;> linarith only [h,hl,hu]

/-- A rigorous replacement for the signed eighth cost. -/
theorem signed_le (hn : threshold ≤ N) (he : Even N) :
    primeCost N + expense N + A81N10.excess N + 18 * A81N19.survivors N ≤ eighth N := by
  unfold eighth
  linarith only [(cost_bounds hn he).2,B81N19.settlement hn he]

end Integer

section Counting
open A85N06 (gain priced rebate tightCredit high_loss)
open A80N06.Early (bandSlack)
open A78N06 (upperSaving room)
open A79N06 (rowCredit)
open A79N10 (shortCount)
open B81N10 (extraErr)
open A81N10 (allowance)
open A85N10 (due)
open private Article169.B81N10.actual from B81N10
open private Article169.A85N06.mixed_loss from A85N06
open private Article169.A78N06.log_upper from A78N06
open private Article169.B81N19.pooled from B81N19
open private Article169.A79N10.scale from A79N10
open private Article169.A80N10.balance_raw from A80N10

/-- The new signed and old high-rank prices compete for the same S.
Only the independently justified row refund is added to the maximum. -/
def increment (N : ℕ) := Close85.extra N +
  max 0 (A85N17.strengthened N - (priced N + A85N06.uplift N))

theorem increment_pos (hn : threshold ≤ N) : 0 < increment N :=
  add_pos_of_pos_of_nonneg ((A85N09.gain_pos hn).trans_le (le_max_left _ _)) (le_max_left _ _)

private theorem account (hn : threshold ≤ N) (he : Even N) :
    priced N + A85N06.uplift N + increment N + Ledger77.refund N -
      Pool76.bill N - 2 * (H N / 10^143) ≤ 18 * (D b170 N:ℝ) := by
  have ht : Budget64.S N + Ledger77.refund N + Close85.extra N -
      Pool76.bill N - 2 * (H N / 10^143) ≤ 18 * (D b170 N:ℝ) := by
    have h := A85N08.account hn
    unfold A85N08.net Close83.rowBill at h
    unfold Close85.extra
    rcases max_choice (A85N09.gain N) (A85N08.credit N) with e|e <;> rw [e]
    · exact A85N09.account hn
    · linarith only [h]
  have hs := (A85N17.compare hn he).trans_lt (A85N17.signed hn he)
  have hu : priced N + A85N06.uplift N +
      max 0 (A85N17.strengthened N - (priced N + A85N06.uplift N)) ≤ Budget64.S N := by
    rw [add_max]
    exact max_le (by simpa using A85N06.joint hn he) (by linarith only [hs])
  unfold increment
  linarith only [ht,hu]

private theorem early (hn : threshold ≤ N) (he : Even N) :
    8.06141011519719 * H N - A79N10.bill N + 18 * shortCount N +
    gain N + increment N + bandSlack N + B81N10.premium N + B81N10.spare N - B81N10.outside N +
      9.5094336 * extraErr N < 18 * (D b170 N:ℝ) := by
  have h := A80N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  unfold upperSaving rowCredit room at h
  have ht := account hn he
  unfold Pool76.bill priced at ht
  have ha := Article169.B81N10.actual hn he
  unfold Sieve76.marked at ha
  unfold gain rebate tightCredit
  linarith only [A85N06.empty hn he,ht,h,ha,high_loss hn he,Article169.A85N06.mixed_loss hn he,
    P13.hpos (above hn),Article169.A78N06.log_upper hn]

def prime (N : ℕ) := min (primeCost N) (18 * (A85N05.price * H N - A85N05.gain N))

theorem prime_bounds (hn : threshold ≤ N) (he : Even N) :
    18 * (OffDiagonal.count N:ℝ) ≤ prime N ∧
    prime N + expense N + A81N10.excess N + 18 * A81N19.survivors N ≤ eighth N := by
  exact ⟨le_min (cost_bounds hn he).1 (by unfold A85N05.price; linarith only [A85N05.off_diagonal hn he]),
    (add_le_add (add_le_add (add_le_add (min_le_left _ _) le_rfl) le_rfl) le_rfl).trans (signed_le hn he)⟩

def credits (N : ℕ) :=
  18 * shortCount N + gain N + increment N +
  A79N10.deductions N + A80N10.returned N + A80N10.otherDebit N +
  3.1698114 * B76N17.singleErr N + 6.6037733 * extraErr N

theorem credits_pos (hn : threshold ≤ N) (he : Even N) : 0 < credits N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : 0 ≤ shortCount N := by unfold shortCount; positivity
  unfold credits
  linarith only [hs,hx,hc,A85N06.gain_nonneg hn he,increment_pos hn,
    A79N10.deductions_nonneg N,A80N10.returned_nn hn,A80N10.otherDebit_nn hn]

theorem net (hn : threshold ≤ N) (he : Even N) :
    2.35185473 * H N - prime N - expense N + credits N < 18 * (D b170 N:ℝ) := by
  have ht := early hn he
  have hc := Article169.B81N19.pooled hn he
  unfold Article169.A79N10.scale at hc
  unfold bandSlack at ht
  unfold credits
  linarith only [ht,hc,Article169.A80N10.balance_raw hn,(prime_bounds hn he).1,
    Merge83.lower8 hn he,Merge83.transfer8 N,R66A10.scale hn he,P13.hpos (above hn)]

/-- The two singleton slices have been paid. The three terms remaining
here correspond to no 3/8/9, a doubleton on 3, and a doubleton on 9. -/
def balance (N : ℕ) := prime N + (∑ p ∈ pending N, allowance N p) +
  due N 0 + due N 3 + due N 4 - A81N10.excess N - credits N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    1.253026823356 * H N < balance N + 18 * ((D b170 N:ℝ) - 3439258 / 10^12 * H N) := by
  unfold balance
  linarith only [net hn he,B81N19.settlement hn he,unswitched hn he]


/-- Strict comparison after charging the same positive rows as in R85. -/
theorem improves (hn : threshold ≤ N) (he : Even N) :
    18 * shortCount N + gain N + 18 * A81N19.survivors N + A81N10.excess N -
      eighth N < credits N - prime N - expense N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold credits
  linarith only [hs,hx,(prime_bounds hn he).2,increment_pos hn,
    A79N10.deductions_nonneg N,A80N10.returned_nn hn,A80N10.otherDebit_nn hn]


end Counting
section Comparison
open private Article169.A85N10.mass_eq from A85N10
open A85N06 (localPrice)
variable {a b : ℕ}

/-- Moving the cofactor mass to the root does not weaken the joint
price, even if the optimizing cuts differ at every level. -/
theorem compare_mixed (hn : threshold ≤ N) (hr : r ∈ U15.rows N)
    (n : ℕ) (hab : a ≤ b) :
    refinePrice N r n a b + B81N19.mass N r a b ≤ A85N10.mixed N r n a b := by
  have h (a b : ℕ) : localPrice N r a b + B81N19.mass N r a b ≤ A85N10.ticket N r a b := by
    apply le_min
    · refine le_sub_iff_add_le.mp ((min_le_right _ _).trans ?_)
      exact sub_le_sub (le_trans (B81N19.stop N r 64 a b) (min_le_left _ _)) le_rfl
    · rw [Article169.A85N10.mass_eq hn hr]
      exact le_sub_iff_add_le.mp (min_le_left _ _)
  induction n generalizing a b with
  | zero => rw [refinePrice,A85N10.mixed]; exact h a b
  | succ n ih =>
    rw [refinePrice,A85N10.mixed]
    refine le_min ((add_le_add (min_le_left _ _) le_rfl).trans (h a b)) ?_
    apply Finset.le_inf'
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp hc
    rw [max_eq_right hab] at hu
    refine (add_le_add ((min_le_right _ _).trans (Finset.inf'_le _ hc)) le_rfl).trans ?_
    linarith only [ih hl,ih hu,B81N19.mass_split N r hl hu]

theorem cost_le_mixed (hn : threshold ≤ N) : cost N ≤ A85N10.cost N := by
  unfold cost A85N10.cost
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦ ?_) (by norm_num)) le_rfl
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  have h := compare_mixed (b:=N) hn hr' 64 (Nat.zero_le N)
  rw [B81N19.mass_full hn hr'] at h
  exact (min_le_right _ _).trans h

end Comparison
#print axioms remain_nonneg
#print axioms compulsory
#print axioms fee_floor
#print axioms units_floor
#print axioms barrier
#print axioms necessary
#print axioms charges
#print axioms unswitched
#print axioms tree_bounds
#print axioms row
#print axioms cost_bounds
#print axioms signed_le
#print axioms increment_pos
#print axioms prime_bounds
#print axioms credits_pos
#print axioms net
#print axioms margin
#print axioms improves
#print axioms compare_mixed
#print axioms cost_le_mixed
end Article169.A86N06
