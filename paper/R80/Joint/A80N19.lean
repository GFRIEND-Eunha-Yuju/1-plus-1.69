import Close79

/-! Direct interval control of the prime measure on the switched rows.
Both branches retain the signed errors and sieve levels of R79. The
interval proof adapts finite Abel summation from A76N09 and the primitive
estimate of B76N09. The endpoint estimates use the prime-measure method
of A78N19 and the ramp integral and row transfer from A79N19. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A80N19
open Finset Real Filter Sift U15 A76N09 A77N09 A78N19 A79N19
open A78N09 (unitCost localCount)
open private Article169.A76N09.K Article169.A76N09.F Article169.A76N09.increasing
  Article169.A76N09.tangent Article169.A76N09.price Article169.A76N09.lower
  Article169.A76N09.upper Article169.A76N09.sub Article169.A76N09.active_sub from A76N09
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A77N09.proportions Article169.A77N09.portion_nn from A77N09
open private Article169.A78N19.cover Article169.A78N19.split_comp
  Article169.A78N19.cutoff_le Article169.A78N19.removed_nn
  Article169.A78N19.distribution_top from A78N19
open private Article169.A79N19.ends Article169.A79N19.y Article169.A79N19.local_bound
  Article169.A79N19.collect Article169.A79N19.tile Article169.A79N19.overhead
  Article169.A79N19.overhead_sum Article169.A79N19.overhead_nn Article169.A79N19.exists_pick from A79N19
open private Article169.A78N09.full Article169.A78N09.empty_start from A78N09
variable {N r a b : ℕ}
local notation "K₀" => Article169.A76N09.K
local notation "F₀" => Article169.A76N09.F
local notation "Y" => Article169.A79N19.y
local notation "κ" => A79N19.factor79

/-- One difference of Mertens sums for an arbitrary closed interval.
The left shift is one unit on the log scale, even if there is an endpoint atom. -/
theorem prime_tail (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, Article169.BE13.w N p) ≤ b-a+11/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N - 1 := by
    rw [show c = a - 1/log N from rfl,sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,K15.huge hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : s ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    have hpr := row_prime (hs hp)
    rw [Finset.mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp (hu p hp),not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp (hl p hp)])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc]

private theorem abel (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, Article169.BE13.w N p * K₀ (z N p)) +
      (b - a + 11/log N - ∑ p ∈ s, Article169.BE13.w N p) * K₀ a ≤
    F₀ b - F₀ a + 11/log N * K₀ b := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have ha' : 0.4 ≤ a := by linarith only [ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,sum_empty]
      have hL := log_pos (Article169.BG06.large hn)
      linarith only [(Article169.A76N09.tangent ha' hab hb).1,
        mul_le_mul_of_nonneg_left (Article169.A76N09.increasing ha' hab hb)
          (by positivity : 0 ≤ 11/log N)]
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image (z N) hne
    have hpa := hl p hp
    have hpb := hu p hp
    have ht := prime_tail hn s hs (ha.trans hpa) hpb hmin hu
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      (ha.trans hpa) hpb (fun _ h ↦ hmin _ (mem_of_mem_erase h))
      (fun _ h ↦ hu _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (Article169.A76N09.increasing ha' hpa (hpb.trans hb)))
    rw [← add_sum_erase s (Article169.BE13.w N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ Article169.BE13.w N q * K₀ (z N q)) hp]
    linarith only [hi,hm,(Article169.A76N09.tangent ha' hpa (hpb.trans hb)).1]

theorem interval (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    ∑ p ∈ s, R64A08.rowCost N p ≤ F₀ b - F₀ a + 88/log N := by
  have ha' : 0 < a := by linarith only [ha]
  have hk : 0 ≤ K₀ a := by unfold Article169.A76N09.K; positivity
  have hm := mul_nonneg (sub_nonneg.mpr (prime_tail hn s hs ha hab hl hu)) hk
  rw [sum_congr (s₂ := s) rfl (fun p hp ↦ Article169.A76N09.price hn (hs hp))]
  have hi := abel hn s hs ha hab hb hl hu
  have hu' := Article169.A76N09.increasing (show 0.4 ≤ b by linarith only [ha,hab]) hb le_rfl
  rw [show K₀ 0.5 = 8 by norm_num [Article169.A76N09.K]] at hu'
  have hL := log_pos (Article169.BG06.large hn)
  rw [show 88/log N = 8 * (11/log N) by ring]
  linarith only [hm,hi,mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 11/log N)]

private theorem log_tight :
    log (500000/349999) ≤ 0.3566778010856711621973978394203162797 := by
  have h := Real.sum_range_sub_log_div_le (x := 150001/849999) (by norm_num) 26
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem one_interval (hn : threshold ≤ N) :
    cost N (main N) ≤ 0.65667980108567116219739783942031628 := by
  have ha : 0 < start := by norm_num [start,b170]
  have hb : 0 < 1 - start := by norm_num [start,b170]
  have t := log_le_sub_one_of_pos
    (show 0 < (1-start)/start / (500000/349999) by positivity)
  rw [log_div (by positivity) (by norm_num),log_div hb.ne' ha.ne'] at t
  have hl : 1.3433201989143288378026021605796837202 ≤ F₀ start := by
    unfold Article169.A76N09.F start b170 at *
    linarith only [t,log_tight]
  have hu : F₀ 0.5 = 2 := by
    unfold Article169.A76N09.F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num,sub_self]
    norm_num
  have h := interval hn (main N) Article169.A76N09.sub
    (show 0.4 ≤ start by norm_num [start,b170])
    (show start ≤ 0.5 by norm_num [start,b170]) le_rfl
    (fun _ hr ↦ (Article169.A76N09.lower hn hr).le)
    (fun _ hr ↦ Article169.A76N09.upper hn (Article169.A76N09.sub hr))
  unfold A76N09.cost
  have hd : 88/log N ≤ 1/10^200 := by
    rw [div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    linarith only [K15.huge hn]
  linarith only [h,hl,hu,hd]

/-! Charge the actual sorted half-rows, retaining both original drifts.
The half-row calculation below uses the identities of A79N19.halves
and pointwise with the new interval estimate. -/
private theorem halves (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ r ∈ main N, max (left N r) (right N r)) ≤
      5.25343840868536929757918271536253090 * H N + error N := by
  have hh := P13.hpos (above hn)
  have he' : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.A79N19.ends hn)
    intro r _ _
    unfold Article169.A79N19.y
    positivity
  have hw := one_interval hn
  unfold A76N09.cost at hw
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have hrow (r : ℕ) (hr : r ∈ main N) :
      max (left N r) (right N r) ≤
      (1/2+1/10^120) * (κ * H N * R64A08.rowCost N r) + 2 * Y N r +
      worst N r + (removed N 0 (N/2) r + removed N (N/2) N r) := by
    have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hp : proportion N a b = 1/2)
        (hd : drift N r (lo a b r) b ≤ worst N r) :
        (cell N a b r).card ≤
          (1/2+1/10^120) * (κ * H N * R64A08.rowCost N r) + 2 * Y N r +
            worst N r := by
      have h := Article169.A79N19.local_bound hn he (Article169.A76N09.sub hr)
        (a := lo a b r) (max_le hab (min_le_left _ _)) hb
      have hk : proportion N (lo a b r) b ≤ 1/2 := by
        rw [← hp,proportion,proportion]
        exact div_le_div_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr (le_max_left _ _)) _)
          (Nat.cast_nonneg _)
      refine h.trans (add_le_add (add_le_add ?_ le_rfl) hd)
      exact mul_le_mul_of_nonneg_right (add_le_add hk le_rfl)
        (by unfold factor79 R64A08.rowCost; positivity)
    have hf := hs 0 (N/2) (Nat.zero_le _) hu (Article169.A77N09.proportions hn he).1
      (le_max_left _ _)
    have hg := hs (N/2) N hu le_rfl (Article169.A77N09.proportions hn he).2 (le_max_right _ _)
    unfold left right value
    exact max_le (add_le_add hf (le_add_of_nonneg_right (Article169.A78N19.removed_nn hn hr _ _)))
      (add_le_add hg (le_add_of_nonneg_left (Article169.A78N19.removed_nn hn hr _ _)))
  have ht := sum_le_sum hrow
  simp only [sum_add_distrib,← mul_sum] at ht he'
  have hl : earlyLoss N + lateLoss N ≤ H N / 10^200 := by
    refine (restoration hn).trans ?_
    have hL := log_pos (Article169.BG06.large hn)
    field_simp
    linarith only [K15.huge hn]
  unfold earlyLoss lateLoss A78N19.saving at hl
  unfold error
  unfold factor79 at ht
  linarith only [ht,he',mul_le_mul_of_nonneg_left hw hh.le,hh,hl]

/-- Pointwise at the original threshold. Each row keeps the larger of
the signed discrepancies for its two admissible intervals. -/
theorem recovered_finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + recovered N ≤
      5.25343840868536929757918271536253091 * H N + error N := by
  have hu := halves hn he
  rw [recovered,add_max]
  refine max_le ?_ ?_
  · have h : (∑ r ∈ main N, left N r) + (∑ r ∈ main N, right N r) + imbalance N =
        2 * ∑ r ∈ main N, max (left N r) (right N r) := by
      rw [imbalance,← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rcases le_total (left N r) (right N r) with hl|hl
      · rw [max_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
        ring
      · rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
        ring
    rw [split_count,← Article169.A78N19.split_comp]
    unfold earlyCount lateCount earlyLoss lateLoss front back
    unfold left right at h
    linarith only [h.trans_le (hu),Article169.A78N19.cover hn 0 (N/2),Article169.A78N19.cover hn (N/2) N,Q06.bound hn,P13.hpos (above hn)]
  have hl := sum_le_sum (s := main N) fun r _ ↦ le_max_left (left N r) (right N r)
  have hr := sum_le_sum (s := main N) fun r _ ↦ le_max_right (left N r) (right N r)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.1
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.2
  rw [Nat.cast_add] at h₁ h₂
  have hf : front N + earlyLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N 0 (N/2) r) ≤ _ at hl
    unfold front earlyLoss
    linarith only [Article169.A78N19.cover hn 0 (N/2),hl,h₁,Article169.A78N19.cutoff_le hn]
  have hb : back N + lateLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N (N/2) N r) ≤ _ at hr
    unfold back lateLoss
    linarith only [Article169.A78N19.cover hn (N/2) N,hr,h₂,Article169.A78N19.cutoff_le hn]
  have ht := max_le hf hb
  rw [max_add_add_right] at ht
  linarith only [ht,hu,split_count N,P13.hpos (above hn)]

theorem recovered_upper : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + recovered N ≤ 5.25343840868536929757918271536253092 * H N := by
  filter_upwards [eventually_ge_atTop threshold,error_eventual] with N hn he' he
  linarith only [recovered_finite hn he,he',P13.hpos (above hn)]

/-! Each node can stop with any of the three existing sieve estimates,
or split at any integral product endpoint. A leaf entirely below r²
also has the elementary bound 1. The overhead is paid for every leaf. -/
open Next75A09 (block)
local notation "OH" => Article169.A79N19.overhead

private theorem split_count_le {c : ℕ} (_ha : a ≤ c) (_hb : c ≤ b) :
    localCount N r a b ≤ localCount N r a c + localCount N r c b := by
  have hq : block N a b r ⊆ block N a c r ∪ block N c b r := by
    intro q hq
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hq
    exact mem_union.mpr ((le_or_gt (r*q) c).imp
      (fun h => mem_filter.mpr ⟨hp,hl,h⟩) (fun h => mem_filter.mpr ⟨hp,h,hu⟩))
  have hm : more N a b r ⊆ more N a c r ∪ more N c b r := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_union.mpr ((le_or_gt q (c/r)).imp
      (fun h => mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h⟩,hp⟩)
      (fun h => mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hu⟩,hp⟩))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hq).trans (card_union_le _ _))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hm).trans (card_union_le _ _))
  rw [Nat.cast_add] at h₁ h₂
  unfold localCount
  linarith only [h₁,h₂]

private theorem prefix_le_one (hr : r ∈ rows N) (hb : b ≤ r^2) :
    localCount N r a b ≤ 1 := by
  have hq : block N a b r ⊆ block N 0 (r^2) r := by
    intro q hq
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h,lt_of_le_of_lt (Nat.zero_le _) h₁,h₂.trans hb⟩
  have hm : more N a b r ⊆ more N 0 (r^2) r := by
    intro q hq
    obtain ⟨hi,h⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨lt_of_le_of_lt (Nat.div_le_div_right (Nat.zero_le a)) hl,hu.trans (Nat.div_le_div_right hb)⟩,h⟩
  exact le_trans (add_le_add (Nat.cast_le.mpr (card_le_card hq))
    (Nat.cast_le.mpr (card_le_card hm))) (Article169.A78N09.empty_start hr)

def basic (N r a b : ℕ) :=
  proportion N a b * (κ * unitCost N r) + clipped N r a b

def leaf (N r a b : ℕ) :=
  if b ≤ r^2 then min 0 (basic N r a b) else basic N r a b

private theorem leaf_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤ leaf N r a b + (OH N r + 1) := by
  have h : localCount N r a b ≤ basic N r a b + OH N r :=
    Article169.A79N19.tile hn he hr hab hb
  unfold leaf
  split_ifs with hsq
  · rw [← min_add_add_right]
    exact le_min (by linarith only [prefix_le_one (a:=a) hr hsq,Article169.A79N19.overhead_nn hn r])
      (by linarith only [h])
  · linarith only [h]

private theorem nonempty (a b : ℕ) : (Icc a (max a b)).Nonempty :=
  ⟨a,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩

def envelope (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => leaf N r a b
  | d+1, a, b => min (leaf N r a b)
      ((Icc a (max a b)).inf' (nonempty a b)
        (fun c => envelope N r d a c + envelope N r d c b))

theorem envelope_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤ envelope N r d a b + (2:ℝ)^d * (OH N r + 1) := by
  induction d generalizing a b with
  | zero => simpa only [envelope,pow_zero,one_mul] using leaf_bound hn he hr hab hb
  | succ d ih =>
    rw [envelope,← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (n:=d+1) (by norm_num : (1:ℝ) ≤ 2))
        (add_nonneg (Article169.A79N19.overhead_nn hn r) zero_le_one)
      linarith only [leaf_bound hn he hr hab hb,h]
    · apply Finset.le_inf'
      intro c hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp hc
      rw [max_eq_right hab] at hu
      rw [pow_succ]
      linarith only [split_count_le (N:=N) (r:=r) hl hu,ih hl (hu.trans hb),ih hu hb]

theorem split_at {d c : ℕ} (h₁ : a ≤ c) (h₂ : c ≤ b) :
    envelope N r (d+1) a b ≤ envelope N r d a c + envelope N r d c b := by
  rw [envelope]
  exact le_trans (min_le_right _ _) (Finset.inf'_le _
    (mem_Icc.mpr ⟨h₁,h₂.trans (le_max_right _ _)⟩))

private theorem stop_leaf (N r d a b : ℕ) : envelope N r d a b ≤ leaf N r a b := by
  cases d with
  | zero => exact le_rfl
  | succ d => rw [envelope]; exact min_le_left _ _

private theorem stop_basic (N r d a b : ℕ) : envelope N r d a b ≤ basic N r a b := by
  refine (stop_leaf _ _ _ _ _).trans ?_
  unfold leaf
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem better_pick (hn : threshold ≤ N) (hr : r ∈ rows N) (d x : ℕ) (hx : x ≤ N) :
    envelope N r (d+1) 0 N - κ * unitCost N r ≤ pick N r x := by
  have hsq := (mem_filter.mp hr).2.le
  have ha := (split_at (N:=N) (r:=r) (d:=d) (Nat.zero_le _) hx).trans
    (add_le_add (stop_basic _ _ _ _ _) (stop_basic _ _ _ _ _))
  have he : envelope N r d 0 (r^2) ≤ 0 := by
    refine (stop_leaf _ _ _ _ _).trans ?_
    simp only [leaf,le_refl,↓reduceIte]
    exact min_le_left _ _
  have hb := (split_at (N:=N) (r:=r) (d:=d) (Nat.zero_le _) hsq).trans
    (add_le_add he (stop_basic _ _ _ _ _))
  have eq (c : ℕ) (hc : c ≤ N) := congrArg (fun z : ℝ => z * (κ * unitCost N r))
    (Article169.A78N09.full hn hc)
  unfold basic at ha hb
  exact le_min (by linarith only [ha,eq x hx]) (by linarith only [hb,eq (r^2) hsq])

/-- No restriction on the location of any split. The overhead allowance at the
stated threshold suffices for 192 levels of binary subdivision in every row. -/
def net80 (N : ℕ) :=
  ∑ r ∈ main N, (envelope N r 192 0 N - κ * unitCost N r)

theorem net_le (hn : threshold ≤ N) : net80 N ≤ net79 N := by
  refine sum_le_sum fun r hr => ?_
  have hx : best79 N r ≤ N := Nat.le_of_lt_succ (mem_range.mp
    (Classical.choose_spec (Article169.A79N19.exists_pick N r)).1)
  exact better_pick hn (Article169.A76N09.sub hr) 191 (best79 N r) hx

private theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) + (more N 0 N r).card ≤
      envelope N r 192 0 N + (2:ℝ)^192 * (OH N r + 1) := by
  have h := envelope_bound hn he hr 192 (Nat.zero_le N) le_rfl
  have hz : localCount N r 0 0 = 0 := by
    have hb : block N 0 0 r = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      exact (mem_filter.mp hq).2.1.not_ge (mem_filter.mp hq).2.2
    simp [localCount,hb,more]
  rw [A78N09.glue hr (Nat.zero_le N),hz,zero_add]
  exact h

theorem optimized (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + A78N09.credit N ≤
      5.25343840868536929757918271536253091 * H N + net80 N := by
  have hh := P13.hpos (above hn)
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hs := sum_le_sum (s:=main N) fun r hr => row_bound hn he (Article169.A76N09.sub hr)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  have ht : (∑ r ∈ main N, unitCost N r) ≤
      0.65667980108567116219739783942031628 * H N := by
    rw [show (∑ r ∈ main N, unitCost N r) = H N * A76N09.cost N (main N) by
      rw [A76N09.cost,mul_sum]; rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right (one_interval hn) hh.le
  have hu := covered hn
  unfold pairs at hu
  rw [net80,sum_sub_distrib,← mul_sum,A78N09.credit]
  unfold factor79
  linarith only [hs,hu,Article169.A79N19.overhead_sum hn,hcard,hh,ht]

def offGain80 (N : ℕ) :=
  max (A78N09.credit N - net80 N) (recovered N - error N)

theorem retain (hn : threshold ≤ N) (he : Even N) : Window79.offGain N ≤ offGain80 N := by
  have hg := Article169.A79N19.collect hn he (late_finite hn) (full_finite hn)
    (by norm_num) (by norm_num)
  rw [show (2:ℝ)*1.5846 = 3.1692 by norm_num] at hg
  exact max_le_max (sub_le_sub_left (net_le hn) _) (sub_le_sub hg le_rfl)

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + offGain80 N ≤
      5.25343840868536929757918271536253091 * H N := by
  rw [offGain80,add_max]
  exact max_le (by linarith only [optimized hn he]) (by linarith only [recovered_finite hn he])

theorem same_fees (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + Window79.offGain N ≤
      5.25343840868536929757918271536253091 * H N :=
  (add_le_add le_rfl (retain hn he)).trans (off_diagonal hn he)

open Charge55 Window79 Window78
open A79N16 (orient)

/-- All terms outside the off-diagonal bound are in the Window79 convention.
Use retain to recover the original net credit verbatim. -/
theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399242081728463746909 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N + Window79.extra N +
      Window79.pairGain N + offGain80 N < (Article169.D b170 N:ℝ) := by
  linarith only [Window79.combined hn he,off_diagonal hn he]

/-! A short certificate for the partition bound. One can exhibit any
interior interval in each row. Its excess over the cheaper of the earlier
linear estimate and Selberg is recovered on top of the empty prefix. -/
def excess (N r a b : ℕ) :=
  max 0 (drift N r a b - (A78N09.capped N r a b +
    proportion N a b * ((B76N09.factor - κ) * unitCost N r)))

private theorem identity (N r a b : ℕ) :
    basic N r a b + excess N r a b =
      proportion N a b * (κ * unitCost N r) + drift N r a b := by
  unfold basic clipped excess
  generalize drift N r a b = x
  generalize A78N09.capped N r a b + proportion N a b * ((B76N09.factor - κ) * unitCost N r) = y
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem interval_credit (hn : threshold ≤ N) (hr : r ∈ rows N)
    (h₁ : r^2 ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ N) (d : ℕ) :
    envelope N r (d+2) 0 N - κ * unitCost N r +
      κ * (proportion N 0 (r^2) * unitCost N r) + excess N r a b ≤ drift N r (r^2) N := by
  have he : envelope N r d 0 (r^2) ≤ 0 := by
    refine (stop_leaf _ _ _ _ _).trans ?_
    simp only [leaf,le_refl,↓reduceIte]
    exact min_le_left _ _
  have hA := (split_at (N:=N) (r:=r) (d:=d) (Nat.zero_le _) h₁).trans
    (add_le_add he (stop_basic _ _ _ _ _))
  have hB := (split_at (N:=N) (r:=r) (d:=d) h₂ h₃).trans
    (add_le_add (stop_basic _ _ _ _ _) (stop_basic _ _ _ _ _))
  have h := (split_at (N:=N) (r:=r) (d:=d+1) (Nat.zero_le _) (h₂.trans h₃)).trans
    (add_le_add hA hB)
  have hd : drift N r (r^2) a + drift N r a b + drift N r b N = drift N r (r^2) N := by
    rw [drift_eq hn hr h₁ (h₂.trans h₃),drift_eq hn hr h₂ h₃,
      drift_eq hn hr h₃ le_rfl,drift_eq hn hr (h₁.trans (h₂.trans h₃)) le_rfl]
    ring
  have hp : proportion N 0 (r^2) + proportion N (r^2) a +
      proportion N a b + proportion N b N = 1 := by
    refine Eq.trans ?_ (Article169.A78N09.full hn h₃)
    unfold proportion
    ring
  have hp' := congrArg (fun z : ℝ => z * (κ * unitCost N r)) hp
  have hn₁ : 0 ≤ excess N r (r^2) a := le_max_left _ _
  have hn₂ : 0 ≤ excess N r b N := le_max_left _ _
  linarith only [h,hd,hp',hn₁,hn₂,identity N r (r^2) a,identity N r a b,identity N r b N]

/-! The full endpoint refund. Integrate theta up to a free endpoint B.
To reach 32, use a band extending to (1 - 10⁻²⁴)√N and account for
the exact normalization of the restored intervals in A78N19. -/
open private Article169.BG13.top Article169.BG13.top_sq Article169.BG13.scale from Route57.G13
open private Article169.A78N19.edge_le Article169.A78N19.both_eq from A78N19
open private Article169.BQ06.bv from Route60.Q06
local notation "X₀" => Article169.BG13.top
private def height (N : ℕ) := (1-1/10^24) * X₀ N
private def upperRows (N : ℕ) :=
  (⌊height N⌋₊).primesLE \ (⌊height N / 10^24⌋₊).primesLE
private theorem height_large (hn : threshold ≤ N) : 10^180 ≤ height N := by
  unfold height Article169.BG13.top
  linarith only [add_one_le_exp (0.5*log N),K15.huge hn]
private theorem height_sq (hn : threshold ≤ N) : height N ^ 2 = (1-1/10^24)^2 * (N:ℝ) := by
  rw [height,mul_pow,Article169.BG13.top_sq hn]
private theorem spec (hn : threshold ≤ N) (hr : r ∈ upperRows N) :
    r ∈ main N ∧ (r:ℝ) ≤ height N ∧ 10^80 ≤ (r:ℝ) ∧
      (0.5-1/10^28) * log N ≤ log r ∧ log r ≤ 0.5 * log N := by
  have hl := K15.huge hn
  have hu := height_large hn
  have hp := Article169.BG06.large hn
  have hp' := zero_lt_one.trans hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  have pr := Nat.prime_of_mem_primesLE ha
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have htop : 0 < height N := by linarith only [hu]
  have hi : (r:ℝ) ≤ height N := (Nat.le_floor_iff htop.le).mp (Nat.le_of_mem_primesLE ha)
  have hj : height N / 10^24 < r := lt_of_not_ge fun h ↦
    hb (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,pr⟩)
  have hlo : X₀ N ≤ 10^25 * (r:ℝ) := by unfold height at hj; linarith only [hj,hr0]
  have hlog := log_le_log (exp_pos _) hlo
  rw [log_exp,log_mul (by positivity) hr0.ne',log_pow,Nat.cast_ofNat] at hlog
  have ha' : (0.5-1/10^28) * log N ≤ log r := by
    linarith only [hlog,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hs := pow_le_pow_left₀ hr0.le hi 2
  rw [height_sq hn] at hs
  have hsq : r^2 < N := by exact_mod_cast (show (r:ℝ)^2 < N by linarith only [hs,hp'])
  have hrN := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hhi : (r:ℝ) ≤ X₀ N := by unfold height at hi; linarith only [hi,hr0]
  have he := log_le_log hr0 hhi
  rw [Article169.BG13.top,log_exp] at he
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hrN,pr⟩,by linarith only [ha',hl]⟩,hsq⟩,
    by linarith only [ha',hl,Article169.A78N19.edge_le hn]⟩,hi,by linarith only [hj,hu],ha',he⟩

local notation "T" => height
local notation "Band" => upperRows
private theorem top_row (hn : threshold ≤ N) (hr : r ∈ Band N) :
    64.0000000000000001 * (H N / log N) / N * (log r * r) ≤
      removed N 0 (N/2) r + removed N (N/2) N r := by
  obtain ⟨hm,_,hx,hnear,hu⟩ := spec hn hr
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp : (0:ℝ) < r := by linarith only [hx]
  have hn' := zero_lt_one.trans (Article169.BG06.large hn)
  have hz := (le_div_iff₀ hL).mpr hnear
  have hc : 32.00000000000000006 * H N / (r:ℝ) ≤ A78N19.cap N r := by
    have hz' := (div_le_iff₀ hL).mpr hu
    have h0 : 0 < 1 - log r / log N := by linarith only [hz']
    have hb := pow_le_pow_left₀ h0.le
      (show 1-log r/log N ≤ (0.5+1/10^28) by linarith only [hz]) 2
    rw [A78N19.cap,R64A08.rowCost,← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity)]
    have h : 32.00000000000000006 * (1 - log r / log N)^2 ≤ B76N09.factor := by
      unfold B76N09.factor
      linarith only [hb]
    convert mul_le_mul_of_nonneg_right h (mul_pos hh hp).le using 1 <;> ring
  have hsq : (1-1/10^28) * (r:ℝ)^2 ≤ (↑(r*r-1:ℕ):ℝ) := by
    have hr' : 0 < r := Nat.cast_pos.mp hp
    rw [Nat.cast_sub (Nat.mul_pos hr' hr'),Nat.cast_mul,Nat.cast_one,← sq]
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  rw [Article169.A78N19.both_eq hm]
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right hsq hn'.le) hc
    (by positivity) (by positivity))
  field_simp
  linarith only [hu,hL]

private theorem full_layer (hn : threshold ≤ N) {B : ℝ}
    (hb : T N/10^24 < B) (_hx : B ≤ T N) :
    (64.0000000000000001 * (H N / log N) / N) * moment (T N) (T N/10^24) B ≤
      earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [height_large hn]
  have hh := P13.hpos (above hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hsub : Band N ⊆ main N := fun _ h => (spec hn h).1
  rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun r h _ => add_nonneg (Article169.A78N19.removed_nn hn h _ _)
      (Article169.A78N19.removed_nn hn h _ _)))
  refine le_trans ?_ (sum_le_sum fun r h => top_row hn h)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub' : Band N ⊆ (⌊T N⌋₊).primesLE := sdiff_subset
  rw [moment,← sum_subset hsub' (f:=fun r : ℕ => log r * ramp (T N/10^24) B r) ?_]
  · refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _)
    exact le_trans (min_le_right _ _) (max_le (Nat.cast_nonneg _) (sub_le_self _ (by positivity)))
  · intro r hr h
    have hr' : r ∈ (⌊T N/10^24⌋₊).primesLE :=
      Classical.byContradiction fun h' => h (mem_sdiff.mpr ⟨hr,h'⟩)
    have hu := (Nat.le_floor_iff (by positivity : 0 ≤ T N/10^24)).mp (Nat.le_of_mem_primesLE hr')
    rw [ramp,max_eq_left (sub_nonpos.mpr hu),min_eq_right (sub_nonneg.mpr hb.le),mul_zero]

/-- Combine a pointwise lower bound at the endpoint and an affine
upper bound on theta on the band. -/
private theorem lower_transfer (hn : threshold ≤ N) {B C E D k : ℝ}
    (h₁ : T N/10^24 < B) (h₂ : B ≤ T N)
    (hl : D ≤ Chebyshev.theta (T N))
    (hu : ∀ u : ℝ, T N/10^24 ≤ u → u ≤ B → Chebyshev.theta u ≤ C*u+E)
    (hc : k * (N:ℝ) ≤ 64.0000000000000001 * ((B-T N/10^24) *
      (D-C*(B+T N/10^24)/2-E))) :
    k * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [height_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have h := layer (by positivity) h₁ h₂ hl hu
  refine le_trans ?_ (full_layer hn h₁ h₂)
  generalize moment (T N) (T N/10^24) B = m at h ⊢
  field_simp
  linarith only [hc,h]

theorem total_finite (hn : threshold ≤ N) :
    26.15934533887138 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have ht : 0 < T N := by linarith only [height_large hn]
  have ha := Article169.BG13.scale (by linarith only [height_large hn] : 10^60 ≤ T N)
  have h₁ : T N/10^24 < 0.87122553*T N := by linarith only [ht]
  have h₂ : 0.87122553*T N ≤ T N := by linarith only [ht]
  refine lower_transfer hn h₁ h₂ ha.1
    (fun u hu hu' => ha.2 u ((by positivity : 0 ≤ T N/10^24).trans hu) (hu'.trans h₂)) ?_
  linarith only [height_sq hn,Nat.cast_nonneg (α:=ℝ) N]
private def Accurate (X : ℝ) : Prop :=
  (1-1/10^23) * X ≤ Chebyshev.theta X ∧
  ∀ u : ℝ, 0 ≤ u → u ≤ X → Chebyshev.theta u ≤ u + X/10^25

private theorem accurate {X : ℝ} (hx : 10^180 ≤ X) (hd : BQ06.uniform 0 ⌊X⌋₊) :
    Accurate X := by
  have hx1 : 1 ≤ X := by linarith only [hx]
  have h0 := zero_lt_one.trans_le hx1
  have hfloor := Nat.floor_le h0.le
  have hlo := Nat.lt_floor_add_one X
  have hm : 10^9 ≤ (⌊X⌋₊:ℝ) := by linarith only [hlo,hx]
  have hu : (⌊X⌋₊:ℝ) / (1 + log ⌊X⌋₊)^135 ≤ X/10^25 := by
    have he := log_le_log (by norm_num : (0:ℝ) < 10^9) hm
    rw [log_pow,Nat.cast_ofNat] at he
    have h₂ := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤10)
    have h3 : (2:ℝ) ≤ 1 + log ⌊X⌋₊ := by linarith only [he,h₂,log_two_gt_d9]
    have hx' := (show (10:ℝ)^25 ≤ 2^135 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h3 135)
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hx').trans
      (div_le_div_of_nonneg_right hfloor (by norm_num))
  have est (u : ℝ) (hu' : u ≤ X) :
      |Chebyshev.psi u - (⌊u⌋₊:ℝ)| ≤ X/10^25 := by
    have h := (hd (fun _ ↦ 1) (fun d ↦ Nat.coprime_one_left _)
      ⌊u⌋₊ (Nat.floor_mono hu')).trans hu
    have heq : F20.psiAP ⌊u⌋₊ 1 1 = Chebyshev.psi u := by
      rw [F20.psiAP,Chebyshev.psi,Nat.floor_natCast,filter_true_of_mem (fun _ _ ↦ Nat.modEq_one)]
      congr 1
    simpa only [rpow_zero,Nat.floor_one,Icc_self,sum_singleton,Nat.totient_one,
      Nat.cast_one,div_one,heq] using h
  have hs : 10^90 ≤ √X := le_sqrt_of_sq_le (by linarith only [hx])
  have hsq := sq_sqrt h0.le
  have hl : log X < √X / 10^25 := by
    apply (log_lt_iff_lt_exp h0).mpr
    have h := pow_div_factorial_le_exp (√X / 10^25) (by positivity) 3
    norm_num [Nat.factorial] at h
    linarith only [h,hsq,mul_le_mul_of_nonneg_right hs (sq_nonneg (√X)),h0]
  constructor
  · linarith only [(abs_le.mp (est X le_rfl)).1,Chebyshev.psi_sub_theta_le hx1,hlo,
      mul_le_mul_of_nonneg_left hl.le (sqrt_nonneg X),hsq,hx]
  intro u hpu hux
  linarith only [Chebyshev.theta_le_psi u,(abs_le.mp (est u hux)).2,Nat.floor_le hpu]

private theorem distribution_height : ∀ᶠ N : ℕ in atTop, Accurate (height N) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv (by norm_num : (0:ℝ)<0.5))
  filter_upwards [eventually_ge_atTop threshold,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (3*(m:ℝ)))] with N hn hN
  change 3*(m:ℝ) ≤ log N at hN
  refine accurate (height_large hn) (hm _ (Nat.le_floor ?_))
  unfold height Article169.BG13.top
  linarith only [add_one_le_exp (0.5 * log N),hN,Nat.cast_nonneg (α := ℝ) m]

theorem total_eventual : ∀ᶠ N : ℕ in atTop, 32 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  filter_upwards [eventually_ge_atTop threshold,distribution_height] with N hn ha
  have ht : 0 < T N := by linarith only [height_large hn]
  have h₁ : T N/10^24 < T N := by linarith only [ht]
  refine lower_transfer hn h₁ le_rfl ha.1 (C:=1) (E:=T N/10^25)
    (fun u hu hu2 => by
      rw [one_mul]
      exact ha.2 u ((by positivity : 0 ≤ T N/10^24).trans hu) hu2) ?_
  linarith only [height_sq hn,Nat.cast_nonneg (α:=ℝ) N]

/-! A telescoping lower rule for the second half. At a moving endpoint t,
integrate the truncated function y - A²/y, where y = min (t X) p.
Its increment on each interval dominates a chord times a clipped ramp. -/
open private Article169.A78N19.top Article169.A78N19.top_sq
  Article169.A78N19.top_large Article169.A78N19.Accurate from A78N19
open private Article169.A79N19.transfer from A79N19
local notation "Z" => Article169.A78N19.top
local notation "α₀" => (0.70711:ℝ)

private def arc (X t x : ℝ) :=
  if x < α₀*X then 0 else min x (t*X) - (α₀*X)^2 / min x (t*X)

private def mass (X t : ℝ) :=
  ∑ r ∈ (⌊X⌋₊).primesLE, log r * arc X t r

private theorem arc_step {X u v : ℝ} (hx : 0 < X) (hu : α₀ ≤ u) (huv : u < v) (x : ℝ) :
    (1+α₀^2/(u*v)) * ramp (u*X) (v*X) x ≤ arc X v x - arc X u x := by
  have h₁ := mul_le_mul_of_nonneg_right hu hx.le
  have h₂ := mul_lt_mul_of_pos_right huv hx
  rcases le_total x (u*X) with h|h
  · rw [ramp,max_eq_left (sub_nonpos.mpr h),min_eq_right (sub_nonneg.mpr h₂.le)]
    unfold arc
    rw [min_eq_left h,min_eq_left (h.trans h₂.le),sub_self,mul_zero]
  let y := min x (v*X)
  have hy : u*X ≤ y := le_min h h₂.le
  have hu0 : 0 < u := by linarith only [hu]
  have hv0 : 0 < v := hu0.trans huv
  have hy0 := (mul_pos hu0 hx).trans_le hy
  have e : ramp (u*X) (v*X) x = y - u*X := by
    rw [ramp,max_eq_right (sub_nonneg.mpr h)]
    unfold y
    rw [min_comm x]
    rcases le_total (v*X) x with h'|h'
    · rw [min_eq_left h',min_eq_left (sub_le_sub_right h' _)]
    · rw [min_eq_right h',min_eq_right (sub_le_sub_right h' _)]
  have hc : α₀^2/(u*v) ≤ (α₀*X)^2 / ((u*X)*y) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (min_le_right x (v*X)) (mul_pos hu0 hx).le))
    exact le_of_eq (by field_simp)
  rw [e,arc,arc,ite_eq_right (not_lt_of_ge (h₁.trans h)),ite_eq_right (not_lt_of_ge (h₁.trans h)),
    min_eq_right h]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hc) (sub_nonneg.mpr hy)).trans_eq ?_
  change _ = y - _ / y - _
  field_simp
  ring

private theorem mass_zero {X : ℝ} (hx : 0 < X) : mass X α₀ = 0 := by
  refine sum_eq_zero fun r _ => ?_
  unfold arc
  split_ifs with h
  · exact mul_zero _
  · rw [min_eq_right (le_of_not_gt h),sq,mul_div_cancel_right₀ _ (by positivity),sub_self,mul_zero]

private theorem mass_step {X u v C E D : ℝ} (hx : 0 < X) (hu : α₀ ≤ u)
    (huv : u < v) (hv : v ≤ 1)
    (hl : D*X ≤ Chebyshev.theta X)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ X → Chebyshev.theta t ≤ C*t+E*X) :
    (1+α₀^2/(u*v))*(v-u)*(D-C*(v+u)/2-E)*X^2 ≤ mass X v - mass X u := by
  have h₀ : 0 < u := by linarith only [hu]
  have h₁ : 0 < v := h₀.trans huv
  have h₂ : v*X ≤ X := mul_le_of_le_one_left hx.le hv
  have h := layer (by positivity : 0 ≤ u*X) (mul_lt_mul_of_pos_right huv hx) h₂ hl
    (fun t ht ht' => hb t ((by positivity : 0 ≤ u*X).trans ht) (ht'.trans h₂))
  refine le_trans (b := (1+α₀^2/(u*v))*moment X (u*X) (v*X)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    exact le_of_eq (by ring)
  · rw [moment,mass,mass,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [mul_left_comm,← mul_sub]
    exact mul_le_mul_of_nonneg_left (arc_step hx hu huv p) (log_natCast_nonneg _)

private theorem late_mass (hn : threshold ≤ N) {t : ℝ} (ht : α₀ ≤ t) :
    63.9996 * (H N / log N) / N * mass (Z N) t ≤ lateLoss N := by
  have hx : 0 < Z N := by linarith only [Article169.A78N19.top_large hn]
  refine Article169.A79N19.transfer hn (arc (Z N) t) ?_ ?_
  · intro x h
    simp only [arc,h,↓reduceIte]
  · intro x h _
    have h₁ := le_min h (mul_le_mul_of_nonneg_right ht hx.le)
    have h₀ : 0 < α₀ * Z N := by positivity
    have hx' := h₀.trans_le h
    have hy := h₀.trans_le h₁
    rw [arc,ite_eq_right (not_lt_of_ge h)]
    constructor
    · rw [sub_nonneg,div_le_iff₀ hy,← sq]
      exact pow_le_pow_left₀ h₀.le h₁ 2
    · have hm := min_le_left x (t*Z N)
      refine (mul_le_mul_of_nonneg_left (sub_le_sub hm
        (div_le_div_of_nonneg_left (sq_nonneg _) hy hm)) hx'.le).trans_eq ?_
      field_simp

/-- Nine chords up to the maximum of the effective integrated lower bound. -/
theorem second_finite (hn : threshold ≤ N) :
    1.733261 * (H N / log N) ≤ lateLoss N := by
  have ha := Article169.BG13.scale (Article169.A78N19.top_large hn)
  have ht : 0 < Z N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have step (u v : ℝ) (hu : α₀ ≤ u) (huv : u < v) (hv : v ≤ 1) :=
    mass_step ht hu huv hv ha.1 (C:=1.077) (E:=(1/10^9))
      (fun x h₁ h₂ => by linarith only [ha.2 x h₁ h₂])
  have h : 1.733261 * (N:ℝ) ≤ 63.9996 * mass (Z N) 0.87122553 := by
    have d0 := step α₀ 0.72 (by norm_num) (by norm_num) (by norm_num)
    have d1 := step 0.72 0.74 (by norm_num) (by norm_num) (by norm_num)
    have d2 := step 0.74 0.76 (by norm_num) (by norm_num) (by norm_num)
    have d3 := step 0.76 0.78 (by norm_num) (by norm_num) (by norm_num)
    have d4 := step 0.78 0.80 (by norm_num) (by norm_num) (by norm_num)
    have d5 := step 0.80 0.82 (by norm_num) (by norm_num) (by norm_num)
    have d6 := step 0.82 0.84 (by norm_num) (by norm_num) (by norm_num)
    have d7 := step 0.84 0.86 (by norm_num) (by norm_num) (by norm_num)
    have d8 := step 0.86 0.87122553 (by norm_num) (by norm_num) (by norm_num)
    linarith only [mass_zero ht,Article169.A78N19.top_sq hn,hp,
      d0,d1,d2,d3,d4,d5,d6,d7,d8]
  refine le_trans ?_ (late_mass hn (t:=0.87122553) (by norm_num))
  field_simp
  linarith only [h]

/-- Fifteen chords up to the top of the band. -/
theorem second_eventual : ∀ᶠ N : ℕ in atTop, 4.908486 * (H N / log N) ≤ lateLoss N := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A78N19.distribution_top] with N hn ha
  have ht : 0 < Z N := by linarith only [Article169.A78N19.top_large hn]
  have hh := P13.hpos (above hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have step (u v : ℝ) (hu : α₀ ≤ u) (huv : u < v) (hv : v ≤ 1) :=
    mass_step ht hu huv hv ha.1 (C:=1) (E:=(1/10^8))
      (fun x h₁ h₂ => by linarith only [ha.2 x h₁ h₂])
  have h : 4.908486 * (N:ℝ) ≤ 63.9996 * mass (Z N) 1 := by
    have d0 := step α₀ 0.72 (by norm_num) (by norm_num) (by norm_num)
    have d1 := step 0.72 0.74 (by norm_num) (by norm_num) (by norm_num)
    have d2 := step 0.74 0.76 (by norm_num) (by norm_num) (by norm_num)
    have d3 := step 0.76 0.78 (by norm_num) (by norm_num) (by norm_num)
    have d4 := step 0.78 0.80 (by norm_num) (by norm_num) (by norm_num)
    have d5 := step 0.80 0.82 (by norm_num) (by norm_num) (by norm_num)
    have d6 := step 0.82 0.84 (by norm_num) (by norm_num) (by norm_num)
    have d7 := step 0.84 0.86 (by norm_num) (by norm_num) (by norm_num)
    have d8 := step 0.86 0.88 (by norm_num) (by norm_num) (by norm_num)
    have d9 := step 0.88 0.90 (by norm_num) (by norm_num) (by norm_num)
    have d10 := step 0.90 0.92 (by norm_num) (by norm_num) (by norm_num)
    have d11 := step 0.92 0.94 (by norm_num) (by norm_num) (by norm_num)
    have d12 := step 0.94 0.96 (by norm_num) (by norm_num) (by norm_num)
    have d13 := step 0.96 0.98 (by norm_num) (by norm_num) (by norm_num)
    have d14 := step 0.98 1 (by norm_num) (by norm_num) (by norm_num)
    linarith only [mass_zero ht,Article169.A78N19.top_sq hn,hp,
      d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]
  refine le_trans ?_ (late_mass hn (t:=1) (by norm_num))
  field_simp
  linarith only [h]

/-- Using only two specified endpoints in each row already captures the
positive excess on that interval together with the missing prefix. -/
theorem interior (hn : threshold ≤ N) (u v : ℕ → ℕ)
    (hs : ∀ r ∈ main N, r^2 ≤ u r ∧ u r ≤ v r ∧ v r ≤ N) :
    net80 N + 26.159345338871379 * (H N / log N) + (∑ r ∈ main N, excess N r (u r) (v r)) ≤
      residual N := by
  have h := sum_le_sum (s:=main N) fun r hr => interval_credit hn (Article169.A76N09.sub hr)
    (hs r hr).1 (hs r hr).2.1 (hs r hr).2.2 190
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  change net80 N + κ * A78N09.omitted N + (∑ r ∈ main N, excess N r (u r) (v r)) ≤
    residual N at h
  have hc := (total_finite hn).trans (A79N19.omitted hn)
  unfold B76N09.factor at hc
  unfold factor79 at h
  linarith only [h,hc,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem half_finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + gain79 N 3.466522 26.15934533887138 ≤
      5.25343840868536929757918271536253091 * H N + error N := by
  have h := Article169.A79N19.collect hn he (second_finite hn) (total_finite hn) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*1.733261 = 3.466522 by norm_num] at h
  exact (add_le_add le_rfl h).trans (recovered_finite hn he)

/-- Both alternatives improve. They use the same majorant and are combined
by a maximum inside gain79. -/
theorem half_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + gain79 N 9.816972 32 ≤
      5.25343840868536929757918271536253092 * H N := by
  filter_upwards [eventually_ge_atTop threshold,second_eventual,total_eventual,recovered_upper]
    with N hn ha hz hu he
  have h := Article169.A79N19.collect hn he ha hz (by norm_num) (by norm_num)
  rw [show (2:ℝ)*4.908486 = 9.816972 by norm_num] at h

  exact (add_le_add le_rfl h).trans (hu he)

/-- The same scalar increment is available whichever R78 branch wins.
This adds 0.000021 H/log N to the uniform R79 increment. -/
theorem additive : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + A78N19.improvement N + 0.00065 * (H N / log N) ≤
      5.25343840868536929757918271536253092 * H N := by
  filter_upwards [eventually_ge_atTop threshold,half_eventual] with N hn hu he
  refine le_trans ?_ (hu he)
  rw [add_assoc,A78N19.improvement,← max_add_add_right,gain79]
  refine add_le_add le_rfl (max_le_max ?_ ?_) <;>
    linarith only [div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19690711261169399242081728463746907 * H N + 6.18833587804092732 * (H N / Real.log N) -
      Window78.cost N + Window78.credit N + Window79.extra N + orient N +
      A79N08.returned N + A79N08.choice N + A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,additive] with N hn hb ho he
  have h := Window79.combined hn he
  unfold Window79.pairGain at h
  linarith only [h,le_max_right (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N),ho he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms prime_tail
#print axioms interval
#print axioms one_interval
#print axioms recovered_finite
#print axioms recovered_upper
#print axioms envelope_bound
#print axioms split_at
#print axioms better_pick
#print axioms net_le
#print axioms optimized
#print axioms retain
#print axioms off_diagonal
#print axioms same_fees
#print axioms effective
#print axioms total_finite
#print axioms total_eventual
#print axioms second_finite
#print axioms second_eventual
#print axioms interior
#print axioms half_finite
#print axioms half_eventual
#print axioms additive
#print axioms eventual
end Article169.A80N19
