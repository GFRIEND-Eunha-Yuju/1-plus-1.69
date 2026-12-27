import Close87
import C86N17

/-! Simultaneous compensation for side pairs and mixed hits. The rank
and short-band estimates apply on the same row. Never spend a mark
twice when two, three or four primes are present. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A88N17
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open A81N07 (stage u actual)
open A85N11 (live adjusted)
open B86N11 (thin due paired mixedRows overlap)
open private Article169.A81N07.small_price Article169.A81N07.rank_price
  Article169.A81N07.free_sub from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A85N04.widened from A85N04
open private Article169.C86N02.paired_exact from C86N02
variable {N p : ℕ}

private theorem fee_cap (hn : threshold ≤ N) (he : Even N) (i : ℕ) :
    Article169.Next75A17.fee N i ≤ 0.000187690000000002 * H N := by
  have h : Article169.Next75A17.fee N i ≤ Next75A17.pairErr N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,hs,ht,Article169.A85N04.widened N,A85N04.error_budget hn he]

theorem side_floor (hn : threshold ≤ N) (he : Even N) :
    0.3237575 * H N ≤ A86N11.countPairs N := by
  have hp := P13.hpos (above hn)
  unfold A86N11.countPairs
  linarith only [Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,fee_cap hn he 2,fee_cap hn he 5,fee_cap hn he 8,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

def freeHits (N : ℕ) := ∑ p ∈ Unified77.free N, A81N07.hits N p

/-- Progressive returns for two to four marked primes. -/
def tiers (n : ℕ) : ℕ :=
  (if 2 ≤ n then 55000 else 0) + (if 3 ≤ n then 78000 else 0) +
  (if 4 ≤ n then 56000 else 0)

def bonus (N p : ℕ) : ℝ := (tiers (Base60.b N p + u N p) : ℝ) / 1000000

def marked (N : ℕ) := ∑ p ∈ Unified77.free N, bonus N p

private theorem cert : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 2 ≤ b+t →
    let q := 50000*(b*t) + tiers (b+t)
    178000 + q ≤ 155918*b + 127750*t ∨
    1178000 + q ≤ 155918*b + 105000*b + 294500*t := by decide +kernel

theorem many (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (ht : 2 ≤ Base60.b N p + u N p) :
    Exact78.raw N p + 0.05 * A81N07.hits N p + bonus N p ≤
      0.1559185 * Base60.b N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hh : Base60.b N p + u N p ≤ 11 := by
    rw [Article169.BQ16.side_eq hs,u]
    have := Clip76.cap hs
    omega
  have h := cert (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh ht
  dsimp only at h
  unfold bonus A81N07.hits
  have h0 := Nat.cast_nonneg (α:=ℝ) (Base60.b N p)
  rcases h with h|h
  · have hx := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at hx
    linarith only [hx,h0,Article169.A81N07.small_price hn hf]
  have hx := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hx
  have eq := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at eq
  linarith only [hx,h0,eq,Article169.A81N07.rank_price hn hf,
    Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

private theorem lone (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hl : Base60.b N p + u N p ≤ 1) :
    Exact78.raw N p = adjusted N p ∧ A81N07.hits N p = 0 ∧ bonus N p = 0 := by
  have h := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have he : A81N07.hits N p = 0 := by
    rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with hx|hx <;> simp [A81N07.hits,hx]
  refine ⟨?_,he,?_⟩
  · rw [A85N11.adjusted_eq hf hn,he,
      Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
      Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
    simp
  simp [bonus,tiers,show ¬ 2 ≤ Base60.b N p + u N p by omega,
    show ¬ 3 ≤ Base60.b N p + u N p by omega,show ¬ 4 ≤ Base60.b N p + u N p by omega]

/-- Charge the angular majorant only on thin rows. -/
theorem angular (hn : threshold ≤ N) :
    Exact78.signed N + 0.05 * freeHits N + marked N + C86N11.discount N ≤
      (∑ p ∈ thin N, A80N07.mark N p) +
      0.1559185 * ∑ p ∈ stage N, (Base60.b N p:ℝ) := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num)))
  unfold Exact78.signed freeHits marked C86N11.discount thin live
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hf => ?_
  by_cases h : Base60.b N p + u N p ≤ 1
  · obtain ⟨hr,he,hb⟩ := lone hn hf h
    simp only [hr,he,hb,mul_zero,add_zero,ite_eq_left h]
    by_cases ha : 0 < adjusted N p
    · simp only [ite_eq_left ha]
      exact C86N11.local_cost hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,h⟩)
    simp only [ite_eq_right ha,add_zero,zero_add]
    exact (le_of_not_gt ha).trans (by positivity)
  simp only [ite_eq_right h,ite_self,add_zero,zero_add]
  exact many hn hf (by omega)

#print axioms side_floor
#print axioms angular

open A81N07 (box d)
open private Article169.A81N07.facts Article169.A81N07.stage_eq from A81N07
open private Article169.B86N11.act Article169.B86N11.wt from B86N11
local notation "facts" => Article169.A81N07.facts
local notation "act" => Article169.B86N11.act

private theorem mix_floor (hn : threshold ≤ N) :
    0.05675 * freeHits N ≤ overlap N + B86N11.spare N := by
  have hsub : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hle : freeHits N ≤ actual N :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold A81N07.hits; positivity)
  have hfloor : 0.05675 * actual N ≤ overlap N + B86N11.spare N := by
    have h (x : ℕ × ℕ) : act N x =
        ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
      rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),
        Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold indicator V04.mark
      split_ifs <;> ring
    have eq : (∑ x ∈ box N, Article169.B86N11.wt N x * act N x) =
        (∑ p ∈ stage N, B86N11.receipt N p) := by
      simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
      rfl
    rw [B86N11.spare,add_comm (overlap N),sub_add_cancel,← eq,A81N07.transpose hn,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hl := (facts hn (mem_product.mp hx).2).2.2.1
    have hpos : 0 ≤ act N x := by
      rw [h]
      exact sum_nonneg fun p _ => by split <;> norm_num
    exact mul_le_mul_of_nonneg_right (by unfold Article169.B86N11.wt; linarith only [hl]) hpos
  linarith only [hle,hfloor]

theorem sum_fee (N : ℕ) :
    Balance78.spent N + (∑ p ∈ V20.survivors N, A85N11.pair N p) =
      0.1559 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
  rw [Balance78.spent,A86N11.pair_count,Fine66.cube,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun p hp => (add_comm _ _).trans (A85N11.paid_pair hp)

/-- All side pairs, including pairs on the complementary rows, are
paid at the full rate. The mixed incidence is additional. -/
theorem signed (hn : threshold ≤ N) :
    Balance87.thinNet N + Balance87.credit N + 0.178 * A86N11.countPairs N +
      0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N + 0.018 * freeHits N ≤
        Exact78.signed N := by
  have h := A85N11.account hn
  change Balance78.charge N - Balance78.rebate N + A85N11.returned N +
      0.03875 * freeHits N = _ at h
  unfold Balance87.thinNet B86N11.refund
  linarith only [h,Balance78.separate hn,sum_fee N,B86N11.partition hn,
    Article169.C86N02.paired_exact hn,mix_floor hn]

def remainder (N : ℕ) :=
  (∑ p ∈ A78N01.broad N \ thin N, A80N07.mark N p) + marked N +
    0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem remainder_nn (N : ℕ) : 0 ≤ remainder N := by
  have h1 : 0 ≤ marked N := sum_nonneg fun _ _ => by unfold bonus; positivity
  have h2 : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h3 := A78N17.plus_nonneg N
  have h4 : 0 ≤ ∑ p ∈ A78N01.broad N \ thin N, A80N07.mark N p :=
    sum_nonneg fun _ _ => A80N07.mark_nn _ _
  unfold remainder
  positivity

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + Close87.receipts N + remainder N ≤ 1.280179 * H N := by
  have hs : thin N ⊆ A78N01.broad N := fun _ hp => (C86N11.row hn hp).2.1
  have hh : 0.152623892813 * H N ≤ freeHits N := A86N11.incidence hn he
  unfold Close87.receipts remainder
  rw [sum_sdiff_eq_sub hs]
  linarith only [angular hn,signed hn,side_floor hn he,hh,C86N11.Side.count hn he,
    C86N11.Marks.kernel_price hn he,P13.hpos (above hn)]

theorem count_gap (hn : threshold ≤ N) (he : Even N) :
    Close87.receipts N + remainder N <
      0.917546640840275822 * H N + 0.178 * Close86.gap N := by
  linarith only [absolute hn he,Balance87.thin_bound hn he]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : 0.917546640840275822 * H N ≤ Close87.receipts N + remainder N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < Close86.gap N
  linarith only [count_gap hn he,h]

#print axioms signed
#print axioms absolute
#print axioms count

open V04 (size)
open A79N07 (others)
open A80N07 (mark)
open A78N01 (start)
open private Article169.A80N07.tag Article169.A80N07.tag_nn from A80N07
local notation "tag₀" => Article169.A80N07.tag

/-- A four-factor row has three complementary primes. At most one
can escape the angular cutoff, since each escape costs over .1095. -/
theorem four (hn : threshold ≤ N) (hp : p ∈ C86N04.four N) :
    adjusted N p + 0.031836 ≤ mark N p := by
  obtain ⟨_,_,hc,hpay,r,hr,_,_,hs,_⟩ := C86N04.geometry hn hp
  have h0 : 0 < adjusted N p :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hr0 : 0.105 ≤ size N r := (facts hn hr).2.2.1
  let M := (others N p).filter fun q => ¬ start N p ≤ size N q
  have hmiss : 0.1095 * (M.card:ℝ) ≤ ∑ q ∈ others N p, pay N q := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show M ⊆ others N p from
      filter_subset _ _) (fun _ _ _ => BG01.pay_nonneg _ _))
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    have hl : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
    have hh := (mem_filter.mp hq).2
    linarith only [hl,hh,show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  have hm : (M.card:ℝ) ≤ 1 := by
    have hlt : (M.card:ℝ) < 2 := by linarith only [hmiss,hpay,h0]
    have : M.card < 2 := by exact_mod_cast hlt
    exact_mod_cast (show M.card ≤ 1 by omega)
  have hsum : ∀ q ∈ others N p,
      0.601/3 - 0.423 * size N q ≤ pay N q + tag₀ N p q +
        (if ¬ start N p ≤ size N q then (0.012579:ℝ) else 0) := by
    intro q _
    by_cases hx : start N p ≤ size N q
    · rw [ite_eq_right (not_not.mpr hx),Article169.A80N07.tag,ite_eq_left hx]
      have h : (0.178+0.423)/3 - 0.423*size N q - pay N q ≤
          B76N01.ticket 0.423 (size N q) := le_max_right _ _
      linarith only [h]
    rw [ite_eq_left hx]
    have hl : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
    linarith only [hl,hx,Article169.A80N07.tag_nn N p q,
      show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  have h := sum_le_sum hsum
  have htag : (∑ q ∈ others N p, tag₀ N p q) ≤ mark N p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=(N-p).primeFactors) (t:=Base60.off N p))
      (fun _ _ _ => Article169.A80N07.tag_nn _ _ _)
  have hM : (∑ q ∈ others N p, if ¬ start N p ≤ size N q then (0.012579:ℝ) else 0) =
      (M.card:ℝ) * 0.012579 := by rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,sum_add_distrib,sum_add_distrib,← mul_sum,hM] at h
  norm_num at h
  linarith only [hm,h,hpay,hs,htag,hr0]

open Panel87 (remaining)

theorem sub_plain (N : ℕ) : remaining N ⊆ Cut87.plain N :=
  fun _ hp => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1).1

private theorem sub_thin (N : ℕ) : remaining N ⊆ thin N :=
  fun _ hp => (mem_sdiff.mp (sub_plain N hp)).1

def fourth (N : ℕ) := (remaining N).filter fun p => (N-p).primeFactorsList.length = 4
def thirdSide (N : ℕ) := (remaining N).filter fun p =>
    (N-p).primeFactorsList.length = 3 ∧ Base60.b N p = 1
def angles (N : ℕ) := ∑ p ∈ remaining N, mark N p

/-- The side surcharge is now restricted to triples. Every remaining
four-factor row instead pays a strictly positive dividend. -/
theorem real_panel (hn : threshold ≤ N) :
    Cut87.bill N (remaining N) + 0.031836 * (fourth N).card ≤
      angles N + 0.1559185 * (thirdSide N).card := by
  have hcard (s : Finset ℕ) (w : ℝ) : w * (s.card:ℝ) = ∑ _i ∈ s, w := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [hcard,hcard,angles,Cut87.bill,fourth,thirdSide,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu,hh⟩ := Panel87.shape hn hp
  have ht := sub_thin N hp
  by_cases h4 : (N-p).primeFactorsList.length = 4
  · have hb : Base60.b N p = 1 := by rcases hh with h|h <;> omega
    rw [ite_eq_left h4,ite_eq_right (by omega),add_zero]
    exact four hn (mem_filter.mpr ⟨ht,hb,h4⟩)
  have h3 : (N-p).primeFactorsList.length = 3 := (A85N11.ranks hn hl).resolve_right h4
  have h := C86N11.local_cost hn ht
  have hg := A80N07.gain_nn hn (mem_filter.mp hl).1
  rw [ite_eq_right h4,add_zero]
  have h01 := (mem_filter.mp ht).2
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with hb|hb <;>
    norm_num [hb,h3] at h ⊢ <;> linarith only [hg,h]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    0.220819759868324178 * H N + Panel87.credit N + 0.031836 * (fourth N).card <
      angles N + 0.1559185 * (thirdSide N).card + 0.178 * Close86.gap N := by
  linarith only [real_panel hn,Panel87.bound hn he]

#print axioms four
#print axioms real_panel
#print axioms reduced

open C86N02 (latePay debit)
open private Article169.C86N02.rate_nn from C86N02

/-- Second ledger: once the medium-prime progression sum is paid at
the stage cutoff, a free medium incidence has price .178, not .12775. -/
def bandReturn (n : ℕ) : ℕ :=
  (if 2 ≤ n then 115900 else 0) + (if 3 ≤ n then 115900 else 0) +
  (if 4 ≤ n then 98000 else 0) + (if 5 ≤ n then 75000 else 0)

private theorem band_cert : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 2 ≤ b+t →
    178000 + 40000*(b*t) + bandReturn (b+t) ≤ 155918*b + 178000*t := by decide +kernel

def heavy (N p : ℕ) := 2 ≤ Base60.b N p + u N p
def liability (N p : ℕ) : ℝ := if heavy N p then 0.1559185 * Base60.b N p else 0
def recovery (N p : ℕ) : ℝ :=
  if heavy N p then latePay N p + (bandReturn (Base60.b N p + u N p):ℝ)/1000000
  else if u N p = 1 then latePay N p else 0

private theorem debit_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ debit N p :=
  sum_nonneg fun _ hq => Article169.C86N02.rate_nn hn (mem_filter.mp hq).1

theorem recovery_nn (N p : ℕ) : 0 ≤ recovery N p := by
  have h : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  unfold recovery
  split_ifs <;> first | exact h | positivity

private theorem cell (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p + 0.04 * A81N07.hits N p + recovery N p ≤
      (if p ∈ Cut87.plain N then adjusted N p else 0) + liability N p + debit N p := by
  have hplain : 0 ≤ if p ∈ Cut87.plain N then adjusted N p else 0 := by
    split
    · rename_i h
      exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2.le
    exact le_rfl
  by_cases ht : heavy N p
  · have hs := (mem_inter.mp (Support77.clean hn hf)).1
    have hh : Base60.b N p + u N p ≤ 11 := by
      rw [Article169.BQ16.side_eq hs,u]
      have := Clip76.cap hs
      omega
    have hx := (Nat.cast_le (α:=ℝ)).mpr (band_cert (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hh ht)
    push_cast at hx
    rw [recovery,liability,ite_eq_left ht,ite_eq_left ht,A81N07.hits]
    linarith only [hplain,hx,C86N02.raw_split hn hf,Nat.cast_nonneg (α:=ℝ) (Base60.b N p)]
  have hb : Base60.b N p + u N p ≤ 1 := by unfold heavy at ht; omega
  obtain ⟨hr,hz,_⟩ := lone hn hf hb
  rw [recovery,liability,ite_eq_right ht,ite_eq_right ht,hz,mul_zero,add_zero,add_zero]
  by_cases hu : u N p = 1
  · rw [ite_eq_left hu]
    have h := C86N02.raw_split hn hf
    rw [hu,Nat.cast_one] at h
    linarith only [h,hplain]
  rw [ite_eq_right hu,add_zero,hr]
  by_cases ha : 0 < adjusted N p
  · have hp : p ∈ Cut87.plain N := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,hb⟩,fun h => hu (mem_filter.mp h).2.2⟩
    rw [ite_eq_left hp]
    exact le_add_of_nonneg_right (debit_nn hn p)
  exact (le_of_not_gt ha).trans (add_nonneg hplain (debit_nn hn p))

def returned (N : ℕ) := (∑ p ∈ Unified77.free N, recovery N p) +
  ∑ p ∈ stage N \ Unified77.free N, debit N p

def heavySide (N : ℕ) := ∑ p ∈ Unified77.free N, liability N p

theorem clearing (hn : threshold ≤ N) :
    Exact78.signed N + 0.04 * freeHits N + returned N ≤
      C86N02.rest N + heavySide N + ∑ p ∈ stage N, debit N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hsub : Cut87.plain N ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1
  have heq : (∑ p ∈ Unified77.free N, if p ∈ Cut87.plain N then adjusted N p else 0) =
      C86N02.rest N := by
    rw [← sum_filter,show (Unified77.free N).filter (· ∈ Cut87.plain N) = Cut87.plain N by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hsub h)]
    rfl
  have h := sum_le_sum (s:=Unified77.free N) fun p hp => cell hn hp
  simp only [sum_add_distrib,← mul_sum,heq] at h
  unfold Exact78.signed freeHits returned heavySide
  rw [sum_sdiff_eq_sub hs]
  linarith only [h]

theorem fee_floor (hn : threshold ≤ N) (he : Even N) :
    0.0230314 * H N + 0.0115 * Fine66.cube N 2 ≤ Balance78.spent N := by
  have hp := P13.hpos (above hn)
  rw [Balance78.spent_eq]
  linarith only [Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,fee_cap hn he 2,fee_cap hn he 5,fee_cap hn he 8,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

def kept (N : ℕ) := Balance87.credit N + 0.0115 * Fine66.cube N 2 +
    0.356 * A78N17.plus00 N + returned N

theorem kept_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ kept N := by
  have h1 := Balance87.credit_nn hn he
  have h2 : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h3 := A78N17.plus_nonneg N
  have h4 : 0 ≤ returned N := add_nonneg (sum_nonneg fun _ _ => recovery_nn _ _)
    (sum_nonneg fun _ _ => debit_nn hn _)
  unfold kept
  positivity

theorem raw_margin (hn : threshold ≤ N) (he : Even N) :
    0.389145295771244178 * H N + kept N <
      C86N02.rest N + heavySide N + 0.178 * Close86.gap N := by
  have hh : 0.152623892813 * H N ≤ freeHits N := A86N11.incidence hn he
  unfold kept
  linarith only [Balance87.direct hn he,Balance78.separate hn,fee_floor hn he,
    clearing hn,C86N02.stage_upper hn he,hh,P13.hpos (above hn)]

#print axioms clearing
#print axioms raw_margin

open Cut87 (bill strip tailRows cut plain)
open Panel87 (middle)

/-- Keep all four angular debits separate from the signed free-row refund. -/
theorem removed (hn : threshold ≤ N) (he : Even N) :
    C86N02.rest N ≤ bill N (remaining N) + 0.0884484358864 * H N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N 0.45 := by
    have ht := cut N (plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have hs : C86N04.peak N ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
    norm_num; exact h
  have hcut : C86N02.rest N ≤ bill N (tailRows N 39000) + 0.0224828218864 * H N := by
    unfold tailRows
    linarith only [h1,h2,cut N (strip N 39000) _ hs,hc]
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hfirst : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have hcore : bill N (C86N10.core N 0.2945) ≤ 0.055723 * H N :=
    C86N10.closed_slice hn he
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    cut N _ _ hs
  unfold Panel87.remaining
  linarith only [hcut,hfirst,hcore,hx,cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

def panelCost (N : ℕ) := bill N (remaining N) + heavySide N - kept N

theorem panel_margin (hn : threshold ≤ N) (he : Even N) :
    0.300696859884844178 * H N < panelCost N + 0.178 * Close86.gap N := by
  unfold panelCost
  linarith only [raw_margin hn he,removed hn he]

def angularCost (N : ℕ) := angles N + 0.1559185 * (thirdSide N).card +
  heavySide N - kept N - 0.031836 * (fourth N).card

theorem angular_margin (hn : threshold ≤ N) (he : Even N) :
    0.300696859884844178 * H N < angularCost N + 0.178 * Close86.gap N := by
  unfold angularCost
  linarith only [real_panel hn,raw_margin hn he,removed hn he]

theorem panel_count (hn : threshold ≤ N) (he : Even N)
    (h : panelCost N ≤ 0.300696859884844178 * H N ∨
         angularCost N ≤ 0.300696859884844178 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < Close86.gap N
  rcases h with h|h
  · linarith only [h,panel_margin hn he]
  linarith only [h,angular_margin hn he]

#print axioms panel_margin
#print axioms angular_margin
#print axioms panel_count

/-- The new cost still controls the original R87 net. -/
theorem compare_net (hn : threshold ≤ N) :
    Close87.net N + 0.178 * A86N11.countPairs N + 0.04 * freeHits N ≤ panelCost N := by
  have h := C86N02.signed_identity hn
  unfold A79N08.higher at h
  unfold Close87.net Panel87.credit panelCost kept
  linarith only [h,C86N02.net_identity hn,Balance78.separate hn,sum_fee N,clearing hn]

private theorem side_disjoint (hn : threshold ≤ N) :
    (0.1559185:ℝ) * (thirdSide N).card + (0.1559185:ℝ) * (fourth N).card + heavySide N ≤
      0.1559185 * ∑ p ∈ stage N, (Base60.b N p:ℝ) := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hr : remaining N ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (Panel87.shape hn hp).1).1
  have heq : (0.1559185:ℝ) * (thirdSide N).card + (0.1559185:ℝ) * (fourth N).card ≤
      ∑ p ∈ remaining N, (0.1559185:ℝ) * Base60.b N p := by
    have hcard (s : Finset ℕ) (w : ℝ) : w * (s.card:ℝ) = ∑ _i ∈ s, w := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [hcard,hcard,fourth,thirdSide,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rcases (Panel87.shape hn hp).2.2 with ⟨hb,h3,_⟩|⟨hb,h3|⟨h3,_⟩⟩ <;> norm_num [hb,h3]
  refine (add_le_add heq (le_refl (heavySide N))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num))
  unfold heavySide
  rw [mul_sum,← sum_sdiff hr (f:=fun p => liability N p),
    ← sum_sdiff hr (f:=fun p => 0.1559185 * (Base60.b N p:ℝ))]
  have hzero : (∑ p ∈ remaining N, liability N p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have ht := (mem_filter.mp (sub_thin N hp)).2
    rw [liability,ite_eq_right (show ¬ heavy N p by unfold heavy; omega)]
  rw [hzero,add_zero,add_comm]
  refine add_le_add (sum_le_sum fun p _ => ?_) le_rfl
  unfold liability
  split
  · exact le_rfl
  positivity

def outsideMarks (N : ℕ) := ∑ p ∈ A78N01.broad N \ remaining N, mark N p

theorem panel_absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + kept N + outsideMarks N + 0.1877545 * (fourth N).card ≤
      1.284452 * H N := by
  have hs : remaining N ⊆ A78N01.broad N :=
    fun _ hp => (C86N11.row hn (sub_thin N hp)).2.1
  have hh : 0.152623892813 * H N ≤ freeHits N := A86N11.incidence hn he
  have h := compare_net hn
  have ha := real_panel hn
  unfold panelCost at h
  unfold angles at ha
  unfold outsideMarks
  rw [sum_sdiff_eq_sub hs]
  linarith only [ha,h,side_disjoint hn,side_floor hn he,hh,C86N11.Side.count hn he,
    C86N11.Marks.kernel_price hn he,P13.hpos (above hn)]

#print axioms compare_net
#print axioms panel_absolute

/-- Keep the side-pair count on the right for use with the actual
pair mass rather than an independent upper envelope. -/
theorem net_margin (hn : threshold ≤ N) (he : Even N) :
    0.294591904172324178 * H N <
      Close87.net N + 0.178 * A86N11.countPairs N + 0.178 * Close86.gap N := by
  have h := C86N02.signed_identity hn
  unfold A79N08.higher at h
  unfold Close87.net Panel87.credit
  linarith only [h,C86N02.net_identity hn,sum_fee N,fee_floor hn he,removed hn he,
    Balance87.direct hn he,C86N02.stage_upper hn he]

#print axioms net_margin

end Article169.A88N17
