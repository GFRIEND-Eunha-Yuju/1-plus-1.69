import Close87
import C86N08
import C86N03

/-! Signed price of rows having no side. The same medium mark pays for
a single positive incidence and creates a full 0.178 discount for every
subsequent incidence. The discount is kept separate from the sieve cost. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A88N08
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open V04 (size)
open A81N07 (u stage left)
open A85N11 (adjusted)
open C86N02 (debit latePay marks sifted)
open C86N08 (zeroBill zeroTerm)
open C86N01 (blank)
open Unified77 (free)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.C86N02.rate_nn from C86N02
open private Article169.A81N07.facts Article169.A81N07.free_sub Article169.A81N07.mid_cnt Article169.A81N07.side_cnt
  Article169.A81N07.stage_eq Article169.A81N07.small_price from A81N07
open private Article169.BP11.cut_iff from Route59.P11
variable {N p q : ℕ}

def zeros (N : ℕ) := (free N).filter fun p => Base60.b N p = 0
def reserveAt (N p : ℕ) : ℝ :=
  if u N p = 0 then max (-adjusted N p) 0
  else 0.178 * ((u N p:ℝ)-1) + latePay N p
def reserve (N : ℕ) := ∑ p ∈ zeros N, reserveAt N p
def unused (N : ℕ) := ∑ p ∈ sifted N \ zeros N, debit N p
def clear (N : ℕ) := ∑ p ∈ blank N, adjusted N p
def excess (N : ℕ) := ∑ p ∈ zeros N, ((u N p - 1:ℕ):ℝ)

private theorem late_nn (N p : ℕ) : 0 ≤ latePay N p :=
  sum_nonneg fun _ _ => BG01.pay_nonneg _ _

private theorem debit_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ debit N p :=
  sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1

theorem reserve_lower (N : ℕ) : 0.178 * excess N ≤ reserve N := by
  rw [excess,reserve,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold reserveAt
  split
  next h => simp [h]
  next h =>
    rw [Nat.cast_sub (by omega : 1 ≤ u N p),Nat.cast_one]
    exact le_add_of_nonneg_right (late_nn N p)

theorem reserve_nn (N : ℕ) : 0 ≤ reserve N :=
  (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans (reserve_lower N)

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N := sum_nonneg fun p _ => debit_nn hn p

private theorem exact_zero (hn : threshold ≤ N) (hp : p ∈ zeros N) :
    adjusted N p = Exact78.raw N p := by
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  have h := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [A85N11.adjusted_eq hf hn]
  simp [A81N07.hits,hb,show countAt N p 2 = 0 by omega]

theorem negative (hn : threshold ≤ N) (hp : p ∈ zeros N) (_hu : 2 ≤ u N p) :
    adjusted N p + 0.0775 + 0.12775 * ((u N p:ℝ)-2) + latePay N p ≤ 0 := by
  have hd : debit N p ≤ 0.05025 * u N p := by
    have hc : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
    rw [debit,← hc,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    unfold C86N02.rate
    linarith only [(Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.2]
  rw [exact_zero hn hp,C86N02.raw_split hn (mem_filter.mp hp).1]
  linarith only [hd]

private theorem blank_sub (N : ℕ) : blank N ⊆ zeros N := by
  intro p hp
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,hb⟩

private theorem debit_zero (hn : threshold ≤ N) (hu : u N p = 0) : debit N p = 0 := by
  have h : marks N p = ∅ := card_eq_zero.mp ((Article169.A81N07.mid_cnt hn p).trans hu)
  rw [debit,h,sum_empty]

theorem signed_row (hn : threshold ≤ N) (hp : p ∈ zeros N) :
    adjusted N p + reserveAt N p = (if p ∈ blank N then adjusted N p else 0) + debit N p := by
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  unfold reserveAt
  split
  next hu =>
    rw [debit_zero hn hu,add_zero]
    have h : p ∈ blank N ↔ 0 < adjusted N p := by
      simp [blank,B86N11.thin,A85N11.live,hf,hb,hu]
    split
    next hl => rw [max_eq_right (neg_nonpos.mpr (h.mp hl).le),add_zero]
    next hl => rw [max_eq_left (neg_nonneg.mpr (le_of_not_gt (mt h.mpr hl))),add_neg_cancel]
  next hu =>
    have hx : p ∉ blank N := fun h => hu (mem_filter.mp h).2.2
    rw [ite_eq_right hx,exact_zero hn (mem_filter.mpr ⟨hf,hb⟩),C86N02.raw_split hn hf]
    ring

theorem signed (hn : threshold ≤ N) :
    zeroBill N + reserve N = clear N + ∑ p ∈ zeros N, debit N p := by
  have h := sum_congr (s₁:=zeros N) rfl fun _ hp => signed_row hn hp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,show (zeros N).filter (· ∈ blank N) =
    blank N by ext p; simp only [mem_filter,and_iff_right_of_imp (fun h => blank_sub N h)]] at h
  rw [zeroBill,show (∑ p ∈ free N, zeroTerm N p) = ∑ p ∈ zeros N, adjusted N p by
    rw [zeros,sum_filter]; rfl]
  exact h

private theorem included (hn : threshold ≤ N) : zeros N ⊆ sifted N := by
  intro p hp
  obtain ⟨hf,hb⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hs := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  rw [Article169.A81N07.stage_eq] at hs
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun q hq hd => ?_⟩
  obtain ⟨h,huq,hnd⟩ := mem_filter.mp hq
  have pr := is_prime N _ q hq
  have hl : 0.105 ≤ size N q := le_of_not_gt fun hh =>
    (mem_filter.mp hs).2 q (mem_filter.mpr ⟨h,hh,hnd⟩) hd
  have hleft : q ∈ left N := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr huq),pr⟩,?_⟩,hnd⟩
    intro hx
    exact hl.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp hx).1))
  have hz : ((left N).filter fun q => q ∣ N-p).card = 0 :=
    (Article169.A81N07.side_cnt hn hv).trans hb
  exact (card_pos.mpr ⟨q,mem_filter.mpr ⟨hleft,hd⟩⟩).ne' hz


theorem zero_price (hn : threshold ≤ N) (he : Even N) :
    zeroBill N + reserve N + unused N ≤ clear N + 0.08314 * H N := by
  have h : (∑ p ∈ sifted N, debit N p) = C86N02.gross N := by
    simp only [debit,marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [C86N02.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,sifted,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  rw [signed hn,unused,sum_sdiff_eq_sub (included hn)]
  linarith only [h,C86N02.gross_upper hn he]

#print axioms signed
#print axioms zero_price
#print axioms negative

/-- Signed amount after removing the medium debit, before subtracting pairs. -/
def value (N p : ℕ) := 0.178 * (1 - (u N p:ℝ)) - latePay N p
def outside (N : ℕ) := ∑ p ∈ stage N \ free N, debit N p
def kept (N : ℕ) := Balance87.credit N + 0.356 * A78N17.plus00 N + 0.0115 * Fine66.cube N 2
def hits (N : ℕ) := ∑ p ∈ free N, A81N07.hits N p

theorem kept_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ kept N :=
  add_nonneg (add_nonneg (Balance87.credit_nn hn he)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N)))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem outside_nn (hn : threshold ≤ N) : 0 ≤ outside N :=
  sum_nonneg fun p _ => debit_nn hn p

private theorem fs (hn : threshold ≤ N) : free N ⊆ stage N :=
  fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1

theorem exact_left (hn : threshold ≤ N) :
    Close87.left N + kept N + outside N + 0.178 * A86N11.countPairs N =
    ∑ p ∈ free N, value N p := by
  have sub : free N ⊆ V20.survivors N := fun _ hp => (mem_filter.mp (fs hn hp)).1
  have ha : (∑ p ∈ V20.survivors N \ free N,
      (Balance78.fee N p + A85N11.pair N p + 0.0221 * (Base60.b N p).choose 2)) =
      ∑ p ∈ V20.survivors N \ free N, (0.178 * ((Base60.b N p).choose 2:ℝ) +
        0.0115 * ((countAt N p 2).choose 3:ℝ)) := by
    refine sum_congr rfl fun p hp => ?_
    linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1]
  have h := C86N02.net_identity hn
  rw [C86N02.outside,ha] at h
  unfold Close87.left Panel87.credit kept outside value
  rw [A86N11.pair_count,Fine66.cube,← sum_sdiff sub,← sum_sdiff sub]
  simp only [C86N02.row,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_sum] at h ⊢
  linarith only [h]

theorem zero_cancel (hn : threshold ≤ N) :
    (∑ p ∈ zeros N, value N p) + reserve N = clear N := by
  have h := sum_congr (s₁:=zeros N) rfl fun p hp =>
    show adjusted N p = value N p + debit N p from
      (exact_zero hn hp).trans (C86N02.raw_split hn (mem_filter.mp hp).1)
  rw [sum_add_distrib] at h
  have ht : zeroBill N = ∑ p ∈ zeros N, adjusted N p := by
    rw [zeroBill,zeros,sum_filter]; rfl
  linarith only [h,ht,signed hn]

private def poly (b : ℕ) : ℝ :=
  0.178 * b - 0.178 * b.choose 2 + 0.178 * b.choose 3

private theorem check : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 →
    (17800*b.choose 2 ≤ 17800*b + 17800*b.choose 3) ∧
    (0 < b → 17800 + 17800*b.choose 2 + 5085*(b*t) ≤
        17800*b + 17800*b.choose 3 + 17800*t) ∧
    (0 < b → 17800 + 17800*b.choose 2 + 3829*(b*t) ≤
        17800*b + 17800*b.choose 3 + 12775*t) := by decide +kernel

private theorem cap (hs : p ∈ stage N) : Base60.b N p + u N p ≤ 11 := by
  have h := (mem_filter.mp hs).1
  rw [Article169.BQ16.side_eq h,u]
  have := Clip76.cap h
  omega

def side (N : ℕ) := free N \ zeros N

private theorem side_pos (hp : p ∈ side N) : 0 < Base60.b N p :=
  Nat.pos_of_ne_zero fun hb => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hb⟩)

private theorem poly_nn (hs : p ∈ stage N) : 0 ≤ poly (Base60.b N p) := by
  have hh := cap hs
  have h := (Nat.cast_le (α:=ℝ)).mpr (check (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh).1
  push_cast at h
  unfold poly
  linarith only [h]

def sideCredit (N : ℕ) := (∑ p ∈ side N, latePay N p) +
  ∑ p ∈ stage N \ side N, poly (Base60.b N p)

theorem sideCredit_nn (N : ℕ) : 0 ≤ sideCredit N :=
  add_nonneg (sum_nonneg fun _ _ => late_nn _ _)
    (sum_nonneg fun _ hp => poly_nn (mem_sdiff.mp hp).1)

private theorem poly_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, poly (Base60.b N p)) + (0.178 * A86N11.countPairs N) * (-1)
      - 0.05085 * hits N ≤ 0.409877994 * H N := by
  have ht : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have h1 := C86N08.singles_upper hn he
  have h2 := C86N08.stage_lower hn he
  unfold C86N08.singles at h1
  unfold C86N08.stagePairs at h2
  simp only [poly,sum_add_distrib,sum_sub_distrib,← mul_sum,hits]
  linarith only [h1,h2,ht.trans (C86N03.cube_upper hn he),C86N08.pairs_lower hn he,
    A86N11.incidence hn he,P13.hpos (above hn)]

private theorem split_hits (N : ℕ) : (∑ p ∈ side N, A81N07.hits N p) = hits N := by
  have hz : (∑ p ∈ zeros N, A81N07.hits N p) = 0 :=
    sum_eq_zero fun _ hp => by simp [A81N07.hits,(mem_filter.mp hp).2]
  rw [side,sum_sdiff_eq_sub (show zeros N ⊆ free N from filter_subset _ _),hz,sub_zero,hits]

theorem left_credit (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + kept N + outside N + reserve N + sideCredit N ≤
      clear N + 0.409877994 * H N := by
  have hs : side N ⊆ stage N := fun _ hp => fs hn (mem_sdiff.mp hp).1
  have hr : ∀ p ∈ side N, value N p + latePay N p + 0.05085 * A81N07.hits N p ≤
      poly (Base60.b N p) := by
    intro p hp
    have hh := cap (hs hp)
    have h := (Nat.cast_le (α:=ℝ)).mpr ((check (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hh).2.1 (side_pos hp))
    push_cast at h
    unfold value A81N07.hits poly
    linarith only [h]
  have h := sum_le_sum hr
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,split_hits] at h
  have hz := exact_left hn
  rw [← sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)] at hz
  rw [sideCredit,sum_sdiff_eq_sub hs]
  unfold side at h ⊢
  linarith only [h,hz,zero_cancel hn,poly_cost hn he]

#print axioms exact_left
#print axioms left_credit

open private Article169.C86N08.receipt_lower from C86N08
open private Article169.A79N02.free_broad from A79N02
open A80N07 (mark gain)

/-- Cancellations left after paying the positive angular and single-side terms. -/
def lossAt (N p : ℕ) :=
  if 0 < adjusted N p then A80N07.gain N p else -adjusted N p
def loss (N : ℕ) := ∑ p ∈ zeros N, lossAt N p

theorem loss_nonneg (hn : threshold ≤ N) : 0 ≤ loss N := by
  refine sum_nonneg fun p hp => ?_
  unfold lossAt
  split
  · exact A80N07.gain_nn hn (mem_filter.mp hp).1
  next h => exact neg_nonneg.mpr (le_of_not_gt h)

theorem angular_zero (hn : threshold ≤ N) (he : Even N) :
    zeroBill N + loss N + (∑ p ∈ A78N01.broad N \ zeros N, mark N p) ≤ 0.902255 * H N := by
  have sub : zeros N ⊆ A78N01.broad N :=
    fun _ hp => Article169.A79N02.free_broad hn (mem_filter.mp hp).1
  have h : ∀ p ∈ zeros N, adjusted N p + lossAt N p ≤ mark N p := by
    intro p hp
    obtain ⟨hf,hb⟩ := mem_filter.mp hp
    unfold lossAt
    split
    next ha =>
      have hu : u N p ≤ 1 := by
        by_contra! h
        have hz : (2:ℝ) ≤ u N p := by exact_mod_cast h
        linarith only [ha,hz,negative hn (mem_filter.mpr ⟨hf,hb⟩) h,late_nn N p]
      have ht := C86N11.local_cost hn
        (show p ∈ B86N11.thin N from mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,by omega⟩)
      simpa [hb] using ht
    rw [add_neg_cancel]
    exact A80N07.mark_nn _ _
  have hz := sum_le_sum h
  rw [sum_add_distrib] at hz
  rw [sum_sdiff_eq_sub sub,zeroBill,show (∑ p ∈ free N, zeroTerm N p) =
    ∑ p ∈ zeros N, adjusted N p by rw [zeros,sum_filter]; rfl,loss]
  linarith only [hz,C86N11.Marks.kernel_price hn he]

private theorem thin_ledger (hn : threshold ≤ N) :
    Balance87.thinNet N + kept N + 0.178 * A86N11.countPairs N +
      0.018 * hits N ≤ ∑ p ∈ free N, Exact78.raw N p := by
  have hr := C86N08.refund_exact hn
  have ha := A85N11.account hn
  have hu := Balance78.separate hn
  have hf := sum_congr (s₁:=V20.survivors N) rfl fun p hp => A85N11.paid_pair hp
  simp only [sum_add_distrib,← mul_sum] at hf
  rw [← A86N11.pair_count] at hf
  unfold Rank86.openCost at hr
  unfold Balance78.spent Exact78.signed at hu
  unfold Balance87.thinNet kept hits Fine66.cube
  linarith only [hr,ha,hu,hf,Article169.C86N08.receipt_lower hn]

def idle (N : ℕ) := ∑ p ∈ stage N \ side N, poly (Base60.b N p)

theorem thin_credit (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + kept N + idle N ≤ zeroBill N + 0.409047721 * H N := by
  have hs : side N ⊆ stage N := fun _ hp => fs hn (mem_sdiff.mp hp).1
  have hr : ∀ p ∈ side N, Exact78.raw N p + 0.03829 * A81N07.hits N p ≤
      poly (Base60.b N p) := by
    intro p hp
    have hh := cap (hs hp)
    have h := (Nat.cast_le (α:=ℝ)).mpr ((check (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hh).2.2 (side_pos hp))
    push_cast at h
    unfold A81N07.hits poly
    linarith only [h,Article169.A81N07.small_price hn (mem_sdiff.mp hp).1]
  have h := sum_le_sum hr
  rw [sum_add_distrib,← mul_sum,split_hits] at h
  have ht := thin_ledger hn
  rw [← sum_sdiff (show zeros N ⊆ free N from filter_subset _ _)] at ht
  have hz : zeroBill N = ∑ p ∈ zeros N, Exact78.raw N p := by
    rw [zeroBill,zeros,sum_filter]
    exact sum_congr rfl fun p hp => by
      unfold zeroTerm
      split
      next hb => exact exact_zero hn (mem_filter.mpr ⟨hp,hb⟩)
      exact rfl
  have hi : 0.152623892813 * H N ≤ hits N := A86N11.incidence hn he
  rw [idle,sum_sdiff_eq_sub hs]
  unfold side at h ⊢
  linarith only [ht,h,hz,hi,poly_cost hn he,P13.hpos (above hn)]

#print axioms thin_credit
#print axioms angular_zero

/- On the rows left after signed cancellation, charge the product sieve
according to *both* of its smaller factors. The second variable starts
at max(a, .411-b), then pays only min(b-.1165,b+d-.411). -/
namespace Tiles
open A86N09 (z)
open C86N10 (core bill big leftSet largeSurvivors)
open Next75A03 (interval)
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A85N10.harmonic from A85N10
variable {a b c d : ℝ} {i r s : ℕ}

def box (N : ℕ) (a b c d : ℝ) := leftSet N a b ∩
  ((interval N a b ×ˢ interval N c d).image (fun x => x.1*x.2))
def indices (N : ℕ) (a b c d : ℝ) := range (z N+1) ∪
  (largeSurvivors N (box N a b c d)).image (fun t => N-t.1*t.2)
def rate (b d : ℝ) := min (b-0.1165) (b+d-0.411)
def ticket (N i : ℕ) (a b c d : ℝ) :=
  if i ∈ indices N a b c d then rate b d else 0

private theorem two_price (hn : threshold ≤ N) (hp : p ∈ core N a)
    (hr : r ∈ (N-p).primeFactors) (hs : s ∈ (N-p).primeFactors) (hne : r ≠ s) :
    adjusted N p ≤ size N r + size N s - 0.411 := by
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp ht).1
  have hside := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : countAt N p 1 = 0 := by omega
  have h2 : countAt N p 2 = 0 := by omega
  have heq := A85N11.adjusted_eq hf hn
  have hcap := Exact78.side_cap N p
  simp [Exact78.raw,Base57.score,A81N07.hits,hb,h1,h2] at heq hcap
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hr,hs⟩
  have hc : ∑ t ∈ ({r,s} : Finset ℕ), Base57.pay N t ≤ Base57.cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [sum_pair hne] at hc
  linarith only [heq,hcap,hc,
    show 0.2945-size N r ≤ Base57.pay N r from le_max_right _ _,
    show 0.2945-size N s ≤ Base57.pay N s from le_max_right _ _]


def low (a b : ℝ) := max a (0.411-b)
def top (a : ℝ) := (1-a)/2

private theorem locate (hn : threshold ≤ N) (hi : i ∈ core N a \ core N b) :
    ∃ y : ℝ, low a b ≤ y ∧ y < top a ∧
      ∀ c d : ℝ, c ≤ y → y < d → adjusted N i ≤ ticket N i a b c d := by
  have hprice := (C86N10.price hn hi).trans (min_le_right _ _)
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
  obtain ⟨r,s,q,pr,ps,pq,hr,hrs,hsq,hl,hu,heq,hmin,hfr,hfs,hne⟩ := C86N10.triple hn hi
  have hlt : size N r < b := by
    by_contra! hh
    exact hout (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,
      fun t ht => hh.trans (hmin t ht)⟩)
  have ht := two_price hn hi hfr hfs hne
  have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
  refine ⟨size N s,max_le (hr.trans hrs) (by linarith only [ht,hlt,hp]),
    by unfold top; linarith only [hr,hu,hsq],?_⟩
  intro c d hcs hsd
  suffices hi' : i ∈ indices N a b c d by
    rw [ticket,ite_eq_left hi',rate]
    exact le_min hprice (by linarith only [ht,hlt,hsd])
  by_cases hz : i ≤ z N
  · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
  obtain ⟨hm,pp⟩ := mem_filter.mp (C86N10.facts hn hi).1
  have hil := mem_range.mp hm
  have hm' : r*s ≤ N := (Nat.le_mul_of_pos_right _ pq.pos).trans (heq.le.trans (Nat.sub_le _ _))
  have hq' : q < N := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans heq.le)
    (Nat.sub_lt (pp.pos.trans hil) pp.pos)
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq',pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp
      (show 0.33333329 < size N q by linarith only [hl,hrs,hsq])⟩
  have hm : r*s ∈ leftSet N a b := by
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨r,Article169.Next75A03.mem_interval hn pr hr hlt,mem_image.mpr ⟨s,Article169.Next75A03.mem_interval hn ps hrs
      (by linarith only [hu,hsq]),rfl⟩⟩,hm'⟩
  have eq : N-r*s*q = i := by omega
  refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(r*s,q),?_,eq⟩))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hm,mem_image.mpr ⟨(r,s),mem_product.mpr ⟨Article169.Next75A03.mem_interval hn pr hr hlt,Article169.Next75A03.mem_interval hn ps hcs hsd⟩,rfl⟩⟩,hq⟩,
    heq.le.trans (Nat.sub_le _ _)⟩,show (N-r*s*q).Prime by rwa [eq]⟩,
    show z N < N-r*s*q by omega⟩

def width (a b : ℝ) := (b-a+1/10^12)/a

private theorem mass (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hc : 0.01 ≤ c) (hcd : c ≤ d) :
    ∑ m ∈ box N a b c d, (m:ℝ)⁻¹ ≤ width a b * width c d := by
  have hx := Article169.A85N10.harmonic hn ha hab
  have hy := Article169.A85N10.harmonic hn hc hcd
  simp only [one_div] at hx hy
  unfold width
  simp only [one_div]
  refine le_trans ?_ (mul_le_mul hx hy (sum_nonneg fun _ _ => by positivity)
    ((sum_nonneg (s:=interval N a b) (f:=fun r : ℕ => (r:ℝ)⁻¹) fun _ _ => by positivity).trans hx))
  refine (sum_le_sum_of_subset_of_nonneg (show box N a b c d ⊆
    (interval N a b ×ˢ interval N c d).image (fun x => x.1*x.2) from inter_subset_right)
    (fun _ _ _ => by positivity)).trans ?_
  have bound_image (T : Finset (ℕ × ℕ)) :
      (∑ r ∈ T.image (fun x => ((x.1*x.2):ℕ)), (↑r:ℝ)⁻¹) ≤ ∑ x ∈ T, ((↑(x.1*x.2):ℝ)⁻¹) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert m S hm ih =>
      rw [image_insert,sum_insert hm]
      by_cases h : m.1*m.2 ∈ S.image (fun x => x.1*x.2)
      · rw [insert_eq_of_mem h]
        exact ih.trans (le_add_of_nonneg_left (by positivity))
      rw [sum_insert h]
      exact add_le_add le_rfl ih
  refine (bound_image _).trans ?_
  rw [sum_product,sum_mul]
  refine le_of_eq (sum_congr rfl fun r _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by simp [mul_comm]

open C86N10 (partners region Good prime_eq dominates switch_bound)
open A86N09 (weight)
open Product85 (payment)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A85N10.pos_interval from A85N10

private def scale (b d : ℝ) := 1.00002 / max 0.33333329 (1-b-d)
private theorem scale_nn (b d : ℝ) : 0 ≤ scale b d :=
  div_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.33333329).trans (le_max_left _ _))

private theorem per_product (hn : threshold ≤ N) {r : ℕ} (hr : 0 < r) (hm : size N r ≤ b+d) :
    (partners N r).card * log N ≤ scale b d * N * (r:ℝ)⁻¹ := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  by_cases h : (partners N r).Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨hb,hb'⟩ := mem_filter.mp ht
    have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hb).1).2.pos
    have hlog : 0.33333329 * log N < log ((N:ℝ)/r) :=
      (mem_filter.mp hb).2.trans_le (log_le_log ht0
        ((le_div_iff₀ hr0).mpr (by rw [mul_comm]; exact_mod_cast hb')))
    have hL := Grid80.tall hn
    have hp := A86N16.prime_count (x := (N:ℝ)/r)
      (by linarith only [hL,hlog,log_le_sub_one_of_pos (div_pos hN hr0)])
      (by linarith only [hL,hlog]) (partners N r) (by
        intro i hi
        obtain ⟨hi,hri⟩ := mem_filter.mp hi
        refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hr0).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast hri)
    rw [div_eq_mul_inv] at hp
    rw [div_eq_mul_inv] at hlog
    have hl : 0 < log N := by linarith only [hL]
    have hbd : (1-b-d) * log N ≤ log ((N:ℝ) * (r:ℝ)⁻¹) := by
      rw [← div_eq_mul_inv,log_div hN.ne' hr0.ne']
      unfold size at hm
      linarith only [(div_le_iff₀ hl).mp hm]
    have hx : max 0.33333329 (1-b-d) * log N ≤ log ((N:ℝ) * (r:ℝ)⁻¹) := by
      rw [max_mul_of_nonneg _ _ hl.le]
      exact max_le hlog.le hbd
    have hh := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (partners N r).card)
    unfold scale
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.33333329) (le_max_left _ _))]
    linarith only [hp,hh]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    have hd := scale_nn b d
    positivity

private theorem local_sieve (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hS : Good N S) (hl : ∀ r ∈ S, size N r ≤ b+d) :
    ((largeSurvivors N S).card:ℝ) ≤
      (8.001618 * scale b d) * H N * (∑ r ∈ S, (r:ℝ)⁻¹) + H N / 10^241 := by
  have eq : ((region N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=S) (fun r hr =>
    per_product hn (r := r) ((Nat.zero_le _).trans_lt (hS r hr).1) (hl r hr))
  rw [← sum_mul,← mul_sum,← eq] at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he hS).trans (add_le_add ?_ le_rfl))
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr h)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)
  refine h1.trans ?_
  rw [show (8.001618 * CN N / log N) * (scale b d * N * (∑ r ∈ S, (r:ℝ)⁻¹) / log N)
    = (8.001618 * scale b d) * H N * (∑ r ∈ S, (r:ℝ)⁻¹) by unfold H; ring]

def price (a b c d : ℝ) :=
  ((8.001618 * scale b d) * (width a b * width c d) + 1/10^99) * rate b d

private theorem bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16675 ≤ a) (hab : a ≤ b) (hc : low a b ≤ c) (hd : c ≤ d) :
    (∑ i ∈ core N a \ core N b, ticket N i a b c d) ≤ price a b c d * H N := by
  have sub : box N a b c d ⊆ leftSet N a b := inter_subset_left
  have hh : ∀ m ∈ box N a b c d, size N m ≤ b+d := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp (mem_inter.mp hm).2
    obtain ⟨pr,_,hr⟩ := Article169.A85N10.pos_interval hn (mem_product.mp h).1
    obtain ⟨ps,_,hs⟩ := Article169.A85N10.pos_interval hn (mem_product.mp h).2
    change size N (r*s) ≤ b+d
    have e : size N (r*s) = size N r + size N s := by
      rw [size,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
      rfl
    rw [e]
    exact add_le_add hr.le hs.le
  have hh0 := scale_nn b d
  have hs := local_sieve hn he (S:=box N a b c d)
    (fun _ hm => C86N10.good_left hn (by linarith only [ha] : 0.166633 ≤ a) _ (sub hm)) hh
  have hx := (card_union_le _ _).trans (Nat.add_le_add (card_range (z N+1)).le
    (card_image_le (s:=largeSurvivors N (box N a b c d)) (f:=fun t => N-t.1*t.2)))
  have hy : ((indices N a b c d).card:ℝ) ≤
      ((z N+1:ℕ):ℝ) + ((largeSurvivors N (box N a b c d)).card:ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hx
  have hp := P13.hpos (above hn)
  have hm := mul_le_mul_of_nonneg_left (mass hn (by linarith only [ha] : 0.01 ≤ a) hab
    (by unfold low at hc; linarith only [ha,(max_le_iff.mp hc).1] : 0.01 ≤ c) hd)
    (by positivity : 0 ≤ (8.001618 * scale b d) * H N)
  have hr : 0 ≤ rate b d := le_min (by linarith only [ha,hab])
    (by unfold low at hc; linarith only [(max_le_iff.mp hc).2,hd])
  have hh : ((indices N a b c d).card:ℝ) ≤
      ((8.001618 * scale b d) * (width a b * width c d) + 1/10^99) * H N := by
    push_cast at hy
    linarith only [hs,hy,hm,Product86.cutoff_small hn,hp]
  unfold ticket
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hk : (({i ∈ core N a \ core N b | i ∈ indices N a b c d}).card:ℝ) ≤
      (indices N a b c d).card := Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  exact (mul_le_mul_of_nonneg_right (hk.trans hh) hr).trans_eq (by unfold price; ring)

private theorem tnn (ha : 0.16675 ≤ a) (hab : a ≤ b) (hd : low a b ≤ d) (N i : ℕ) :
    0 ≤ ticket N i a b c d := by
  unfold ticket
  split
  · exact le_min (by linarith only [ha,hab])
      (by unfold low at hd; linarith only [(max_le_iff.mp hd).2])
  exact le_rfl

def packet (a b : ℝ) :=
  let l := low a b
  let w := (0.2945-l)/4
  price a b l (l+w) + price a b (l+w) (l+2*w) + price a b (l+2*w) (l+3*w) +
  price a b (l+3*w) 0.2945 + price a b 0.2945 (top a)

theorem band (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16675 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    bill N a - bill N b ≤ packet a b * H N := by
  let l := low a b
  let w := (0.2945-l)/4
  have hl : l ≤ 0.2945 := max_le (hab.trans hb) (by linarith only [ha,hab])
  have h0 : l ≤ l+w := by unfold w; linarith only [hl]
  have h1 : l+w ≤ l+2*w := by linarith only [h0]
  have h2 : l+2*w ≤ l+3*w := by linarith only [h0]
  have h3 : l+3*w ≤ 0.2945 := by unfold w; linarith only [hl]
  have h4 : 0.2945 ≤ top a := by unfold top; linarith only [hab,hb]
  have e1 := h0.trans h1
  have e2 := e1.trans h2
  have e4 := hl.trans h4
  have h := add_le_add (add_le_add (add_le_add (add_le_add
    (bound hn he ha hab le_rfl h0) (bound hn he ha hab h0 h1))
    (bound hn he ha hab e1 h2)) (bound hn he ha hab e2 h3)) (bound hn he ha hab hl h4)
  simp only [← add_mul,← sum_add_distrib] at h
  rw [bill,bill,← sum_sdiff_eq_sub (C86N10.core_mono N hab)]
  refine le_trans ?_ h
  refine sum_le_sum fun i hi => ?_
  obtain ⟨y,hy,hu,hy'⟩ := locate hn hi
  have A := tnn (c:=l) ha hab h0 N i
  have B := tnn (c:=l+w) ha hab e1 N i
  have C := tnn (c:=l+2*w) ha hab e2 N i
  have D := tnn (c:=l+3*w) ha hab hl N i
  have E := tnn (c:=0.2945) ha hab e4 N i
  rcases lt_or_ge y (l+w) with h|h
  · linarith only [hy' l _ hy h,B,C,D,E]
  rcases lt_or_ge y (l+2*w) with j|j
  · linarith only [hy' _ _ h j,A,C,D,E]
  rcases lt_or_ge y (l+3*w) with k|k
  · linarith only [hy' _ _ j k,A,B,D,E]
  rcases lt_or_ge y 0.2945 with m|m
  · linarith only [hy' _ _ k m,A,B,C,E]
  linarith only [hy' _ _ m hu,A,B,C,D]

#print axioms band

private def priceQ (a b c d : ℚ) :=
  ((8.001618 * (1.00002 / max 0.33333329 (1-b-d))) * (((b-a+1/10^12)/a) * ((d-c+1/10^12)/c)) + 1/10^99) *
    min (b-0.1165) (b+d-0.411)
private def packetQ (a b : ℚ) :=
  let l := max a (0.411-b)
  let w := (0.2945-l)/4
  priceQ a b l (l+w) + priceQ a b (l+w) (l+2*w) + priceQ a b (l+2*w) (l+3*w) +
  priceQ a b (l+3*w) 0.2945 + priceQ a b 0.2945 ((1-a)/2)

private theorem packet_cast (x y : ℚ) : (packetQ x y:ℝ) = packet x y := by
  unfold packetQ packet low top
  dsimp only
  unfold priceQ price rate width scale
  push_cast
  norm_num

private theorem step (hn : threshold ≤ N) (he : Even N) (x y v : ℚ)
    (h : 0.16675 ≤ x ∧ x ≤ y ∧ y ≤ 0.2945 ∧ packetQ x y ≤ v) :
    bill N (x:ℝ) - bill N (y:ℝ) ≤ (v:ℝ) * H N := by
  obtain ⟨hx,hxy,hy,hv⟩ := h
  have ha := Rat.cast_le (K:=ℝ) |>.mpr hx
  have hb := Rat.cast_le (K:=ℝ) |>.mpr hy
  push_cast at ha hb
  refine (band hn he ha (by exact_mod_cast hxy) hb).trans
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  rw [← packet_cast]
  exact_mod_cast hv


/- 64 intervals for the least exponent, five intervals for the second.
Each rational cost certificate is checked by kernel reduction. -/
private theorem slab0 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.16675 - bill N 0.18271875 ≤ 0.053853608 * H N := by
  have e0 := step hn he 0.16675 0.16874609375 0.006114612 (by decide +kernel)
  have e1 := step hn he 0.16874609375 0.1707421875 0.006294783 (by decide +kernel)
  have e2 := step hn he 0.1707421875 0.17273828125 0.006472854 (by decide +kernel)
  have e3 := step hn he 0.17273828125 0.174734375 0.006648964 (by decide +kernel)
  have e4 := step hn he 0.174734375 0.17673046875 0.006823249 (by decide +kernel)
  have e5 := step hn he 0.17673046875 0.1787265625 0.006995840 (by decide +kernel)
  have e6 := step hn he 0.1787265625 0.18072265625 0.007166863 (by decide +kernel)
  have e7 := step hn he 0.18072265625 0.18271875 0.007336443 (by decide +kernel)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7]

private theorem slab1 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.18271875 - bill N 0.1986875 ≤ 0.064661189 * H N := by
  have e8 := step hn he 0.18271875 0.18471484375 0.007504698 (by decide +kernel)
  have e9 := step hn he 0.18471484375 0.1867109375 0.007671745 (by decide +kernel)
  have e10 := step hn he 0.1867109375 0.18870703125 0.007837697 (by decide +kernel)
  have e11 := step hn he 0.18870703125 0.190703125 0.008002665 (by decide +kernel)
  have e12 := step hn he 0.190703125 0.19269921875 0.008166757 (by decide +kernel)
  have e13 := step hn he 0.19269921875 0.1946953125 0.008330078 (by decide +kernel)
  have e14 := step hn he 0.1946953125 0.19669140625 0.008492731 (by decide +kernel)
  have e15 := step hn he 0.19669140625 0.1986875 0.008654818 (by decide +kernel)
  push_cast at e8 e9 e10 e11 e12 e13 e14 e15
  linarith only [e8,e9,e10,e11,e12,e13,e14,e15]

private theorem slab2 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.1986875 - bill N 0.21465625 ≤ 0.074146218 * H N := by
  have e16 := step hn he 0.1986875 0.20068359375 0.008816438 (by decide +kernel)
  have e17 := step hn he 0.20068359375 0.2026796875 0.008977689 (by decide +kernel)
  have e18 := step hn he 0.2026796875 0.20467578125 0.009138667 (by decide +kernel)
  have e19 := step hn he 0.20467578125 0.206671875 0.009293404 (by decide +kernel)
  have e20 := step hn he 0.206671875 0.20866796875 0.009378580 (by decide +kernel)
  have e21 := step hn he 0.20866796875 0.2106640625 0.009453059 (by decide +kernel)
  have e22 := step hn he 0.2106640625 0.21266015625 0.009517166 (by decide +kernel)
  have e23 := step hn he 0.21266015625 0.21465625 0.009571215 (by decide +kernel)
  push_cast at e16 e17 e18 e19 e20 e21 e22 e23
  linarith only [e16,e17,e18,e19,e20,e21,e22,e23]

private theorem slab3 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.21465625 - bill N 0.230625 ≤ 0.077400051 * H N := by
  have e24 := step hn he 0.21465625 0.21665234375 0.009615502 (by decide +kernel)
  have e25 := step hn he 0.21665234375 0.2186484375 0.009650310 (by decide +kernel)
  have e26 := step hn he 0.2186484375 0.22064453125 0.009675907 (by decide +kernel)
  have e27 := step hn he 0.22064453125 0.222640625 0.009692549 (by decide +kernel)
  have e28 := step hn he 0.222640625 0.22463671875 0.009700479 (by decide +kernel)
  have e29 := step hn he 0.22463671875 0.2266328125 0.009699929 (by decide +kernel)
  have e30 := step hn he 0.2266328125 0.22862890625 0.009691118 (by decide +kernel)
  have e31 := step hn he 0.22862890625 0.230625 0.009674257 (by decide +kernel)
  push_cast at e24 e25 e26 e27 e28 e29 e30 e31
  linarith only [e24,e25,e26,e27,e28,e29,e30,e31]

private theorem slab4 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.230625 - bill N 0.24659375 ≤ 0.075882417 * H N := by
  have e32 := step hn he 0.230625 0.23262109375 0.009649544 (by decide +kernel)
  have e33 := step hn he 0.23262109375 0.2346171875 0.009617169 (by decide +kernel)
  have e34 := step hn he 0.2346171875 0.23661328125 0.009577313 (by decide +kernel)
  have e35 := step hn he 0.23661328125 0.238609375 0.009530146 (by decide +kernel)
  have e36 := step hn he 0.238609375 0.24060546875 0.009475832 (by decide +kernel)
  have e37 := step hn he 0.24060546875 0.2426015625 0.009414525 (by decide +kernel)
  have e38 := step hn he 0.2426015625 0.24459765625 0.009346373 (by decide +kernel)
  have e39 := step hn he 0.24459765625 0.24659375 0.009271515 (by decide +kernel)
  push_cast at e32 e33 e34 e35 e36 e37 e38 e39
  linarith only [e32,e33,e34,e35,e36,e37,e38,e39]

private theorem slab5 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.24659375 - bill N 0.2625625 ≤ 0.070713138 * H N := by
  have e40 := step hn he 0.24659375 0.24858984375 0.009190083 (by decide +kernel)
  have e41 := step hn he 0.24858984375 0.2505859375 0.009102204 (by decide +kernel)
  have e42 := step hn he 0.2505859375 0.25258203125 0.009007994 (by decide +kernel)
  have e43 := step hn he 0.25258203125 0.254578125 0.008907569 (by decide +kernel)
  have e44 := step hn he 0.254578125 0.25657421875 0.008801033 (by decide +kernel)
  have e45 := step hn he 0.25657421875 0.2585703125 0.008688487 (by decide +kernel)
  have e46 := step hn he 0.2585703125 0.26056640625 0.008570027 (by decide +kernel)
  have e47 := step hn he 0.26056640625 0.2625625 0.008445741 (by decide +kernel)
  push_cast at e40 e41 e42 e43 e44 e45 e46 e47
  linarith only [e40,e41,e42,e43,e44,e45,e46,e47]

private theorem slab6 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.2625625 - bill N 0.27853125 ≤ 0.062418090 * H N := by
  have e48 := step hn he 0.2625625 0.26455859375 0.008315715 (by decide +kernel)
  have e49 := step hn he 0.26455859375 0.2665546875 0.008180026 (by decide +kernel)
  have e50 := step hn he 0.2665546875 0.26855078125 0.008038749 (by decide +kernel)
  have e51 := step hn he 0.26855078125 0.270546875 0.007891953 (by decide +kernel)
  have e52 := step hn he 0.270546875 0.27254296875 0.007739703 (by decide +kernel)
  have e53 := step hn he 0.27254296875 0.2745390625 0.007582059 (by decide +kernel)
  have e54 := step hn he 0.2745390625 0.27653515625 0.007419077 (by decide +kernel)
  have e55 := step hn he 0.27653515625 0.27853125 0.007250808 (by decide +kernel)
  push_cast at e48 e49 e50 e51 e52 e53 e54 e55
  linarith only [e48,e49,e50,e51,e52,e53,e54,e55]

private theorem slab7 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.27853125 - bill N 0.29450 ≤ 0.051328056 * H N := by
  have e56 := step hn he 0.27853125 0.28052734375 0.007077298 (by decide +kernel)
  have e57 := step hn he 0.28052734375 0.2825234375 0.006898593 (by decide +kernel)
  have e58 := step hn he 0.2825234375 0.28451953125 0.006714729 (by decide +kernel)
  have e59 := step hn he 0.28451953125 0.286515625 0.006525744 (by decide +kernel)
  have e60 := step hn he 0.286515625 0.28851171875 0.006331667 (by decide +kernel)
  have e61 := step hn he 0.28851171875 0.2905078125 0.006132527 (by decide +kernel)
  have e62 := step hn he 0.2905078125 0.29250390625 0.005928348 (by decide +kernel)
  have e63 := step hn he 0.29250390625 0.29450 0.005719150 (by decide +kernel)
  push_cast at e56 e57 e58 e59 e60 e61 e62 e63
  linarith only [e56,e57,e58,e59,e60,e61,e62,e63]

theorem trimmed (hn : threshold ≤ N) (he : Even N) :
    bill N 0.16675 - bill N 0.2945 ≤ 0.530402767 * H N := by
  linarith only [slab0 hn he,slab1 hn he,slab2 hn he,slab3 hn he,slab4 hn he,
    slab5 hn he,slab6 hn he,slab7 hn he]

theorem total (hn : threshold ≤ N) (he : Even N) :
    bill N 0.16675 ≤ 0.586125767 * H N := by
  linarith only [C86N10.closed_slice hn he,slab0 hn he,slab1 hn he,slab2 hn he,slab3 hn he,slab4 hn he,slab5 hn he,slab6 hn he,slab7 hn he]

#print axioms total
end Tiles

theorem clear_upper (hn : threshold ≤ N) (he : Even N) :
    clear N ≤ 0.586125767 * H N := by
  have sub : blank N ⊆ C86N10.core N 0.16675 := by
    intro p hp
    obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,hb,fun _ hr => ((C86N01.geometry hn hp).2 _ hr).2.2⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (f:=adjusted N) ?_) ?_
  · exact fun _ hp _ => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le
  change C86N10.bill N 0.16675 ≤ _
  linarith only [Tiles.total hn he,P13.hpos (above hn)]

theorem zero_upper (hn : threshold ≤ N) (he : Even N) :
    zeroBill N + reserve N + unused N ≤ 0.669265767 * H N := by
  linarith only [zero_price hn he,clear_upper hn he]

theorem left_upper (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + kept N + outside N + reserve N + sideCredit N ≤ 0.996003761 * H N := by
  linarith only [left_credit hn he,clear_upper hn he]

#print axioms zero_upper
#print axioms left_upper

private theorem removed (hn : threshold ≤ N) :
    Close87.net N + C86N10.bill N 0.2945 ≤ Close87.left N := by
  have sub : Panel87.remaining N ⊆ Cut87.plain N := by
    intro p hp
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1).1
  have core : C86N10.core N 0.2945 ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,hb,hq⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    obtain ⟨q,hm⟩ := card_eq_one.mp (C86N02.single_rank hn h).2.2
    have hm' : q ∈ marks N p := hm.symm ▸ mem_singleton_self q
    obtain ⟨hr,hd⟩ := mem_filter.mp hm'
    obtain ⟨pr,_,_,hu⟩ := Article169.A81N07.facts hn hr
    have hs := (mem_filter.mp (fs hn (mem_filter.mp (mem_filter.mp ht).1).1)).1
    have h' := hq q (Nat.mem_primeFactors.mpr ⟨pr,hd,
      (zero_lt_one.trans (mem_filter.mp hs).2.1).ne'⟩)
    linarith only [h',hu]
  have hdis : Disjoint (Panel87.remaining N) (C86N10.core N 0.2945) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
  have h := sum_le_sum_of_subset_of_nonneg (f:=adjusted N) (union_subset sub core)
    (fun _ hp _ => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2.le)
  rw [sum_union hdis] at h
  unfold Close87.net Close87.left Cut87.bill C86N10.bill C86N02.rest
  unfold Cut87.plain at h
  linarith only [h]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + kept N + outside N + reserve N + sideCredit N ≤ 0.940280761 * H N := by
  have sub : blank N ⊆ C86N10.core N 0.16675 := by
    intro p hp
    obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,hb,fun _ hr => ((C86N01.geometry hn hp).2 _ hr).2.2⟩
  have hl : clear N ≤ C86N10.bill N 0.16675 :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ hp _ =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le)
  linarith only [removed hn,Tiles.trimmed hn he,hl,left_credit hn he]

theorem thin_upper (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + kept N + idle N + reserve N + unused N ≤ 1.078313488 * H N := by
  linarith only [thin_credit hn he,zero_upper hn he]

#print axioms net_upper
#print axioms thin_upper
end Article169.A88N08
