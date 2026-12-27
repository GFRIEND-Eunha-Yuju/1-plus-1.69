import Close84
import A81N07
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A85N11
open Finset Sift Base57 BQ16 Charge55 Balance78
open A81N07 (u hits paid selected missed)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A81N07.small_price Article169.A81N07.free_sub from A81N07
variable {N p : ℕ}
open private Article169.A81N07.side_cnt Article169.A81N07.mid_cnt
  Article169.A81N07.facts Article169.A81N07.cnt from A81N07
open Real
/-- If the two marks exhaust the factorization, the complement is tiny.
This avoids charging a missing mark to the sought-after count. -/
theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N) (hh : 0 < hits N p) :
    N-p ≤ Side75A09.cutoff N := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hv := (mem_filter.mp ha).1
  have hm := (mem_filter.mp hv).2.1
  have hm0 := zero_lt_one.trans hm
  rw [hits,← Article169.A81N07.side_cnt hn hv,← Article169.A81N07.mid_cnt hn] at hh
  unfold Article169.A81N07.cnt at hh
  rw [← Nat.cast_mul,Nat.cast_pos] at hh
  have both {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
    constructor <;> by_contra! hz <;> rw [Nat.eq_zero_of_le_zero hz] at h <;> simp at h
  obtain ⟨hr,hs⟩ := both hh
  obtain ⟨r,hr⟩ := card_pos.mp hr
  obtain ⟨s,hs⟩ := card_pos.mp hs
  obtain ⟨hr,dr⟩ := mem_filter.mp hr
  obtain ⟨hs,ds⟩ := mem_filter.mp hs
  obtain ⟨pr,_,_,ur⟩ := Article169.A81N07.facts hn hr
  obtain ⟨ps,_,ls,us⟩ := Article169.A81N07.facts hn hs
  have hnq : r ≠ s := by rintro rfl; exact ur.not_ge ls
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    exact insert_subset (Nat.mem_primeFactors.mpr ⟨pr,dr,hm0.ne'⟩)
      (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨ps,ds,hm0.ne'⟩))
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  have eq := eq_of_subset_of_card_le hsub (by rw [hk,card_pair hnq]; exact hlen)
  rw [← eq,sum_pair hnq] at hsize
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.30125 * log N :=
    (div_lt_iff₀ hL).mp (show V04.size N (N-p) < 0.30125 by linarith only [ur,us,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [hL,hu,h,he]

theorem incidence (hn : threshold ≤ N) (he : Even N) :
    0.12997418 * H N ≤ (∑ p ∈ Unified77.free N, hits N p) +
      1.000000000001 * A81N07.localErr N 0.1345 0.185 + H N / 10^150 := by
  let S := (missed N).filter fun p => 0 < hits N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, hits N p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      rw [hits,← Nat.cast_mul]
      exact_mod_cast (show Base60.b N p * u N p ≤ 1 by
        have : Base60.b N p ≤ 2 := by omega
        interval_cases (Base60.b N p) <;> omega)
    linarith
  have h := A81N07.paid_lower hn he
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  linarith only [h,hsum,ht]
#print axioms incidence

/-- The old fee plus this new pair price has constant pair coefficient.
The 222 cubic is left intact. -/
def pair (N p : ℕ) : ℝ :=
  0.0714 * (countAt N p 1).choose 2 +
  0.0859 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.1004 * (countAt N p 2).choose 2

private theorem choose_table : ∀ x ∈ range 12, ∀ y ∈ range 12,
    (x+y).choose 2 = x.choose 2 + x*y + y.choose 2 := by decide +kernel

theorem paid_pair (hs : p ∈ V20.survivors N) :
    pair N p + Balance78.fee N p = 0.1559 * (Base60.b N p).choose 2 +
      0.0115 * (countAt N p 2).choose 3 := by
  have h := Clip76.cap hs
  rw [Article169.BQ16.side_eq hs,choose_table _ (mem_range.mpr (by omega)) _
    (mem_range.mpr (by omega))]
  unfold pair Balance78.fee units
  push_cast
  ring

def adjusted (N p : ℕ) : ℝ :=
  weight N p + 0.03875 * hits N p - pair N p

theorem adjusted_eq (hf : p ∈ Unified77.free N) (hn : threshold ≤ N) :
    adjusted N p = Exact78.raw N p + 0.03875 * hits N p -
      0.1559 * (Base60.b N p).choose 2 - 0.0115 * (countAt N p 2).choose 3 := by
  have h := paid_pair (mem_inter.mp (Support77.clean hn hf)).1
  unfold adjusted Balance78.weight
  linarith only [h]

open private Article169.A81N07.rank_price from A81N07
private theorem table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 3 ≤ b →
    let d := 3875*(b*t) + 9656*b.choose 2 + 2600*(b-1).choose 3
    17800 + d ≤ 15590*b.choose 2 + 12775*t ∨
    117800 + d ≤ 15590*b.choose 2 + 10500*b + 29450*t := by decide +kernel

/-- A surplus on each free row with three or more sides, with a
further refund starting at four. No estimate on its cardinality is assumed. -/
theorem many (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hb : 3 ≤ Base60.b N p) :
    adjusted N p + 0.09656 * (Base60.b N p).choose 2 +
      0.026 * (Base60.b N p - 1).choose 3 + 0.0115 * (countAt N p 2).choose 3 ≤ 0 := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hh : Base60.b N p + u N p ≤ 11 := by
    rw [Article169.BQ16.side_eq hs,u]
    have := Clip76.cap hs
    omega
  have ht := table (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh hb
  dsimp only at ht
  rw [adjusted_eq hf hn,hits]
  rcases ht with ht|ht
  · have h := (Nat.cast_le (α:=ℝ)).mpr ht
    push_cast at h
    linarith only [h,Article169.A81N07.small_price hn hf]
  have h := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at h
  have eq := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at eq
  linarith only [h,eq,Article169.A81N07.rank_price hn hf,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

/-- Each remaining two-side row has no medium mark. Each single-side
row with a medium mark has weight at most half of the old cap. -/
theorem active (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (ha : 0 < adjusted N p) :
    (p ∈ Balance78.rows N ∨ Base60.b N p = 1 ∧ u N p = 1 ∧
      (N-p).primeFactorsList.length ≤ 4) ∧
    (Base60.b N p = 0 ∧ adjusted N p = weight N p ∨
     Base60.b N p = 1 ∧ u N p ≤ 1 ∧ adjusted N p ≤ 0.178 - 0.089 * u N p ∨
     Base60.b N p = 2 ∧ u N p = 0 ∧ adjusted N p ≤ 0.0221) := by
  have hcap := Article169.A81N07.small_price hn hf
  have eq := adjusted_eq hf hn
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
  have hb : Base60.b N p ≤ 2 := by
    by_contra! h
    linarith only [ha,many hn hf h,hc,Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((Base60.b N p-1).choose 3)]
  constructor
  · have hnn : 0 ≤ pair N p := by unfold pair; positivity
    have hw := show adjusted N p = weight N p + 0.03875 * hits N p - pair N p from rfl
    by_cases h : 0 < u N p ∧ 0 < Base60.b N p
    · have hu : (1:ℝ) ≤ u N p := by exact_mod_cast h.1
      have hb' : Base60.b N p = 1 := by
        by_contra hn'
        norm_num [hits,show Base60.b N p = 2 by omega,Nat.choose] at eq
        linarith only [hu,hcap,ha,eq,hc]
      have h1 : u N p = 1 := by
        by_contra hn'
        have hu' : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
        norm_num [hits,hb',Nat.choose] at eq
        linarith only [hu',hcap,ha,eq,hc]
      right
      refine ⟨hb',h1,?_⟩
      by_contra! hr
      have hk : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
        exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
      have hs := (mem_inter.mp (Support77.clean hn hf)).1
      have hbR : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by
        rw [Article169.BQ16.side_eq hs] at hb'
        exact_mod_cast hb'
      norm_num [hits,hb',h1,Nat.choose,Exact78.raw] at eq
      linarith only [eq,ha,hc,hk,hbR,BG09.score_rank (Support77.clean hn hf),Exact78.side_cap N p,
        Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
    left
    refine mem_filter.mpr ⟨hf,?_⟩
    have hn0 : hits N p = 0 := by
      rcases show Base60.b N p = 0 ∨ u N p = 0 by omega with e|e <;> simp [hits,e]
    linarith only [ha,hw,hn0,hnn]
  interval_cases h : Base60.b N p
  · left
    have hs := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
    simp [adjusted,hits,pair,h,show countAt N p 1 = 0 by omega,
      show countAt N p 2 = 0 by omega]
  · right; left
    norm_num [hits,h,Nat.choose] at eq
    refine ⟨rfl,?_,by linarith only [eq,hcap,hc]⟩
    by_contra! hg
    have hu : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
    linarith only [hu,eq,ha,hcap,hc]
  right; right
  norm_num [hits,h,Nat.choose] at eq
  refine ⟨rfl,?_,by linarith only [eq,hcap,hc,Nat.cast_nonneg (α:=ℝ) (u N p)]⟩
  by_contra hg
  have hu : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
  linarith only [hu,eq,ha,hcap,hc]

def live (N : ℕ) := (Unified77.free N).filter fun p => 0 < adjusted N p
def rest (N : ℕ) := ∑ p ∈ live N, adjusted N p
def returned (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ Unified77.free N, (pair N p + Balance78.fee N p)) +
  ∑ p ∈ Unified77.free N, max (-adjusted N p) 0

theorem ranks (hn : threshold ≤ N) (hp : p ∈ live N) :
    (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 := by
  obtain ⟨hf,ha⟩ := mem_filter.mp hp
  rcases (active hn hf ha).1 with hr|⟨_,_,h⟩
  · exact (Cover78.geometry hn hr).2.2.2.1
  have := (Pricing.live_rank hn (mem_filter.mp hf).1).1
  omega

theorem returned_floor (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N \ Unified77.free N, (0.1559:ℝ) * (Base60.b N p).choose 2) +
    (∑ p ∈ Unified77.free N with 3 ≤ Base60.b N p,
      ((0.09656:ℝ) * (Base60.b N p).choose 2 + (0.026:ℝ) * (Base60.b N p-1).choose 3)) +
    0.0115 * Fine66.cube N 2 ≤ returned N := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  rw [Fine66.cube,← sum_sdiff hs,mul_add,mul_sum,mul_sum,add_add_add_comm,returned]
  apply add_le_add
  · rw [← sum_add_distrib]
    exact sum_le_sum fun p hp => (paid_pair (mem_sdiff.mp hp).1).symm.le
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · rename_i hb
    exact le_trans (by linarith only [many hn hp hb]) (le_max_left _ _)
  rename_i hb
  have he := Article169.BQ16.side_eq (hs hp)
  rw [Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
  simp

theorem returned_nn (N : ℕ) : 0 ≤ returned N :=
  add_nonneg (sum_nonneg fun _ _ => by unfold pair Balance78.fee; positivity)
    (sum_nonneg fun _ _ => le_max_right _ _)

theorem account (hn : threshold ≤ N) :
    charge N - rebate N + returned N + 0.03875 * (∑ p ∈ Unified77.free N, hits N p) =
      rest N + ∑ p ∈ V20.survivors N, pair N p := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  have ha : rest N = (∑ p ∈ Unified77.free N, adjusted N p) +
      ∑ p ∈ Unified77.free N, max (-adjusted N p) 0 := by
    rw [rest,live,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · next h => rw [max_eq_right (by linarith only [h]),add_zero]
    next h => rw [max_eq_left (by linarith only [h]),add_neg_cancel]
  have had : (∑ p ∈ Unified77.free N, adjusted N p) = Exact78.signed N -
      (∑ p ∈ Unified77.free N, Balance78.fee N p) +
      0.03875 * (∑ p ∈ Unified77.free N, hits N p) - ∑ p ∈ Unified77.free N, pair N p := by
    simp only [adjusted,Balance78.weight,Exact78.signed,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have h := Balance78.separate hn
  rw [spent,← sum_sdiff hs] at h
  rw [ha,had,returned,sum_add_distrib,← sum_sdiff hs]
  linarith only [h]

/-- The upper pair sieve and the lower side/medium sieve have opposite
signs. Their errors are kept separate here. -/
theorem budget (hn : threshold ≤ N) (he : Even N) :
    charge N - rebate N + returned N ≤ rest N +
      0.035277223752678174 * H N + 0.100400000000002 * R70A12.markedErr N +
      0.03875000000003875 * A81N07.localErr N 0.1345 0.185 := by
  obtain ⟨a,b,c,ha,hb,hc,hs,h1,h2,h3⟩ := A78N13.pair_prices hn he
  have h := account hn
  simp only [pair,sum_add_distrib,← mul_sum] at h
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h,h1,h2,h3,ha,hb,hc,hs,incidence hn he,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    charge N - rebate N + returned N ≤ rest N +
      0.035277223752678174 * H N + 0.139150000000041 * totalErr N := by
  linarith only [budget hn he,R70A12.marked_le N,A81N07.localErr_le N 0.1345 0.185,
    Band55.total_nonneg N]

#print axioms ranks
#print axioms returned_floor
#print axioms budget
#print axioms net

set_option maxHeartbeats 900000
open Duo55 Kernel53 Scheme53 Ideal53 Ux17
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A78N13.main_bounds Article169.A78N13.pair_debits
  Article169.A78N13.debit Article169.A78N13.nn Article169.A78N13.same
  Article169.A78N13.mixed from A78N13
open private Article169.Mixed79.mixed_abs_sum from Mixed79
open private Article169.A78N02.scale from A78N02
open private Article169.Next75A19.strip_mass Article169.Next75A19.mass from Next75A19
open private Article169.A81N07.main Article169.A81N07.rad Article169.A81N07.delta
  Article169.A81N07.inj Article169.A81N07.region Article169.A81N07.X
  Article169.A81N07.base_lower Article169.A81N07.rectangle Article169.A81N07.row_price
  Article169.A81N07.mass Article169.A81N07.mlog from A81N07
open A81N07 (box d left right actual)
variable {L : Finset ℕ} {Y : ℝ}
open Core53 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear Moment79
open V04 (size)
open private Article169.A81N07.moment from A81N07
open private Article169.Next75A19.strip from Next75A19
attribute [local irreducible] Mertens52.eps

private theorem corrected_pairs (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N L Y) :
    Article169.A78N13.debit N (duo N) ≤
    1.00000000000001 * Bias79.error N (modulus L) Y + 0.00000169 * H N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hu (t : Finset ℕ) (ht : t ∈ duo N) : (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans ((BE07.support hn ht).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ duo N) :
      |T04.beta true N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  refine le_trans (Article169.Mixed79.mixed_abs_sum (s:=duo N) (D:=BE07.radius N)
    hn he hM (fun _ ht => width_le hn (BE07.support hn ht))
    (fun _ ht => by rw [(mem_powersetCard.mp ht).2]; decide)
    (fun _ ht => BD08.fits_some hn ht) hu (fun _ => true) (by norm_num) hb) ?_
  have hh : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold Bias79.hard at hh
  linarith only [hh]

namespace Shift
open Bias79 (Model bias)
variable {B : Finset ℕ} {q m : ℕ}
private theorem sub (N : ℕ) : small N ordinary ⊆ small N 0.105 := by
  intro p hp
  obtain ⟨h,h',h''⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,h'.trans_le (by norm_num [ordinary]),h''⟩

private theorem part (h : Model N B Y) (hs : separated N m 0.105)
    (hq : q ∈ (modulus (small N 0.105)).divisors) :
    bias (modulus B) Y (Nat.lcm m q) =
      (Y / m.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime m (modulus (small N 0.105)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N 0.105
  have hb := fun p (hh : p ∈ B) ↦ hp p ((sub N) (h.sub hh))
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N 0.105))
  rw [show (modulus (small N 0.105)).primeFactors = small N 0.105 from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ m*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime m :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p ((sub N) (h.sub h')))).symm
    constructor
    · intro a
      have he := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left a) (Nat.pos_of_mem_divisors hq).ne'
      rwa [show (modulus B).primeFactors = B from Nat.primeFactors_prod hb] at he
    · intro a
      have hx : modulus B ∣ ∏ p ∈ q.primeFactors, p := prod_dvd_prod_of_subset _ _ _ a
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hx
      exact dvd_mul_of_dvd_right hx _
  simp only [hq'.lcm_eq_mul,bias,hdiv]
  split
  · rw [S09.gMul_gShift hsq,Nat.totient_mul hq',Nat.cast_mul]
    ring
  · ring

private def change (N b : ℕ) (Y : ℝ) (up : Bool) (D : ℝ) (m : ℕ) :=
  ∑ q ∈ (modulus (small N 0.105)).divisors,
    Kernel53.coeff up N 0.105 D q * Bias79.rest N b Y (Nat.lcm m q)

private theorem split_test (h : Model N B Y) (hs : separated N m 0.105) (up : Bool) (D : ℝ) :
    test up N m 0.105 D (realAP N) - center up N m 0.105 D =
    change N (modulus B) Y up D m + (Y / m.totient) *
      response (small N 0.105) B gShift (Kernel53.coeff up N 0.105 D) := by
  rw [test_eq hs,change,response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [Bias79.rest,part h hs hq]
  ring

private theorem estimate (hn : threshold ≤ N) (he : Even N) (h : Model N B Y)
    (hs : separated N m 0.105) (up : Bool) (D : ℝ) :
    |test up N m 0.105 D (realAP N) - center up N m 0.105 D| ≤
      |change N (modulus B) Y up D m| +
      (1/10^8 * (T09.X N * Q11.density (small N 0.105))) * (1 / m.totient) := by
  rw [split_test h hs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m.totient : (0:ℝ) ≤ m.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (Smooth79.response_le hn he (by norm_num) (h.sub.trans (sub N)) h.big up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring


private theorem injective_sum (hn : threshold ≤ N) (c : ℝ) (hc : 0 < c) (b : ℕ) (Y : ℝ)
    (up : Bool) (S : Finset ℕ) (G : ℕ → ℝ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ separated N m c)
    (hs : ∀ m ∈ S, (m:ℝ) * level N c (G m) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |∑ q ∈ (modulus (small N c)).divisors, Kernel53.coeff up N c (G d) q *
      Bias79.rest N b Y (Nat.lcm d q)|) ≤ Bias79.error N b Y ∧ S ⊆ Wider51.slice N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff up N c (G x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := G d) hn hc up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))

  have ht : (∑ d ∈ S, |∑ q ∈ P, w (d,q) * Bias79.rest N b Y (F (d,q))|) ≤ (∑ m ∈ Wider51.slice N, |Bias79.rest N b Y m|) := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Bias79.rest N b Y (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Bias79.rest N b Y (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Bias79.rest N b Y m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := G x.1) hn hc up
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ level N c (G d) :=
      (one_le_rpow hN hc.le).trans (le_max_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        ((hs d hd).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))))⟩,(hf d hd).2.1⟩

  exact ⟨ht,hs'⟩

private theorem test_price (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (up : Bool) (m : ℕ) (T : ℝ) (hs : separated N m 0.105) :
    |test up N m 0.105 T (realAP N) - price up N m 0.105 T (T09.X N)| ≤
      |change N (modulus B) Y up T m| +
       (1/10^8 * (T09.X N * Q11.density (small N 0.105))) * (1 / m.totient) +
       0.000001 * |Bias79.rest N (modulus B) Y m| := by
  refine (abs_sub_le _ (Ux17.center up N m 0.105 T) _).trans
    (add_le_add (estimate hn he hM hs _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  have hsep : separated N m ordinary := fun p hp => hs p (sub N hp)
  rw [Bias79.zero_base hM hsep]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact A81N07.small_beta hn he (by norm_num) (by norm_num) _ _

private theorem collect (S : Finset ℕ) (f g h w : ℕ → ℝ) (C E : ℝ)
    (hg : (∑ m ∈ S, g m) ≤ E) (hh : (∑ m ∈ S, h m) ≤ E)
    (hr : ∀ m ∈ S, f m ≤ g m + C * w m + 0.000001 * h m) :
    (∑ m ∈ S, f m) ≤ 1.000001 * E + C * ∑ m ∈ S, w m := by
  have ht := sum_le_sum hr
  simp only [sum_add_distrib,← mul_sum] at ht
  linarith only [ht,hg,hh]

private theorem corrected (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (up : Bool) (S : Finset ℕ) (G : ℕ → ℝ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ separated N m 0.105)
    (hs : ∀ m ∈ S, (m:ℝ) * level N 0.105 (G m) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ m ∈ S, |test up N m 0.105 (G m) (realAP N) -
      price up N m 0.105 (G m) (T09.X N)|) ≤ 1.000001 * Bias79.error N (modulus B) Y +
      (1/10^8 * (T09.X N * Q11.density (small N 0.105))) * ∑ m ∈ S, (1:ℝ) / m.totient := by
  obtain ⟨ht,hs'⟩ := injective_sum hn 0.105 (by norm_num) (modulus B) Y up S G hf hs
  have hj : (∑ m ∈ S, |Bias79.rest N (modulus B) Y m|) ≤ Bias79.error N (modulus B) Y :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  change (∑ d ∈ S, |change N (modulus B) Y up (G d) d|) ≤ Bias79.error N (modulus B) Y at ht
  exact collect S (fun m => |test up N m 0.105 (G m) (realAP N) - price up N m 0.105 (G m) (T09.X N)|) _ _ (fun m => (1:ℝ)/m.totient)
    (1/10^8 * (T09.X N * Q11.density (small N 0.105))) _ ht hj
    (fun m hm => test_price hn he hM up m (G m) (hf m hm).2.2)

local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "delta" => Article169.A81N07.delta
local notation "main" => Article169.A81N07.main
local notation "region" => Article169.A81N07.region
local notation "facts" => Article169.A81N07.facts
local notation "stage" => A81N07.stage

private theorem one_strip (hn : threshold ≤ N) {a b : ℝ} (ha : 0.105 ≤ a) (hb : b ≤ 0.16675)
    (hab : a ≤ b) : (∑ q ∈ strip N a b, Z13.a q) ≤ 1 := by
  have hl := Article169.A81N07.moment hn (by linarith : 0.01 ≤ a) hab
  have h : 0.105 * (∑ q ∈ strip N a b, Z13.a q) ≤ b-a + 1/10^12 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) hl
    obtain ⟨pr,_,hr,_⟩ := facts hn hq
    rw [Z13.a,mul_one_div]
    exact div_le_div_of_nonneg_right (ha.trans hr) (sub_nonneg.mpr
      (by exact_mod_cast pr.one_lt.le))
  linarith only [ha,hb,h]

private theorem rectangle_cost (hn : threshold ≤ N) :
    (∑ m ∈ (box N).image d, (1:ℝ)/m.totient) ≤ 1 := by
  rw [sum_image (Article169.A81N07.inj hn)]
  have h : (∑ x ∈ box N, (1:ℝ)/(d x).totient) =
      (∑ r ∈ left N, Z13.a r) * (∑ q ∈ right N, Z13.a q) := by
    rw [show (∑ r ∈ left N, Z13.a r) * (∑ q ∈ right N, Z13.a q) =
         ∑ x ∈ box N, Z13.a x.1 * Z13.a x.2 by simp only [A81N07.box,sum_product,← mul_sum,← sum_mul]]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨pr,_,_,hr⟩ := facts hn h₁
    obtain ⟨pq,_,hq,_⟩ := facts hn h₂
    have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; exact hr.not_ge hq
    have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
      rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
      have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
      rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
    exact ht
  rw [h]
  have hn0 : 0 ≤ ∑ q ∈ right N, Z13.a q := by
    refine sum_nonneg fun q hq => ?_
    have hp := (facts hn hq).1
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  exact (mul_le_of_le_one_left hn0
    (one_strip hn (le_refl (0.105:ℝ)) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))).trans
    (one_strip hn (by norm_num : (0.105:ℝ) ≤ 0.1345) (le_refl (0.16675:ℝ)) (by norm_num))

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    (∑ x ∈ box N, delta N (d x)) ≤ 1.000001 * Bias79.error N (modulus B) Y +
      0.000000107 * H N := by
  rw [← sum_image (Article169.A81N07.inj hn)]
  refine le_trans (corrected hn he hM false _ (rad N) ?_ ?_) ?_
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hc,hs,_⟩ := region hn hx
    exact ⟨hp,hc,hs⟩
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨hp,_,_,_,_,hu⟩ := region hn hx
    have hq : (N:ℝ)^size N (d x) = d x := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N (d x) by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N (d x) * (N:ℝ)^(0.499899 - size N (d x)) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  · have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
      mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
    refine add_le_add le_rfl ((mul_le_of_le_one_right hk (rectangle_cost hn)).trans ?_)
    linarith only [Article169.A78N02.scale hn he,P13.hpos (above hn)]

private theorem transfer (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    (∑ x ∈ box N, main N x) ≤ actual N + (1.000001 * Bias79.error N (modulus B) Y +
      0.000000107 * H N) := by
  rw [A81N07.transpose hn]
  refine le_trans ?_ (add_le_add le_rfl (discrepancy hn he hM))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
  have ht := neg_le_abs (Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - main N x)
  change main N x ≤ _ + |Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - main N x|
  linarith only [ht,h]


private theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.12997419 * H N ≤ ∑ x ∈ box N, main N x := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hh : 0.12997419 * H N ≤ Article169.A81N07.X N * (11.0285 * (0.289898 * (Article169.A81N07.mass (left N)*Article169.A81N07.mass (right N)) -
      Article169.A81N07.mlog N (left N)*Article169.A81N07.mass (right N) - Article169.A81N07.mass (left N)*Article169.A81N07.mlog N (right N))) := by
    linarith only [Article169.A81N07.base_lower hn he,P13.hpos (above hn),mul_le_mul_of_nonneg_left (Article169.A81N07.rectangle hn) hX]
  refine hh.trans ?_
  have sep (f g : ℕ → ℝ) :
      (∑ r ∈ left N, f r) * (∑ q ∈ right N, g q) =
      ∑ x ∈ box N, f x.1 * g x.2 := by
    simp only [A81N07.box,sum_product,← mul_sum,← sum_mul]
  simp only [Article169.A81N07.mass,Article169.A81N07.mlog,sep]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x hx => le_trans ?_ (Article169.A81N07.row_price hn he hx)
  exact le_of_eq (by ring)


private theorem paid_corrected (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    0.12997407 * H N ≤ paid N + 1.000001 * Bias79.error N (modulus B) Y := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : actual N - paid N ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [actual,paid,← sum_sdiff_eq_sub hs]
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold A81N07.hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    rw [A81N07.hits,Article169.BQ16.side_eq hs,u]
    exact_mod_cast (show (countAt N p 1 + countAt N p 2) *
      (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ 121 from
      Nat.mul_le_mul (show countAt N p 1 + countAt N p 2 ≤ 11 by omega)
        (show countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ 11 by omega))
  linarith only [BN09.exceptional_card hn,hb,main_lower hn he,transfer hn he hM,P13.hpos (above hn)]

private theorem inc (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    0.12997407 * H N ≤ (∑ p ∈ Unified77.free N, A81N07.hits N p) +
      1.000001 * Bias79.error N (modulus B) Y + H N / 10^150 := by
  let S := (missed N).filter fun p => 0 < A81N07.hits N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, A81N07.hits N p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      rw [A81N07.hits,← Nat.cast_mul]
      exact_mod_cast (show Base60.b N p * u N p ≤ 1 by
        have : Base60.b N p ≤ 2 := by omega
        interval_cases (Base60.b N p) <;> omega)
    linarith
  have h := paid_corrected hn he hM
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  linarith only [h,hsum,ht]

theorem model_bound (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (hE : Bias79.error N (modulus B) Y ≤ 0.000186 * H N) :
    charge N - rebate N + returned N ≤ rest N + 0.035304 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have h := account hn
  simp only [pair,sum_add_distrib,← mul_sum] at h
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h,h1,h2,h3,inc hn he hM,P13.hpos (above hn),corrected_pairs hn he hM,
    Article169.A78N13.pair_debits N,hE,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

end Shift

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    charge N - rebate N + returned N ≤ rest N + 0.035304 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    by_cases hs : (p.1:ℕ).primeFactors ⊆ small N ordinary
    · have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
        (mem_filter.mp hc.1).2).1
      have hq : modulus (p.1:ℕ).primeFactors = (p.1:ℕ) := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N (p.1:ℕ).primeFactors Y :=
        ⟨hs,by rw [hq]; exact le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc),hy⟩
      exact Shift.model_bound hn he hM (by rwa [hq])
    linarith only [net hn he,Conductor79.outside hn he hs Y,hb,P13.hpos (above hn)]
  linarith only [net hn he,Floor82.plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]
#print axioms unconditional

theorem higher (hn : threshold ≤ N) (he : Even N) :
    A79N08.higher N + (500/89)*returned N + 2*A78N17.plus00 N ≤
      (500/89)*(rest N + 0.035304*H N) := by
  unfold A79N08.higher
  linarith only [unconditional hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.002230358506093561 * H N + 6.189014563191332845 * (H N / log N) -
      3.00000000000004 * totalErr N - A81N14.residual N -
      (500/89) * (rest N - returned N) + 2 * A78N17.plus00 N +
      A80N19.offGain80 N + Rank83.net N < (D b170 N:ℝ) := by
  have h := Rank83.joint hn he
  unfold B81N14.remaining at h
  linarith only [h,higher hn he,P13.hpos (above hn)]

#print axioms higher
#print axioms joint
end Article169.A85N11
