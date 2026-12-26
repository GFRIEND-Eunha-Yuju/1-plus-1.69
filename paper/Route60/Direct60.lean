import Route60.Moment60
import Route60.Q10
import Route60.Q11
import Route60.Q14

/-! Pass from the two actual ordered blocks to isolated outside hits.
Subtracting collisions keeps an unconditional count of distinct primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.Direct60
open Finset Base60 Base59 Anchor57 Shift59 Filter
open private Article169.BQ13.off_split from Route60.Q13
variable {N p q : ℕ}

def bandHits (N p i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
def first (N : ℕ) : ℝ := ∑ p ∈ Base59.single N, ((bandHits N p 1).card:ℝ)
def marked (N : ℕ) := (Base59.single N).filter fun p => 0 < b N p
def once (N : ℕ) := (Base59.single N).filter fun p => b N p = 1

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.53457668469 * H N < mixed N :=
  BQ11.mixed_of_eq hn he hb (BQ13.mixed_eq N)

theorem off_weight (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.349504333763 * H N < hitsOne N := by
  linarith only [mixed_lower hn he hb,BQ17.missed_bound hn he hb,
    BQ04.keep_sharp hn,P13.hpos (above hn)]

private theorem sub (N : ℕ) : Base59.single N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (mem_filter.mp hp).1).1

theorem second_cap (N : ℕ) : hitsOne N ≤ first N + block N 2 := by
  rw [BQ13.block_hits N (by decide : 2 ≠ 0)]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (sub N)
    (fun _ _ _ => by positivity)))
  rw [hitsOne,first,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [BQ01.card (sub N hp),Article169.BQ13.off_split,a,(mem_filter.mp hp).2]
  simp [bandHits]

theorem first_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.099509907253 * H N < first N := by
  linarith only [BQ11.one hn he hb,BQ13.mixed_eq N,second_cap N,BQ17.missed_bound hn he hb,
    BQ04.keep_sharp hn,P13.hpos (above hn)]

private theorem width (hq : q ∈ bandHits N p 1) :
    0.015 ≤ 0.1345 - V04.size N q := by
  have hl := (mem_filter.mp (mem_filter.mp hq).1).2
  have he : Range52.edge 2 = 0.1195 := by norm_num [Range52.edge,Tables.edges,List.getD]
  have hu : V04.size N q < Range52.edge 2 :=
    lt_of_not_ge fun h => (show Tables.level N q < 2 by omega).not_ge
      ((V18.le_level_iff (by decide : 1 ≤ 2) (by decide)).mpr h)
  linarith only [he,hu]

theorem centre (N : ℕ) : 0.015 * first N ≤ Side60.centre N := by
  rw [first,Side60.centre,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hs : bandHits N p 1 ⊆ off N p := by
    intro q hq
    obtain ⟨ha,hd⟩ := mem_filter.mp hq
    obtain ⟨hr,hl⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,by omega⟩,?_⟩,hd⟩
    intro h
    have ht := (mem_filter.mp h).2
    omega
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ hq => width hq).trans (sum_le_sum_of_subset_of_nonneg hs
    fun _ hq _ => sub_nonneg.mpr (BQ03.off_size hq).le)

theorem debit_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.057413342010 * H N < debit N := by
  linarith only [mixed_lower hn he hb,BQ17.missed_bound hn he hb,
    Side60.payment hn,centre N,first_floor hn he hb,P13.hpos (above hn)]

theorem cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base60.charge N < 1.13756844782 * H N := by
  linarith only [debit_lower hn he hb,BQ02.charge_debit_le hn,Window59.upper hn he hb,
    P13.hpos (above hn)]

theorem signed_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) <
      1.11971445122 * H N := by
  linarith only [debit_lower hn he hb,BQ10.lower hn he hb,BQ09.upper_sharp hn,
    Window59.upper hn he hb,P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 < 1.11971445122 * H N := by
  linarith only [signed_cap hn he hb,Nat.cast_nonneg (α := ℝ) (Band59.short N).card]

theorem collisions (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ Base59.single N, ((b N p).choose 2:ℝ)) ≤ 0.139706482717 * H N := by
  refine le_trans ?_ (BQ14.side_bound hn he hb)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub N) fun _ _ _ => by positivity)
  exact sum_le_sum fun p hp => by rw [a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]

private theorem mark (k : ℕ) :
    (k:ℝ) ≤ (if 0 < k then 1 else 0) + (k.choose 2:ℝ) ∧
    (k:ℝ) ≤ (if k = 1 then 1 else 0) + 2 * (k.choose 2:ℝ) := by
  cases k with
  | zero => norm_num
  | succ k =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => norm_num
    | succ t =>
      simp only [Nat.succ_pos, ite_true, Nat.succ_ne_zero, Nat.succ.injEq, ite_false]
      push_cast
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t,
        Nat.cast_nonneg (α := ℝ) ((t+1).choose 2)]

theorem distinct (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.209797851046 * H N < ((marked N).card:ℝ) ∧
    0.070091368329 * H N < ((once N).card:ℝ) := by
  have h := off_weight hn he hb
  have hc := collisions hn he hb
  have hm : hitsOne N ≤ ((marked N).card:ℝ) + ∑ p ∈ Base59.single N, ((b N p).choose 2:ℝ) := by
    rw [hitsOne,marked,← sum_boole,← sum_add_distrib]
    exact sum_le_sum fun _ _ => (mark _).1
  have ho : hitsOne N ≤ ((once N).card:ℝ) + 2 * ∑ p ∈ Base59.single N, ((b N p).choose 2:ℝ) := by
    rw [hitsOne,once,← sum_boole,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => (mark _).2
  constructor <;> linarith only [h,hc,hm,ho]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.209797851046 * H N < ((marked N).card:ℝ) ∧
    0.070091368329 * H N < ((once N).card:ℝ) ∧
    0.730597291964 * H N < Base60.charge N ∧
    shiftedNet N 0.2945 < 1.11971445122 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨(distinct hn he hb).1,(distinct hn he hb).2,Gross60.shifted_lower hn he hb,upper hn he hb⟩

end Article169.Direct60
