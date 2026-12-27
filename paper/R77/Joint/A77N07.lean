import Sieve76
import B76N07

/-! Exact cancellation between singleton rows of rank three and the two
large prime factors in the empty-triple majorant. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A77N07
open Finset Tables Sift Angle Pricing Charge55
open A76N10 (smallRanks emptyRows)
open private Article169.V20.single_table from Article169.V20
open private Article169.BG19.trio_clean from Route57.G19
variable {N p q i : ℕ}

def singles (N : ℕ) := (Base57.trios N).filter fun p => (V20.low N (N-p)).length = 1
def label (N p : ℕ) := (V20.low N (N-p)).headD 16
def sides (N p : ℕ) := (N-p).primeFactors \ BG19.lowFactors N p
def K : ℝ := 18 / 0.10805
def side (N q : ℕ) : ℝ := max (0.36935 - V04.size N q) 0
def wing (N p : ℕ) := ∑ q ∈ sides N p, side N q
def excessSide (N p : ℕ) := ∑ q ∈ sides N p, max (V04.size N q - 0.36935) 0
def missing (N p : ℕ) := 1 - V04.size N (N-p)
def tariff (N p : ℕ) := pay (charge N) (N-p)

theorem single_label (hp : p ∈ singles N) :
    V20.low N (N-p) = [label N p] ∧ label N p < 16 := by
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (mem_filter.mp hp).2
  have hi' : i ∈ V20.low N (N-p) := by simp [hi]
  have h : label N p = i := by rw [label,hi]; rfl
  rw [h]
  exact ⟨hi, of_decide_eq_true (List.mem_filter.mp hi').2⟩

theorem mem_marked : singles N ⊆ smallRanks N \ emptyRows N := by
  intro p hp
  obtain ⟨hv,he⟩ := mem_filter.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl, by rw [hk]; decide⟩,fun h => ?_⟩
  rw [(mem_filter.mp h).2] at he
  contradiction

theorem clean (hp : p ∈ singles N) : p ∈ Base57.clean N :=
  Article169.BG19.trio_clean (mem_filter.mp hp).1

theorem below (hp : p ∈ singles N) : N-p < N := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (clean hp)
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions hc (mem_filter.mp hv).2
  exact Nat.sub_lt (hpr.pos.trans hlt) hpr.pos

theorem missing_pos (hp : p ∈ singles N) : 0 < missing N p := by
  have h := (mem_filter.mp (mem_inter.mp (clean hp)).1).2.1
  rw [missing,sub_pos,V04.size,div_lt_one (Real.log_pos (by exact_mod_cast h.trans (below hp)))]
  exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans h) (by exact_mod_cast below hp)

theorem low_card (hp : p ∈ singles N) : (BG19.lowFactors N p).card = 1 :=
  (F04.smallCount_eq N p).symm.trans (mem_filter.mp hp).2

theorem low_mem (hq : q ∈ BG19.lowFactors N p) : level N q ∈ V20.low N (N-p) := by
  obtain ⟨hh,hq⟩ := mem_filter.mp hq
  refine List.mem_filter.mpr ⟨?_,decide_eq_true hq⟩
  rw [marks,List.mem_insertionSort]
  exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hh),rfl⟩

theorem low_label (hp : p ∈ singles N) (hq : q ∈ BG19.lowFactors N p) :
    level N q = label N p := by
  have h := low_mem hq
  rw [(single_label hp).1,List.mem_singleton] at h
  exact h

theorem two_sides (hp : p ∈ singles N) : (sides N p).card = 2 := by
  rw [sides,card_sdiff_of_subset (show BG19.lowFactors N p ⊆ (N-p).primeFactors from
    filter_subset _ _),low_card hp,(BG19.clean_sizes (clean hp)).1,(mem_filter.mp (mem_filter.mp hp).1).2]

theorem high_iff : q ∈ sides N p ↔ q ∈ (N-p).primeFactors ∧ 0.2945 ≤ V04.size N q := by
  simp only [sides,mem_sdiff,BG19.lowFactors,mem_filter, V04.size, ← F04.level16_iff]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨h,le_of_not_gt (fun hl => hx ⟨h,hl⟩)⟩
  · rintro ⟨h,hx⟩
    exact ⟨h,fun hh => hx.not_gt hh.2⟩

theorem debit_eq (hp : p ∈ singles N) : B76N10.debit N p = K * wing N p := by
  have hv := (mem_inter.mp (clean hp)).1
  obtain ⟨hpool,hr⟩ := mem_filter.mp hv
  have hs : ((B76N10.window N).filter fun q => q ∣ N-p) =
      (sides N p).filter fun q => V04.size N q < 0.36935 := by
    ext q
    rw [mem_filter,mem_filter,high_iff,B76N10.window,V04.mem_band]
    constructor
    · rintro ⟨⟨hm,_,hl,hu⟩,hd⟩
      exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hm).2,hd,(zero_lt_one.trans hr.1).ne'⟩,hl⟩,hu⟩
    · rintro ⟨⟨h,hl⟩,hu⟩
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt
        (below hp)),pr⟩,F11.not_dvd_of_hit hpool pr hd,hl,hu⟩,hd⟩
  rw [B76N10.debit,hs,sum_filter,wing,K]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  unfold side B76N10.wt
  split
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

theorem shape (hp : p ∈ singles N) (hq : q ∈ BG19.lowFactors N p) :
    wing N p = V04.size N q - 0.2613 + missing N p + excessSide N p := by
  have he : BG19.lowFactors N p = {q} :=
    (card_eq_one.mp (low_card hp)).elim fun r hr => by
      rw [hr] at hq
      rw [hr,mem_singleton.mp hq]
  have h : (∑ s ∈ sides N p, V04.size N s) = V04.size N (N-p) - V04.size N q := by
    rw [sides,sum_sdiff_eq_sub (show BG19.lowFactors N p ⊆ (N-p).primeFactors from filter_subset _ _),
      (BG19.clean_sizes (clean hp)).2,he,sum_singleton]
  have hh : wing N p - excessSide N p = ∑ s ∈ sides N p, (0.36935 - V04.size N s) := by
    rw [wing,excessSide,← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold side
    rcases le_total (V04.size N s) 0.36935 with hs|hs
    · rw [max_eq_left (sub_nonneg.mpr hs),max_eq_right (sub_nonpos.mpr hs),sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hs),max_eq_left (sub_nonneg.mpr hs)]
      ring
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,two_sides hp,h] at hh
  push_cast at hh
  unfold missing
  linarith only [hh]


theorem tariff_nn (N p : ℕ) : 0 ≤ tariff N p :=
  sum_nonneg (s := range 20) fun i _ => charge_nonneg N i (N-p)

theorem no15 (hp : p ∈ singles N) (hi : label N p ≠ 15) : tariff N p = 0 := by
  apply Z16.pay_eq_zero_of_no15
  intro h
  have h' : 15 ∈ V20.low N (N-p) := List.mem_filter.mpr ⟨h,by decide⟩
  rw [(single_label hp).1,List.mem_singleton] at h'
  exact hi h'.symm

theorem residual (hp : p ∈ singles N) :
    U20.residual N (N-p) = 18 - V20.debit (label N p) - tariff N p := by
  obtain ⟨hl,hi⟩ := single_label hp
  have hr := (mem_filter.mp (mem_inter.mp (clean hp)).1).2
  have hw : W N (N-p) = 18 - V20.debit (label N p) := by
    rw [W,ite_eq_left hr,V20.units_low,hl,Article169.V20.single_table _ hi,
      Int.cast_sub,Int.cast_natCast,V20.debit]
    push_cast
    ring
  rw [U20.residual,hw]
  apply max_eq_left
  change 0 ≤ 18 - V20.debit (label N p) - tariff N p
  by_cases ht : label N p = 15
  · rw [ht,show V20.debit 15 = 3.1698113 by norm_num [V20.debit,V20.debits,List.getD]]
    unfold tariff
    linarith only [U17.pay_le (below hp) (N := N)]
  · have hb : ∀ j : Fin 16, V20.debits.getD j.val 0 ≤ 148301887 := by decide +kernel
    have h : (V20.debits.getD (label N p) 0:ℝ) ≤ 148301887 := by
      exact_mod_cast hb ⟨_,hi⟩
    rw [no15 hp ht,V20.debit]
    linarith only [h]

open private Article169.U18.union_prefix from Article169.U18

private theorem price_lower (hq : q ∈ (N-p).primeFactors) (hl : 0.26275 ≤ V04.size N q)
    (hu : V04.size N q < U18.endpoint 19) : 0.7924528 ≤ tariff N p := by
  have h : q ∈ U18.band N (N-p) 0 19 := mem_filter.mpr ⟨hq,by
    change ((483039600:ℕ):ℝ) / 1838400000 ≤ V04.size N q
    exact le_trans (by norm_num) hl,hu⟩
  rw [← Article169.U18.union_prefix _ _ _ (by decide)] at h
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp h
  have hseg : (1:ℝ) ≤ (U18.segment N (N-p) i).card := by
    exact_mod_cast (card_pos.mpr ⟨q,hm⟩ : 0 < (U18.segment N (N-p) i).card)
  have hb : ∀ i : Fin 19, 7924528 ≤ penalties.getD i.val 0 := by decide +kernel
  have hb' : (7924528:ℝ) ≤ penalties.getD i 0 := by exact_mod_cast hb ⟨_,mem_range.mp hi⟩
  refine le_trans ?_ (single_le_sum (f := fun j => charge N j (N-p))
    (fun j _ => charge_nonneg N j _) (range_mono (by decide : 19 ≤ 20) hi))
  rw [U18.charge_eq]
  linarith only [mul_le_mul hseg hb' (by norm_num) (by positivity)]

/-- The two side prices and tariff are minimized together, at the left edge of slot zero. -/
theorem slot15 (hp : p ∈ singles N) (hi : label N p = 15) :
    1.5849056 + K * (0.00145 + missing N p + excessSide N p) ≤
      tariff N p + B76N10.debit N p := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (BG19.lowFactors N p).card by rw [low_card hp]; decide)
  have hl : 0.26275 ≤ V04.size N q := by
    have h := Top.edge_le (by decide : 14 < 24)
      (show 14 < level N q by rw [low_label hp hq,hi]; decide)
    change ((1051/4000:ℚ):ℝ) ≤ V04.size N q at h
    push_cast at h
    linarith only [h]
  rw [debit_eq hp,shape hp hq,K]
  by_cases hx : V04.size N q < U18.endpoint 1
  · have hh : q ∈ U18.segment N (N-p) 0 := mem_filter.mpr ⟨(mem_filter.mp hq).1,by
      change ((483039600:ℕ):ℝ) / 1838400000 ≤ V04.size N q
      exact le_trans (by norm_num) hl,hx⟩
    have hh' : (1:ℝ) ≤ (U18.segment N (N-p) 0).card := by
      exact_mod_cast (card_pos.mpr ⟨q,hh⟩ : 0 < (U18.segment N (N-p) 0).card)
    have ht : charge N 0 (N-p) ≤ tariff N p :=
      single_le_sum (f := fun j => charge N j (N-p)) (fun j _ => charge_nonneg N j _) (show 0 ∈ range 20 by decide)
    rw [U18.charge_eq,U18.penalty_zero] at ht
    push_cast at ht
    linarith only [hh',ht,hl]
  · change ¬ V04.size N q < ((498543918:ℕ):ℝ) / 1838400000 at hx
    push_cast at hx
    by_cases hy : V04.size N q < U18.endpoint 19
    · linarith only [price_lower (mem_filter.mp hq).1 hl hy (p := p),hx]
    · change ¬ V04.size N q < ((514960256:ℕ):ℝ) / 1838400000 at hy
      push_cast at hy
      linarith only [hy,tariff_nn N p]

open private Article169.B76N06.unitsDue from B76N06

def offset (i : ℕ) : ℝ := if i = 12 then 0.2264149 else 0

theorem due_single (hp : p ∈ singles N) : B76N06.due N p = offset (label N p) := by
  have h : ∀ j : Fin 16, Article169.B76N06.unitsDue [BG12.bin j.val] =
      if j.val = 12 then 2264149 else 0 := by decide +kernel
  have hl := h ⟨label N p,(single_label hp).2⟩
  dsimp only at hl
  rw [B76N06.due, R66A20.word, (single_label hp).1, List.map_cons,List.map_nil,hl,offset]
  split <;> norm_num

def face (i : ℕ) := 18 - V20.debit i - offset i
def net (N p : ℕ) := face (label N p) - tariff N p - K * wing N p

theorem net_eq (hp : p ∈ singles N) :
    U20.residual N (N-p) - B76N06.due N p - B76N10.debit N p = net N p := by
  rw [residual hp,due_single hp,debit_eq hp,net,face]
  ring

theorem net15 (hp : p ∈ singles N) (hi : label N p = 15) :
    net N p + K * (missing N p + excessSide N p) < 13.00373 := by
  have h := slot15 hp hi
  rw [debit_eq hp,K] at h
  rw [net,hi,show face 15 = 14.8301887 by norm_num [face,V20.debit,V20.debits,List.getD,offset],K]
  linarith only [h]

open private Article169.Next75A20.cap_pos from Next75A20
open private Article169.F18.not_two from Article169.F18

theorem start_low (hp : p ∈ Base57.clean N) :
    Anchor57.start N p ⊆ BG19.lowFactors N p := by
  have ht := (Exceptions.conditions (mem_inter.mp hp).2
    (mem_filter.mp (mem_inter.mp hp).1).2).2.1
  intro q hq
  refine mem_filter.mpr ⟨BM19.start_subset ht hq,lt_of_not_ge fun h => ?_⟩
  have hl : 0.2945 ≤ V04.size N q := F04.level16_iff.mp h
  linarith only [hl,(BM19.start_size hq).2]

/-- The old full-price ordered projection is exactly the zero label. -/
theorem full_iff (hn : threshold ≤ N) :
    p ∈ Side75A07.full N ↔ p ∈ singles N ∧ label N p = 0 := by
  constructor
  · intro hp
    obtain ⟨hs,hb⟩ := mem_filter.mp (A76N07.full_unit hp)
    obtain ⟨hc,hcard⟩ := mem_filter.mp hs
    obtain ⟨hv,he⟩ := mem_inter.mp hc
    have hk := (mem_filter.mp (mem_filter.mp hp).1).2
    have htr : p ∈ Base57.trios N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨he,(mem_filter.mp hv).2,Article169.F18.not_two hk⟩,hk⟩
    have heq : BG19.lowFactors N p = Anchor57.start N p := by
      refine Subset.antisymm ?_ (start_low hc)
      intro q hq
      by_contra ha
      have ht := (A76N07.unit_iff hs).mp (A76N07.full_unit hp) q
        (mem_sdiff.mpr ⟨(mem_filter.mp hq).1,ha⟩)
      exact (mem_filter.mp hq).2.not_ge (F04.level16_iff.mpr ht)
    have h1 : p ∈ singles N := mem_filter.mpr ⟨htr,
      (F04.smallCount_eq N p).trans (by change (BG19.lowFactors N p).card = 1; rw [heq,hcard])⟩
    refine ⟨h1,?_⟩
    rw [BN01.card hn hv,(single_label h1).1] at hcard
    by_contra h
    simp [h] at hcard
  · rintro ⟨hp,h0⟩
    have hc := clean hp
    have hk := (mem_filter.mp (mem_filter.mp hp).1).2
    have ha : (Anchor57.start N p).card = 1 := by
      rw [BN01.card hn (mem_inter.mp hc).1,(single_label hp).1,h0]
      rfl
    have hs : p ∈ Base59.single N := mem_filter.mpr ⟨hc,ha⟩
    have heq := eq_of_subset_of_card_le (start_low hc) (by rw [ha,low_card hp])
    have hu : p ∈ Next75A20.unitRows N := by
      refine (A76N07.unit_iff hs).mpr fun q hq => ?_
      rw [Base59.rest,heq] at hq
      exact (high_iff.mp hq).2
    have hb := (mem_filter.mp hu).2
    have hpos := Article169.Next75A20.cap_pos hs
    have hon : p ∈ Single58.once N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨hc, by rw [hb]; exact hpos⟩,hk.ge⟩,ha⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hon,hk⟩,(div_eq_one_iff_eq hpos.ne').mpr hb⟩

/-- Remove singleton rows from all three sums simultaneously. -/
def outside (N : ℕ) : ℝ :=
  (∑ p ∈ (smallRanks N \ emptyRows N) \ singles N, U20.residual N (N-p)) +
    18 * (OffDiagonal.count N:ℝ) - J07a.credit N - V17.saving N -
    (B76N06.refund N + (∑ p ∈ (V20.survivors N \ B76N06.rows N) \ singles N, B76N06.due N p) +
      R70A11.refund N) - A76N20.negative N -
    ((∑ p ∈ (V20.survivors N \ emptyRows N) \ singles N, B76N10.debit N p) +
      ∑ p ∈ emptyRows N, (B76N10.debit N p - U20.residual N (N-p)))

theorem marked_exact (N : ℕ) :
    Sieve76.marked N = outside N + ∑ p ∈ singles N, net N p := by
  have h6 : singles N ⊆ V20.survivors N \ B76N06.rows N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (clean hp)).1,fun h => ?_⟩
    have hk := (mem_filter.mp (mem_filter.mp hp).1).2
    have hb := (mem_Ico.mp (mem_filter.mp h).2).1
    omega
  have h10 : singles N ⊆ V20.survivors N \ emptyRows N :=
    fun _ hp => mem_sdiff.mpr ⟨(mem_inter.mp (clean hp)).1,(mem_sdiff.mp (mem_marked hp)).2⟩
  rw [sum_congr rfl (fun p hp => (net_eq (N := N) (p := p) hp).symm)]
  unfold Sieve76.marked A76N10.marked B76N06.credits B76N06.unused B76N10.refund outside
  rw [sum_sdiff_eq_sub mem_marked, sum_sdiff_eq_sub h6, sum_sdiff_eq_sub h10,
    sum_sub_distrib,sum_sub_distrib,sum_sub_distrib]
  ring

def covered (N : ℕ) := (singles N).filter fun p =>
  face (label N p) < tariff N p + K * wing N p
def remaining (N : ℕ) := singles N \ covered N
def compensation (N : ℕ) := ∑ p ∈ covered N, (tariff N p + K * wing N p - face (label N p))
def peeled (N : ℕ) := outside N + ∑ p ∈ remaining N, net N p

theorem covered_iff : p ∈ covered N ↔ p ∈ singles N ∧ net N p < 0 := by
  rw [covered,mem_filter,net]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]

theorem compensation_pos (h : (covered N).Nonempty) : 0 < compensation N :=
  sum_pos (fun _ hp => sub_pos.mpr (mem_filter.mp hp).2) h

theorem peel (N : ℕ) : Sieve76.marked N = peeled N - compensation N := by
  have hs : covered N ⊆ singles N := filter_subset _ _
  have h : compensation N = -(∑ p ∈ covered N, net N p) := by
    rw [compensation,← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by unfold net; ring
  rw [marked_exact,peeled,remaining,sum_sdiff_eq_sub hs,h]
  ring

theorem positive_part (N : ℕ) : peeled N = outside N + ∑ p ∈ singles N, max (net N p) 0 := by
  rw [peeled,remaining,sdiff_eq_filter,sum_filter]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  split
  · next h => exact (max_eq_left (le_of_not_gt (fun hh => h (covered_iff.mpr ⟨hp,hh⟩)))).symm
  · next h => exact (max_eq_right (covered_iff.mp (not_not.mp h)).2.le).symm

/-- Uncapped radius for a single side. The other side may only improve it. -/
def cut (i : ℕ) := 0.36935 - face i / K

theorem one_side (hq : q ∈ sides N p) :
    net N p ≤ K * (V04.size N q - cut (label N p)) - tariff N p := by
  have h : 0.36935 - V04.size N q ≤ wing N p :=
    (le_max_left _ _).trans (single_le_sum (f := side N) (fun _ _ => le_max_right _ _) hq)
  unfold net cut K
  linarith only [h]

theorem removed (hp : p ∈ singles N) (hq : q ∈ sides N p)
    (h : V04.size N q < cut (label N p)) : p ∈ covered N := by
  refine covered_iff.mpr ⟨hp,lt_of_le_of_lt (one_side hq) ?_⟩
  unfold K
  linarith only [h,tariff_nn N p]

theorem remaining_sides (hp : p ∈ remaining N) (hq : q ∈ sides N p) :
    cut (label N p) + tariff N p / K ≤ V04.size N q := by
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hp
  rw [covered_iff,and_iff_right hs,not_lt] at hc
  have h := one_side hq
  unfold K at h ⊢
  linarith only [hc,h]

def near (N : ℕ) := (Side75A07.full N).filter fun p =>
  ∃ q ∈ sides N p, V04.size N q ≤ 0.35

theorem near_point (hn : threshold ≤ N) (hp : p ∈ near N) :
    p ∈ covered N ∧ 0.0536 < -net N p ∧ 2.98 * B76N07.spare N p < -net N p := by
  obtain ⟨hf,q,hq,hu⟩ := mem_filter.mp hp
  obtain ⟨hs,h0⟩ := (full_iff hn).mp hf
  have hh := one_side hq
  rw [h0,cut,show face 0 = 3.1698113 by norm_num [face,V20.debit,V20.debits,List.getD,offset],K] at hh
  have hb : 0.0536 < -net N p := by linarith only [hh,hu,tariff_nn N p]
  refine ⟨covered_iff.mpr ⟨hs,by linarith only [hb]⟩,hb,?_⟩
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data (mem_filter.mp hf).1).2.2
  have h := (BM19.start_size (show r ∈ Anchor57.start N p by simp [hr])).1
  rw [(B76N07.full_exact hn hf).1,B76N07.gap,hr,sum_singleton]
  unfold ordinary at h
  linarith only [hh,hu,tariff_nn N p,h]

theorem near_lower (hn : threshold ≤ N) :
    max (0.0536 * ((near N).card : ℝ)) (2.98 * ∑ p ∈ near N, B76N07.spare N p) ≤
      compensation N := by
  have hs : near N ⊆ covered N := fun _ h => (near_point hn h).1
  have he : compensation N = ∑ p ∈ covered N, -net N p := by
    exact sum_congr rfl fun p _ => by unfold net; ring
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ h _ =>
    neg_nonneg.mpr (covered_iff.mp h).2.le)
  rw [mul_comm (0.0536:ℝ),← nsmul_eq_mul,← sum_const,mul_sum]
  exact max_le (sum_le_sum fun _ h => (near_point hn h).2.1.le)
    (sum_le_sum fun _ h => (near_point hn h).2.2.le)

theorem marked_count (hn : threshold ≤ N) (he : Even N) :
    19.033738796711312873 * H N - 292.950788010000585040524 * totalErr N -
      peeled N + compensation N < 18 * (D b170 N:ℝ) := by
  linarith only [Sieve76.marked_count hn he,peel N]

def early (N : ℕ) := Side75A07.full N \ A76N07.farOdd N

theorem early_point (hn : threshold ≤ N) (hp : p ∈ early N) :
    p ∈ near N ∧ 4.39038 < -net N p ∧
    7.38363 < -net N p + K * B76N07.spare N p := by
  obtain ⟨hf,hnf⟩ := mem_sdiff.mp hp
  obtain ⟨hs,h0⟩ := (full_iff hn).mp hf
  have hw : (Next75A20.window N p).card ≠ 0 := fun hz => hnf (mem_filter.mpr ⟨hf,hz⟩)
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  obtain ⟨hm,hx⟩ := mem_filter.mp hq
  have hc := (BP01.active_data (mem_filter.mp hf).1).2.2
  have heq := eq_of_subset_of_card_le (start_low (clean hs)) (by rw [hc,low_card hs])
  rw [Base59.rest,heq] at hm
  obtain ⟨r,hr⟩ := card_eq_one.mp hc
  have h := (BM19.start_size (show r ∈ Anchor57.start N p by simp [hr])).1
  unfold ordinary at h
  rw [R66A11.cap,hr,sum_singleton] at hx
  refine ⟨mem_filter.mpr ⟨hf,q,hm,by linarith only [hx,h]⟩,?_⟩
  have hh := one_side (N := N) (p := p) (q := q) hm
  rw [h0,cut,show face 0 = 3.1698113 by norm_num [face,V20.debit,V20.debits,List.getD,offset],K] at hh
  rw [(B76N07.full_exact hn hf).1,B76N07.gap,hr,sum_singleton,K]
  constructor <;> linarith only [hh,tariff_nn N p,hx,h]

theorem early_card (hn : threshold ≤ N) :
    ((early N).card:ℝ) = 3 * ((Side75A07.full N).card:ℝ) - Next75A20.oddLoss N := by
  have hs : A76N07.farOdd N ⊆ Side75A07.full N := filter_subset _ _
  rw [early,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith only [A76N07.odd_split hn]

def strip (N : ℕ) := (singles N).filter fun p => 0 < label N p ∧ label N p < 15 ∧
    ∃ q ∈ sides N p, V04.size N q ≤ 0.2986

theorem face_upper (hi : i < 15) : face i ≤ 11.7735849 := by
  have h : ∀ j : Fin 15, 62264151 ≤ V20.debits.getD j.val 0 := by decide +kernel
  have hr : (62264151:ℝ) ≤ V20.debits.getD i 0 := by exact_mod_cast h ⟨_,hi⟩
  unfold face V20.debit offset
  split <;> linarith only [hr]

theorem strip_point (hp : p ∈ strip N) : p ∈ covered N ∧ 0.012625 < -net N p := by
  obtain ⟨hs,_,hi,q,hq,hu⟩ := mem_filter.mp hp
  have hh := one_side hq
  rw [cut,K] at hh
  have hb : 0.012625 < -net N p := by linarith only [hh,hu,face_upper hi,tariff_nn N p]
  exact ⟨covered_iff.mpr ⟨hs,by linarith only [hb]⟩,hb⟩

/-- Three disjoint price classes. The near class includes the early class,
so only the incremental difference 4.33678 is charged on early rows. -/
def concrete (N : ℕ) : ℝ := 0.0536 * ((near N).card:ℝ) +
  4.33678 * (3 * ((Side75A07.full N).card:ℝ) - Next75A20.oddLoss N) +
  0.012625 * ((strip N).card:ℝ)

theorem concrete_le (hn : threshold ≤ N) : concrete N ≤ compensation N := by
  have hs : early N ⊆ near N := fun _ h => (early_point hn h).1
  have hd : Disjoint (near N) (strip N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_filter.mp hq).2.1.ne' ((full_iff hn).mp (mem_filter.mp hp).1).2
  have ht : near N ∪ strip N ⊆ covered N := union_subset
    (fun _ h => (near_point hn h).1) (fun _ h => (strip_point h).1)
  have he : compensation N = ∑ p ∈ covered N, -net N p :=
    sum_congr rfl fun p _ => by unfold net; ring
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun _ h _ =>
    neg_nonneg.mpr (covered_iff.mp h).2.le)
  rw [concrete,← early_card hn,sum_union hd,← sum_sdiff hs]
  have ha : 4.39038 * ((early N).card:ℝ) ≤ ∑ p ∈ early N, -net N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => (early_point hn h).2.1.le
  have hb : 0.0536 * ((near N \ early N).card:ℝ) ≤ ∑ p ∈ near N \ early N, -net N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => (near_point hn (mem_sdiff.mp h).1).2.1.le
  have hc : 0.012625 * ((strip N).card:ℝ) ≤ ∑ p ∈ strip N, -net N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => (strip_point h).2.le
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hb
  linarith only [ha,hb,hc]

theorem concrete_count (hn : threshold ≤ N) (he : Even N) :
    19.033738796711312873 * H N - 292.950788010000585040524 * totalErr N -
      peeled N + concrete N < 18 * (D b170 N:ℝ) := by
  linarith only [concrete_le hn,marked_count hn he]

#print axioms slot15
#print axioms net15
#print axioms full_iff
#print axioms marked_exact
#print axioms peel
#print axioms near_lower
#print axioms early_point
#print axioms concrete_count

/-- Use the surplus of the larger factors as well as the angular tariff.
On the top label the minimum is taken before the tariff and the side
bound are rounded separately. -/
def rate (i : ℕ) : ℝ := if i = 15 then 13.00373 else face i
def correction (N p : ℕ) : ℝ := if label N p = 15 then
    K * (missing N p + excessSide N p) else K * wing N p

theorem correction_nn (hp : p ∈ singles N) : 0 ≤ correction N p := by
  unfold correction K
  split
  · exact mul_nonneg (by norm_num) (add_nonneg (missing_pos hp).le
      (sum_nonneg fun _ _ => le_max_right _ _))
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_right _ _)

theorem rate_bound (hp : p ∈ singles N) : net N p + correction N p ≤ rate (label N p) := by
  rw [rate,correction]
  split
  · next hi => exact (net15 hp hi).le
  · next hi => rw [net,no15 hp hi]; exact le_of_eq (by ring)

def pending (N : ℕ) : ℝ :=
  outside N + (∑ p ∈ remaining N, rate (label N p)) - ∑ p ∈ remaining N, correction N p

theorem pending_bound (N : ℕ) : peeled N ≤ pending N := by
  have h : (∑ p ∈ remaining N, (net N p + correction N p)) ≤
      ∑ p ∈ remaining N, rate (label N p) :=
    sum_le_sum fun _ hp => rate_bound (mem_sdiff.mp hp).1
  rw [sum_add_distrib] at h
  unfold peeled pending
  linarith only [h]

/-- No point of the marked residual is charged for both a singleton
and an exposed empty-triple incidence. -/
theorem marked_upper (hn : threshold ≤ N) :
    Sieve76.marked N + concrete N ≤ pending N := by
  linarith only [peel N,pending_bound N,concrete_le hn]

/-- Keep the signed sieve refinements independently of the row cancellation. -/
def reserve (N : ℕ) : ℝ :=
  65.05899605341625 * (H N / Real.log N) + 5.3207547 * Third58.refund N +
  28.8436751 * Next75A17.pairErr N + 25.6738637 * B76N17.singleErr N +
  22.504052400000405040524 * (totalErr N - R70A12.markedErr N)

theorem reserve_nonneg (hn : threshold ≤ N) : 0 ≤ reserve N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := sub_nonneg.mpr (R70A12.marked_le N)
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold reserve
  linarith only [hf,hp,hs,hm,hh]

theorem refined_count (hn : threshold ≤ N) (he : Even N) :
    19.033738796711312873 * H N - 292.950788010000585040524 * totalErr N -
      peeled N + compensation N + reserve N < 18 * (D b170 N:ℝ) := by
  have h := B76N06.bill hn he
  unfold B76N06.low at h
  rw [A76N10.split_low] at h
  have hm := peel N
  unfold Sieve76.marked at hm
  have hh := P13.hpos (above hn)
  unfold reserve
  linarith only [h,hm,B76N17.baseline hn he,B76N10.empty_upper hn he,A76N20.account hn,
    hh,div_nonneg hh.le (Real.log_natCast_nonneg N)]

theorem pending_count (hn : threshold ≤ N) (he : Even N) :
    19.033738796711312873 * H N - 292.950788010000585040524 * totalErr N -
      pending N + concrete N + reserve N < 18 * (D b170 N:ℝ) := by
  linarith only [refined_count hn he,concrete_le hn,pending_bound N]

/-- Explicit clean counts on the first cell after deleting the whole
old short-side window. This upper bound does not need the set covered. -/
theorem full_net (hn : threshold ≤ N) :
    (∑ p ∈ Side75A07.full N, net N p) ≤
      3.1698113 * ((A76N07.farOdd N).card:ℝ) -
        max (4.39038 * ((early N).card:ℝ))
          (7.38363 * ((early N).card:ℝ) - K * ∑ p ∈ early N, B76N07.spare N p) := by
  have hs : A76N07.farOdd N ⊆ Side75A07.full N := filter_subset _ _
  have h1 : (∑ p ∈ early N, net N p) ≤ ∑ _p ∈ early N, (-4.39038:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    linarith only [(early_point hn hp).2.1]
  have h2 : (∑ p ∈ early N, net N p) ≤
      ∑ p ∈ early N, (K * B76N07.spare N p - 7.38363) := by
    refine sum_le_sum fun p hp => ?_
    linarith only [(early_point hn hp).2.2]
  have h3 : (∑ p ∈ A76N07.farOdd N, net N p) ≤ ∑ _p ∈ A76N07.farOdd N, (3.1698113:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h,h0⟩ := (full_iff hn).mp (mem_filter.mp hp).1
    have hh := rate_bound h
    rw [h0,show rate 0 = 3.1698113 by norm_num [rate,face,V20.debit,V20.debits,List.getD,offset]] at hh
    linarith only [hh,correction_nn h]
  rw [sum_const,nsmul_eq_mul] at h1 h3
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h2
  rw [← sum_sdiff hs]
  change (∑ p ∈ early N, net N p) + _ ≤ _
  rcases le_total (4.39038 * ((early N).card:ℝ))
      (7.38363 * ((early N).card:ℝ) - K * ∑ p ∈ early N, B76N07.spare N p) with hx|hx
  · rw [max_eq_right hx]
    linarith only [h2,h3]
  · rw [max_eq_left hx]
    linarith only [h1,h3]

#print axioms marked_upper
#print axioms reserve_nonneg
#print axioms refined_count
#print axioms pending_count
#print axioms full_net
end Article169.A77N07
