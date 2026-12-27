import Close84
import A80N01

/-! Sieve the unique small cofactor of a positive boundary row.
Retain all marks on other survivors, and the payment of the remaining
large cofactors on each charged row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A85N01
open Finset Sift Charge55 Anchor57 Base59
open A81N14 (rough edge candidates residual row toll)
open private Article169.A81N14.cap_pos Article169.A81N14.side_low
  Article169.A81N14.surv from A81N14
open private Article169.R66A12.hit from R66A12
open private Article169.A80N03.key_panel from A80N03
variable {N p q r j : ℕ} {a : ℝ} {S : Finset (ℕ × ℕ)}

def live (N : ℕ) := (edge N).filter fun p => 0 < row N p
def below (N : ℕ) (a : ℝ) := (live N).filter fun p =>
  ∀ q ∈ A81N14.small N p, V04.size N q < a
def charged (N : ℕ) (a : ℝ) := live N \ below N a
def core (N : ℕ) (a : ℝ) := (∑ p ∈ rough N, max 0 (row N p)) +
  ∑ p ∈ below N a, row N p

def coPay (N p : ℕ) :=
  (∑ q ∈ rest N p \ A81N14.small N p, Base57.pay N q) / R66A11.cap N p

def marks (N : ℕ) (S : Finset (ℕ × ℕ)) (p : ℕ) : ℝ :=
  ∑ z ∈ S, if modulus {z.1,z.2} ∣ N-p then R70A04.price N z else 0
def bill (N : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ z ∈ S, R70A04.price N z * Anchor57.actual N z
def rebate (N : ℕ) (a : ℝ) (S : Finset (ℕ × ℕ)) :=
  (∑ p ∈ V20.survivors N \ charged N a, marks N S p) +
    ∑ p ∈ charged N a, coPay N p

private theorem cp_nn (N p : ℕ) : 0 ≤ coPay N p :=
  div_nonneg (sum_nonneg fun q _ => BG01.pay_nonneg N q)
    (Article169.A81N14.cap_pos N p).le

private theorem price_nn (N : ℕ) (z : ℕ × ℕ) : 0 ≤ R70A04.price N z :=
  div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

private theorem marks_nn (N : ℕ) (S : Finset (ℕ × ℕ)) (p : ℕ) : 0 ≤ marks N S p :=
  sum_nonneg fun z _ => ite_nonneg (price_nn _ z) le_rfl

theorem rebate_nn (N : ℕ) (a : ℝ) (S : Finset (ℕ × ℕ)) : 0 ≤ rebate N a S :=
  add_nonneg (sum_nonneg fun _ _ => marks_nn _ _ _) (sum_nonneg fun _ _ => cp_nn _ _)

private theorem active_live (hp : p ∈ live N) : p ∈ R66A13.both N :=
  (A81N14.supported (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2).1

private theorem mark (hp : p ∈ active N j) (hr : start N p = {r})
    (hq : q ∈ rest N p) (hu : V04.size N q < 0.1953125) :
    (r,q) ∈ R70A01.panel N ∧ modulus {r,q} ∣ N-p := by
  have ha : r ∈ start N p := by simp [hr]
  obtain ⟨hm,hd⟩ := Article169.R66A12.hit hp ha hq
    (Article169.A81N14.side_low hp hq) (by linarith only [hu])
  refine ⟨Article169.A80N03.key_panel (mem_filter.mpr ⟨hm,?_⟩),hd⟩
  unfold R70A04.price R70A04.share R66A12.high
  dsimp only
  rw [max_eq_left (show V04.size N q - 0.2945 ≤ 0 by linarith only [hu])]
  exact div_pos (lt_max_of_lt_right (by norm_num))
    (add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

private theorem row_charge (hr : start N p = {r}) (hq : A81N14.small N p = {q})
    (hu : V04.size N q < 0.1953125) :
    row N p + coPay N p ≤ R70A04.price N (r,q) := by
  have hb : (∑ t ∈ rest N p \ A81N14.small N p, toll N p t) = coPay N p := by
    rw [coPay,sum_div]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨ht,ho⟩ := mem_sdiff.mp ht
    have h : ¬ V04.size N t < 0.222 := fun h => ho (mem_filter.mpr ⟨ht,h⟩)
    rw [toll,ite_eq_right (by linarith only [h] : ¬ V04.size N t < 0.1953125),ite_eq_right h]
  have hf : R70A04.price N (r,q) = (589/6000) / R66A11.cap N p := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [R66A11.cap,hr,sum_singleton,max_eq_left
      (show V04.size N q - 0.2945 ≤ 0 by linarith only [hu])]
    norm_num
  rw [row,← sum_sdiff (show A81N14.small N p ⊆ rest N p from filter_subset _ _),hb,hq,
    sum_singleton,toll,ite_eq_left hu,hf]
  linarith only [le_max_right (Base57.pay N q / R66A11.cap N p)
    (1 - (589/6000) / R66A11.cap N p)]

def Covers (N : ℕ) (a : ℝ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ z ∈ R70A01.panel N, a ≤ V04.size N z.2 → V04.size N z.2 < 0.1953125 → z ∈ S

private theorem point (hs : Covers N a S) (hp : p ∈ charged N a) :
    row N p + coPay N p ≤ marks N S p := by
  obtain ⟨hl,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hc,hk,hu⟩ := mem_filter.mp (mem_filter.mp hl).1
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp hc).1).2
  obtain ⟨q,hq⟩ := card_eq_one.mp hk
  have hm : q ∈ A81N14.small N p := by simp [hq]
  have hq' := (mem_filter.mp hm).1
  have ha : a ≤ V04.size N q := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨hl,by simpa [hq] using h⟩)
  have hz : (r,q) ∈ R70A01.panel N ∧ modulus {r,q} ∣ N-p :=
    (mem_union.mp (active_live hl)).elim
      (fun h => mark h hr hq' (hu q hm)) (fun h => mark h hr hq' (hu q hm))
  refine (row_charge hr hq (hu q hm)).trans ?_
  unfold marks
  rw [← sum_filter]
  exact single_le_sum (fun z _ => price_nn N z)
    (mem_filter.mpr ⟨hs (r,q) hz.1 ha (hu q hm),hz.2⟩)

theorem reduce (hs : Covers N a S) :
    residual N + rebate N a S ≤ core N a + bill N S := by
  have ha : charged N a ⊆ V20.survivors N := fun _ hp =>
    Article169.A81N14.surv (active_live (mem_sdiff.mp hp).1)
  have hb : (∑ p ∈ V20.survivors N, marks N S p) = bill N S := by
    unfold marks bill
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  have hc : (∑ p ∈ edge N, max 0 (row N p)) = ∑ p ∈ live N, row N p := by
    rw [live,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  have hd := sum_le_sum (s := charged N a) fun _ hp => point hs hp
  rw [sum_add_distrib,charged,sum_sdiff_eq_sub (show below N a ⊆ live N from filter_subset _ _)] at hd
  rw [A81N14.residual,hc,rebate,sum_sdiff_eq_sub ha,hb,core]
  unfold charged
  linarith only [hd]

#print axioms reduce

open private Article169.A76N03.ep from A76N03
open B81N14 (carry excess singles free)

def balance (N : ℕ) := carry N - 0.370396 * B76N03.bandError N
def spare (N : ℕ) := rebate N 0.18375 (B76N03.strip N) + balance N

theorem balance_lower (N : ℕ) :
    0.371356 * A79N16.orient N + 0.092964 * A79N08.early N +
      0.190019 * B76N08.error N ≤ balance N := by
  unfold balance carry A79N08.early
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h6,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,Article169.A76N03.ep N 5]

theorem spare_nn (N : ℕ) : 0 ≤ spare N := by
  have h8 : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  exact add_nonneg (rebate_nn _ _ _) (le_trans (by
    have := A79N16.orient_nn N
    have := A79N08.early_nn N
    positivity) (balance_lower N))

theorem seventh (hn : threshold ≤ N) (he : Even N) :
    residual N + spare N ≤ core N 0.18375 + 0.076584186333422 * H N + carry N := by
  have hs : Covers N 0.18375 (B76N03.strip N) :=
    fun _ hz hl hu => mem_filter.mpr ⟨hz,hl,hu⟩
  have h := reduce hs
  change _ ≤ _ + A77N03.Left.base N at h
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold spare balance
  linarith only [h,hb,A77N03.Left.base_price hn he,P13.hpos (above hn)]

theorem island_short (hn : threshold ≤ N) (he : Even N) :
    0.007262005958435 * H N + 0.634271780913277 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - core N 0.18375 + A81N14.returned N +
      spare N + A78N03.credit N 0.222 + A79N08.choice N + A81N14.shortfall N +
      excess true N + free N + singles N < (D b170 N : ℝ) := by
  linarith only [Island83.island_short hn he,seventh hn he]

#print axioms island_short
#print axioms spare_nn

/- The first two side bands give a second estimate, simultaneous on
rough rows and all seven edge bands, independently of the strip bill. -/
def weight (b : ℕ) : ℝ := if b = 0 then 1 else if b = 1 then 0.370395243 else 0

def budget (N : ℕ) := ∑ p ∈ single N, weight (Base60.b N p)
def positiveRough (N : ℕ) := (rough N).filter fun p => 0 < row N p
def support (N : ℕ) := positiveRough N ∪ live N
def late (N : ℕ) := (live N).filter fun p => Base60.b N p = 0
def leftOver (N : ℕ) := (∑ p ∈ single N \ support N, weight (Base60.b N p)) +
  (∑ p ∈ support N, coPay N p) + 0.629604757 * (late N).card

theorem leftOver_nn (N : ℕ) : 0 ≤ leftOver N := by
  have hw (j : ℕ) : 0 ≤ weight j := by unfold weight; split_ifs <;> norm_num
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => hw _) (sum_nonneg fun _ _ => cp_nn _ _))
    (by positivity)

private theorem small_card (hp : p ∈ candidates N) :
    Base60.b N p ≤ (A81N14.small N p).card := by
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [BQ01.card hv]
  refine card_le_card fun q hq => mem_filter.mpr ⟨BQ03.off_subset_rest hv hq,?_⟩
  exact (BQ03.off_size hq).trans (by norm_num)

private theorem rough_le (hp : p ∈ positiveRough N) :
    row N p + coPay N p ≤ weight (Base60.b N p) := by
  obtain ⟨hc,h0⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hb := small_card hc
  have h := A81N14.row_bound (mem_filter.mp hc).1
  rw [h0,Nat.cast_zero,mul_zero,add_zero] at h
  rw [weight,ite_eq_left (show Base60.b N p = 0 by omega)]
  exact h

private theorem edge_le (hp : p ∈ live N) :
    row N p + coPay N p + (if Base60.b N p = 0 then (0.629604757:ℝ) else 0) ≤
      weight (Base60.b N p) := by
  obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hb := small_card hc
  have h := A81N14.row_bound (mem_filter.mp hc).1
  rw [h1,Nat.cast_one] at h
  unfold weight coPay
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with he|he <;>
    norm_num [he] <;> linarith only [h]

theorem budget_lower (N : ℕ) : A81N14.residual N + leftOver N ≤ budget N := by
  have hd : Disjoint (positiveRough N) (live N) := by
    refine disjoint_left.mpr fun p hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp (mem_filter.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hs : support N ⊆ single N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;>
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have pos (S : Finset ℕ) : (∑ p ∈ S, max 0 (row N p)) =
      ∑ p ∈ S with 0 < row N p, row N p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  have hr := sum_le_sum (s := positiveRough N) fun _ hp => rough_le hp
  have he := sum_le_sum (s := live N) fun _ hp => edge_le hp
  rw [sum_add_distrib] at hr
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (0.629604757:ℝ)] at he
  rw [A81N14.residual,pos,pos,leftOver,sum_sdiff_eq_sub hs,budget,support,sum_union hd,sum_union hd,late]
  unfold positiveRough live at *
  linarith only [hr,he]

private theorem majorant (b : ℕ) :
    weight b + 0.629604757 * (b:ℝ) ≤ 1 + 0.296271424 * (b.choose 2 : ℝ) := by
  by_cases h : b < 4
  · interval_cases b <;> norm_num [weight,Nat.choose]
  have hb : (4:ℝ) ≤ b := by exact_mod_cast (le_of_not_gt h)
  rw [weight,ite_eq_right (show b ≠ 0 by omega),ite_eq_right (show b ≠ 1 by omega),
    Nat.cast_choose_two]
  nlinarith only [hb,sq_nonneg ((b:ℝ) - 4)]

theorem moments (hn : threshold ≤ N) :
    budget N + 2 * BQ16.diag N 0 + 0.629604757 * (Base60.mixed N + BQ14.correction N) ≤
      J12a.bandCount N 0 + 3 * Base58.triples N +
      1.259209514 * Base60.missed N + 0.296271424 * BQ14.sideTriples N +
      14 * (H N / 10^150) := by
  have h := sum_le_sum (s := single N) fun p _ => majorant (Base60.b N p)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  have hs : (∑ p ∈ single N, ((Base60.b N p).choose 2:ℝ)) ≤ BQ14.sideTriples N := by
    have sub : single N ⊆ V20.survivors N :=
      fun p hp => (mem_inter.mp (mem_filter.mp hp).1).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
    exact sum_le_sum fun p hp => by rw [Base60.a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  have hh := BQ14.corrected hn
  unfold Base60.hitsOne at hh
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  unfold budget
  linarith only [h,hs,hh,Window59.isolate hn,P13.hpos (above hn)]

#print axioms budget_lower
#print axioms moments

open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.pair_loss Article169.A79N03.triple_loss from A79N03
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17
local notation "feeAt" => Article169.Next75A17.fee
local notation "err3" => Article169.R70A16.loss

def recovery (N : ℕ) := 2 * B76N17.singleErr N + Next75A17.pairErr N +
  0.370395243 * (feeAt N 1 + feeAt N 4) + 0.1475872 * feeAt N 16 +
  0.2117304 * feeAt N 17 + 0.740790486 * err3 N (fun k => 8 ≤ k ∧ k ≤ 9) +
  0.703728576 * err3 N (fun k => 4 ≤ k ∧ k ≤ 6)

theorem recovery_nn (N : ℕ) : 0 ≤ recovery N := by
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hf (i : ℕ) : 0 ≤ feeAt N i := sum_nonneg fun _ _ => abs_nonneg _
  have ht (f : ℕ → Prop) [DecidablePred f] : 0 ≤ err3 N f := sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  unfold recovery
  linarith only [hp,hs,hf 1,hf 4,hf 16,hf 17,ht (fun k => 8 ≤ k ∧ k ≤ 9),ht (fun k => 4 ≤ k ∧ k ≤ 6)]

theorem budget_price (hn : threshold ≤ N) (he : Even N) :
    budget N + recovery N +
      0.629604757 * BQ14.correction N + 4 * A78N17.plus00 N +
      0.542650818185425 * (H N / Real.log N) ≤
    1.890417843494032 * H N + 3.00000000000003 * R70A12.markedErr N := by
  have h := moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  unfold recovery
  linarith only [h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    B76N17.joint_error hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem all_rows (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + leftOver N + recovery N +
      0.629604757 * BQ14.correction N + 4 * A78N17.plus00 N +
      0.542650818185425 * (H N / Real.log N) ≤
    1.890417843494032 * H N + 3.00000000000003 * R70A12.markedErr N := by
  linarith only [budget_lower N,budget_price hn he]

theorem counters (N : ℕ) :
    ((positiveRough N).card:ℝ) + 0.370395243 * (live N).card +
      0.629604757 * (late N).card ≤ budget N := by
  have hd : Disjoint (positiveRough N) (live N) := by
    refine disjoint_left.mpr fun p hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp (mem_filter.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hs : support N ⊆ single N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;>
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hr : (∑ p ∈ positiveRough N, weight (Base60.b N p)) =
      ((positiveRough N).card:ℝ) := by
    have h : ∀ p ∈ positiveRough N, weight (Base60.b N p) = 1 := by
      intro p hp
      obtain ⟨hc,h0⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hb := small_card hc
      rw [weight,ite_eq_left (show Base60.b N p = 0 by omega)]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]
  have he := sum_le_sum (s := live N) fun p hp =>
    show 0.370395243 + (if Base60.b N p = 0 then (0.629604757:ℝ) else 0) ≤
      weight (Base60.b N p) from by
      obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hb := small_card hc
      rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with h|h <;>
        norm_num [weight,h]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  unfold budget
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by
    unfold weight
    split_ifs <;> norm_num))
  rw [support,sum_union hd,hr,late]
  linarith only [he]

#print axioms counters
#print axioms all_rows
#print axioms recovery_nn

/- Retain the difference between the quartic count and its former
per-row draw. It raises the mixed coefficient on the full island. -/
section Quartic
open B81N14 (rows deposit draw demand anchor)
open Base60 (b off)
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.bounds from B76N16
open private Article169.A77N16.w_max Article169.A77N16.exact0
  Article169.A77N16.shared_nn Article169.A77N16.shared from A77N16
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.B81N14.excess_row Article169.B81N14.mixed_price from B81N14
local notation "sideSet" => Article169.B76N16.sides
local notation "item" => Article169.Incidence75.item

open private Article169.B76N16.sizes Article169.B76N16.Y
  Article169.B76N16.paid Article169.B76N16.fee from B76N16

/-- At the only exceptional corner, the product constraint forces
an average side size below 0.113. Use the actual fee before truncation. -/
theorem five (hn : threshold ≤ N) (hp : p ∈ rows N) (hk : (start N p).card = 5)
    (hj : (sideSet N p).card = 5) :
    31 ≤ R66A11.slack N p + deposit N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hs := Article169.B76N16.sizes hn hv
  have h0 := sum_le_sum (s := start N p) fun r hr => (BM19.start_size hr).1
  have h1 := sum_le_sum (s := sideSet N p) fun q _ =>
    (le_max_right (0:ℝ) (0.2945 - V04.size N q))
  rw [sum_const,nsmul_eq_mul,hk] at h0
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hj] at h1
  unfold ordinary at h0
  unfold Article169.B76N16.Y at hs
  have hm : 0.906 ≤ ∑ q ∈ sideSet N p, Base57.pay N q := by
    unfold Base57.pay Base57.y
    push_cast at h0 h1
    linarith only [hs,h0,h1]
  have hfee (r : ℕ) (hr : r ∈ start N p) :
      3.2 ≤ ∑ q ∈ sideSet N p, Article169.B76N16.fee N r q := by
    have hl := (BM19.start_size hr).1
    unfold ordinary at hl
    unfold Article169.B76N16.fee
    rw [← sum_div,le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
    linarith only [hm,(BM19.start_size hr).2]
  have h := sum_le_sum (s := start N p) fun r hr => sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,hk] at h
  have hf := sum_le_sum (s := start N p) fun r hr => hfee r hr
  rw [sum_const,nsmul_eq_mul,hk] at hf
  push_cast at hf h
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  have hd : 0 ≤ deposit N p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _
  unfold R66A11.slack
  linarith only [h,hf,hi,hd]

theorem schedule {k j : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148) (hc : ¬ (k = 5 ∧ j = 5)) :
    3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) + 0.419736504666666 * (k.choose 2:ℝ)*j ≤
    (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j := by
  have hu : k ≤ 11 := by omega
  have hj : j ≤ (if k = 5 then 4 else (1148-100*k)/120) := by split <;> omega
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  interval_cases k <;> norm_num [Nat.choose] at hj ⊢ <;>
    (first
    | (have hh := (Nat.cast_le (α:=ℝ)).mpr hj; push_cast at hh; linarith only [hh,h0])
    | (have hh : (j:ℝ) ≤ 0 := by simp [hj]
       linarith only [hh,h0]))

private theorem gain_row (hn : threshold ≤ N) (hp : p ∈ rows N) :
    anchor N p + (0.024936504666666/0.6142) * A77N16.incidence N p +
      0.024936504666666 * (item N p 3 + item N p 4 + item N p 5) ≤
    R66A11.slack N p + deposit N p + anchor N p -
      demand true (start N p).card (sideSet N p).card + ((start N p).card.choose 4 : ℝ) := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hv] using h
  have h := Article169.B76N16.js hv
  have hw' : (0.024936504666666/0.6142) * A77N16.incidence N p +
      0.024936504666666 * (item N p 3 + item N p 4 + item N p 5) ≤
      0.024936504666666 * ((start N p).card.choose 2:ℝ) * (sideSet N p).card := by
    rw [h]
    unfold Article169.Incidence75.item
    push_cast
    linarith only [hw]
  rw [add_assoc (anchor N p)]
  refine le_trans (add_le_add le_rfl hw') ?_
  by_cases hk : 2 ≤ (start N p).card
  · by_cases hc : (start N p).card = 5 ∧ (sideSet N p).card = 5
    · have hf := five hn hp hc.1 hc.2
      norm_num [hc.1,hc.2,demand,B81N14.third,B81N14.side,B81N14.fourth,Nat.choose]
      linarith only [hf]
    have ht := schedule hk (Article169.B76N16.bounds hn hv).1 hc
    have hr := B81N14.revenue hp
    norm_num [demand,B81N14.third,B81N14.side,B81N14.fourth]
    linarith only [ht,hr]
  have hne : (start N p).card ≠ 1 := fun h => hs (mem_filter.mpr ⟨hc,h⟩)
  have hz : (start N p).card = 0 := by omega
  have he := Article169.B81N14.excess_row true hn hp
  unfold anchor at he ⊢
  simpa [hz,Nat.choose] using he

def boost (N : ℕ) := excess true N + Quartic70.fourth N - draw N -
  ((0.024936504666666/0.6142) * (A77N16.mixed N - 1210 * (H N / 10^150)) +
   0.024936504666666 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
     3630 * (H N / 10^150)))

theorem boost_nn (hn : threshold ≤ N) : 0 ≤ boost N := by
  have hw : A77N16.mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, A77N16.incidence N p := by
    refine Article169.Incidence75.kept hn (A77N16.incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold A77N16.incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [A77N16.incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have h4 : (∑ p ∈ rows N, ((start N p).card.choose 4:ℝ)) ≤ Quartic70.fourth N :=
    sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
      (fun _ _ _ => Nat.cast_nonneg _)
  have h := sum_le_sum (s := rows N) fun p hp => gain_row hn hp
  unfold boost
  simp only [sum_add_distrib,← mul_sum] at h
  unfold B81N14.excess draw
  unfold rows at h h4 ⊢
  linarith only [hw,h3,h04,h05,h4,h]

#print axioms boost_nn

def credits (N : ℕ) := A81N14.returned N + A78N03.credit N 0.222 + A79N08.choice N +
    A81N14.shortfall N + boost N + free N + singles N +
    2.580263495333334 * Article169.A77N16.shared N +
    3 * A81N18.Reserve.third N + 4.00000000000004 * A81N18.Reserve.spare N

def errors (N : ℕ) := 1.00000000000001 * A79N16.fee N 1 +
    2.00000000000002 * A79N16.fee N 2 + 3.00000000000003 * A79N16.fee N 3 +
    4.00000000000004 * A79N16.fee N 4

theorem errors_le (N : ℕ) : errors N ≤ 4.00000000000004 * totalErr N := by
  unfold errors
  linarith only [A79N16.split_error N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3]

theorem boosted (hn : threshold ≤ N) (he : Even N) :
    0.084208651577002 * H N + 0.634634240198419 * (H N / Real.log N) -
      errors N - A81N14.residual N + carry N + credits N < ((Band59.short N).card:ℝ) := by
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.side,B81N14.fourth] at ha
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold errors credits boost A81N18.Reserve.spare
  linarith only [B81N14.before hn he,ha,Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,A81N18.Reserve.third_joint hn he,A81N18.Reserve.fourth_sharp hn he,
    A81N14.signed_eq N,hp,hh]

theorem trimmed (hn : threshold ≤ N) (he : Even N) :
    0.007624465243580 * H N + 0.634634240198419 * (H N / Real.log N) -
      errors N - core N 0.18375 + spare N + credits N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  linarith only [boosted hn he,seventh hn he]

theorem credits_nn (hn : threshold ≤ N) : 0 ≤ credits N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hp : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold credits singles
  linarith only [ht,hs,hp,A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,boost_nn hn,
    B81N14.free_nn N,A81N18.Reserve.third_nn N,A81N18.Reserve.spare_nn N,
    Article169.A77N16.shared_nn N,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card]

#print axioms five
#print axioms credits_nn
#print axioms boosted
#print axioms trimmed
end Quartic

/-- Only rows with positive net weight remain in either counter.
Their cofactor payment is disjoint from the rows charged by the strip. -/
def retained (N : ℕ) (a : ℝ) :=
  (∑ p ∈ positiveRough N, coPay N p) + ∑ p ∈ below N a, coPay N p

theorem retained_nn (N : ℕ) (a : ℝ) : 0 ≤ retained N a :=
  add_nonneg (sum_nonneg fun _ _ => cp_nn _ _) (sum_nonneg fun _ _ => cp_nn _ _)

theorem counted_core (N : ℕ) (a : ℝ) :
    core N a + retained N a ≤
      ((positiveRough N).card:ℝ) + 0.370395243 * (below N a).card := by
  have h₁ : (∑ p ∈ rough N, max 0 (row N p)) = ∑ p ∈ positiveRough N, row N p := by
    rw [positiveRough,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  have h₂ := sum_le_sum (s := positiveRough N) fun p hp =>
    show row N p + coPay N p ≤ 1 from
      (rough_le hp).trans (by unfold weight; split_ifs <;> norm_num)
  have h₃ := sum_le_sum (s := below N a) fun p hp =>
    show row N p + coPay N p ≤ 0.370395243 from by
      obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have h := A81N14.row_bound (mem_filter.mp hc).1
      rw [h1,Nat.cast_one] at h
      unfold coPay
      linarith only [h]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h₂
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm] at h₃
  rw [core,h₁,retained]
  linarith only [h₂,h₃]

theorem counted (hn : threshold ≤ N) (he : Even N) :
    0.007624465243580 * H N + 0.634634240198419 * (H N / Real.log N) -
      errors N - ((positiveRough N).card:ℝ) - 0.370395243 * (below N 0.18375).card +
      retained N 0.18375 + spare N + credits N < (D b170 N:ℝ) := by
  linarith only [trimmed hn he,counted_core N 0.18375]

/-- Any failure of the printed bound forces a simultaneous lower
bound on the two remaining counters after restoration of all payments. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : ¬ (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)) :
    0.007621025985580 * H N + 0.634634240198419 * (H N / Real.log N) +
      retained N 0.18375 + spare N + credits N <
    ((positiveRough N).card:ℝ) + 0.370395243 * (below N 0.18375).card + errors N := by
  linarith only [counted hn he,le_of_not_gt h]

#print axioms seventh
#print axioms counted
#print axioms obstruction
end Article169.A85N01
